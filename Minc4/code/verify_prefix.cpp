// Reproduction of the finite prefix certificate in the original Minc4 manuscript.
// Requires C++20. Compile with optimizations enabled.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {

using Mask = std::uint32_t;
using Integer = std::int64_t;

constexpr int max_rows = 9;
constexpr int max_columns = 3 * max_rows + 1;
constexpr int max_unused_columns = max_columns - max_rows;
constexpr int max_cached_columns = 3 * (max_rows - 1) + 1;

constexpr Integer scale = 100000;
constexpr Integer degree_two_upper = 141422;
constexpr Integer degree_three_upper = 181713;
constexpr Integer degree_four_lower = 221336;

static_assert(degree_two_upper * degree_two_upper > 2 * scale * scale);
static_assert(degree_three_upper * degree_three_upper * degree_three_upper >
              6 * scale * scale * scale);
// Reduce 221336/100000 to 27667/12500 before taking fourth powers.
constexpr Integer fourth_power(Integer x) { return x * x * x * x; }
static_assert(degree_four_lower * 12500 == 27667 * scale);
static_assert(fourth_power(27667) < 24 * fourth_power(12500));

constexpr Mask bit(int index) { return Mask{1} << index; }
constexpr Mask first_bits(int count) { return bit(count) - 1; }

struct Term {
    Mask used;
    int count;
};

struct Prefix {
    int rows = 0;
    int columns = 0;
    std::array<Mask, max_columns> incidence{};
    std::vector<Term> injections;
};

struct Counts {
    Integer visited = 0;
    Integer pruned = 0;
    Integer closed = 0;
    Integer maximum = 0;

    bool operator==(const Counts&) const = default;
    Integer continued() const { return visited - pruned - closed; }
};

class CertificateSearch {
public:
    void run() {
        prepare_bounds();
        Prefix root;
        root.injections.push_back({0, 1});
        visit(root, first_bits(4), 0);

        constexpr std::array<Counts, max_rows> expected = {{
            {1, 0, 0, 0},
            {4, 0, 0, 0},
            {18, 0, 0, 0},
            {214, 0, 1, 24},
            {5467, 336, 1, 44},
            {172171, 73648, 10, 82},
            {5938072, 5846270, 154, 148},
            {10026961, 10026946, 4, 360},
            {758, 758, 0, 0},
        }};
        std::cout << "rows visited pruned closed continued max_closed\n";
        Integer total = 0;
        for (int rows = 1; rows <= max_rows; ++rows) {
            const auto& count = counts[rows];
            std::cout << rows << ' ' << count.visited << ' ' << count.pruned << ' '
                      << count.closed << ' ' << count.continued() << ' '
                      << count.maximum << '\n';
            if (count != expected[rows - 1]) {
                throw std::logic_error("prefix statistics disagree with the manuscript");
            }
            total += count.visited;
        }
        std::cout << "total " << total << "\nPASS\n";
    }

private:
    Integer weight[max_unused_columns + 1][max_unused_columns + 1]{};
    Integer threshold[max_columns + 1]{};
    std::array<Counts, max_rows + 1> counts{};
    // Scratch storage for aggregating injections with the same set of used columns.
    // Populated only before depth nine and cleared before descending further.
    std::array<int, bit(max_cached_columns)> tally{};

    void prepare_bounds() {
        weight[0][0] = scale;
        for (int a = 0; a <= max_unused_columns; ++a) {
            if (a > 0) {
                weight[a][0] = (weight[a - 1][0] * degree_three_upper + scale - 1) / scale;
            }
            for (int b = 1; a + b <= max_unused_columns; ++b) {
                weight[a][b] = (weight[a][b - 1] * degree_two_upper + scale - 1) / scale;
            }
        }
        threshold[7] = 148 * scale;
        for (int columns = 8; columns <= max_columns; ++columns) {
            const Integer previous = threshold[columns - 1];
            threshold[columns] = (previous / scale) * degree_four_lower +
                                 (previous % scale) * degree_four_lower / scale;
        }
    }

    static bool respects_overlap(const Prefix& previous, Mask row, int overlap) {
        std::array<int, max_rows - 1> shared{};
        for (Mask other_columns = row; other_columns; other_columns &= other_columns - 1) {
            const Mask incidence = previous.incidence[std::countr_zero(other_columns)];
            for (Mask other_rows = incidence; other_rows; other_rows &= other_rows - 1) {
                if (++shared[std::countr_zero(other_rows)] > overlap) {
                    return false;
                }
            }
            for (Mask pairs = other_columns & (other_columns - 1); pairs; pairs &= pairs - 1) {
                const Mask paired_incidence = previous.incidence[std::countr_zero(pairs)];
                if (std::popcount(incidence & paired_incidence) >= overlap) {
                    return false;
                }
            }
        }
        return true;
    }

    void visit(const Prefix& previous, Mask row, int overlap) {
        Prefix prefix;
        const int rows = prefix.rows = previous.rows + 1;
        const int columns = prefix.columns = std::max(previous.columns, int(std::bit_width(row)));
        if (rows > max_rows || columns > 3 * rows + 1 || std::popcount(row) != 4) {
            throw std::logic_error("invalid prefix dimensions");
        }
        if (rows >= 3 && overlap < 4 && !respects_overlap(previous, row, overlap)) {
            return;
        }
        Counts& count = counts[rows];
        ++count.visited;

        Mask full = 0;
        Mask one = 0;
        Mask two = 0;
        int pivot = -1;
        int highest_degree = 0;
        for (int column = 0; column < columns; ++column) {
            const Mask incidence = previous.incidence[column] |
                                   ((row & bit(column)) ? bit(rows - 1) : 0);
            prefix.incidence[column] = incidence;
            const int degree = std::popcount(incidence);
            if (degree < 1 || degree > 4) {
                throw std::logic_error("invalid column degree");
            }
            if (degree == 1) one |= bit(column);
            if (degree == 2) two |= bit(column);
            if (degree == 4) {
                full |= bit(column);
            } else if (degree > highest_degree) {
                highest_degree = degree;
                pivot = column;
            }
        }

        Integer upper = 0;
        for (const auto& [used, multiplicity] : previous.injections) {
            Mask available = row & ~used;
            const Mask needed = full & ~used;
            if (needed) {
                if (std::popcount(needed) > 1) continue;
                available &= needed;
            }
            for (; available; available &= available - 1) {
                const Mask used_next = used | bit(std::countr_zero(available));
                const int a = std::popcount(one & ~used_next);
                const int b = std::popcount(two & ~used_next);
                upper += multiplicity * weight[a][b];
                if (pivot >= 0 && rows < max_rows) {
                    if (tally[used_next] == 0) prefix.injections.push_back({used_next, 0});
                    tally[used_next] += multiplicity;
                }
            }
        }
        for (auto& [used, multiplicity] : prefix.injections) {
            multiplicity = tally[used];
            tally[used] = 0;
        }

        if (pivot < 0) {
            if (columns != rows || upper % scale != 0) {
                throw std::logic_error("invalid closed prefix");
            }
            if (rows == max_rows) throw std::logic_error("closed prefix at depth nine");
            ++count.closed;
            count.maximum = std::max(count.maximum, upper / scale);
            return;
        }
        if (columns >= 8 && upper < threshold[columns]) {
            ++count.pruned;
            return;
        }
        if (rows == max_rows) throw std::logic_error("unpruned prefix at depth nine");

        if (rows == 1) {
            // Transpose if needed so the maximum overlap is attained by two rows.
            for (int limit = 1; limit <= 4; ++limit) {
                visit(prefix, first_bits(limit) | (first_bits(4 - limit) << 4), limit);
            }
        } else {
            extend(prefix, pivot, overlap, 0, 3, bit(pivot));
        }
    }

    void extend(const Prefix& prefix, int pivot, int overlap, int start, int left, Mask row) {
        if (left == 0) {
            visit(prefix, row, overlap);
            return;
        }
        for (int column = start; column < prefix.columns; ++column) {
            if (column == pivot || std::popcount(prefix.incidence[column]) == 4) continue;
            bool first_in_class = true;
            for (int other = start; other < column; ++other) {
                if (other != pivot && prefix.incidence[other] == prefix.incidence[column]) {
                    first_in_class = false;
                    break;
                }
            }
            if (first_in_class) {
                extend(prefix, pivot, overlap, column + 1, left - 1, row | bit(column));
            }
        }
        visit(prefix, row | (first_bits(left) << prefix.columns), overlap);
    }
};

}  // namespace

int main() {
    static CertificateSearch search;
    try {
        search.run();
    } catch (const std::logic_error& error) {
        std::cerr << "FAIL " << error.what() << '\n';
        return 1;
    }
}
