// Exact verification of the lattice and box comparisons in the square-frame paper.
// Build with a C++17 compiler supporting signed 128-bit integers.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Int = std::int64_t;
using Wide = __int128_t;
constexpr Int B = 1000000000, piLo = 3141592653, piHi = 3141592654;
constexpr Int square(Int x) { return x*x; }

void require(bool ok, const char *test, Int index) {
    if (!ok) {
        std::cerr << test << " failed at " << index << '\n';
        std::exit(EXIT_FAILURE);
    }
}

// q is the positive-quadrant count at squared radius s, including the circle.
// p is the closed nonnegative-quadrant count there. For strict counting use
// it on the next half-open interval s < R^2 <= s+1.
void square_bounds() {
    constexpr int A = 9261;
    std::vector<std::uint16_t> bins(A*A+1);
    for (int i=1; i<A; ++i)
        for (int j=1; i*i+j*j<=A*A; ++j) ++bins[i*i+j*j];
    Int q=0, t=0;
    for (Int s=0; s<=square(A); ++s) {
        q += bins[s];
        if (square(t+1)<=s) ++t;
        const Int p=q+2*t+1;
        // All four estimates are scaled by 4B.
        const Int du=piHi*(s+1)-4*B*q, nu=4*B*p-piLo*s;
        const Int dl=piLo*s-4*B*q, nl=4*B*p-piHi*(s+1);
        const Int hi=std::max(du,nu), lo=std::min(dl,nl);
        if (s<square(96)) require(hi<=4*B*109,"constant upper bound",s);
        else require(Wide(hi)*hi<Wide(4560000000)*4560000000*s,"linear upper bound",s);
        if (s>=square(128)-1)
            require(lo>0 && Wide(lo)*lo>Wide(3500000000)*3500000000*(s+1),
                    "linear lower bound",s);
        // The ratios d(R)/R and n(R)/R are monotone on their half-open
        // intervals. These additional comparisons apply to multiple holes.
        require(Wide(du)*du*9<Wide(16*B)*(16*B)*(s+1),
                "Dirichlet upper ratio",s);
        if (s>=9)
            require(dl>0 && Wide(dl)*dl>Wide(2200000000)*2200000000*s,
                    "Dirichlet lower ratio from 3",s);
        if (s>=21)
            require(dl>0 && Wide(dl)*dl>Wide(2520000000)*2520000000*s,
                    "Dirichlet lower ratio from sqrt(21)",s);
        if (s>=35)
            require(nl>0 && Wide(nl)*nl>Wide(2480000000)*2480000000*(s+1),
                    "Neumann lower ratio from 6",s);
        if (s>=36)
            require(Wide(nu)*nu<Wide(6000000000)*6000000000*s,
                    "Neumann upper ratio above 6",s);
        if (s==35) require(p==33,"Neumann count at 6",s);
    }
    std::cout << "Verified " << square(A)+1 << " squared-radius intervals.\n";
}

// All lengths are integer numerators in units of 1/S.
constexpr Int S=2048, F=16;
constexpr int maxZ=384;
std::vector<Int> positive, nonnegative;

void prepare() {
    for (int i=0; i<=maxZ; ++i)
        for (int j=0; j<=maxZ; ++j) {
            nonnegative.push_back(square(i)+square(j));
            if (i && j) positive.push_back(square(i)+square(j));
        }
    std::sort(positive.begin(),positive.end());
    std::sort(nonnegative.begin(),nonnegative.end());
}

Int count_square(Int length, bool dir) {
    const Int bound=square(length)-(dir?0:1);
    if (bound<0) return 0;
    const auto &v=dir?positive:nonnegative;
    return std::upper_bound(v.begin(),v.end(),bound/square(S))-v.begin();
}

// j is the transverse index. The largest admissible longitudinal index m
// never increases as j increases. For Neumann, subtract one before testing.
Int strip(Int x, Int y, bool dir) {
    if (x==0 || y==0) return 0;
    Int count=0, m=y/S;
    for (Int j=dir?1:0; j*S<=x; ++j) {
        const Wide rhs=Wide(square(x)-square(j*S))*square(y)-(dir?0:1);
        while (m>=0 && Wide(square(m*S))*square(x)>rhs) --m;
        count+=std::max<Int>(0,m+(dir?1:0));
    }
    return count;
}

Int corner(Int u, Int v, bool dir) {
    if (u==0 || v==0) return 0;
    Int count=0, m=v/S;
    for (Int j=0; (2*j+1)*S<=2*u; ++j) {
        const Wide rhs=Wide(4*square(u)-square((2*j+1)*S))*square(v)-(dir?0:1);
        while (m>=0 && Wide(square((2*m+1)*S))*square(u)>rhs) --m;
        count+=m+1;
    }
    return count;
}

// Each coordinate offset divided by x lies in one of two intervals.
// The two coordinate axes are interchangeable. Round the four widths
// upwards for a Dirichlet upper bound and downwards for a Neumann lower bound.
Int pieces(Int x, Int y, bool dir) {
    if (x==0 || y==0) return 0;
    constexpr Int H=2*F;
    Int w[2][2], sides[2];
    for (int i=0; i<2; ++i) {
        const Int a=i*x/H, b=((i+1)*x+H-1)/H;
        w[i][0]=x-(dir?a:b);
        w[i][1]=x+(dir?b:a);
        sides[i]=strip(w[i][0],y,dir)+strip(w[i][1],y,dir);
    }
    Int bound=0;
    for (int i=0; i<2; ++i) for (int j=0; j<=i; ++j) {
        Int value=sides[i]+sides[j];
        for (Int u:w[i]) for (Int v:w[j]) value+=corner(u,v,dir);
        if (i==0 || (dir?value>bound:value<bound)) bound=value;
    }
    return bound;
}

struct Cover {
    const bool aligned;
    Int nodes=0, leaves=0, tail=0, gap=0, ritz=0, cosine=0;
    int maxDepth=0;

    void visit(Int x, Int y, Int h, int depth) {
        ++nodes;
        maxDepth=std::max(maxDepth,depth);
        const Int X=x+h, Y=y+h, z=2*x+y, Z=2*X+Y;
        if (z>=128*S) { ++leaves; ++tail; return; }
        const Wide unit=Wide(B)*square(S);
        const Wide correction=Wide(B/50)*S*Z;
        const Wide low=Wide(piLo)*x*(x+y), high=Wide(piHi)*X*(X+Y);
        auto d_ok=[&](Int k) { return k==0 || k*unit+correction<low; };
        auto n_ok=[&](Int k) { return k*unit>high+correction; };

        // An arbitrary-position box can miss either of the claimed size ranges.
        bool d=(!aligned && 11*y>18*X) ||
               d_ok(count_square(Z,true)-count_square(y,true));
        bool n=(!aligned && 3*y>2*X) || n_ok(1) ||
               n_ok(count_square(z,false)-count_square(Y,false));
        bool useGap=false, useRitz=false, useCosine=false;
        if (aligned) {
            const Int lowerY=F*y-2*X, upperY=F*Y+2*X;
            if (!d && 2*square(Z)<=41*square(S) && 25*lowerY>=11*F*Z && d_ok(11))
                d=useGap=true;
            if (!n) n=(2*square(z)>=3*square(S) && n_ok(3)) ||
                      (square(z)>=3*square(S) && n_ok(4));
            if (!n) {
                useRitz=(square(z)>=7*square(S) && 10*upperY<=7*F*z && n_ok(7)) ||
                        (square(z)>=15*square(S) && 5*upperY<=3*F*z && n_ok(12)) ||
                        (square(z)>=24*square(S) && 3*upperY<=2*F*z && n_ok(16)) ||
                        (square(z)>=24*square(S) && 2*upperY<=F*z && n_ok(18)) ||
                        (square(z)>=48*square(S) && 8*upperY<=5*F*z && n_ok(29));
                n=useRitz;
            }
            if (!d && h<=S/16) d=d_ok(pieces(X,Y,true));
            if (!n && h<=S/16) n=n_ok(pieces(x,y,false));
        } else if (!n && 4*square(z)>=15*square(S) && n_ok(4)) {
            n=useCosine=true;
        }
        if (d && n) {
            ++leaves;
            gap+=useGap; ritz+=useRitz; cosine+=useCosine;
            return;
        }
        require(h>1,"unresolved parameter box",nodes);
        for (int i=0; i<2; ++i)
            for (int j=0; j<2; ++j) visit(x+i*h/2,y+j*h/2,h/2,depth+1);
    }

    void verify() {
        visit(0,0,128*S,0);
        require(4*leaves==3*nodes+1,"quadtree identity",nodes);
        std::cout << (aligned?"Aligned":"Free") << " comparison: "
                  << nodes << " nodes, " << leaves << " leaves, depth " << maxDepth
                  << ", tail " << tail << ", gap " << gap << ", Ritz " << ritz
                  << ", cosine " << cosine << ".\n";
    }
};

int main() {
    square_bounds();
    prepare();
    Cover{true}.verify();
    Cover{false}.verify();
}
