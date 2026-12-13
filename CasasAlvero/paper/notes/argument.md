# What is needed for the unrestricted theorem

This record summarizes the investigation of 13 December 2026. It separates the statements in the [manuscript](../paper.pdf) from two attempts to prove the remaining implication.

## A common nonzero coefficient

Let $f$ be monic of degree $n>1$ with $r\ge2$ distinct roots $x_i$ of multiplicities $b_i$. Write $M=\max b_i$ and $N=n-M$. Define

$$
P_i(T)=T^n f(x_i+T^{-1})=\prod_{h\ne i}(1+(x_i-x_h)T)^{b_h}.
$$

For $1\le j\le N$, the coefficient $[T^j]P_i$ equals $f^{(n-j)}(x_i)/(n-j)!$. For $N<j<n$ the root of multiplicity $M$ already supplies a witness. Thus a proof for every characteristic-zero polynomial is equivalent to finding some $j\in[1,N]$ for which $\prod_i [T^j]P_i\ne0$.

Theorem 5 gives an index no larger than $C(r-1,t)$ when the minimum degree of $t$ products is at least that large. Its proof treats the factors in different rows independently. It applies to the rows above for any choice of $t$ witnesses covering the top $N$ derivatives. This leaves precisely the short range $N<C(r-1,t)$ to be dealt with for such a choice. Theorem 1 bounds $n$ there separately for each $r$. It provides no common upper bound for $r$.

There is a simple reason why an argument for unrelated products cannot yield the required conclusion at their minimum degree. The polynomials $1+T^2$ and $1+T^3$ have no common positive index in their supports, even though both are products of linear factors with integral exponents. A sharper theorem must make use of additional information. For the target problem every row is a translate of a single polynomial.

## A second obstruction from local moments

Write $n=mp^e$ for a prime divisor $p$ and $p\nmid m$. The logarithmic derivative $f'/(nf)$ has integral coefficients at infinity after normalizing the roots. This allows the use of divided differences to interpolate indicators of groups of roots, with a loss smaller than one in valuation. The sum of the multiplicities in each such group must be a multiple of $p^e$. Thus there are at most $m$ groups through a range of scales.

When $r$ is too small relative to $p^e$, at one of those scales the roots in each group can be replaced by one representative in certain moments. Taking the product of the resulting expressions over the groups gives an exponential sum. Its recurrence transports the high valuation from the positive indices back to zero, where the factors are the masses outside each group. Their product has explicitly bounded valuation. This yields Theorem 9 even when the smaller problem in degree $m$ has counterexamples in characteristic $p$. Proposition 11 gives a related lower bound on the absolute ramification of a splitting field.

The argument requires a range of indices $Hu$ with $H\ge Ar$ and $HJ\le p^e/p^K$. An unrestricted counterexample can have $r$ comparable to $n$. Then no such range is guaranteed. Neither high ramification nor many distinct roots is prohibited by the original hypotheses.

## Why continuous multiplicities lose information

Proposition 4 proves finiteness by projecting to total weight. A finite image can have isolated integral points. In particular, one cannot assume that a solution at an integer continues to nearby total weights.

Even imposing real nodes, all weights at least one and a largest weight greater than two does not by itself contradict the full infinite system of Proposition 4. For a direct check let $6\le s\le7$ and set

$$
c=\frac12+\frac1{s(s-1)},\qquad y=1+\sqrt{1-c},\qquad
G_s(X)=X^4-sX^3+\binom{s}{2}cX^2+\binom{s}{4}(3-6c).
$$

By expansion $G_s(1)=0$, and with $y$ evaluated at the corresponding endpoint we have

$$
G_6(y)=\frac{-371+16\sqrt{105}}{225}<0,\qquad
G_7(y)=\frac{-740+75\sqrt{210}}{441}>0.
$$

Choose $6<s<7$ for which $G_s(y)=0$. The other two roots are real and of opposite signs because the constant term is negative. Their sum is $s-1-y>3$, so the positive one exceeds $y$. These are four distinct nonzero real roots. Give each of these roots weight one and the node at the origin weight $s-4$.

The generating series at the origin is $T^4G_s(1/T)$. At a node $z$ the series is obtained by substituting $T/(1+zT)$ and multiplying by $(1+zT)^s$. Through degree four the normalized coefficients are $a_0,\ldots,a_4=1,-1,c,0,3-6c$. The four required zeros occur at $1,y,0,1$, respectively. Indeed the normalized polynomials have values $1-1$, $y^2-2y+c$, $0$ and $1-4+6c+3-6c$ there. All higher coefficients vanish at the origin. The total weight $s$ is nonintegral, so this construction gives no polynomial counterexample.

## A first-order test for raising the degree

Fix distinct witnesses $u_1,\ldots,u_t$ with $t\ge2$ and let $a(k)$ label the witness for order $k$. Impose $f(u_i)=0$ and $f^{(k)}(u_{a(k)})=0$ for $1\le k<n$. These are $n+t-1$ equations in the $n$ lower coefficients of a monic polynomial and the $t$ nodes. At a solution, simultaneous translations and dilations give two independent tangent directions. Hence the Jacobian has a nonzero left kernel.

For each element $(b_i,c_k)$ of that kernel put

$$
L_i(g)=b_i g(u_i)+\sum_{a(k)=i} c_k g^{(k)}(u_i),\qquad L=\sum_i L_i.
$$

The columns for coefficients and nodes give $L(g)=0$ for $\deg g<n$ and $L_i(f')=0$ for every $i$. Since $L(f)=0$, this extends to $\deg g\le n$. Applying $L$ to $X^2 f'-nXf$ and using the product rule gives

$$
\sum_{k=1}^{n-1} k(n-k+1)c_k f^{(k-1)}(u_{a(k)})=0 .
$$

For a first-order change $f\mapsto (1-\varepsilon X)f+\varepsilon g$ with $\deg g\le n$ and moving nodes, the same equations require $L(Xf)=0$ for every left kernel element. Equivalently,

$$
\sum_{k=1}^{n-1} k c_k f^{(k-1)}(u_{a(k)})=0 .
$$

The factor $n-k+1$ in the first identity varies with $k$. No implication to the second identity has been established. Even its proof would address only the first-order equations for the given labels. A degree-raising argument would still need an actual family and the added derivative condition.

## Remaining scope

The six-root argument leaves configurations of six collinear points using all four interior roots. More generally the available bounds allow arbitrarily many roots with large splitting-field ramification. A proof of the original conjecture must cover those configurations. The extra local hypotheses in Appendix B and any uniform isolation estimate for a deformation require independent justification.
