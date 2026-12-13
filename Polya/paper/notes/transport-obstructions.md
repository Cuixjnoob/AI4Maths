# Two tests for extending the Dirichlet transport argument

These are finite-dimensional checks on possible proof strategies. They do not provide counterexamples to any Pólya inequality.

## Closing channels in the common-endpoint determinant

In the one-dimensional determinant bound, a single potential \(A\) is compressed to the currently active coordinates. If channels can also close, one might keep the derivative data at the left endpoint and take the free outgoing datum \(y_i'-iky_i\) at the individual right endpoint of channel \(i\). Contractivity on the real axis already fails for two overlapping intervals.

Set \(a=\pi/4\), \(b=3\pi/\sqrt2\), \(I_1=(0,a+b)\), \(I_2=(a,2a+b)\) and take \(A\) to be the two by two matrix all of whose entries are one. Write \(p=y'\). At \(k=0\), the data after opening the second channel, with incoming derivatives \(v_1,v_2\), are
$$
 y=(v_1\sin a,0),\qquad p=(v_1\cos a,v_2).
$$
The symmetric eigenvector of \(A\) accumulates phase \(3\pi\) across the overlap. The antisymmetric eigenvector is free. Immediately before the first channel closes,
$$
 p=(-v_2,-v_1\cos a),\qquad
 y_2=-v_1\sin a+(b/2)(v_2-v_1\cos a).
$$
The two output rows are \(p_1\) and \(p_2\cos a-y_2\sin a\). Their determinant is
$$
 -\cos(2a)+(b/4)\sin(2a)=3\pi/(4\sqrt2)>1 .
$$
Small positive real frequencies and small positive definite perturbations of \(A\) preserve the strict failure by continuity. Reversing the direction gives the same test by interchanging the two channels.

## A phase change across a slit

A second potential approach uses one-sided boundary transport on two arcs separated by a gap. Projecting away the gap leaves a unitary transport between the two arcs. The following finite-dimensional calculation isolates the cost of varying that unitary. It applies to the algebraic model and does not assume a continuum determinant is defined.

Let \(A\) be a Hermitian matrix on \(K_L\oplus K_R\), let \(O_L,O_R\) map a common finite-dimensional port space into the two summands, and set \(O=\operatorname{diag}(O_L,O_R)\). Assume \(M=A+icOO^*\) is invertible, \(c>0\). Vary the lower off-diagonal block by \(2ic O_R R O_L^*\), with \(R\) a unitary on the port space. The determinant is multiplied by \(\det(I-KR)\), with
$$
 K=-2ic O_L^*(M^{-1})_{LR}O_R .
$$
This is just the identity \(\det(I+XY)=\det(I+YX)\). The matrix \(K\) is an off-diagonal block of \(I-2icO^*M^{-1}O\), which is unitary by \(M-M^*=2icOO^*\). Hence \(\|K\|\le1\).

Let \(R'=iRL\) with \(L\ge0\) and put \(V=KR\). Where \(I-V\) is invertible the continuous determinant phase satisfies
$$
 \frac{d}{dt}\arg\det(I-V)
 =\frac12\operatorname{tr}L-
 \frac12\operatorname{tr}\big(L(I-V)^{-*}(I-V^*V)(I-V)^{-1}\big).
$$
Indeed logarithmic differentiation gives \(-\operatorname{Re}\operatorname{tr}((I-V)^{-1}VL)\). If \(\|K\|\le\kappa\), the derivative is at most \(\kappa\,\operatorname{tr} L/(1+\kappa)\). The endpoint \(\operatorname{tr}L/2\) is sharp. Take \(c=O_L=O_R=1\) and \(A\) equal to the two by two matrix interchanging the coordinates. Then \(K=-i\). For \(R=e^{it}\) on \(0<t<\pi/2\) the phase of \(1+i e^{it}\) has derivative exactly \(1/2\).

Thus a contraction argument alone permits an additional positive phase when the transport through the gap changes. A proof using conformal slits would need information about the actual boundary response or the phase lost in imposing the slit condition.
