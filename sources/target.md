# Planar angle realizability with and without a reference configuration

Frederike Dümbgen, Majed El Helou and Adam Scholefield, [Realizability of Planar Point Embeddings from Angle Measurements](https://arxiv.org/pdf/2005.04469v1), §4.4, p. 3.

> Conjecture 1. If both linear and non-linear constraints are satisfied, then the angle set θ is realizable.

## Complete data and the published constraints

For every integer \(N\ge3\) let \(V=\{1,\ldots,N\}\), \(E=\binom V2\), \(\mathcal T=\binom V3\). Write \(ij=\{i,j\}\) and \(ijk=\{i,j,k\}\). As in §3.1, the data are all \(M=N\binom{N-1}2=3|\mathcal T|\) labeled, nondirected inner angles \(0<\theta_i(j,k)=\theta_i(k,j)<\pi\) on distinct labels, in any fixed indexing. Realization means existence of points \(p_i\in\mathbb R^2\) with every smaller angle between \(p_j-p_i\) and \(p_k-p_i\) equal to the specified entry. Points must be distinct with no three collinear. Similarities here allow translations, orthogonal maps including reflections, and positive scaling.

A reference configuration is any such nondegenerate point set, with no prescribed lengths or angle values imposed on the solution. Its triple signs (chirotope) are
\(\chi(i,j,k)=\operatorname{sgn}\det(p_j-p_i,p_k-p_i)\).
The paper's **equivalency class** specifies only the circular clockwise sequence of edges at each vertex. We distinguish this information from the choice of which adjacent angles add to which larger inner angle in §4.1.

For the single-point equations use the following exact branch convention. At each \(i\), follow the reference rays cyclically. If a gap exceeds \(\pi\), cut there and for each nonconsecutive pair in the resulting linear order equate its angle to the sum of the intervening consecutive angles. Otherwise impose the full consecutive sum \(2\pi\) and for each cyclically nonadjacent pair equate its angle to the consecutive sum on the shorter reference path. Equivalently use the following rows for every triple \(j,k,l\) of neighbors of \(i\), taken in increasing order. Put \(c_{ab}=\chi(i,a,b)\) at this vertex and sum over \((a,b)=(j,k),(k,l),(l,j)\):
\[
 \sum c_{ab}\theta_i(a,b)=
 \begin{cases}
 2\pi c_{jk} & c_{jk}=c_{kl}=c_{lj},\\
 0 & \text{otherwise}.
 \end{cases}                                                    \tag{S}
\]
These rows encode the branch of the adjacent sums. A simultaneous reversal of all signs gives the same conditions. There are no single-point rows for \(N=3\).

Fix any \(r\in V\). Write (T) for
\[
 \theta_i(j,k)+\theta_j(i,k)+\theta_k(i,j)=\pi
 \qquad (ijk\in\mathcal T),                                      \tag{T}
\]
and \((T_r)\) for just the triangles containing \(r\). The linear system \(A_\chi\theta=b_\chi\) is (S) at **every** point and \((T_r)\), or any equivalent affine row basis. Section 4.2's nullspace description corresponds to taking all affine relations on a branch when samples span its affine hull.

For each four-set choose **one** ordering \(a,b,c,d'\), calling \(a\) the hub. Equation (5) is
\[
 \frac{\sin\theta_b(a,c)}{\sin\theta_b(a,d')}
 \frac{\sin\theta_c(a,d')}{\sin\theta_c(a,b)}
 \frac{\sin\theta_{d'}(a,b)}{\sin\theta_{d'}(a,c)}-1=0.            \tag{5}
\]
Write \(F(a;b,c,d')\) for the logarithm of the product before subtracting one. The test (F) is \(F=0\). The full system uses \(K=\binom N4\) tests. Reversing the nonhub cycle negates \(F\).

**Source conventions.** In §4.1 an arc of \(\ell\) steps from \(k\) to \(k+\ell\) sums indices \(k,\ldots,k+\ell-1\), with cyclic indexing for a full turn. The printed inclusive upper index and start range do not implement these endpoints and the full turn. We use the stated geometric adjacent-sum rule. We distinguish the printed row counts in (3) and (6) from ranks. The single-point rank per vertex is \(\sum_{i=1}^{N-3}i\), and \(M-(2N-4)-L=\binom{N-2}2\). The branch is fixed by the conditions in §4.1, with the limitation on §3.1's clockwise description specified below.

## Theorem 1. Reference-based Conjecture 1

1. For every reference, every \(r\), and **every** choice of one ordering per four-set, \(A_\chi\theta=b_\chi\) and (5) on all four-sets hold if and only if there is a realization with signs \(\chi\), unique up to similarity. Existence of a passing branch is equivalent to unrestricted planar realizability. Sufficiency even holds for (S) defined by any alternating assignment of signs \(\pm1\) to distinct triples, without presupposing it is realizable.
2. The linear system alone implies (T) and makes all hub choices on each four-set equivalent as zero tests. Fix any pivot \(o\), possibly different from \(r\), and put \(W=V\setminus\{o\}\). Retain tests only on \(\{o\}\cup t\) for \(t\in J\subseteq\binom W3\), one arbitrary hub on each. On each reference branch this is sufficient for all inputs exactly when the oriented boundaries of \(J\) span the real cycle space of the complete graph on \(W\) (kernel of its oriented vertex-edge incidence matrix). The minimum is \(\binom{N-2}2\), attained by all \(t\) through any fixed \(s\in W\). Failure of spanning permits false positives arbitrarily close to each realization on that branch.
3. On any reference branch the linear rank is
\[
 L=N\binom{N-2}2+\binom{N-1}2=M-\binom N2+1.
\]
The whole affine solution space, before angle bounds, is the affine hull of the realizable tables on that branch, even using configurations in any open neighborhood of the reference.
4. At \(N=4\) the ordered point sets
\[
 ((0,0),(9,0),(0,9),(3,3)),\qquad
 ((0,0),(0,9),(3,3),(9,0))
\]
have identical clockwise lists and different linear systems. The affine hull of the union of their two branches is exactly (T). Thus the conjecture with the actual adjacent sums and the interpretation using only affine relations common to a clockwise class have different answers. The latter fails even with a choice of one test per four-set.

## Reference-free data and relation to Theorem 1

A fan at \(i\) is a collection of planar unit vectors \(u_{ij}\) with pairwise inner products \(\cos\theta_i(j,k)\) for distinct neighbors. Equivalently the matrix with these entries and diagonal ones is positive semidefinite of rank two. The **single-fan assumptions** are (T) and existence of a fan at one specified \(o\). The linear hypotheses of Theorem 1 imply these assumptions for every \(o\). Theorem 2 gives an equivalent test for membership in the union of the full systems of Theorem 1, using no supplied signs. Theorem 3 distinguishes the two sets of hypotheses before all tests are imposed.

In each triangle \(t\) put \(s_{t,e}=\log\sin\theta_i(j,k)\) for \(e=jk\subset t\), \(i\in t\setminus e\). Fix any base edge \(e_t\subset t\). Define, for the two other edges,
\[
 d_{t,e}=s_{t,e}-s_{t,e_t},\qquad
 (Bx)_{t,e}=x_e-x_{e_t}\quad(x\in\mathbb R^E).
\]
Use \(d_{t,e_t}=0\) as a convention only. Set
\[
 y^a_{bc}=d_{abc,ac}-d_{abc,ab},\qquad
 F(a;b,c,d')=y^a_{bc}+y^a_{cd'}+y^a_{d'b},                         \tag{F}
\]
where \(abc\) denotes an unordered triangle and the four labels are distinct. A test requires \(F=0\), the logarithmic form of (5). Choose one cyclic orientation of the three other labels per hub \(a\) on a four-set. Reversal negates the row. For a collection \(Q\) of tests let \(r(Q)\) be the real rank of their coefficient rows in the \(2|\mathcal T|\) coordinates of \(d\).

## Theorem 2. Exact rank criterion and local sharpness

The kernel of \(B\) consists of constants. The rows (F) span \(\ker B^\top\), of dimension
\[
 R=2\binom N3-\binom N2+1=\binom{N-2}2+2\binom{N-1}3.
\]
An explicit basis, for any \(s\in W\), consists of

* \(F(o;s,i,j)\) for \(i<j\) in \(W\setminus\{s\}\),
* \(F(i;o,j,k),F(j;o,i,k)\) for each \(i<j<k\) in \(W\).

Under the single-fan assumptions, realization is equivalent to \(Bx=d\) being solvable, and is unique up to similarity including reflection. For **every** collection \(Q\), passing it guarantees realization for all such inputs if and only if \(r(Q)=R\).

More precisely, fix the entire fan angle table at \(o\) of **any** realizable input. In the open product of triangle angle domains subject to (T) and this fixed table, the locus passing \(Q\) is a smooth submanifold of codimension \(r(Q)\). Inside it the realizable locus has codimension \(R-r(Q)\). For deficient rank there are nonrealizable inputs passing \(Q\) arbitrarily close to that very input with the prescribed fan unchanged. These perturbations admit no realization in any Euclidean dimension.

## Theorem 3. Uniform budgets on four-sets

For \(N\ge4\) and \(k=1,2,3,4\), the maximum possible rank using at most \(k\) hubs on each four-set is
\[
 \min\{R,k\tbinom N4\}.
\]
Thus the smallest uniform budget admitting a sufficient choice is three for \(N=4,5\), two for \(6\le N\le9\), and one for \(N\ge10\). Every choice of three distinct hubs per four-set suffices. For each \(N\ge4\) there are deficient choices even with two per four-set.

At \(N=4\), even with fans required at **all** vertices, every specified pair of hubs admits false positives. Three suffice. Locally, given any realizable table \(\theta^0\), set \(\delta=\min_m\{\theta_m^0,\pi-\theta_m^0\}\). With all fans and (T), any one hub suffices for \(\|\theta-\theta^0\|_\infty<2\delta/3\).

More precisely, at \(N=4\) write \(x_{ij}=\theta_i(k,l)\) for \(\{i,j,k,l\}=V\) and \(s_i=\sum_{j\ne i}x_{ij}\). A branch code gives the four local equations in vertex order. Symbol \(j\ne i\) means \(s_i=2x_{ij}\) (ray \(j\) in the middle), and \(*\) means \(s_i=2\pi\). Among the \(4^4\) codes, exactly 37 admit positive angles below \(\pi\) satisfying (T). Exactly seven of these have rank seven with (T), namely
\[
 2143,\quad3412,\quad4321,\quad *111,\quad2*22,\quad33*3,\quad444* .
\]
These are exactly the reference branches. The other 30 have rank eight with (T) and are the relabelings of \(2311\) and \(2341\). The table with rows in lexicographic neighbor-pair order, in units of \(\pi/6\),
\[
 (1,2,1),\quad (2,1,3),\quad (3,1,2),\quad (3,4,1)
\]
has code \(3142\), passes exactly hubs 1 and 2, and fails \(A_\chi\theta=b_\chi\) for every realizable \(\chi\) and every \(r\).

## Theorem 4. Short arcs and a reduced angular test

A circular order here is directed, with the same counterclockwise convention at every vertex. The following geometric facts concern actual realizations in general position.

* On any four labels the four circular neighbor lists distinguish convex position from a triangle with an interior point. In convex position they determine the cyclic hull order. If \(v\) is extreme with successive bounding rays to its two hull neighbors \(u,w\) (named so the interior sector runs counterclockwise from \(u\) to \(w\)) and there is a fourth extreme \(x\), then in every configuration with the same circular lists, the sector from \(u\) to \(w\) at \(v\) containing \(x\) is short (less than \(\pi\)) and contains every other neighbor strictly. All oriented triple signs are determined. This assertion uses no angle values. For an unsigned fan alone, membership of \(x\) in the short arc between \(u,w\) is equivalent to \(\theta_v(u,x)+\theta_v(x,w)=\theta_v(u,w)\).
* The same circular lists can occur for different triangular hulls. Independent fans with prescribed lists of a convex quadrilateral, (T) and two hub tests need not obey the convex short arcs.

Here is an angle criterion requiring no supplied lists or reference. Assume the single-fan hypotheses with \(o=v\) and that the fan lies in an open semicircle. Index its rays in order along their spanning short arc, using either reflection. For each triple \(a,b,c\) of other labels in this order put, at each \(i\in\{a,b,c\}\) with remaining labels \(j,k\),
\[
 A_i=\theta_i(j,k),\quad P_i=\theta_i(v,j),\quad Q_i=\theta_i(v,k),
 \quad L_i=|P_i-Q_i|,\quad U_i=\min(P_i+Q_i,2\pi-P_i-Q_i).
\]
Realizability is equivalent to the first group of basis tests in Theorem 2 with hub \(v\) and
\[
               A_a\ge L_a,\qquad A_c\ge L_c,\qquad A_b\ge U_b             \tag{M}
\]
for every such triple. This covers all configurations with a specified extreme vertex, including triangular hulls. If all fans exist, only the middle comparison in (M) needs testing. At each \(b\) with rays on both sides in the linear order at \(v\), it suffices to test this comparison on any spanning tree of the complete bipartite graph joining earlier to later labels (excluding \(v,b\)). For a given such \(v\), beyond the fan and triangle assumptions this uses \(\binom{N-2}2\) hub tests and \((N-3)^2\) comparisons. The extreme vertex may be found by trying all labels.
