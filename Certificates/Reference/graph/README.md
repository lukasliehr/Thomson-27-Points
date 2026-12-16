# Fixed-graph experiments and exact certificates for 27 points

> The ordinary bounds in this note are the initial passes. See [the angular calculation](../angular/README.md) for the later exclusions and the sharper bound on row 161.

These files answer two conditional questions. How many specified graph cells can a single matrix-valued zonal bound exclude? What prevents such bounds from finishing the proof? The first answer depends strongly on the pair intervals. For the second, three explicit obstructions survive **every Legendre degree**.

## Replay

From this directory, using the workspace Python environment, run

```sh
../.venv/bin/python check_exclusions.py
../.venv/bin/python check_barrier.py
```

The first checker uses Python integers and bounded NumPy signed integers. The second uses the Python standard library and reads the center in [competitor209.txt](../local/competitor209.txt). Neither checker imports the search code or a numerical optimization package. Both require assertions enabled. The combined replay takes under a minute on the development machine.

## Conditional graph exclusions

Let $t_{ij}=x_i\cdot x_j$. The supplied [catalogue](h6.txt) numbers graphs from zero. Each row gives the cyclic neighbors of each vertex, starting at `a` for vertex 0 and ending at `{` for vertex 26. The catalogue consists of the 271 sphere triangulations with 27 vertices and degrees 5 and 6 obtained by filtering the 329,824 minimum-degree-five outputs of Plantri 5.5. This enumeration is a search input. The [independent disk recursion](../census/README.md) proves coverage when the contact graph is a degree-five-and-six triangulation. It does not show that a global minimizer must belong to this class.

In the table, every edge has $t\in[a,0.832]$. A nonedge with no common neighbor has $t\le h_0$. A nonedge with at least one common neighbor has $t\le h_+$. For any pair with $k\ge 1$ common neighbors the lower bound is $t\ge 2ka^2/(1+(k-1)0.832)-1$, obtained by applying Cauchy–Schwarz to the sum of those neighbors and $x_i+x_j$.

| Assumed graph cell | $a$ | $h_+$ | $h_0$ | Excluded rows | Minimum certified surplus over 287.302615034 |
|---|---:|---:|---:|---:|---:|
| [Initial threshold](initial.npz) | .53 | .53 | .53 | 177 | .000658083 |
| [Threshold at chord .90](ordinary.npz) | .595 | .595 | .4168 | 254 | .000122141 |
| [Delaunay with edge chord at most 1.07](delaunay.npz) | .42755 | .595 | .4168 | 8 | .000903863 |

The last two rows assume a nonedge without a common neighbor has chord at least 1.08. All three are implications from the intervals stated. The third uses an additional conditional edge length bound. The threshold rows require that exact threshold graph to be one of the catalogue graphs. Drawing a Delaunay triangulation leaves open whether every edge lies above a prescribed dot product threshold.

The second row alone leaves 17 graph IDs. The subsequent [two-child check](check_split.py) excludes ID 4 and therefore leaves the following 16, including the candidate 161 and competitor 209. The verification and arithmetic bounds for that check are in the [census note](../census/README.md).

```text
7 27 32 39 46 81 82 112 122 150 159 161 178 209 244 245
```

The third row excludes IDs 89, 207, 229, 233, 234, 237, 242, 243. Relative to the second row, simply widening the edge interval loses most of the exclusions. Failure to find a bound on a row supplies no claim about realizability, energy or optimality of the method.

### Verification of each exclusion

The addition theorem for spherical harmonics gives $[P_l(t_{ij})]\succeq 0$, where $P_l(1)=1$. With any $Z_l=F_l^\mathsf{T} F_l$ it follows that

$$
E\ge -\sum_l\operatorname{tr}Z_l
 +\sum_{i<j}\min_{r\in J_{ij}}
\left(\frac1r-2\sum_l (Z_l)_{ij}P_l(1-r^2/2)\right).
$$

The archive stores the selected graph IDs and signed integer entries of $2^{16}F_l$. There are 14 rows per factor. The degree bound is 9 on the initial cells and 13 on the two revised sets, including zero padding. Intervals $J_{ij}$ in chord units are rounded outwards and split into 80 or 128 pieces.

Multiply each scalar objective by $r$. Its numerator is a polynomial of degree at most $n=2d+1$ for maximum degree $d$. On any piece $[u,v]$, every Bernstein coefficient of $r$ in degree $n$ is positive. The ratio of polynomials is at least the minimum ratio of corresponding Bernstein coefficients, by the nonnegative Bernstein basis. The checker uses

$$
P_l(1-r^2/2)=\sum_{m=0}^l(-1)^m\binom lm\binom{l+m}m r^{2m}/4^m,
\quad
b_i(r^p)=\frac{\sum_q\binom iq\binom{n-i}{p-q}u^{p-q}v^q}{\binom np}.
$$

The coefficient ratios for $1$ and $rP_l$ are tabulated downwards in units of $2^{-25}$. Each negative multiplier incurs one extra unit times its absolute magnitude. Python integers compute the tables. Before a NumPy matrix product, the checker bounds all absolute partial sums inside the signed 64-bit range. The fixed factor-size bound separately controls the Gram products and ordinary sums. The final reduction uses Python integers.

## Rigorous obstructions to a single zonal certificate

Assign a finite rational probability measure $\mu_{ij}$ to each unordered pair on its allowed dot products. The diagonal is always the point mass at 1. Put

$$
B_l=\left[\int P_l(t)\,d\mu_{ij}(t)\right]_{i,j=1}^{27},\qquad
\bar E=\sum_{i<j}\int (2-2t)^{-1/2}\,d\mu_{ij}(t).
$$

If every $B_l\succeq0$, replacing each minimum by the corresponding average in the preceding lower bound shows **every** such lower bound is at most $\bar E$. Indeed the resulting expression is $\bar E-\sum_l\operatorname{tr}(Z_l B_l)$. This applies regardless of degree, factor rank, numerical optimizer or label dependence. It also bounds any convergent limit of those certificates. These are formal one-pair distributions. They need no common realization by points in three dimensions.

Use the reference with the north pole followed by five regular pentagonal rings at heights $a,b,0,-b,-a$, then the south pole. The north pole has index 0, the rings have indices 1 through 25, and the south pole has index 26. Here $a=.753856444970348$, $b=.358924270356490$. The second and fourth rings are rotated by $\pi/5$. Call this coordinate matrix $X$, its Gram matrix $C$, and write $Q=X(X^\mathsf{T}X)^{-1}X^\mathsf{T}$. The checker verifies a permutation taking its threshold-.5 graph to catalogue row 161. Let $G_C=\sum_{i<j}(t_{ij}-C_{ij})^2$ and $T=\operatorname{tr}((I-Q)[t_{ij}])$. Bars denote the same expressions integrated pairwise.

| Certificate | Exact support restrictions | Upper bound on $\bar E$ | Additional strict inequalities |
|---|---|---:|---|
| [Small candidate box](barrier.json) | $\lvert t-C_{ij}\rvert\le.005001$ | 287.302515230 | |
| [Larger candidate box](outer.json) | $\lvert t-C_{ij}\rvert\le.050001$ | 287.296870789 | $\bar G_C>.19,\ \bar T>.021$ |
| [Competitor 209](barrier209.json) | Edges $[.60,.79]$, nonedges as below | 287.300733099 | $\bar G_{209}>.28$ |

On the competitor the nonedge intervals for 0, 1, 2 common neighbors are respectively $[-1,-.14],[-.18,.23],[.08,.49]$. Its $G_{209}$ uses the individually normalized rows from [the local comparison](../local/competitor209.txt). Thus even enforcing the additional lower bounds $G_C\ge.14, T\ge.01$ on the candidate box, or $G_{209}\ge.25$ on the competitor box, via nonnegative scalar multipliers does not suffice. For example, on $T\ge.01$ a uniformly valid energy lower bound can use $E-\lambda(T-.01)$, $\lambda\ge0$, but the corresponding integrated upper limit only decreases. The candidate reference heights differ from the [certified local heights](../local/candidate.py) by less than $10^{-15}$. Since all horizontal ring radii exceed $.65$, the changes in the dot products are below $10^{-14}$. This changes $\bar G_C$ by less than $2\cdot10^{-11}$. The formula for $Q$ given below yields an entrywise change below $10^{-13}$ and hence a change in $\bar T$ below $10^{-10}$. The obstruction to the local comparisons therefore has ample slack. Subdivision, consistency constraints between pairs, rank identities and stationarity remain available.

### Verification at every degree

The support and weights are integers divided by the recorded denominators. An integer square root rounds each energy term upwards. For dot products of the five rings, the checker evaluates the cosines of multiples of $\pi/5$ using $\sqrt5$ and uses integer square roots for ring radii. At scale $F=10^{22}$, each radius has error under one unit, each cosine under two, so the resulting dot product has error below 20 units. The squared column norms of $X$ are $u,u,v$ with $v=\sum_i z_i^2$, $u=(27-v)/2$. They exceed 8. Therefore $Q_{ij}=(C_{ij}-z_i z_j)/u+z_i z_j/v$ computed as two floors has error below five units. For the normalized competitor one signed integer square root evaluates each dot product to within one unit.

For fixed support point $t$ define

$$
N_t(p,q)^2=q^2+(p-tq)^2/(1-t^2).
$$

The Legendre update $(p,q)\mapsto(q,z)$, $z=((2l+1)tq-lp)/(l+1)$, is a contraction in this norm since

$$
N_t(q,z)^2=q^2+(z-tq)^2/(1-t^2)
 =q^2+\left(\frac l{l+1}\right)^2(p-tq)^2/(1-t^2).
$$

Rounding the new entry down in units $1/F$ adds less than $10000/F$ to the error norm because the checker verifies $(1-t^2)^{-1/2}\le10000$. Starting with $P_0=1$ and rounded $P_1=t$, the degree-$l$ error is at most $10000l/F$. The checker subtracts 26 times this error from the matrix diagonal, giving a lower bound as a quadratic form. Each Schur complement update rounds entries upwards by less than one integer unit and subtracts the matrix dimension on the diagonal, preserving the lower bound. Positive pivots through degree 1800 prove positive definiteness there.

For the tail, the norm at degree 1800 plus its error bounds all later absolute Legendre values at the same support point. The checker averages these absolute bounds and proves strict weighted diagonal dominance with positive weights. Hence all remaining matrices are positive definite too. The degree-zero matrix is the all-ones matrix.

## Reproducing the numerical search

The [search directory](search/) is optional. Its floating-point computations do not enter either checker. Run in a scratch directory to avoid overwriting the checked archives. `generate.py` accepts `--mode ordinary`, `--mode initial`, `--mode delaunay` or the default `all`. New solver versions may find different factors. The exact replay determines whether they suffice.

```sh
cd graph
root="$PWD"
mkdir -p scratch
cd scratch
"$root/../.venv/bin/python" "$root/search/generate.py" --workers 6
"$root/../.venv/bin/python" "$root/search/obstructions.py"
"$root/../.venv/bin/python" "$root/search/embedding.py"
```

The dual search uses L-BFGS on factor matrices with successive smooth approximations to minima on scalar grids. Hard cases restart at degree 11 and then 13. The obstruction search solves finite semidefinite programs on probability weights, using symmetry to reduce the matrices before rounding. CLARABEL can report limited numerical accuracy. The integer checker directly tests the rounded result.

As a diagnostic, normalizing the first three nonconstant graph Laplacian eigenvectors row by row and descending the Coulomb energy leads to the candidate energy on 255 of 271 graphs. Graphs 209 and 29 lead to two other stationary neighborhoods, with energy differences about .00699673 and .00691540. The second neighborhood has four nearly equal diagonal products around .538779. This leaves 73 edges at threshold .595. These observations guide the separate [local comparisons](../local/competitor.py).

To reproduce the catalogue from [Plantri 5.5](https://users.cecs.anu.edu.au/~bdm/plantri/plantri55.tar.gz), use the commands below in a fresh directory. The archive SHA-256 is `911cdf5bcca7294eb80f8f79fefc148183f7ba81da15b3aa4d6d2401a3bc7ded`. The filtered file has SHA-256 `2f21009d94bfdd8c11e7a065f9c3aed975896d60c7c5902644fb9be911968321`.

```sh
tar -xzf plantri55.tar.gz
make -C plantri55 plantri
plantri55/plantri -m5 -a 27 | LC_ALL=C grep -v '[a-z{]\{7\}' > h6.txt
sha256sum h6.txt
```

The optional [split search](search/split.py) regenerates the two factors for row 4 in the working directory. Run it from a scratch directory with the search environment. It uses a perturbed higher-degree start, adaptive refinement around competing scalar minima, and quadratic regularization during each refinement. Both factor arrays regenerated exactly on this machine.
