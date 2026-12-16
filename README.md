# The Thomson problem for 27 points

This repository contains a computer-assisted proof of the Thomson problem for
$N=27$ points on the unit sphere $S^2$. The minimizing configuration is unique
up to orthogonal transformations and relabeling. It consists of the two poles
and five regular pentagons on parallel circles. Consecutive pentagons are
rotated by $36^\circ$ relative to one another.

The symmetry group is $D_{5h}$. The convex hull has 27 vertices, 75 edges and
50 triangular faces. The four colors in the drawing represent the four orbits
of the symmetry group.

![The 27 points and the edges of their convex hull rotating about the fivefold axis.](Visualization/thomson-27-minimizer.svg)

## Preliminaries

For a configuration $Y=(y_1,\ldots,y_{27})$ of distinct points of $S^2$, put

```math
E(Y)=\sum_{1\le i<j\le 27}\frac{1}{\lVert y_i-y_j\rVert}.
```

The configuration $X(a,b)$ consists of the poles $(0,0,\pm1)$ and the 25 points
below, indexed by $0\le j,k\le4$.

```math
\left(\sqrt{1-z_j^2}\cos\phi_{jk},\ \sqrt{1-z_j^2}\sin\phi_{jk},\ z_j\right)\quad\text{with}\quad\phi_{jk}=\frac{2k+(j\bmod 2)}{5}\pi .
```

The heights of the five rings are $(z_0,z_1,z_2,z_3,z_4)=(a,b,0,-b,-a)$.
The [stationarity equations and isolating box](Certificates/Reference/local/candidate.py)
specify the two heights. To the displayed precision they are
$a\approx0.75385644497034827435$ and $b\approx0.35892427035648965737$.

## Theorem

For every such $Y$ one has $E(Y)\ge E(X(a,b))$, with equality precisely for
the orthogonal images of $X(a,b)$ and permutations of their points. The
[certified energy enclosure](Certificates/Reference/local/README.md) has width
$10^{-100}$. Its first digits are

```math
287.30261503303916309139418675385828\ldots
```

## The proof

The argument imposes no symmetry assumption on a competing configuration.
It restricts a global minimizer by its contact graph and a triangulation of
its convex hull. A comparison using the rank of the Gram matrix and the
equilibrium equations proves uniqueness near the proposed minimizer.
Harmonic bounds and inequalities on spherical triangles exclude all other
cases.

| Directory | Contents |
| --- | --- |
| [AnalyticArguments](AnalyticArguments) | [Illustrated proof guide](AnalyticArguments/analytic_arguments.pdf), its source and a reading guide to the mathematical argument |
| [Certificates](Certificates) | [Detailed proof](Certificates/Reference/PROOF.md), reference programs, certificate data, [verification transcript](Certificates/Reference/logs/progress/cap.txt) and [additional audit](Certificates/Reference/audit/README.md) |
| [Visualization](Visualization) | [Animated SVG](Visualization/thomson-27-minimizer.svg) and [the Python program that generates it](Visualization/make_svg.py) |

## Verification

Use x86-64 Linux, Python 3.12 and a C++20 compiler supporting OpenMP and
signed 128-bit integers. Keep assertions enabled. From the repository root run

```sh
sha256sum --quiet -c SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -Bu verify.py cap --jobs 24
```

The [recorded full verification](Certificates/Reference/SERVER.md) took
**50 minutes 48 seconds** on Worldstream with 24 workers. This measures all
19 verification stages and excludes the initial search for fixed certificates.
Use **cap** for the complete check. The default **core** stage proves an
intermediate result.

The proof depends on the mathematical reductions, coverage of the finite
cases, integer and interval verifiers, compilers and arithmetic libraries.
See [the reference implementation](Certificates/Reference/README.md) for
the checks at each stage and the assumptions they use. Independent review is welcome.

## Related problems

The [15-point](https://github.com/lukasliehr/Thomson-15-Points) and
[16-point](https://github.com/lukasliehr/Thomson-16-Points) projects motivated
several of the reductions. The [account of the methods](Certificates/Reference/ROUTE.md)
describes which arguments carry over. The 27-point verification runs independently.
