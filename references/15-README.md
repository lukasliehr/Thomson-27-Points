# Fifteen Coulomb charges on the sphere

**A proposed computer-assisted proof, 14 December 2026.**
The full strict replay on an isolated local copy passed with zero
outstanding cases. The result awaits independent human review and has
not been formalized in a proof assistant.

**Theorem.** For fifteen distinct unit vectors in three dimensions the
minimum of the sum of the 105 reciprocal chord lengths is attained by
a unique configuration up to orthogonal transformations and relabelling.
Its symmetry group consists of six proper rotations and is isomorphic
to \(D_3\). The two mirror images are inequivalent under proper rotations
and relabelling.

The minimum lies strictly between the following number and that number
plus \(10^{-100}\).

~~~
80.6702441142939007956656148000121305093043884526817041409929436645313535348598365433496812201920425311
~~~

The [45 reference integers](evidence/reference.json) give an explicit
identification. Normalize each triple, then the minimizing configuration
is within \(10^{-107}\) in the Euclidean norm of the aligned labelled tuple.
This conclusion uses the [quantitative inner argument](TOP.md).
It does not require the normalized reference itself to be exactly critical.

**[Complete replay log](logs/complete.log) · [Measured times](TIMING.md) ·
[How to regenerate the witnesses](SEARCH.md)**

## The mathematical steps

1. A minimizing configuration exists. The normalized rational reference
   gives energy below \(U=80670244115/10^9\). A minimizer is collision-free
   and stationary. Contacts mean inner product at least \(1/5\), including
   equality.
2. [Geometry and enumeration](PROOF.md) reduce the graph premises to
   **70 energy inequalities and one azimuth comparison**. Starting from
   31 possible full neighbourhoods, the map proof enumerates a covering
   list of 250,732 complete graphs. It allows crossing contacts.
3. [The no-common-contact gap](../structural12/README.md) shows that a
   pair without a common neighbour has inner product below −0.36 or
   above 0.555. A common neighbour also gives a quantitative bound by
   Cauchy–Schwarz. The graph fixes which intervals may be used.
4. [Five harmonic degrees](ENERGY.md) give 105 separate univariate
   inequalities per leaf. The exact checker excludes 250,725 complete
   graphs in 583,051 leaves. The seven [explicit relabellings](named.json)
   are checked on all 105 pairs. The graph phase avoids the entire
   12,067-case queue and the numerical continuation through levels 12–15.
5. [Whole-graph inequalities](../cells12/README.md) exclude the six
   alternatives. This step uses the full stationary intervals on each
   alternative, so no additional saddle slabs are needed once all six
   pass. On K the [ordered cover](../fastcells/README.md) and
   [preceding certificates](../day/cells/) reduce localization to 16
   regions. [Final-cell checks](TOP.md) address the remainder.
6. With all outer regions of K excluded, the
   [core reduction](../check_core.py) and [local uniqueness](../LOCAL.md)
   give the chiral \(D_3\) minimizer up to orthogonal transformations
   and relabelling. The finite computations in steps 2–5 do not assume
   that a minimizer has any symmetry.

## What the strict run checked

| Part of the proof | Result |
|---|---:|
| Unlisted complete graphs removed | 250,725 |
| Remaining alternatives to K removed | 6 of 6 |
| K regions closed after the previous reduction | 16 of 16 |
| Zonal leaves outside the study list | 583,051 |
| Zonal leaves on the alternatives | 1,567,993 |
| Zonal leaves on K | 6,945,117 |
| Total zonal leaf checks | 9,096,161 |
| Open goals | **0** |

The leaf count measures one kind of arithmetic. It excludes the separate
graph premises, polynomial and matrix bounds, local inequalities and
geometric cover checks, which also passed. See the [complete
log](logs/complete.log) for all stages.

## Replay

From the repository root, use a little-endian Linux system, Bash,
Python 3.10+ without -O, python-flint and gmpy2, and g++ with C++20 and
signed 128-bit integer support. The tests used python-flint 0.9.0 and
gmpy2 2.3.2. The numerical optimizer is never loaded for verification.
The inputs are in the N15 working tree. Neither a server connection nor
the old release nor the sibling project is needed.

~~~sh
JOBS=6 bash reduction/twelve/verify.sh --graph
JOBS=6 bash reduction/twelve/verify.sh --partial
JOBS=6 bash reduction/twelve/verify.sh --complete
~~~

The first command ends at the seven graphs. The second runs the remaining
checks and prints any open goals. The third requires a complete proof
and fails if any of the prescribed regions or graphs have no proof.
Set **PYTHON** if the interpreter is not python3. Use a temporary
directory permitting native compilation with room for unpacked tree data.
Running without an argument selects the strict mode. To check a
distributed copy, run `sha256sum --quiet -c reduction/twelve/SHA256SUMS`
from its N15 directory. The [archive instructions](../../REPLAY.md)
describe the environment. The manifest is for transport integrity.
The proof checks do not trust recorded status flags.

The [strict isolated replay](logs/complete.log) took 15 min 37 s using up to ten workers.
The [clean graph replay](logs/replay-graph.log) took 328 seconds with six
workers on the shared local machine. This is a measurement of proof
checking. Generation times, assembly and the final geometric work are
separate. [Timing notes](TIMING.md) explain the scope.

### Verification dependencies

[inputs.py](inputs.py) regenerates the cones and identifies the exact
keys. [premises.py](premises.py) checks their numerical evidence, the
angular comparison and all extra analytic premises of the census and
energy tests. It uses [40 new cone certificates](evidence/centres/) and
[30 further certificates](evidence/files.txt) in the day directory.
The list in files.txt names all 70 inputs. A failure to find an extra
file cannot turn an inequality into a proof.

[maps.py](maps.py) runs the complete enumeration and compares all keys,
then performs an additional [reverse embedding check](rotations.cpp).
[zonal/finish.py](zonal/finish.py) checks exact set coverage. The separate
[audit](zonal/audit.py) recomputes all chord tables with a different
formula and compares the integer kernel with arbitrary precision
arithmetic. Optional [rejection tests](zonal/rejection_tests.py) exercise
corrupted data, including zero and truncated factors and missing children.

[top.py](top.py) obtains the exact ordered boxes from source data,
replays the candidate and whole-graph exclusions and runs the inner
checks. A successful individual optimization run, time estimate, saved
log or sampled energy by itself proves no exclusion.

## Regenerating the large graph witnesses

This optional search needs NumPy and a compiler with the usual native
optimization flags. It is separate from replay. The full graph keys and
the named maps must have been checked first.

~~~sh
work=$(mktemp -d)
python3 -uB reduction/twelve/zonal/regenerate.py "$work/search" --jobs 8
python3 -B reduction/twelve/zonal/finish.py --generated "$work/search"
~~~

The regenerator runs the two successive searches followed by a parallel
subdivision pass. Only exact verification against the complete key set
can end the process successfully. On a different processor it can find
different witnesses or require a larger node budget.

The floating solver for the 70 preceding graph inequalities is described
[here](../day/solver/README.md). For the 40 cone witnesses try degrees
2, 4 and 6 in order. The order-five independent-neighbour obstruction
is geometric. For the other 30 keys use the degrees in
[evidence/files.txt](evidence/files.txt). The degree is a search
parameter only. The proof checker charges the actual residual on every
rational interval.
