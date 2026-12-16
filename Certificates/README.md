# Certificates

[Reference](Reference) contains the programs, data and estimates for the
computer-assisted proof. The data stay beside the checks that read them.
The [proof](Reference/PROOF.md) explains the mathematical implications and
the [stage index](Reference/README.md) lists the individual calculations.

## Complete verification

The [root instructions](../README.md#verification) install the two Python
dependencies and run all 19 stages. From the repository root the last command is

~~~sh
.venv/bin/python -Bu verify.py cap --jobs 24
~~~

The root entry point delegates to the original [driver](Reference/verify.py).
A complete run must exit successfully and print the final congruence statement.
The partial commands **core**, **reduction** and **finish** each check a portion
of the argument. Commands in the technical notes under Reference use that
directory as their working directory.

[MANIFEST.sha256](MANIFEST.sha256) covers the files under Reference. To check
the certificate package alone, run the following from the repository root.

~~~sh
(cd Certificates && sha256sum --quiet -c MANIFEST.sha256)
~~~

## Evidence and scope

| File | Contents |
| --- | --- |
| [Complete replay](Reference/logs/progress/cap.txt) | All 19 stages in a single run, including strict exclusions for the last 40 cases |
| [Environment and timings](Reference/SERVER.md) | Software versions, the proof snapshot and the time for each stage |
| [Final comparisons](Reference/finish/README.md) | Individual scalar bounds, the matrix witnesses and the coverage rule for every split |
| [Indexing audit](Reference/audit/README.md) | A second implementation of the last symmetry and subdivision checks |
| [Historical runs](Reference/logs) | Earlier stages, exploratory calculations and separate checks |

Proof verification uses Python, C++ and exact or outward-rounded arithmetic.
Numerical searches supply proposals. Only checked inequalities justify an
exclusion. The [additional search dependencies](Reference/requirements-search.txt)
are optional.
