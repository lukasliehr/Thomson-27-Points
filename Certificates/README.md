# Certificates

The computational part of the proof consists of the statements that
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf) calls
certificates. Each of them is established by exact data on which the Lean kernel evaluates a
checker. The checkers and the theorems that derive a mathematical statement from an accepted check
are in [LeanCode](../LeanCode). This folder holds the data: 1,094 Lean modules, stored compressed.

The modules of this folder are modules of the Lake library `T27`. The file
`Certificates/<folder>/<Name>.lean.xz` is the module `T27.<Name>`, and Lean needs it as
`LeanCode/T27/<Name>.lean`; the program [unpack.py](unpack.py) writes these files. The folders
only sort the packed files, and the name of a module is unique.

| Folder | Statement | Modules | Main theorems |
| --- | --- | ---: | --- |
| [Reference](Reference) | The comparison near the configuration $X$ of the theorem: a positive semidefinite matrix of order 243 and a sum of squares (Section 4, Certificate 4.5) | 3 | `T27.Ref.Cert.psd_ok`, `T27.Ref.Cert.pos_ok` |
| [Grid](Grid) | Tables of lower bounds for the angles of a spherical triangle and for the other functions of a face, at the 115,240 nodes of three grids. All energy bounds for triangulations use them (Section 11, Certificate 11.3) | 11 | `T27.Face.tabs`, `T27.Face.cred_sound` |
| [Classes](Classes) | Energy bounds for all triangulations with given numbers of vertices of each degree. They exclude 13 classes and six regions of classes at once (files `GenK…`, `GenKR…`; Section 12, Certificate 12.2), they give the prices for the search in the other twelve classes (files `GenK…`; Certificate 12.4), and they exclude vertices with eight or more neighbours (files `EightR…`; Certificate 12.6) | 198 | `T27.GenK13.shut`, `T27.GenK22.slk`, `T27.C8.R.ok` |
| [Search](Search) | The searches in the twelve classes, 14.0 million steps. They leave 30,982 triangulations. The two digits after `GenC` are the class, and `GenRest` is the list of the 584 triangulations that need an individual bound (Section 13, Certificate 13.3) | 581 | `T27.Gen.C22.search` and the same theorem for the other classes |
| [Hulls](Hulls) | Bounds for single triangulations: the table with nine labels, which excludes all but 584 of the 30,982 (file `HullCertData9`; Section 14, Certificate 14.3), the bounds that exclude 580 of the 584 (files `HullCertPA…`, `HullCertPH…`; Certificate 14.6), and the bounds for the sets of long edges in the four triangulations that remain (files `HullCertPR…`; Section 15, Certificate 15.1). The files `HullCertPG…` contain functions that several of these bounds share | 86 | `T27.Nine.ent`, `T27.Gen.priced`, `T27.HC1.PR161.list` |
| [Pieces](Pieces) | Bounds for the four remaining triangulations with prescribed intervals for the edges, 213 pieces in 213 files; the number after the first letters of the name is that of the triangulation. The files `OneOutT` and `OneAxT` contain tables that the pieces share (Section 15, Certificate 15.4) | 215 | `T27.Cov.X81`, `T27.Cov.X82`, `T27.Cov.X161`, `T27.Cov.X209` |

The sections and the numbers of the certificates are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). A
*triangulation* is a triangulation of the sphere with 27 vertices, 75 edges and 50 faces; the
convex hull of a global minimizer of the energy gives one, and the certificates of the folders
`Classes`, `Search`, `Hulls` and `Pieces` show that it is the one of $X$. The *class* of a
triangulation is given by its numbers of vertices of degree four and of degree seven. The
certificates for the critical point, for the distances and for the supporting planes (Sections 3, 6,
7 and 8) and the covers of the four triangulations by pieces (Certificate 15.5) have their data in
the modules of [LeanCode/T27](../LeanCode/T27).

The folder `Search` contains more than half of the 36 MB.

## Data modules

A data module contains natural numbers, most of them in hexadecimal notation (`hex% "…"`),
definitions that arrange them, and theorems that the Lean kernel proves by evaluating a checker on
the data: theorems of the form `check data = true := by decide +kernel`. Some modules contain only
data, and the theorems are in other modules of their family. All of them were written by programs.
The header of a module often names its program; the programs are not part of this repository, and
nothing in the verification depends on them: Lean checks the modules as they are.

The unpacked modules have 180 MB. No packed file is larger than 1 MB.

## Unpacking

Lean needs the data modules as `.lean` files in `LeanCode/T27`. From the root of the repository:

```sh
python3 Certificates/unpack.py
```

This writes `LeanCode/T27/<Name>.lean` for every `<Name>.lean.xz` below this folder and then
compares all 1,546 modules of the three libraries with [MANIFEST.sha256](MANIFEST.sha256), which
lists the SHA-256 of every module, a data module in its unpacked form. The program needs Python 3
only.

```sh
python3 Certificates/unpack.py --check    # only compare the modules with the manifest
python3 Certificates/unpack.py --clean    # remove the unpacked modules again
```

On Linux the comparison can also be made from the root of the repository by
`sha256sum --quiet -c Certificates/MANIFEST.sha256`. The file
[LeanCode/T27/.gitignore](../LeanCode/T27/.gitignore) keeps the unpacked modules out of the
repository.
