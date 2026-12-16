# Replaying hundreds of thousands of harmonic bounds

The matrix inequality and Bernstein construction are in [the fixed-graph proof](../graph/README.md). For each Legendre degree \(l\) let \(F_l\) be a matrix of integer columns indexed by the points and \(M_l=F_l^\mathsf T F_l\). The positive harmonic squares, with each factor divided by \(S=2^{17}\), give
\[
 S^2 E\ \ge\ -\sum_l\operatorname{tr}M_l+
 \sum_{i<j}\min_{r\in I_{ij}}\left(\frac{S^2}r-2\sum_l M_{l,ij}P_l(1-r^2/2)\right).
\]
Each pair interval is defined by the graph code. For a chord \(r\) put \(t=1-r^2/2,\ T=0.83122,\ a=0.595\). Every contact has \(a\le t\le T\). A nonedge with no common contact satisfies \(t\le0.3728\) by [the stationary gap](../zonal/README.md). With \(k>0\) common contacts use
\[
 2k a^2/(1+(k-1)T)-1\le t\le a.
\]
This follows by pairing the sum of the endpoints with the sum of the common neighbors and using Cauchy–Schwarz. Any three common neighbors suffice if there are more. [replay.cpp](replay.cpp) decodes the complete adjacency lists, checking symmetry, and determines these labels itself. With mode 1 it removes the temporary vertex of a filled polygon and omits that vertex in common-neighbor counts.

[table.py](table.py) uses the rational Bernstein ratios for the interval multiplied by \(r\). The columns of the table are rounded down at \(B=2^{25}\). For the signed integer row \(z=(S^2,-2M_{1,ij},\ldots)\), the lower numerator is
\[
 \min_c z\cdot T_c+\sum_l\min(0,z_l).
\]
This pays one unit per negative coefficient for the rounded-down ratios. All entries have magnitude at most \(2B\). The checker bounds the running \(\ell^1\) norm times \(2B+1\) before each multiplication. Individual proposed entries are bounded by \(4S\), so the trace and coefficient construction also fit in signed 64 bits. The largest possible trace in the allowed builds is \(27(20)(16)(4S)^2<2^{63}\). The final sum, trace times \(B\), and integer comparison against \(287302615034/10^9\) use signed 128-bit arithmetic. Acceptance is strict. The bound is above the certified trial energy.

A preliminary pass builds labels, [search.cpp](search.cpp) proposes factors with a smoothed minimum and limited-memory BFGS, then a different executable performs the integer proof. The first row is scaled separately because most of the constant harmonic contribution is shared by all columns. The search executable alone is compiled with fast floating-point optimizations. Its `SHARE` options supply the optional [bulk graph test](../budget/README.md). The verifier only sees integers. [sweep.py](sweep.py) checks the length of every decision array and retains every complete string whose byte is zero. Builds use the system C++20 compiler, OpenMP and temporary storage. Files with raw arrays are written and read on the same host.

The [four sweeps](../families/replay.py) use degrees 8, 8, 11 and 13 with 16, 16, 48 and 80 chord pieces. Most rows pass the first one. This arrangement avoids shipping a large table of factors. Replaying a sweep includes fresh numerical discovery. Different CPUs, compilers or mathematical libraries can propose different factors. An unsuccessful proposal leaves the code in the list. The calling programs compare full surviving strings against explicit proof and exception sets and stop on an unexpected case. Logs provide observed wall and aggregate child CPU time in seconds.
