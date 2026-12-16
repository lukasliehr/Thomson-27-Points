# A four-point inequality for the gaps left by zonal bounds

The [three obstructions](../graph/README.md) assign a probability distribution to each pair. Every matrix of averaged Legendre values is positive semidefinite, yet the averaged energy is lower than the candidate's. A real configuration must also obey the following inequality. It is valid after integration for **any joint distribution of actual configurations**. The test only needs scalar pair moments, so its dual can be added to the existing one-variable checker.

## The inequality

Let \(B\) be the \(3\times3\) matrix whose rows are three anchor points \(y_1,y_2,y_3\), and let \(T=[y_i\cdot y_j]\) be the Gram matrix of the three anchors and a fourth point. Use a constant \(\gamma>0\) so that \(BB^T\succeq\gamma I\) on the anchor intervals. It suffices to check their eight corners by convexity of the positive semidefinite cone. The checker uses Sylvester's criterion over the rationals. Since the ambient dimension is three, also \(B^T B\succeq\gamma I\). For real coefficients \(z\) and \(u=\sum_{i=1}^4z_i y_i\) this gives
\[
 \gamma z^T Tz\le \sum_{a=1}^3\Big(\sum_i z_i T_{ai}\Big)^2.
\]
Choose a symmetric reference \(M\) of unit diagonal and solve \((Mz)_a=0\) for the anchors, with \(z_4=1\). Choose arbitrary positive \(s_{ai}\) for \(i\ne a\). Weighted Cauchy gives
\[
 \gamma z^T Tz\le
 \sum_{a=1}^3\bigg(\sum_{i\ne a}|z_i|s_{ai}\bigg)
                  \sum_{i\ne a}\frac{|z_i|}{s_{ai}}(T_{ai}-M_{ai})^2. \tag{R}
\]
Every term is univariate in one of six dot products. The equality \(T_{aa}=M_{aa}=1\) removes the diagonal differences. No estimate of unknown correlations is required. In higher ambient dimension the step from \(BB^T\) to \(B^TB\) would fail.

One can use the same test on a larger parent cell without splitting every anchor. Clip the three anchor products to certified intervals. The spectral norm lost in clipping is at most the sum of the three distances to the corresponding intervals. Subtract this sum times \(\|z\|_1^2\) from the left of (R), using \(\|u\|\le\|z\|_1\). This gives a valid inequality on the entire parent, with piecewise-linear penalties. Where the adjusted lower spectral bound is nonpositive the inequality is automatic. This extension also explains why a violation supported inside narrower anchor windows is informative for the whole graph.

## Exact separating examples

Run `python3 rank/check.py`. Use the mean matrix of the proposed pair distributions as \(M\). If the variance of pair \(a,i\) is \(V_{ai}\), take \(s_{ai}\) equal to the integer square root of \(10^{28}V_{ai}\) rounded down, plus one, all divided by \(10^{14}\). This gives a strictly positive rational upper bound on the standard deviation. Averaging the right side of (R) is then bounded above by \(\sum_a(\sum_{i\ne a}|z_i|s_{ai})^2\). The left side averages to \(\gamma z^TMz\). The checker verifies the support, the matrix inverse and the strict inequalities in exact arithmetic.

| Distribution | Anchors | Fourth point | Anchor products | \(\gamma\) | Left / upper bound on right |
|---|---|---:|---|---:|---:|
| Small candidate box | 6, 11, 16 | 12 | [.595,.83122] | .08 | >17.578 |
| Larger candidate box | 6, 11, 16 | 12 | [.69,.81] | .14 | >1.473 |
| Competitor 209 | 14, 15, 22 | 25 | [.595,.83122] | .08 | >1.219 |

Labels are zero-based in the corresponding distribution file. This disproves compatibility of each witness with the rank condition. **It does not exclude any whole graph cell.** A new choice of pair distributions may pass these inequalities.

## Numerical stress test

The optional `python rank/test_cuts.py .05` uses the candidate symmetry to average a relaxation on the full labeled box. It uses degree 14, 24 samples per pair orbit plus the reference, and at most eight rounds of cuts obtained from the latest primal moments. The sampled minimum minus the target changed from roughly −.01039 to −.01000. The solver reported limited accuracy. These figures are diagnostic only. The finite grids do not certify bounds on the continuous boxes. They suggest combining (R) with stationarity and genuinely joint constraints before increasing the polynomial degree. The three exact tests above are independent of this experiment.
