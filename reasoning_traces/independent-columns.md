# Why compare against the measured lengths?

[Manuscript](../preprints/Gaussian-Width-Bounds-for-Independent-Columns-December-30-2026/paper.pdf) · [Formal statements](../lean/IndependentColumns/README.md)

Suppose a matrix has just two columns, $a$ and $b$. For coefficients $s$ and $t$, the squared length of $sa+tb$ is

$$
\|sa+tb\|^2=s^2\|a\|^2+t^2\|b\|^2+2st\langle a,b\rangle.
$$

The first two terms are exactly what we would get from perpendicular columns of the **same observed lengths**. Subtracting them isolates the interaction between directions. If the input uses just one column, the discrepancy is zero even when that column is very long.

With many columns the same cancellation leaves a sum over pairs. Randomly dividing the indices into two groups lets us study interactions between independent groups. The difficulty is controlling the whole set of inputs at once. Choosing the smallest output within a cluster can bias the chosen direction.

The proof uses a finite Gaussian mixture to separate a controlled correction from a remainder whose projections can be bounded. Across successively finer clusters it measures changes against the actual local output lengths. This leads to the Gaussian complexity bound. The two-column identity explains the comparison; it does not by itself prove the uniform estimate.
