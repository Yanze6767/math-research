# Ratios for locally colored rooted forests

[Manuscript, 9 pages](proof.pdf) · [LaTeX](proof.tex) · [Check output](checks.txt) · [Sources](../SOURCES.md) · [Index](../README.md) · [Contributions and AI use](../AUTHORSHIP.md)

Give every edge of an unlabeled, unordered rooted tree one of $m$ colors. At any vertex the colors on edges to its children may be permuted together, independently of the other vertices. Write $t_n$ and $f_n$ for the numbers of tree and forest classes under these operations and isomorphism, with $f_0=1$.

## Where the ratio first exceeds two

[Kim and Park, Conjecture 4.2](https://arxiv.org/abs/2612.15972v1) gives a uniform threshold of 12. **[Emile Bunel Horriere, Theorem 1](https://doi.org/10.5281/zenodo.25151000) already proves the uniform inequalities**, with sharper bounds. The manuscript uses a contour integral and positive moments to distinguish the thresholds by palette and classify decreases in successive ratios.

For $m\ge3$ we have $t_n<3f_{n-1}$ at every $n\ge1$. The inequality $t_n<2f_{n-1}$ holds until the index in this table, from which point $t_n>2f_{n-1}$ always holds.

| Colors | 3 | 4 | At least 5 |
| --- | ---: | ---: | ---: |
| First index above two | 12 | 10 | 9 |

For three colors, $t_{11}=34395$ falls just five short of $2f_{10}=34400$. The next count $t_{12}=123998$ exceeds $2f_{11}=122806$ by 1192.

## Decreasing ratios

[Cho et al., Question 4.5](https://arxiv.org/abs/2106.12788v1) concerns successive ratios for two colors. The first tree counts $1,1,3,7$ already show a drop from $3$ to $7/3$. Kim and Park prove the two-color upper bound of four and eventual log-convexity for each fixed palette. The draft shows that forest ratios increase strictly for $m\ge2$ and gives all indices with $t_{n+1}/t_n<t_n/t_{n-1}$.

| Colors | 2 | 3 | At least 4 |
| --- | --- | --- | --- |
| All decreases | 3, 5, 7 | 3 | 3, 5 |

## Verification

Run `make check-forest` at the repository root. Pages 2–7 contain the analytic argument. The programs check numerical constants and the finite range.

| Program | What it checks |
| --- | --- |
| [bounds.py](bounds.py) | Rational estimates including bounds for series tails |
| [verify.cpp](verify.cpp) | Counts through 900 by logarithmic differentiation, ratios through 900 and log-convexity through central index 899 |
| [product.cpp](product.cpp) | Every entry by direct expansion of the multiset products |

The file `build/counts.txt` contains rows `m n f_n t_n`. Each of the 19 palettes from 2 to 20 and the unrestricted model (coded 0) contributes 900 pairs, for 18,000 in total. The output label `20+` uses the 20-color counts as lower bounds and unrestricted counts as upper bounds, choosing the unfavorable direction in each inequality. The argument for $n\ge900$ relies on the cut integral and outer-circle error estimates on pages 6–7.
