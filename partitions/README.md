# One sign change for double partitions

[Manuscript](proof.pdf) · [Read the proof online](proof.en.md) · [LaTeX](proof.tex) · [Checks](checks.txt) · [All notes](../README.md) · [Contributions and AI use](../AUTHORSHIP.md)

A double partition is a partition of an integer together with an ordinary partition of each outer part, called a *rough part*. For $n=3$ the outer partitions $(3)$, $(2,1)$ and $(1,1,1)$ allow three, two and one choices. Distinct rough parts give $a_3=5$, while odd rough parts give $b_3=4$.

[William J. Keith, p. 19](https://arxiv.org/pdf/2612.09320v1#page=19) reports that the order reverses at 1126 and asks whether it ever reverses again. The proposed answer is **no**. At $n=0,1$ the two counts both equal one.

| Difference | Strictly positive | Strictly negative |
| --- | --- | --- |
| $a_n-b_n$ | $2\le n\le1125$ | $n\ge1126$ |
| $2a_n-b_n$ | $0\le n\le1180$ | $n\ge1181$ |

The second row retains the optional empty component in [Keith's Theorem 17](https://arxiv.org/pdf/2612.09320v1#page=10). Keith also describes the normalization in the first row.

## How the proof covers every index

1. Exact integer recurrences through 2054 supply 255 consecutive starting values.
2. At $x=0.80,0.83,0.87,0.94$ a product bound for $a_n$ and a positive recurrence for $b_n$ propagate the inequalities to $2^{36}$. Directed rounding preserves the upper bounds.
3. At larger indices, distinct rough parts number at most $\sqrt{2n}$. On the odd side, one repeated odd size and some ones suffice to beat the resulting upper bound.

Pages 5–6 separately derive growth rates. The sign proof does not use those asymptotics.

## Reproduction

Run `python3 partitions/check.py` from the root to check all finite steps using the standard library. Run `make check-partitions` for both implementations.

| Quantity | [Python](check.py) | [C++ with GMP](audit.cpp) |
| --- | --- | --- |
| Ordinary counts | Add parts in order | Divisor-sum recurrence |
| $a_n$ | Product expansion | Logarithmic derivative |
| $b_n$ | Logarithmic derivative | Negative binomial expansion |
| Product bounds | Round up after each product | Round powers up and multiply exactly |

The programs compare 4,097 ordinary counts and 2,055 pairs of double partition counts. The AI-assisted proof awaits independent review.
