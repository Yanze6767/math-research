# The first missing count for powers of $2+\sqrt2$

[Manuscript](proof.pdf) · [Read the proof online](proof.en.md) · [LaTeX](proof.tex) · [Witnesses](examples.txt) · [Checks](checks.txt) · [All notes](../README.md) · [Contributions and AI use](../AUTHORSHIP.md)

For $\beta>1$ let $b_\beta(\alpha)$ count polynomials with nonnegative integer coefficients whose value at $\beta$ equals $\alpha$. The [example in Kala and Zindulka, Question 2](https://arxiv.org/pdf/2305.16688v2#page=8) asks about the base $2+\sqrt2$.

**The proposed first missing positive count is 3109.** For each $m$ from 1 through 3108, line $m$ of [examples.txt](examples.txt) supplies integers $m,A,B$ satisfying $b_\beta(A+B\beta)=m$. The infinite complement follows from a general counting proof. Only the first gap requires finite computations.

## Which bases attain every positive count?

For a quadratic algebraic integer $\beta>1$ with conjugate $\gamma$, put $E=\beta+\gamma$ and $C=\beta\gamma$. Sparse means at most $\exp(O_\beta(\sqrt{\log X}))$ distinct positive counts up to $X$.

| Conjugate | Condition | Range |
| --- | --- | --- |
| $0<\gamma<1$ | $E<2C$ | All positive counts |
| $0<\gamma<1$ | $E\ge2C$ | Sparse |
| $\gamma<0$ | $E<0$ | All positive counts |
| $\gamma<0$ | $E\ge0$ | Sparse |
| Both roots above 1 | One root below 2 | All positive counts by [Kala and Zindulka, Theorem 2](https://arxiv.org/pdf/2305.16688v2#page=2) |
| Both roots above 2 | | Unclassified here |

[Zindulka's Problem 4](https://arxiv.org/pdf/2612.06707v1#page=10) therefore remains unresolved in general. Section 7 gives examples in every degree $d\ge2$. For the positive root of $x^d+2x^{d-1}-6$ and every $m\ge0$,

$$
b_\beta\left(\beta^{md}+2\sum_{j=1}^{m}\beta^{jd-1}\right)=m+1.
$$

## Reproduction

Run `make check-quadratic` at the root with Python 3.8+ and a C++17 compiler.

- [audit.cpp](audit.cpp) starts at the constant term, covers 322,846 possible second coordinates and verifies each witness.
- [check.py](check.py) starts at the highest possible power using two integer coordinate constraints. It allows alternative representations of higher degree than the initial polynomial.

For the fast C++ check alone, run

```sh
make build/quadratic-audit
./build/quadratic-audit < quadratic/examples.txt
```

This AI-assisted draft awaits independent peer review.
