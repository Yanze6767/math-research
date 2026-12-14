# Research notes in number theory and combinatorics

[中文导读](README.md) · [Number theory PDF](binomial/proof.pdf) · [Combinatorics PDF](forest/proof.pdf)

**Unreviewed, AI-assisted research drafts** in Chinese with source files and reproducible finite checks. The statements refer to the specific preprint versions linked below. No claim of priority is made. See [source notes](SOURCES.md) and the [BibTeX file](references.bib).

## A counterexample with eight candidates

Let $p^e$ be the largest prime power at most $n$, put $b=n-p^e$, and take $G(n)$ to be the gcd of the binomial coefficients with $b<k<p^e$ and $\gcd(k,n)=1$.

[Chung, Conjecture 5.2](https://arxiv.org/abs/2612.11603v1) predicts $G(n)=np$ for odd $n>2$ that are not prime powers. The first note gives the counterexample

$$
n=3^{21}+3^6+3=10460353935,\qquad G(n)=3np.
$$

Here $b=62$ and $p=10460353873$. For an admissible $k$, the exponent of 3 in the binomial coefficient is one plus the number of borrows when subtracting $k-1$ from $n-1$ in base 3. A subtraction with no borrows would require $k=c+i3^6+j3^{21}$ with $c$ equal to 1 or 2 and each of $i,j$ equal to 0 or 1. Four choices are outside the band. The remaining four are 730, 731 and their complements in $n$, all sharing a factor of 5 or 43 with $n$. Thus 9 divides $G(n)$, although 9 does not divide $np$.

[The manuscript](binomial/proof.pdf) gives the exact gcd, infinite odd and even families, and a density-one result for Conjecture 5.3. **The last result still allows exceptional parameters.**

## Exceptional exponents

[Chung, §5, p. 11](https://arxiv.org/pdf/2612.11603v1#page=11) reduces Conjecture 5.3 for $n=2^{6t}+2$ to finding a coprime index using ternary digits. The [follow-up note](ternary/proof.pdf) proposes an $O(X^{1-10^{-12}})$ bound for the number of exceptions with $t\le X$. Independently, a [finite certificate](ternary/README.md) covers every $1\le t\le 3^{105}$. The note also proves the conjectured equality whenever $6t-1$ is prime. The unrestricted conjecture remains open in this work.

## Two counting sequences

Write $t_n$ and $f_n$ for the numbers of locally colored rooted trees and forests on $n$ vertices, respectively. The [forest note](forest/proof.pdf) proposes a computer-assisted proof of [Kim and Park, Conjecture 4.2](https://arxiv.org/abs/2612.15972v1). The threshold for $t_n>2f_{n-1}$ is 12 for three colors, 10 for four colors, and 9 for five or more colors. The upper bound $t_n<3f_{n-1}$ holds throughout these cases.

For two colors, [Cho et al., Question 4.5](https://arxiv.org/abs/2106.12788v1) asks about ratios of consecutive counts. The draft proves strict log-convexity for the forest counts and identifies all decreases of the tree ratios at indices 3, 5 and 7.

## Double partitions

[Keith, §5, p. 19](https://arxiv.org/pdf/2612.09320v1#page=19) asks whether the difference between counts with distinct and odd rough parts changes sign again after 1126. The [English proof](partitions/proof.en.md) rules out any further changes. Retaining the optional empty component from Theorem 17 shifts the unique crossing to 1181. The [Chinese manuscript](partitions/proof.pdf) also derives growth estimates for both counts.

## Partitions into powers of an algebraic number

[Kala and Zindulka, Questions 2–3](https://arxiv.org/pdf/2305.16688v2#page=8) ask which counts can occur. For $\beta=2+\sqrt2$, the [English proof](quadratic/proof.en.md) gives 3109 as the first missing count, with an [explicit witness for each smaller count](quadratic/examples.txt). It also gives examples attaining every count in every degree $d\ge2$. The [classification](quadratic/proof.pdf) covers quadratic integers $\beta>1$ with conjugate below one. [Zindulka's Problem 4](https://arxiv.org/pdf/2612.06707v1#page=10) remains open here for two conjugates above 2.

## Reproduction

Run `python3 binomial/check.py` with Python 3.8+ for the counterexample. Run `make check` from the repository root for all finite checks. This also requires GNU Make, a C++17 compiler and the GMP development libraries. The two counting algorithms are compared on 18,000 pairs. The computations do not certify the analytic arguments.

To rebuild the PDFs, run `make pdf` with XeLaTeX and the Noto Serif CJK SC and Noto Sans CJK SC fonts installed. Corrections with page numbers or reproducible examples are welcome.
