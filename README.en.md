# Binomial gcds and locally colored rooted forests

[中文导读](README.md) · [Number theory PDF](binomial/proof.pdf) · [Combinatorics PDF](forest/proof.pdf)

Two **unreviewed, AI-assisted research drafts** in Chinese with source files and reproducible finite checks. The statements refer to the specific preprint versions linked below. No claim of priority is made.

## A counterexample with eight candidates

Let $p^e$ be the largest prime power at most $n$, put $b=n-p^e$, and take $G(n)$ to be the gcd of the binomial coefficients with $b<k<p^e$ and $\gcd(k,n)=1$.

[Chung, Conjecture 5.2](https://arxiv.org/abs/2612.11603v1) predicts $G(n)=np$ for odd $n>2$ that are not prime powers. The first note gives the counterexample

$$
n=3^{21}+3^6+3=10460353935,\qquad G(n)=3np.
$$

Here $b=62$ and $p=10460353873$. For an admissible $k$, the exponent of 3 in the binomial coefficient is one plus the number of borrows when subtracting $k-1$ from $n-1$ in base 3. A subtraction with no borrows would require $k=c+i3^6+j3^{21}$ with $c$ equal to 1 or 2 and each of $i,j$ equal to 0 or 1. Four choices are outside the band. The remaining four are 730, 731 and their complements in $n$, all sharing a factor of 5 or 43 with $n$. Thus 9 divides $G(n)$, although 9 does not divide $np$.

[The manuscript](binomial/proof.pdf) gives the exact gcd, infinite odd and even families, and a density-one result for Conjecture 5.3. **The last result still allows exceptional parameters.**

## Two counting sequences

Write $t_n$ and $f_n$ for the numbers of locally colored rooted trees and forests on $n$ vertices, respectively. The [second note](forest/proof.pdf) proposes a computer-assisted proof of [Kim and Park, Conjecture 4.2](https://arxiv.org/abs/2612.15972v1). The threshold for $t_n>2f_{n-1}$ is 12 for three colors, 10 for four colors, and 9 for five or more colors. The upper bound $t_n<3f_{n-1}$ holds throughout these cases.

For two colors, [Cho et al., Question 4.5](https://arxiv.org/abs/2106.12788v1) asks about ratios of consecutive counts. The draft proves strict log-convexity for the forest counts and identifies all decreases of the tree ratios at indices 3, 5 and 7.

## Reproduction

Run `python3 binomial/check.py` with Python 3.8+ for the counterexample. Run `make check` from the repository root for all finite checks. This also requires GNU Make, a C++17 compiler and the GMP development libraries. The two counting algorithms are compared on 18,000 pairs. The computations do not certify the analytic arguments.

To rebuild both PDFs, run `make pdf` with XeLaTeX and the Noto Serif CJK SC and Noto Sans CJK SC fonts installed. Corrections with page numbers or reproducible examples are welcome.
