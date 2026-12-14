# The exceptional set in Chung's Conjecture 5.3

[Manuscript, 9 pages](proof.pdf) · [LaTeX](proof.tex) · [Sources](../SOURCES.md) · [Check output](checks.txt) · [Index](../README.md) · [Contributions and AI use](../AUTHORSHIP.md)

For $n=2^{6t}+2$ let $G(n)$ denote the gcd of central binomial coefficients with lower index coprime to $n$. [Chung's Conjecture 5.3](https://arxiv.org/pdf/2612.11603v1#page=11) predicts $G(n)=4n$ for every positive integer $t$.

**This earlier manuscript gives partial results. The general case remains unresolved here.** Its asymptotic estimate improves the [earlier density bound](../binomial/proof.pdf). The implied constant gives no test for an individual parameter.

| Result | Scope | Argument |
| --- | --- | --- |
| Power saving | $O(X^{1-10^{-12}})$ exceptions up to $X$ | pp. 1–6, no computation |
| Finite verification | $1\le t\le 3^{105}$, beyond $10^{50}$ | pp. 7–8, integer certificates |
| Residue restriction | At most 564,112 classes modulo $3^{105}$ can contain larger exceptions | pp. 7–8, universal certificates |
| Sufficient condition | Prime $6t-1$, or a condition on its least prime factor | p. 9 |

## How the certificates work

Set $M=(64^t-1)/9$. Chung reduces the problem to finding an index $2<k<2^{6t}$ coprime to $n$, of the form $k=c+9m$ with $c=1,2$ and each ternary digit of $m$ at most the corresponding digit of $M$. For example, if digit 1 is nonzero, try $m=3$ and $k=29$. The order of 2 modulo 29 is 28, which cannot divide $2(6t-1)$. Thus 29 is coprime to $n$ for every $t$.

The [pattern file](patterns.txt) begins with `1 28`. The first column lists zero-based digit positions separated by commas, with multiplicity at most two. The second column gives a candidate exponent $E$. Recover $m$ from the positions, set $k=9m+1+(m\bmod 2)$, and remove all factors of 2 and 3 from $E$ to get $E_0$. Both programs check

$$
2^E\equiv1\pmod k,\qquad \gcd(2^{E_0}+1,k)=1.
$$

At any odd prime dividing both $n$ and $k$, the order of 2 would be $2d$ with $d$ dividing $6t-1$. Then $d$ divides $E_0$ with odd quotient, contradicting the second test.

The 26,178 rows encode sufficient conditions. The search considered sums of at most six ternary units and tried small prime factors, sometimes using [SymPy](https://doi.org/10.7717/peerj-cs.103) `factorint`. Candidate exponents were products of $(a-1)a^{j-1}$ for putative prime powers $a^j$. Verification uses just the two tests above. Neither a complete factorization nor a complete list of possible patterns is required.

## Reproduction

Run `make check-ternary` at the repository root.

1. [check.py](check.py) verifies every certificate, encodes ternary digits as sets and excludes all low-digit strings containing a universal pattern. For each survivor it recovers $t$ and finds an index directly. It also checks $t\le105$ separately. Run `python3 ternary/check.py` for this pass alone with Python 3.8+.
2. [audit.cpp](audit.cpp) verifies the same certificates and enumerates whole digits grouped by the highest position. It compares the complete lists and rechecks the interval, gcd and ternary borrows for every witness with GMP.
3. The temporary file `build/witnesses.txt` uses rows `U t k`. The value `U=-1` marks a small-parameter check. Otherwise $U=M\bmod 3^{105}$. The zero string corresponds to $t=3^{105}$. The file is generated locally and occupies about 60 MB.

The enumeration and arithmetic implementations are separate. They share the pattern data and the same mathematical reduction.
