# Eight indices refute Chung's Conjecture 5.2

[Manuscript](proof.pdf) · [LaTeX](proof.tex) · [Lean proof](../formal/MathResearch/Counterexample.lean) · [Python](check.py) · [Results](checks.txt) · [All notes](../README.md) · [Contributions and AI use](../AUTHORSHIP.md)

Let $P=p^e$ be the largest prime power at most $n$, put $b=n-P$ and take $G(n)$ to be the gcd of $\binom nk$ over all $b<k<P$ with $\gcd(k,n)=1$. [Chan-Liang Chung, Conjecture 5.2](https://arxiv.org/pdf/2612.11603v1#page=10) predicts $G(n)=np$ for odd $n>2$ that are not prime powers.

## The counterexample

Take $n=3^{21}+3^6+3=10460353935$. Here $P=p=10460353873$ and $b=62$. Exactly one factor of 3 divides $n$. For every admissible $k$,

$$
\nu_3\binom nk=1+\nu_3\binom{n-1}{k-1}.
$$

By [Kummer's theorem and Chung's Lemma 3.1](../SOURCES.md), the second term counts borrows when subtracting $k-1$ from $n-1=3^{21}+3^6+2$ in base three. A subtraction with no borrows would require $k=c+i3^6+j3^{21}$ with $c=1,2$ and $i,j=0,1$. The remaining possible units digit of $k-1$ would make $3\mid k$.

| Candidate indices | Obstruction |
| --- | --- |
| $1,2$ | Below the band |
| $730,731$ | Share factors 5 and 43 with $n$, respectively |
| $n-731,n-730$ | Share factors 43 and 5 with $n$, respectively |
| $n-2,n-1$ | Above the band |

Thus 9 divides $G(n)$ but does not divide $np$. The [first page](proof.pdf) proves the stronger exact value

$$
G(n)=3np=328257011390784120765.
$$

## Verification

- `python3 binomial/check.py` uses the standard library. It checks the prime power gap, the eight candidates, five valuation witnesses and three small even gcds.
- The [Lean project](../formal/) proves the negation of Conjecture 5.2 and the numerical gcd, including the uniform argument for all other primes.

## Related results

Page 2 gives infinitely many odd counterexamples $3^{21+84j}+3^{6+84j}+3$ for all sufficiently large $j$. It also answers the even question on p. 11 of Chung's paper using $5\cdot2^u+2$ for odd $u\ge3$. Chung already gave the example 42.

Pages 3–5 give a density-one estimate for Conjecture 5.3 on $n=2^{6t}+2$. The [follow-up note](../ternary/) sharpens that estimate and includes finite verification. The universal claim for all $t$ remains open here.
