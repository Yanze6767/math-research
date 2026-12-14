# A single change of sign for two counts of double partitions

[full manuscript](proof.pdf) · [Reproduction](check.py) · [Independent audit](audit.cpp) · [Results](checks.txt) · [Repository](../README.md) · [Contributions and AI use](../AUTHORSHIP.md)

**Status.** AI-assisted research draft. The proof below includes a finite computation. It has not been independently peer reviewed. No claim of priority is intended.

## Question and answer

William J. Keith, [*Multisets of partitions, or, double partitions*, v1, p. 19](https://arxiv.org/pdf/2612.09320v1#page=19), reports a change of sign at 1126 and asks whether another occurs. Write $p(k)$ for the ordinary partition numbers. In the notation of [Theorems 17 and 18, p. 10](https://arxiv.org/pdf/2612.09320v1#page=10), removing the optional empty component from the first product gives

$$
A(z)=\prod_{k\ge1}(1+p(k)z^k),\qquad
B(z)=\prod_{k\ge1,\ k\ \mathrm{odd}}(1-z^k)^{-p(k)}.
$$

Let their coefficients be $a_n,b_n$. They count double partitions with distinct and odd rough parts, respectively. Rough parts are the sizes of the component partitions.

**Theorem.** The two counts agree at 0 and 1. Then $a_n>b_n$ for $2\le n\le1125$ and $a_n<b_n$ for every $n\ge1126$. Including the factor at $k=0$ in Theorem 17 replaces $a_n$ by $2a_n$. Under that convention $2a_n>b_n$ for $0\le n\le1180$ and $2a_n<b_n$ for every $n\ge1181$. Keith discusses both normalizations immediately after the proof of Theorem 17.

## Finite comparison and propagation

Logarithmic differentiation gives

$$
n b_n=\sum_{j=1}^n s_j b_{n-j},\qquad
s_j=\sum_{k\mid j,\ k\ \mathrm{odd}} k p(k).
$$

The finite checks below compare the two products through $n=2054$ and verify $b_n(4/5)^n>2^{164}$ throughout $1800\le n\le2054$. To propagate such a bound put $K=255$ and

$$
S(x)=\sum_{1\le k\le K,\ k\ \mathrm{odd}}k p(k)x^k.
$$

If the preceding $K$ values of $b_j x^j$ are strictly greater than $C>0$, then for $K\le n\le S(x)$,

$$
n b_n x^n\ge \sum_{1\le k\le K,\ k\ \mathrm{odd}} k p(k)x^k b_{n-k}x^{n-k}
>CS(x)\ge Cn.
$$

Thus $b_n x^n>C$ persists to $\lfloor S(x)\rfloor$. If also $2A(x)<C$ then $2a_n x^n\le 2A(x)< b_n x^n$.

For later use, $p(k)\le2^{4\sqrt k}$. Indeed the Euler product for ordinary partitions gives, for $u>0$,

$$
\log p(k)\le ku+\sum_{j\ge1}\frac1{j(e^{ju}-1)}
\le ku+\frac{7}{4u}.
$$

Here $\sum_{j\ge1}j^{-2}\le 1+1/4+\int_2^\infty v^{-2}dv=7/4$. Take $u=4/(3\sqrt{k})$ and use $\log 2>2/3$. All products converge for $0<x<1$.

For $H=4096$ and $x\le94/100$, the inequality $2\cdot94^{16}<99^{16}$ shows that $p(k)x^k\le(99/100)^k$ for $k>H$. The logarithm of the tail of $A(x)$ is at most $100(99/100)^{H+1}<1/2$. The following table certifies

$$
2A(x)<4\prod_{k=1}^H(1+p(k)x^k)<2^h,\qquad M\le\lfloor S(x)\rfloor .
$$

| $x$ | $h$ | $\lfloor S(x)\rfloor$ | Stop at $M$ | $d$ |
| --- | ---: | ---: | ---: | ---: |
| $80/100$ | 164 | 4572 | 4000 | 19 |
| $83/100$ | 357 | 26069 | 20000 | 15 |
| $87/100$ | 1210 | 810660 | 400000 | 9 |
| $94/100$ | 25274 | 250004841125 | $2^{36}$ | |

For each row let $C=2^h$. Starting from the 255 verified values, propagate to $M$. If $y,g$ are the first two entries of the next row, then $(y/x)^d\ge2$ and $M-K\ge d(g-h)$. Thus $b_n y^n>2^g$ on the final $K$ indices of the current row. This starts the next induction. Together the rows cover all remaining indices through $2^{36}$.

## An elementary bound beyond the table

Suppose $n\ge2^{36}$. A set of distinct rough parts $k_1,\ldots,k_s$ has $s\le\sqrt{2n}$. There are at most $p(n)$ possible sets. By Cauchy–Schwarz,

$$
\log_2(2a_n)\le1+4\sqrt n+4\sqrt{sn}
\le1+4\sqrt n+4\cdot2^{1/4}n^{3/4}<5n^{3/4}.
$$

Let $\ell=\lceil\log_2 n\rceil$ and let $k$ be the least odd integer at least $2\ell^2+3\ell$. Every subset of the integers from 2 to $2\ell+1$ can be padded with ones to make an ordinary partition of $k$. Thus $p(k)\ge2^{2\ell}$. Put $m=\lfloor n/k\rfloor$. Using $m$ rough parts equal to $k$ and $n-mk$ ones gives

$$
b_n\ge\binom{p(k)+m-1}{m}\ge(p(k)/m)^m\ge 2^{\ell m}.
$$

Since $k\le9\ell^2/4$ and $n>2^{\ell-1}\ge(45/2)\ell^2$, we have $m\ge2n/(5\ell^2)$. Also $n^{1/4}\ge25\ell/2$. For $\ell=36,37$ use $n^{1/4}\ge512$, and thereafter use the increase of $2^{(\ell-1)/4}/\ell$. This proves $\log_2 b_n\ge 5n^{3/4}$ and completes the comparison.

## Reproducing the finite part

Run `python3 partitions/check.py` from the repository root. All arithmetic uses integers. To check the product upper bounds, start with $Z_0=2^{100}$ and compute $Z_j=Z_{j-1}+\lceil Z_{j-1}p(j)x^j\rceil$. Then $Z_H/2^{100}$ bounds the truncated product from above. Test $4Z_H<2^{100+h}$. Each $S(x)$ is evaluated with denominator $100^{255}$.

Run `make check-partitions` for a second implementation using GMP. This reverses the roles of product expansion and logarithmic differentiation, compares every coefficient and bounds the product by rounding powers of $x$ upwards on a grid of spacing $2^{-512}$. The optional growth estimates in the full manuscript, pp. 5–6, are independent of the sign proof.
