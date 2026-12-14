# The first missing count for powers of $2+\sqrt2$

[full manuscript](proof.pdf) · [Fast verifier](audit.cpp) · [Second verifier](check.py) · [Witnesses](examples.txt) · [Repository](../README.md) · [Contributions and AI use](../AUTHORSHIP.md)

**Status.** This AI-assisted draft has not been independently peer reviewed. No priority claim is made. References and attribution are given below.

For $\beta>1$ write $b_\beta(\alpha)$ for the number of polynomials $P$ with nonnegative integer coefficients such that $P(\beta)=\alpha$. Let $\mathcal R_\beta$ be its set of positive values. Negative real inputs automatically give zero. We consider partitions into powers of this one base.

**Theorem.** For $\beta=2+\sqrt2$, the least positive integer outside $\mathcal R_\beta$ is **3109**. In fact $\mathcal R_\beta$ has at most $\exp(O(\sqrt{\log X}))$ members up to $X$. Only the identification of the first gap uses finite calculations.

This answers the example singled out in [Kala and Zindulka, §4, Question 2](https://arxiv.org/pdf/2305.16688v2#page=8). We first prove a more general classification for real quadratic integers $\beta>1$ with conjugate $\gamma<1$. Put $E=\beta+\gamma$ and $C=\beta\gamma$.

## 1. A positive conjugate below one

Here $C\ge1$ and $E\ge C+2$. Given one representation $a(x)=\sum a_i x^i$, the others are obtained uniquely by adding

$$
(x^2-Ex+C)\sum_{i\ge1}c_i x^{i-1}
$$

with integer $c_i$ of finite support, subject to $a_i-Ec_i+c_{i-1}+Cc_{i+1}\ge0$ for $i\ge0$, where $c_{-1}=c_0=0$. Compare the use of polynomial division for one special family in [Kala and Zindulka, pp. 6–7](https://arxiv.org/pdf/2305.16688v2#page=6).

The coordinatewise maximum of two feasible vectors is feasible. At coordinate $i$ take the vector giving the larger $c_i$. Both neighboring entries can only increase. There are finitely many representations since $\beta>1$, so there is a greatest vector. Use the corresponding polynomial as the new $a$. All feasible changes are now nonpositive. In particular, $a_i<E$ for $i\ge1$, since otherwise the vector with a single 1 at $i$ would be feasible.

Writing $w=-c$, the count equals the number of nonnegative, finitely supported integer vectors satisfying

$$
w_{i-1}+Cw_{i+1}\le a_i+Ew_i,\qquad w_{-1}=w_0=0.\tag{1}
$$

Let $l$ be the degree of $a$. A nonzero $w$ must end at or before $l-1$, and its first positive entry at $s$ requires $a_{s-1}\ge C$. If no $j\le l-2$ satisfies $a_j\ge C$, the count is 1. Otherwise take the least such $j$ and remove the digits below $j$, shifting down by $j$. The omitted coordinates of $w$ are forced to be zero. The shifted representation is still greatest, since any feasible positive change could be shifted back. Its constant digit may be replaced by $Ct$, with $t$ the original constant digit divided by $C$ and rounded down. This leaves (1) unchanged and cannot permit a new positive change.

We now have $h=l-j-1$ free coordinates $w_1,\ldots,w_h$, with $w_1\le t$, $t\ge1$, and $a_{h+1}\ge1$.

**If $E<2C$, every positive count occurs.** Take $a(x)=C+\sum_{i=2}^n x^i$ for $n\ge1$. If a feasible $c$ had positive maximum $M$, the rightmost index $i$ attaining it would require $a_i\ge(E-C-1)M+C>1$. Thus (1) applies. Its solutions have an initial string of ones followed by zeros. Indeed $w_1\le1$, a zero forces the next entry to be zero, and after a 1 we have $Cw_{i+1}\le E<2C$ by $a_1=0$ or by the preceding 1. All lengths from 0 to $n-1$ work, giving exactly $n$.

**If $E\ge2C$, the range is sparse.** Since $w_h<E$ and $w_{i-1}\le E-1+Ew_i$, we have $w_1\le E^h-1$. We can cap $t$ there, so at most $\exp(O_\beta(h))$ counts can occur for fixed $h$.

For large $h$, set $r=\lfloor h/4\rfloor$, $u_1=1$, $u_2=2$, $u_{i+1}=\lfloor3u_i/2\rfloor$ for $i\ge2$. Put $w_i=w_{h+1-i}=u_i$ for $1\le i\le r$. Independently choose every intermediate digit in $[u_r,\lfloor4u_r/3\rfloor]$. Even with every interior $a_i$ set to zero, (1) holds. At the ends use $2C\le E$. For the increasing, decreasing and middle segments, respectively, use

$$
1+3C/2\le E,\qquad 3/2+C\le E,\qquad 4(C+1)/3\le E.
$$

As $u_r\ge 2(4/3)^{r-2}$, there are at least $\exp(c h^2)$ choices for some $c>0$ and all sufficiently large $h$. A count at most $X$ requires $h=O_\beta(1+\sqrt{\log X})$. Summing over these lengths proves the bound.

## 2. The exact gap at $E=4$, $C=2$

Take $w_1=w_h=1$ and $1\le w_i\le8$. Starting at the pair $(0,1)$, replace $(x,y)$ by $(y,z)$ for each $1\le z\le8$ with $x+2z\le4y$. Add multiplicities for equal terminal pairs.

| Length | Steps | Terminal condition | Paths |
| ---: | ---: | --- | ---: |
| 10 | 9 | $y=1$, $x\le4$ | 3677 |
| 11 | 10 | $y=1$, $x\le2$ | 5989 |

The first row allows the next entry to be zero. The second allows any number of further ones followed by zero. These are lower bounds independent of the intermediate digits of $a$, so $h\ge10$ is excluded for the target count 3109.

Define $U_0=0$, $U_1=1$ and $U_{i+1}=4U_i-2U_{i-1}$. Then $\beta^i=U_i\beta-2U_{i-1}$ for $i\ge1$. At length $h\le9$, the shifted input can be written $A+B\beta$, with integer $A$ and

$$
0\le B\le 3\sum_{i=1}^{10} U_i=322845.
$$

Write $H(A,B)=b_\beta(A+B\beta)$. We have $H(A,0)=1$ if $A\ge0$ and 0 otherwise. For $B\ge1$, the constant coefficient in any representation must have the form $A+2s$, leaving the target $(B-4s)+s\beta$ upon division by $\beta$. The new second coordinate $s$ is nonnegative and the conjugate $B-\beta s$ is also nonnegative. Conversely every representation of the new target works as long as $A+2s\ge0$. Therefore

$$
H(A,B)=\sum_{s=\max(0,\lceil-A/2\rceil)}^{\lfloor B/\beta\rfloor}H(B-4s,s).
$$

The upper limit is the largest $0\le s\le B$ with $2(B-s)^2\ge B^2$. For each $B$ in increasing order, sum from that limit downwards to 0. These partial sums and zero cover **every integer $A$**. Since all terms are nonnegative, cap each entry at 3110 and stop a row as soon as the cap is reached.

The [C++ verifier](audit.cpp) implements this recursion and checks both path counts. All values 1 through 3108 occur, and 3109 does not. Each row $m,A,B$ of [examples.txt](examples.txt) also satisfies $H(A,B)=m$. A [separate Python verifier](check.py) starts at the highest possible power, using the two integer coordinate inequalities explained on page 7 of the full manuscript.

```sh
make build/quadratic-audit
./build/quadratic-audit < quadratic/examples.txt
```

Run `make check-quadratic` to reproduce both calculations.

## 3. A negative conjugate and arbitrary higher degrees

**Negative trace.** More generally, let $x^d+D x^{d-1}-Q$ be irreducible with $d\ge2$, $D\ge1$ and $Q\ge D+2$ integers. Its positive root $\beta$ exceeds 1. We claim

$$
b_\beta\left(\beta^{md}+D\sum_{j=1}^m\beta^{jd-1}\right)=m+1.
$$

Replacing $Q$ copies of $\beta^i$ by $D$ copies of $\beta^{i+d-1}$ and one $\beta^{i+d}$ reduces the digit sum. The reduced polynomial with digits below $Q$ is unique. Otherwise, remove the lowest power of $x$ from the difference of two such polynomials. The remaining nonzero constant coefficient would be divisible by $Q$ and have magnitude less than $Q$.

The polynomial on display is reduced. Call its digits $a_i$. Inverting a vector $w$ of moves produces digits $a_i+Qw_i-Dw_{i-d+1}-w_{i-d}$, with negative subscripts zero. Nonnegative digits are necessary and sufficient for a nonnegative finite vector $w$, and distinct vectors give distinct polynomials. A nonzero $w$ ends at or before $(m-1)d$.

Descend through $k=m-1,\ldots,0$. Assuming the higher entries away from multiples of $d$ vanish, the constraint at $(k+1)d-1$ is $Dw_{kd}+w_{kd-1}\le D$. Thus $w_{kd}\le1$. For $d\ge3$, the constraints at $(k+1)d-2,\ldots,kd+1$ have zero right side and force all intervening nonmultiples to vanish. For $d=2$, the entry $w_{kd-1}$ is zero by the displayed constraint if $w_{kd}=1$, and by the constraint at $kd$ otherwise. A zero at $kd$ forces a zero at $(k-1)d$. All lengths of the initial string of ones on the descending multiples of $d$ work. This proves the claim, including the trivial case $m=0$.

Take $D=-E$, $Q=-C$ for the negative-trace quadratic case. For every $d\ge2$, take $D=2,Q=6$ and use Eisenstein at 2. This answers the existence question in [Kala and Zindulka, §4, Question 3](https://arxiv.org/pdf/2305.16688v2#page=8).

**Nonnegative trace.** For $E>0$ write $\beta^j=A_j+B_j\beta$. Both coordinates are positive for $j\ge2$ and comparable to $\beta^j$, since $|\gamma|<\beta$, $B_j=(\beta^j-\gamma^j)/(\beta-\gamma)$ and $A_j=-C B_{j-1}$. For the target $A+B\beta$ with nonnegative coordinates, count the vectors $d_j$ for $j\ge2$ satisfying $\sum A_jd_j\le A$, $\sum B_jd_j\le B$. The leftover coordinates specify $d_0,d_1$.

Let $l$ be the largest individually feasible index $j\ge2$. If none exists the count is one. Otherwise $\min(A,B)$ is comparable to $\beta^l$, by feasibility of $l$ and infeasibility of $l+1$. The larger budget may be capped at a constant times the smaller since the coordinate ratios are bounded above and below. Thus there are at most $\exp(O_\beta(l))$ counts for fixed $l$. For large $l$, freely choosing $d_j\le\beta^{l/4}$ for $2\le j\le l/2$ uses $O_\beta(\beta^{3l/4})$ of each budget and gives at least $\exp(c_\beta l^2)$ choices. This proves sparsity as in Section 1.

For $E=0$, $\beta=\sqrt Q$ with nonsquare $Q=-C\ge2$. The count is $b_Q(A)b_Q(B)$ by separating even and odd powers. The integer-base bound follows from [Zindulka, Theorem 1.1](https://arxiv.org/pdf/2612.06707v1#page=2), or the same freely chosen lower digits padded with ones. Its square still has the claimed order of upper bound.

## Scope and sources

- Vítězslav Kala and Mikuláš Zindulka, [*Partitions into powers of an algebraic number*](https://arxiv.org/abs/2305.16688v2), v2, 30 January 2024. [Published version](https://doi.org/10.1007/s11139-024-00845-2), *The Ramanujan Journal* 64 (2024), 537–551. Theorem 2 proves surjectivity when both conjugates exceed 1 and at least one is below 2. Proposition 11 concerns the special inputs $E\beta^n$ when $0<\gamma<1$.
- Mikuláš Zindulka, [*Counting representations in a rational base with unbounded digits*](https://arxiv.org/abs/2612.06707v1), v1, 4 December 2026. Theorem 1.1 gives a rational-base dichotomy. Compare the rewriting argument in Lemma 5.1 and the range bound in Proposition 5.6. Problem 4 on page 10 asks for a full classification of quadratic integers.

The case in which **both conjugates exceed 2** remains unresolved here.
