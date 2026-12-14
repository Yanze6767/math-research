# Perfect Skolem-type sequences modulo four

[Six-page proof](proof.pdf) · [LaTeX](proof.tex) · [Lean proof and definitions](formal.md) · [Direct enumeration](audit.cpp) · [Results](checks.txt) · [Sources](../SOURCES.md#perfect-skolem-type-sequences) · [All notes](../README.md) · [Contributions and AI use](../AUTHORSHIP.md)

**For every order $n$, the number of perfect Skolem-type sequences is one modulo four.** This is [Gustav Nordh's Conjecture 13, p. 8 of the 2005 preprint](https://arxiv.org/pdf/math/0506155v1#page=8). The [Lean theorem](../formal/MathResearch/Skolem/Nordh.lean) starts with the words themselves. This AI-assisted draft awaits independent review.

## What is counted?

Pair up $2n$ consecutive positions, requiring all $n$ distances to be different. Write the distance of each pair at both of its endpoints. The resulting word determines the pairing. A word and its reversal both count when different. The set of distances can vary. The total is [OEIS A060963](https://oeis.org/A060963).

For example, these are the five words at $n=3$.

| Distance set | Words | Count |
| --- | --- | --- |
| $\{1,3,5\}$ | `531135` | 1 |
| $\{1,2,4\}$ | `411242`, `242114` | 2 |
| $\{2,3,4\}$ | `423243`, `342324` | 2 |

## A stronger statement

Let $A_n(D)$ count words with distance set $D$. Put $O_n=\{1,3,\ldots,2n-1\}$. The largest distance forces the outer pair in $O_n$, and repetition gives **exactly one** word.

Exactly $2\binom n3$ distance sets have $A_n(D)\equiv2\pmod4$. They are obtained as follows.

1. Choose $1\le i<j<b\le n$ and put $t=b-j$.
2. Choose either $a=t+i$ or the unique positive member of $\{t-i,i+1-t\}$.
3. Delete $2a-1,2b-1$ from $O_n$ and insert $2i,2j$.

Every other set has count divisible by four, possibly zero. Each output of the rule is realizable. The congruence leaves the general existence questions in Nordh's Conjectures 8 and 10 separate.

## How the proof works

**1. Sign the pairings.** Order $D$ as $d_1,\dots,d_n$. The Vandermonde determinant with column pairs $(t_r^{-k},t_r^k)$, for rows $0\le k<2n$, is

$$
P=\prod_r(t_r-t_r^{-1})\prod_{r<s}(u_s-u_r)^2,\qquad u_r=t_r+t_r^{-1}.
$$

The coefficient of $\prod_r t_r^{d_r}$ is the signed count. The order of the lengths fixes the order of the pairs, and positivity orients each pair. Nordh's reflection [on p. 7](https://arxiv.org/pdf/math/0506155v1#page=7) preserves each sign, since it reverses $2n$ row labels and exchanges the entries of $n$ pairs. Outside $O_n$ there are no fixed pairings. A two-element orbit contributes $2$ or $-2$, which agree modulo four.

**2. Isolate two even lengths.** Put $v_r=t_r^2+t_r^{-2}$. Each square in $P$ is

$$
(u_s-u_r)^2=(v_s-v_r)+2(v_r+2-u_ru_s).
$$

At most one correction can matter modulo four. Only $-2u_ru_s$ changes exponent parity. Thus a set different from $O_n$ contributes zero modulo four unless exactly two lengths are even.

**3. Restore one factor.** Suppose $2i,2j$ replace $2a-1,2b-1$ with $i<j$ and $a<b$. The product obtained by taking the first summand in every square, including the prefactor, is

$$
P_0=\det\big[t_r^{2k-1}-t_r^{1-2k}\big]_{r,k=1}^n.
$$

This follows by a monic change of basis in the Vandermonde determinant on the $v_r$. Omit the factor $v_b-v_a$ from the product for $P_0$ and multiply by $u_a u_b$ to obtain $Q$. Let $f(x,y)$ be the coefficient in $Q$ modulo two at exponents $2x,2y$ in slots $a,b$ and $2k-1$ elsewhere. The desired residue is $-2f(i,j)$ modulo four.

**4. Solve the coefficient equation.** In $(v_b-v_a)Q=u_au_bP_0$, the fixed exponents leave just two determinant permutations. Over $\mathbb F_2$, write $E_h(x)=[x=h]+[x=-h]$ and $S_h=E_h+E_{h-1}$. The coefficients satisfy

$$
f(x,y-1)+f(x,y+1)+f(x-1,y)+f(x+1,y)
=S_a(x)S_b(y)+S_b(x)S_a(y).
$$

All sufficiently high rows are zero. This determines the solution down to row zero. For $y\ge0$ the solution is $F_{a,b}+F_{b,a}$, where

$$
F_{a,b}(x,y)=[y<b]\big(E_{a+b-y-1}(x)+E_{a-b+y}(x)\big).
$$

The [proof on p. 5](proof.pdf#page=5) verifies the equation, including the two boundary rows. At $0<i<j$, the second summand $F_{b,a}(i,j)$ vanishes. For $j<b$ the first summand gives the three tests $a=t+i$, $a=t-i$, $a=i+1-t$. Exactly two choices are positive and below $b$. For $j\ge b$ the result is zero.

The even lengths and omitted odd lengths recover all four indices. Thus there are no repetitions and the total is $1+2\cdot2\binom n3\equiv1\pmod4$.

## Reproduce the checks

From the repository root, run `make check-skolem` for the independent enumeration and `make lean` for the general proof. The [formal guide](formal.md) gives a shorter build for this note alone.

The C++17 check visits all **173,377,780** legal pairings through order 11, including the empty pairing. It checks the residue of all **478,193** candidate sets and compares the totals and numbers of realized sets with [Nordh, Tables 2 and 4](https://arxiv.org/pdf/math/0506155v1#page=7). The finite output is independent of the Lean proof.
