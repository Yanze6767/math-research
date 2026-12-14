# Perfect Skolem sets with two missing distances

[10-page paper](proof.pdf) · [LaTeX](proof.tex) · [Lean guide](formal.md) · [Constructor](construct.py) · [Table](rules.txt) · [Audit](check.py) · [Sources](../SOURCES.md#two-missing-distances) · [Contributions and AI use](../AUTHORSHIP.md)

Remove $a,b$ from $1,\ldots,n$ with $1\le a<b\le n$. Can each remaining number $d$ appear twice, exactly $d$ positions apart, in a word of length $2n-4$?

**A word exists precisely when $a+b\equiv\lfloor n/2\rfloor\pmod2$ and the triple is outside the four rows below.** The empty word is allowed at $n=2$.

| $n$ | $a,b$ | Remaining distances | Sum | Maximum possible |
| --- | --- | --- | --- | --- |
| 3 | 1, 2 | 3 | 3 | 1 |
| 4 | 1, 3 | 2, 4 | 6 | 4 |
| 5 | 1, 3 | 2, 4, 5 | 11 | 9 |
| 6 | 1, 2 | 3, 4, 5, 6 | 18 | 16 |

This proves [Gustav Nordh's Conjecture 9, p. 5 (2005)](https://arxiv.org/pdf/math/0506155v1#page=5) with the modulus four indicated by his Corollary 7. The preprint prints “mod $n$” in the two tests on $n$. For $n\ge7$ it also proves the parity criterion proposed by [Colin Reid and Nabil Shalaby, Conjecture 3, p. 930 (2006)](https://www.m-hikari.com/imf-password/17-20-2006/shalabyIMF17-20-2006.pdf#page=22). These are two formulations of the same problem. The four exceptions were known.

## Try a word

From the repository root with Python 3.8 or newer, run

```sh
python3 two-defects/construct.py 10 5 6
```

```text
Row 56 (OE), bridge 7
Word: 7 1 1 10 8 3 9 7 3 2 4 2 8 10 4 9
```

Indexing from zero, the two copies of 7 are at positions 0 and 7, the copies of 10 at 3 and 13. [Page 1](proof.pdf#page=1) shows all eight arcs. The function `construct(n, a, b)` accepts either order of the omitted distances, returns a list for a solution and `None` for an impossible case. Invalid parameters raise `ValueError`.

## How the construction works

The sum of the distances has the parity of the sum of the positions and cannot exceed $(n-2)^2$. This gives both obstructions. [Page 2](proof.pdf#page=2) handles the small cases explicitly.

For $n\ge8$ start with nested pairs in two strips, one for the odd distances in $[4,n-3]$ and one for the even distances. Leave a single extra site $X$. A key step is the [replacement lemma](proof.pdf#page=3). At a missing length, insert a short pair of length $d$ and translate a progression of inner pairs. The free sites now depend only on one residue. A preceding unit replacement handles two omissions of the same parity.

Reserve a middle length $k$ for a pair using $X$. Remove $a,b,k$ wherever they occur in the strips and join the few free sites, restoring $k$. The [90 rows](rules.txt) describe all choices needed. Each row requires a constant number of arithmetic operations before writing the word. [Pages 4–6](proof.pdf#page=4) explain the notation, check two rows in detail and give the coverage argument. The PDF includes the entire table.

## Verification

```sh
make check-two-defects
make pdf-two-defects
cd formal
lake build MathResearch.Near.Nordh
```

The [audit](checks.txt) tries all 117,480 inputs through order 89. It checks every applicable row, including ties, by reading the positions of each label from the output word. A separate exhaustive search through order 11 assumes neither parity nor the table. [Page 10](proof.pdf#page=10) explains the reduction of the coverage check to order 89. The [Lean proof](formal.md) works directly at arbitrary order.

## Attribution and scope

[Zhang and Cao (2023)](https://doi.org/10.1016/j.disc.2023.113556) obtained the cases $b-a\le2$ and $n\ge3b+1$ as reported by [Gu, Zhang and Cao (2023), p. 69](https://ajc.maths.uq.edu.au/download/87/ajc_v87_p068.pdf#page=2). The latter authors settled $a=1$. Their insertion of a short pair on pp. 70–71 motivated the replacement lemma. The [source notes](../SOURCES.md#two-missing-distances) give precise references and limits of the literature search.

The argument concerns two omitted distances only. It leaves Nordh's general Conjectures 8 and 10 untouched. This is an AI-assisted draft awaiting independent review. No priority claim is made.
