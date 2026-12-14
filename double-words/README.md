# Rechecking enumeration by pattern recurrence index

[Manuscript](proof.pdf) · [LaTeX](proof.tex) · [Results](checks.txt) · [All notes](../README.md) · [Contributions and AI use](../AUTHORSHIP.md)

**Prior solution.** [Zixuan He, Theorems 1–3](https://doi.org/10.5281/zenodo.24796019), posted on 3 December 2026, already proves the results checked here, including the same interval-pair method. This directory is a review and reproduction of those counts. The problem comes from [Tristan Cohen-Rider, Manda Riehl and Kaelin Wang Hu, Conjecture 6.1 and §7](https://arxiv.org/pdf/2612.00880v1#page=15).

A double occurrence word contains each of $n$ distinct letters twice. Name letters by order of first appearance. Each reduction deletes two nonoverlapping intervals listing the same distinct letters in equal or reverse order. There can be a gap between them. The pattern recurrence index is the fewest such reductions needed to reach the empty word.

For $n\ge3$ the number of words of index two is

$$
a_{n,2}=\frac{7n^3-18n^2-7n+30}{3}.
$$

For any fixed index $r\ge1$, the count is polynomial of degree $3r-3$ for $n\ge3r-1$. The manuscript gives a hand calculation for index two, explains the degree, and checks the index-three count using forward differences. The signed skeletons used here record the same information as He's tagged templates.

Run `make check-double-words` from the repository root. [Python](check.py) counts marked skeletons and [C++17](audit.cpp) inserts intervals directly into uncompressed words. The two methods agree for both indices through $n=14$. The direct calculation at $n=14$ gives 5,204 and 3,501,069 respectively.

The [nesting index](../nesting/) uses consecutive blocks and simultaneous deletion. Its shortest-word problem is separate.
