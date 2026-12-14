# Near-Langford sequences of arbitrary defect

**Project initiated by [Yanze Liu](https://github.com/Yanze6767)** · 14 December 2026 · [Proof (PDF)](near-langford/proof.pdf) · [Lean 4](formal/MathResearch/Langford/Nordh.lean) · [Cite this work](#citation-and-license)

**AI disclosure.** OpenAI Codex developed the construction, drafted the proof, wrote the programs and Lean formalization, and ran the checks. This draft awaits independent review. [Contributions and AI use](AUTHORSHIP.md)

## Necessary and Sufficient Conditions

Let $a,m,b$ be integers with $1\le a\le m\le b$ and $a<b$. Delete $m$ from the interval of distances $a,\ldots,b$. Write

$$
D=\lbrace a,a+1,\ldots,b\rbrace\setminus\lbrace m\rbrace,\qquad
n=|D|=b-a,\qquad S=\sum_{d\in D}d=\frac{(a+b)(n+1)}{2}-m.
$$

**Theorem.** There is a word of length $2n$ in which every $d\in D$ appears exactly twice, at positions differing by $d$, **if and only if**

$$
\boxed{S\equiv n\pmod{2}\quad\text{and}\quad S\le n^2.}
$$

For $a<m<b$ this answers the near-Langford existence question in [Gustav Nordh, *Perfect Skolem sets* (2005), p. 16](https://arxiv.org/pdf/math/0506155v1#page=16). Deleting an endpoint gives the ordinary Langford problem. The [prior work](SOURCES.md#near-langford-sequences) includes defects one and two and the extremal case $S=n^2$. Nordh's [Conjecture 8](https://arxiv.org/pdf/math/0506155v1#page=4) concerns arbitrary distance sets and remains outside this result.

## Core construction

Pair two blocks of equal positive width $w$ in reverse order. With $g$ positions between the blocks, the innermost pair has distance $g+1$. Moving outward one step at each end increases the distance by two. The blocks supply exactly

$$
g+1,\ g+3,\ \ldots,\ g+2w-1.
$$

List the distances $a,\ldots,b$ by parity. Deleting $m$ splits its parity class into two lists. Together with the other class, this gives three progressions, some possibly empty. After reducing one endpoint case, the [proof](near-langford/proof.pdf#page=4) covers the admissible parameters with 104 residue classes in four regions. At each leaf of the classification, the block widths are affine functions of nonnegative integers. Checking their coefficients covers every size in that branch. [Lean verifies both directions](near-langford/formal.md), and a [separate Python check](near-langford/check.py) verifies the identities for all 1,713 terminal cases.

**Example.** For $(a,m,b)=(3,5,10)$, the seven distances sum to $47$. Both tests pass. In the following word the two copies of $10$ occupy positions 4 and 14.

```text
9  7  4  10  8  6  4  3  7  9  3  6  8  10
```

Run `python3 near-langford/construct.py 3 5 10` to reproduce the example. The [constructor](near-langford/#construct-a-word) also supports compressed output and single-position queries.

The [seven-page paper](near-langford/proof.pdf) includes a plain-text attachment with all 104 classification trees. [Extraction instructions](near-langford/#pdf-supplement) explain how to check it against the Lean sources.

[Full argument](near-langford/) · [LaTeX](near-langford/proof.tex) · [Electronic appendix](formal/MathResearch/Langford/) · [Check results](near-langford/checks.txt) · [Build instructions](#reproduce-the-checks)

## Citation and license

**Credit Yanze Liu as project initiator and include the repository URL.** Identify the manuscript or theorem and the version or commit you used. Credit the authors of the original question and any earlier results you rely on, as documented in [SOURCES.md](SOURCES.md).

> *Near-Langford sequences of arbitrary defect*. Research draft and Lean 4 proof developed with OpenAI Codex. Project initiated by Yanze Liu. Version 0.1.0, 14 December 2026. [https://github.com/Yanze6767/math-research](https://github.com/Yanze6767/math-research)

[Download BibTeX for the paper and collection](CITATION.bib) · [Citation File Format](CITATION.cff) · [License and attribution](LICENSE)

| Material | License | Attribution on redistribution |
| --- | --- | --- |
| Original manuscripts, figures and documentation | [CC BY 4.0](LICENSES/CC-BY-4.0.txt) | Credit Yanze Liu, retain the source link where practicable, link the [license](https://creativecommons.org/licenses/by/4.0/) and identify changes. |
| Lean proofs, programs, build files and verification data | [MIT](LICENSES/MIT.txt) | Keep the copyright notice with its repository URL and the permission notice in copies or substantial portions. |

## Research notes in combinatorics and number theory

These manuscripts present proofs, counterexamples, and constructions for conjectures in discrete mathematics. Selected results have [formal proofs in Lean 4](formal/) using mathlib. The [reproducible computations](#reproduce-the-checks) use Python and C++.

- **Pairings and sequences** — [Skolem sequences and perfect Skolem sets](skolem/), [near-Langford sequences](near-langford/), [missing distances](two-defects/), and [prescribed vacancies](two-holes/).
- **Graphs, permutations, and words** — [chord diagrams and genus ranges](chord-genus/), [permutation X-rays](xrays/), and [the nesting index of double occurrence words](nesting/).
- **Number theory and partitions** — [central binomial coefficients](binomial/), [double partitions](partitions/proof.en.md), and [partitions into powers of algebraic numbers](quadratic/proof.en.md).

[Conjectures by author and year](README.en.md#conjectures-from-2005-to-2014) · [All manuscripts](README.en.md#all-manuscripts) · [Sources and prior work](SOURCES.md) · [BibTeX](references.bib)

The [index](README.en.md) records the scope of verification for the main conjectures, including the separate symbolic computation for two vacancies. No priority claim is made.

## Two prescribed vacancies in a near-Skolem sequence

[Read the classification](two-holes/) · [12-page PDF](two-holes/proof.pdf) · [Source](two-holes/proof.tex) · [Lean scope](two-holes/formal.md) · [Generate a word](two-holes/#try-a-word)

[Reid and Shalaby, Conjecture 2, p. 930 (2006)](https://www.m-hikari.com/imf-password/17-20-2006/shalabyIMF17-20-2006.pdf#page=22) asks when every distance from $1$ to $n$ except $m$ can occur in a matching of $1,\ldots,2n$ with vacancies $p,q$.

**For every $n\ge7$ the exact condition is $m+p+q\equiv\lfloor n/2\rfloor\pmod2$.** There are [19 exceptions up to reversal](two-holes/#exceptions) below seven, including two known from the extended Rosa case. The [worked family](two-holes/proof.pdf#page=8) illustrates how a prescribed vacancy moves along a strip.

The proof is computer-assisted. [Lean](two-holes/formal.md) verifies necessity, the full result through order six and the general displacement lemmas. A [separate verifier](two-holes/verify.cpp) checks the unbounded families by exact inequalities, congruences and affine identities. [Reproduce the checks](two-holes/#reproduce-the-check) with or without stored search hints.

## Perfect Skolem sets with two missing distances

[Read the construction](two-defects/) · [10-page PDF](two-defects/proof.pdf) · [Source](two-defects/proof.tex) · [Lean proof](two-defects/formal.md) · [Generate a word](two-defects/#try-a-word)

[Nordh, Conjecture 9, p. 5 (2005)](https://arxiv.org/pdf/math/0506155v1#page=5) asks which two numbers $a,b$ can be removed from $1,\ldots,n$ so that each remaining number $d$ occurs twice, exactly $d$ positions apart, with no gaps.

**For every $n\ge7$ the exact condition is $a+b\equiv\lfloor n/2\rfloor\pmod2$.** Below seven there are four known exceptions to sufficiency, all listed by Nordh. This uses modulus four for the two congruences on $n$ in the preprint, as indicated by Corollary 7. It gives the corrected form of [Reid and Shalaby's Conjecture 3 (2006)](https://www.m-hikari.com/imf-password/17-20-2006/shalabyIMF17-20-2006.pdf#page=22) as well.

A [replacement lemma](two-defects/proof.pdf#page=3) turns arbitrary omissions into a fixed number of free positions near the middle of two strips. [Lean verifies the equivalence](formal/MathResearch/Near/Nordh.lean) at every order. The [linear-time constructor](two-defects/construct.py) uses the same 90 rules as the paper. The [audit](two-defects/checks.txt) checks all 117,480 inputs through order 89.

## Long runs in unique permutation X-rays

[Read the argument](xrays/) · [4-page PDF](xrays/proof.pdf) · [Source](xrays/proof.tex) · [Lean proofs](xrays/formal.md) · [Checks](xrays/checks.txt)

[Bebeacua, Mansour, Postnikov and Severini (2005), end of §3](https://arxiv.org/pdf/math/0506334v1#page=5) conjectured that a permutation determined by its antidiagonal sums cannot have three consecutive positive sums. **The least counterexamples have order nine.** In one-line notation they are **649281753** and **753928164**.

For every $k\ge1$ the [construction](xrays/proof.pdf#page=2) gives a run of $k$ consecutive positive sums in order $4k-3$. Even among doubly stochastic matrices, exactly one matrix has these sums. [Lean proves the general result](formal/MathResearch/XRay/Unbounded.lean) and [the complete list at the least order](formal/MathResearch/XRay/Classification.lean). An independent check covers all 409,113 permutations of orders 1 through 9.

## Perfect Skolem-type sequences modulo four

[Read the argument](skolem/) · [6-page PDF](skolem/proof.pdf) · [Source](skolem/proof.tex) · [Lean proof](skolem/formal.md) · [Checks](skolem/checks.txt)

[Gustav Nordh, Conjecture 13, p. 8 (2005)](https://arxiv.org/pdf/math/0506155v1#page=8) asks about pairings of $2n$ consecutive positions with all distances distinct. **For every $n$ the total is one modulo four.** The count is [OEIS A060963](https://oeis.org/A060963).

There is a sharper result for individual distance sets. Exactly $2\binom n3$ sets have count two modulo four, and the all-odd set has a unique pairing. All other counts are divisible by four. The [proof](skolem/proof.pdf#page=2) combines reflection with two Vandermonde determinants. [Lean verifies the complete residue rule and total](formal/MathResearch/Skolem/Nordh.lean) starting from words. An independent check covers 478,193 candidate sets through order 11.

## Chord diagrams with exactly two genera

[Read the argument](chord-genus/) · [5-page PDF](chord-genus/proof.pdf) · [Source](chord-genus/proof.tex) · [Lean proofs of 3.2–3.4](chord-genus/formal.md) · [Checks](chord-genus/checks.txt)

[Burns, Jonoska and Saito, Conjectures 3.2–3.4](https://arxiv.org/pdf/1410.6148v1#page=5) concern orientable bands attached to the two boundary circles of an annulus. Each end of a band may attach to either circle.

**Every diagram with exactly two attainable genera admits genus one.** The key is to choose, for each chord, an arc containing no complete chord. The chosen starts and ends have the same cyclic order. Placing the starts on one circle and the ends on the other then produces one boundary component per chord.

Lean verifies the [two possible ranges](formal/MathResearch/Chord/Two.lean), $\{0,1\}$ and $\{1,2\}$, in the combinatorial boundary model. It proves [uniqueness for the first range](formal/MathResearch/Chord/Tail.lean), [uniqueness for the second](formal/MathResearch/Chord/Triangle.lean) and the [complete exceptional lists](formal/MathResearch/Chord/Exceptions.lean) at two and four chords. The existence assertion in Conjecture 3.4 requires $n\ge3$, a condition missing in the printed wording. A separate audit covers 5,941 diagrams up to symmetry and 88,911,460 attachments through seven chords.

## Equal frequencies for consecutive genera

[Construction and obstruction](balanced/) · [5-page PDF](balanced/proof.pdf) · [Source](balanced/proof.tex) · [Lean proof](balanced/formal.md) · [Checks](balanced/checks.txt)

[Arredondo, Conjecture 2, p. 43](https://digitalcommons.usf.edu/etd/4979/) asks when a rigid graph can realize each of two consecutive genera in half its rotations. The answer on $n$ vertices for genera $m,m+1$ is **exactly $m\ge1$ and $n\ge2m+1$**. The construction works at the least possible order. Reversing the rotations at two fixed vertices pairs the two classes. The obstruction at $m=0$ follows from [Wang, Theorem 6.5](https://doi.org/10.5281/zenodo.23434456) and also has a direct boundary-coloring proof. [Lean checks the classification](formal/MathResearch/Rigid/Positions.lean) on double occurrence words of every positive size.

## Marked edges at extremal genera

[Read the argument](edges/) · [11-page PDF](edges/proof.pdf) · [Source](edges/proof.tex) · [Lean proof](edges/formal.md) · [Try a marked edge](edges/#try-a-marked-edge)

[Arredondo, Question 2, p. 43](https://digitalcommons.usf.edu/etd/4979/) asks when one can prescribe the boundary behavior of an edge at minimum or maximum genus. **A single table of two ranks answers both questions and counts the rotations at every genus.** The tests apply separately to each edge. Their four possible outcomes all occur.

[Lean verifies both equivalences](formal/MathResearch/Edge/Question.lean) in the rigid rotation model. The proof shifts the rows of [Wang's binary lift](https://doi.org/10.5281/zenodo.23434456) according to the position of the marked edge. At maximum genus two the only obstruction to the maximum property is a star with at least two leaves after isolated letters are ignored.

## The shortest word of nesting index 17

[Read the argument](nesting/) · [9-page PDF](nesting/proof.pdf) · [Source](nesting/proof.tex) · [Lean proof](formal/MathResearch/Minimum.lean) · [Checks](nesting/checks.txt)

[Arredondo, Conjecture 1, p. 42](https://digitalcommons.usf.edu/etd/4979/) predicts that a double occurrence word of nesting index $k$ has minimum length $2(k+\lfloor\sqrt{k-1}\rfloor)$. The first failure is $k=17$. The exact minimum length is **40**, against a prediction of 42.

```text
ABCDEFGHIJKLMNOPDCQIGRSTLKBAPOSFEQJHTRNM
```

A reduction in 17 steps is easy to exhibit. The proof that 16 steps cannot suffice uses the crossing graph to limit the letters that can disappear in simultaneous rounds. The [Lean theorem `first_failure`](formal/MathResearch/Minimum.lean) verifies the formula for every smaller positive index, the exact minimum at 17 and the failure of the prediction there. A separate direct audit checks all $2^{20}$ restrictions of this word.

## The nesting index under insertion

[Read the argument](insertion/) · [9-page PDF](insertion/proof.pdf) · [Source](insertion/proof.tex) · [Lean proof](insertion/formal.md) · [Run the algorithm](insertion/#try-the-example)

Arredondo [asked in 2013](https://arxiv.org/pdf/1311.3543v1#page=7) for a faster way to compute the nesting index. **The exact index takes $O(n^4)$ time and $O(n^2)$ space on $n$ letters.** A [verified Lean implementation](formal/MathResearch/Insertion/Fast.lean) evaluates the interval recurrence.

[Question 1 of the 2014 thesis, pp. 42–43](https://digitalcommons.usf.edu/etd/4979/), asks when every insertion of a fresh pair preserves the index. The [criterion](formal/MathResearch/Insertion/Stability.lean) checks whether an optimal assignment of the original letters to rounds can accommodate the new pair. A reverse pass determines all preserving gaps in $O(n^5)$ time. Inserting X twice in AABB to form AXABXB raises the index from 1 to 2, correcting the adjacent-pair example on p. 43.

## Exact distance for gapped repeats

[Read the argument](distance/) · [9-page PDF](distance/proof.pdf) · [Source](distance/proof.tex) · [Lean proof](distance/formal.md) · [Shortest-path solver](distance/solver.py)

[Nabergall's 2017 thesis, Conjecture 2.2.9, p. 23](https://digitalcommons.usf.edu/etd/6912/) asks for the minimum number of moves between arbitrary words when a move inserts or deletes two equal blocks with a gap. **The exact distance is computable.** A path of any fixed length can be encoded by quadratic word equations. [Lean verifies the total distance function](formal/MathResearch/Distance/Distance.lean), including when no path exists.

The note also [classifies connected components](formal/MathResearch/Distance/Components.lean) for arbitrary gapped pattern families and [characterizes confluence](formal/MathResearch/Distance/Confluence.lean). A finite list of patterns, even with reversal, admits a polynomial-space algorithm. A decidable infinite list can encode the halting problem even on a one-letter alphabet with graph diameter three.

## A binomial gcd counterexample

[Mathematical proof](binomial/) · [6-page PDF](binomial/proof.pdf) · [Formal statements and build instructions](formal/)

For [Chung's Conjecture 5.2](https://arxiv.org/pdf/2612.11603v1#page=10), let $P=p^e$ be the largest prime power at most $n$. Write $G(n)$ for the gcd of $\binom nk$ over $n-P<k<P$ with $\gcd(k,n)=1$. At $n=10460353935$ the largest prime power is the prime $p=10460353873$. The conjecture predicts $np$. Lean checks the refutation and the exact value

$$
G(n)=3np=328257011390784120765.
$$

The [Lean sources](formal/MathResearch/) cover the concrete counterexample. The infinite families and density arguments in the manuscript have separate mathematical proofs.

## Other manuscripts

| Topic | Result and scope |
| --- | --- |
| [Double partitions](partitions/) · [PDF](partitions/proof.pdf) | Keith's reported sign change at 1126 is the last one. Including the optional empty component shifts the crossing to 1181. |
| [Algebraic bases](quadratic/) · [PDF](quadratic/proof.pdf) | The first missing positive count for powers of $2+\sqrt2$ is 3109. Examples attain all counts in every degree at least two. The full classification for two conjugates above 2 remains open here. |
| [Rooted forests](forest/) · [PDF](forest/proof.pdf) | Exact palette thresholds and all decreases of successive ratios. [Bunel Horriere, Theorem 1](https://doi.org/10.5281/zenodo.25151000) already proves the uniform Kim–Park inequalities. |
| [Pattern recurrence index](double-words/) · [PDF](double-words/proof.pdf) | Reproduction of [He's Theorems 1–3](https://doi.org/10.5281/zenodo.24796019). These reductions allow a gap between the two intervals. |
| [Ternary digits](ternary/) · [PDF](ternary/proof.pdf) | Earlier partial results on Chung's Conjecture 5.3, including a finite certificate through $3^{105}$. The general case remains open here. |

## Reproduce the checks

Run these commands from the repository root. Each target can run independently.

```sh
make check-near-langford
make check-two-holes
make check-two-defects
make check-xrays
make check-skolem
make check-chord-genus
make check-balanced
make check-edges
make check-nesting
make check-insertion
make check-distance
make check
make pdf
make lean
make lean-index
```

- **Finite checks** use GNU Make, Python 3.8+, a C++17 compiler and, for the full suite, GMP development libraries. Each directory contains the expected output in `checks.txt`. All seventeen checks run offline. The two-vacancy check uses Python's `lzma` module and C++ support for 128-bit unsigned integers. It checks the symbolic cover as well as finite examples.
- **PDFs** use XeLaTeX with Latin Modern, TikZ and the packages in [preamble.tex](preamble.tex). Each manuscript has a target such as `make pdf-nesting`. Build files go under `build/`. The optional `make check-near-langford-pdf` compares the embedded tables with the Lean sources using Poppler's `pdfdetach` and `cmp`.
- **Lean** uses Elan, Lean 4.24.0 and pinned mathlib dependencies. The first build requires network access. See [formal/](formal/) for the declarations and axiom report.

For a correction, please identify the manuscript, page or theorem and the step in question. See [Citation and license](#citation-and-license) for attribution and reuse.
