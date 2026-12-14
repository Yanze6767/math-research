# Manuscript index

[Research overview](README.md) · [Sources and prior work](SOURCES.md) · [Bibliography](references.bib) · [Lean proofs](formal/)

Yanze Liu initiated this project. OpenAI Codex generated substantial parts of the arguments, text, programs and formal proofs. All seventeen English drafts await independent review. See [contributions and AI use](AUTHORSHIP.md).

## Conjectures from 2005 to 2014

These nine statements appear in seven manuscripts. The dates refer to the versions linked below. The [source notes](SOURCES.md) give the journal versions, earlier cases and search limits. The three conjectures on chord diagrams share one proof. The two formulations of the missing-distance problem count once.

| Original statement | Result in the draft | Scope of verification |
| --- | --- | --- |
| [Bebeacua et al. (2005), end of §3](https://arxiv.org/pdf/math/0506334v1#page=5) | [Refuted](xrays/proof.pdf). The least counterexamples have order nine. There is no bound on the run length. | [Lean](xrays/formal.md) including minimality |
| [Nordh (2005), Conjecture 9](https://arxiv.org/pdf/math/0506155v1#page=5) | [Proved with the indicated modulus correction](two-defects/proof.pdf). Parity suffices apart from four known exceptions. | [Lean](two-defects/formal.md) for every order |
| [Nordh (2005), Conjecture 13](https://arxiv.org/pdf/math/0506155v1#page=8) | [Proved](skolem/proof.pdf). The number of perfect Skolem-type sequences is always one modulo four. | [Lean](skolem/formal.md) for every order |
| [Reid and Shalaby (2006), Conjecture 2](https://www.m-hikari.com/imf-password/17-20-2006/shalabyIMF17-20-2006.pdf#page=22) | [Corrected classification](two-holes/proof.pdf). Parity suffices from order seven. There are 27 smaller exceptions including reversals. | [Lean for part of the proof](two-holes/formal.md) and [C++ symbolic verification](two-holes/#what-the-computer-proves) |
| [Arredondo (2014), Conjecture 1](https://digitalcommons.usf.edu/etd/4979/) | [Refuted](nesting/proof.pdf). The minimum at index 17 is 40. The formula gives 42. | [Lean](formal/MathResearch/Minimum.lean) including first failure |
| [Arredondo (2014), Conjecture 2](https://digitalcommons.usf.edu/etd/4979/) | [Classified](balanced/proof.pdf). Equal frequencies for $m,m+1$ are possible exactly for $m\ge1$ and $n\ge2m+1$. | [Lean](balanced/formal.md) in the rigid rotation model |
| [Burns et al. (2014), Conjecture 3.2](https://arxiv.org/pdf/1410.6148v1#page=5) | [Proved](chord-genus/proof.pdf#page=2). Every two-value range contains genus one. | [Lean](chord-genus/formal.md) in the boundary model |
| [Burns et al. (2014), Conjecture 3.3](https://arxiv.org/pdf/1410.6148v1#page=5) | [Proved](chord-genus/proof.pdf#page=4). The range $\{0,1\}$ determines the diagram except at two chords. | [Lean](chord-genus/formal.md) including both classes at order two |
| [Burns et al. (2014), Conjecture 3.4](https://arxiv.org/pdf/1410.6148v1#page=5) | [Classified](chord-genus/proof.pdf#page=4). The range $\{1,2\}$ requires at least three chords. There are four classes at four chords and one for every other feasible size. | [Lean](chord-genus/formal.md) including the missing small-order condition |

The [binary X-ray conjecture in §4](https://arxiv.org/pdf/math/0506334v1#page=7) is a separate question and remains open here. See [the full list](#all-manuscripts) for the later conjectures, research questions, reproductions and partial results.

## Near-Langford existence problem (2005)

[Nordh, p. 16, paragraph before Theorem 28](https://arxiv.org/pdf/math/0506155v1#page=16) states a separate open question. We count it separately from the nine conjectures above. The [manuscript](near-langford/proof.pdf) gives an exact criterion for an interval of $n+1$ positive integers with one distance removed. The remaining sum $S$ must satisfy $S\equiv n\pmod2$ and $S\le n^2$, and these conditions suffice. [Lean verifies both directions](near-langford/formal.md) for all orders. The [prior cases](SOURCES.md#near-langford-sequences) include defects one and two and the extremal case. This result covers the interval family within the broader setting of [Conjecture 8](https://arxiv.org/pdf/math/0506155v1#page=4).

## All manuscripts

| Topic | PDF | Read online | Source |
| --- | --- | --- | --- |
| Near-Langford sequences of arbitrary defect | [7 pages](near-langford/proof.pdf) | [Criterion and constructor](near-langford/) | [LaTeX](near-langford/proof.tex) |
| Two prescribed vacancies | [12 pages](two-holes/proof.pdf) | [Classification and verification](two-holes/) | [LaTeX](two-holes/proof.tex) |
| Two missing distances | [10 pages](two-defects/proof.pdf) | [Existence and construction](two-defects/) | [LaTeX](two-defects/proof.tex) |
| Permutation X-rays | [4 pages](xrays/proof.pdf) | [Counterexamples and uniqueness](xrays/) | [LaTeX](xrays/proof.tex) |
| Perfect Skolem-type sequences | [6 pages](skolem/proof.pdf) | [Congruence and distance sets](skolem/) | [LaTeX](skolem/proof.tex) |
| Genus ranges of chord diagrams | [5 pages](chord-genus/proof.pdf) | [Classification](chord-genus/) | [LaTeX](chord-genus/proof.tex) |
| Equal frequencies for consecutive genera | [5 pages](balanced/proof.pdf) | [Construction and obstruction](balanced/) | [LaTeX](balanced/proof.tex) |
| Marked edges at extremal genera | [11 pages](edges/proof.pdf) | [Criteria and algorithm](edges/) | [LaTeX](edges/proof.tex) |
| Minimum length at fixed nesting index | [9 pages](nesting/proof.pdf) | [Counterexample](nesting/) | [LaTeX](nesting/proof.tex) |
| The nesting index under insertion | [9 pages](insertion/proof.pdf) | [Criterion and algorithm](insertion/) | [LaTeX](insertion/proof.tex) |
| Exact distance for gapped patterns | [9 pages](distance/proof.pdf) | [Algorithm and classification](distance/) | [LaTeX](distance/proof.tex) |
| Central binomial coefficients | [6 pages](binomial/proof.pdf) | [Counterexample](binomial/) | [LaTeX](binomial/proof.tex) |
| Double partitions | [7 pages](partitions/proof.pdf) | [Sign argument](partitions/proof.en.md) | [LaTeX](partitions/proof.tex) |
| Algebraic bases | [10 pages](quadratic/proof.pdf) | [Proof](quadratic/proof.en.md) | [LaTeX](quadratic/proof.tex) |
| Locally colored rooted forests | [9 pages](forest/proof.pdf) | [Thresholds and prior work](forest/) | [LaTeX](forest/proof.tex) |
| Pattern recurrence index | [8 pages](double-words/proof.pdf) | [Reproduction of prior work](double-words/) | [LaTeX](double-words/proof.tex) |
| Ternary digits | [9 pages](ternary/proof.pdf) | [Partial results](ternary/) | [LaTeX](ternary/proof.tex) |

See the [build instructions](README.md#reproduce-the-checks) for local verification.
