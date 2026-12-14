# Chord diagrams with exactly two orientable genera

[Five-page proof](proof.pdf) · [LaTeX](proof.tex) · [Lean proofs and formal model](formal.md) · [Check the classification](check.py) · [Enumerate rotations](audit.cpp) · [Results](checks.txt) · [All notes](../README.md) · [Contributions and AI use](../AUTHORSHIP.md)

**Main result.** Every chord diagram with exactly two attainable genera admits an attachment of genus one. This gives a proposed proof of Conjecture 3.2 of [Burns, Jonoska and Saito](https://doi.org/10.1142/S0218216515500224), followed by a classification for Conjectures 3.3–3.4. The proof works for arbitrary size and uses no finite search.

The [2014 preprint, p. 5](https://arxiv.org/pdf/1410.6148v1#page=5) and the [2015 article, §3.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC4607078/#S11) state the conjectures. This is an AI-assisted research draft awaiting independent review.

## The classification

A chord diagram is a circle with paired marked points. Thicken the circle to an annulus. Attach one orientable band per chord, choosing the inner or outer boundary separately for each end. A diagram with $n$ chords has $4^n$ choices. Label the chords and read around the circle to obtain a word. Equivalence allows rotation, reversal and relabeling.

Let $U_j$ denote $j$ consecutive doubled letters on a fresh alphabet. Put $T=123123$.

| Genus range | Number of chords | All representatives up to equivalence |
| --- | --- | --- |
| $\{0,1\}$ | $n=1$ or $n\ge3$ | $U_n$ |
| $\{0,1\}$ | $n=2$ | `1122` and `1212` |
| $\{1,2\}$ | $n=3$ or $n\ge5$ | $T U_{n-3}$ |
| $\{1,2\}$ | $n=4$ | `44123123`, `41423123`, `41243123`, `41234123` |

The text of Conjecture 3.4 excludes $n=4$ but omits the feasibility condition $n\ge3$. Its existence clause is false for one and two chords. The table handles this explicitly and supplies the four exceptional classes.

## The ordering argument

For genus $g$ and boundary count $b$, Euler characteristic gives $2g=n+2-b$. A chord with a complete chord on either side produces the separated pattern `123321`. By **Lemma 4.4 of Burns, Jonoska and Saito**, such a diagram admits at least three different genera.

Consequently, if the genus range has two values, each chord has a choice of an open arc between its endpoints containing no complete chord. Orient all chosen arcs in the same direction around the circle. Lift the starts to $0\le s_1<\cdots<s_n<1$ and choose the ends with $s_i<t_i<s_i+1$. Then

$$
t_1<\cdots<t_n<t_1+1.
$$

An inversion would put both endpoints of a later chord inside an earlier arc. Failure at the last inequality would put the first chord, shifted by one turn, inside the last arc. Thus the two lists have the same cyclic order.

Attach every start on the inner circle and every end on the outer circle. The induced boundary orientations are opposite, so a boundary walk from inner end $i$ goes to outer end $i-1$ and back. There are $n$ such boundary components, giving genus one. Since attainable genera are consecutive, the only possible two-value ranges are those in the table.

## Why the representatives are forced

- A crossing pair can be put on the inner circle to add one handle. Any third chord can then join the two circles to give genus two. Thus for $n\ge3$ a diagram with range $\{0,1\}$ has no crossing. Its chosen arcs must be empty, which gives $U_n$.
- Two crossing pairs using four distinct chords can be put on opposite circles. Any fifth chord can then give genus three. With range $\{1,2\}$ and $n\ge5$, the crossing graph therefore has no two disjoint edges. It is nonbipartite, since a proper two-coloring would give a planar attachment. This forces one triangle and isolated vertices.
- The triangle reads $T$. The isolated chords are adjacent pairs. If they occupied two different gaps of $T$, one triangle chord would separate them, giving the forbidden triple. The converse constructions are from the proof of **Lemma 5.2** in the original paper.

The [manuscript](proof.pdf#page=4) proves the exceptional cases and gives the details of the boundary arguments.

## Formal verification

The [Lean project](../formal/) checks [3.2](../formal/MathResearch/Chord/Two.lean), [3.3](../formal/MathResearch/Chord/Tail.lean) and [3.4 on its feasible domain](../formal/MathResearch/Chord/Triangle.lean) in the combinatorial boundary model. It also proves [impossibility below three chords](../formal/MathResearch/Chord/Families.lean) and the [exceptional lists](../formal/MathResearch/Chord/Exceptions.lean). The [model guide](formal.md) explains the boundary walks, the Cohn–Lempel equality and the exact Euler identity. Run `make lean` from the repository root.

## Reproduction

Run `make check-chord-genus` from the repository root. The C++17 program enumerates the cyclic orders of half-edges at every marked point and counts boundary cycles. The Python program checks the matching orbits, traces annulus attachments, and compares the entire list of two-value classes with the theorem. The audit through seven chords covers **5,941 classes and 88,911,460 attachment choices**.

In the [nesting-index problem](../nesting/) a word is linear and the reduction rules differ. The same letters can carry different information in the two settings.
