# Sources and scope of the arguments

[Research index](README.md) · [BibTeX](references.bib)

Page numbers refer to printed pages of the cited versions. For theses the PDF viewer may count the front matter separately. This guide identifies the sources of definitions, claims, examples and methods. All manuscripts are AI-assisted drafts without independent peer review.

## Permutation X-rays

- **Cecilia Bebeacua, Toufik Mansour, Alex Postnikov and Simone Severini**, [*On the X-rays of permutations*](https://doi.org/10.1016/j.endm.2005.05.063), *Electronic Notes in Discrete Mathematics* 20 (2005), 193–203. The unnumbered conjecture appears at the end of §3, [p. 5 of arXiv:math/0506334v1](https://arxiv.org/pdf/math/0506334v1#page=5) and [p. 7 of the author copy](https://math.mit.edu/~apost/papers/xray.pdf#page=7). The [manuscript](xrays/proof.pdf) quotes this sentence on p. 1. The definition of degeneracy, the involution observation and singleton counts in orders 2 through 7 come from `2–3. Their distinct binary X-ray conjecture in §4 is numbered 5 in v1 and 4.2 in the author copy.
- **Bangzheng Li, Yuewei Liu and Yuan Yao**, [*Binary X-rays of doubly stochastic matrices*, v2, Proposition 3.1 and equation (2), p. 5](https://arxiv.org/pdf/2608.01442v2#page=5). **Prashant Chaudhary and Kapil Khandelwal**, [*Facets of the X-ray polytope of doubly stochastic matrices*, v1, pp. 1–2 and 5](https://arxiv.org/abs/2610.30058v1). These give the dual inequalities and the change from diagonal to antidiagonal indexing. For the weights on p. 3 of our note, use their potential $u_i=w_i+K$. On occupied antidiagonals the minimum of $u_i+u_j$ equals $2K-h_{i+j}$. On the other antidiagonals our bound is deliberately weaker. Our argument concerns one exposed point at each size $4m+1$ and its unique preimage.
- **Martin Rubey**, [*The set of alternating sign matrices which are determined by their X-ray is a member of the Catalan family*, v1, introduction and Theorem 1.1, p. 1](https://arxiv.org/pdf/1707.06802v1#page=1). Rubey describes the general classification for permutations as apparently open in 2017. His bijection concerns alternating sign matrices. Our result answers the adjacency question only and allows nonnegative doubly stochastic matrices in the uniqueness proof.

The [direct argument](xrays/proof.pdf#page=2) forces pairs in order. The second proof gives explicit quadratic weights. The [Lean check](xrays/formal.md) proves the weighted argument and minimality. The [Python enumeration](xrays/check.py) groups every permutation through order nine independently of the involution search.

**Literature check, 14 December 2026.** We checked arXiv, OpenAlex, Zenodo and zbMATH Open, including the citations indexed for [the 2005 paper](https://openalex.org/W2140809923) and [the 2014 paper](https://openalex.org/W2032069549). Searches included degeneracy, uniqueness, adjacent nonzero coordinates, antidiagonal sums and permutation X-rays. We found no earlier resolution of this specific conjecture in the material reviewed. We could verify bibliographic details for **Richard A. Brualdi and Eliseu Fritscher**, [*Hankel and Toeplitz X-rays of permutations*](https://doi.org/10.1016/j.laa.2014.02.037), *Linear Algebra and its Applications* 449 (2014), 350–380, but could not inspect the full text for overlap. The search cannot establish priority.

## Perfect Skolem-type sequences

- **Gustav Nordh**, [*Perfect Skolem sets*](https://arxiv.org/abs/math/0506155v1), 8 June 2005. Numbering here follows v1. The definition on p. 2 and the distinction between sets and multisets on pp. 6–7 determine the count. **[Conjecture 13, p. 8](https://arxiv.org/pdf/math/0506155v1#page=8)** follows Table 2 on p. 7. The reversal argument for oddness is Nordh's. Section 4.1 identifies the restricted fixed-point-free involutions and includes `411242`. The [journal version](https://doi.org/10.1016/j.disc.2006.12.003) appeared in *Discrete Mathematics* 308 (9), 1653–1664 (2008).
- **Erich Friedman and contributors**, [OEIS A060963](https://oeis.org/A060963) (8 May 2001, revision 44, accessed 14 December 2026). The OEIS record gives the pairing interpretation, the five examples at order three and additional terms. The [direct enumeration](skolem/audit.cpp) is independent code. Its two reference arrays use Nordh's Tables 2 and 4, with the empty case added.
- **The mathlib Community**, [*Mathlib* 4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). The [Vandermonde module](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/LinearAlgebra/Vandermonde.lean), credited to Anne Baanen and Peter Nelson, supplies `Matrix.det_vandermonde` and `Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde`.

The [manuscript](skolem/proof.pdf) uses reflection to compare the signed determinant and unsigned count modulo four. The second determinant, coefficient recurrence and two-choice rule give a residue for each set, including sets with no realization. The [formal guide](skolem/formal.md) maps the argument to Lean. The claim concerns Table 2. Table 3 concerns extremal sequences. The existence conjectures 8 and 10 ask different questions.

**Literature check, 14 December 2026.** We searched arXiv, OpenAlex, Zenodo and the OEIS entry, including citation records for [Nordh's paper](https://openalex.org/W2017428135) and queries for “perfect Skolem-type sequences”, “A060963”, “distinct differences” and “Nordh” with “4k + 1”. The Skolem counts in [Assarpour, Bar-Noy and Liu, *Counting Skolem Sequences*, v4](https://arxiv.org/abs/1507.00315v4), and [Assarpour, *List, Sample, and Count*](https://academicworks.cuny.edu/gc_etds/2869/) concern the classical fixed-distance problem. We found no earlier resolution of Conjecture 13 in the records examined. Index coverage and terminology limit the search. No claim of priority is made.

## Genus ranges of chord diagrams

**Jonathan Burns, Nataša Jonoska and Masahico Saito**, [*Genus Ranges of Chord Diagrams*](https://doi.org/10.1142/S0218216515500224), *Journal of Knot Theory and Its Ramifications* 24 (4), 1550022 (2015). See the [2014 preprint](https://arxiv.org/abs/1410.6148v1) and the [author manuscript](https://pmc.ncbi.nlm.nih.gov/articles/PMC4607078/#S11).

| Source | Use in the [proof](chord-genus/proof.pdf) |
| --- | --- |
| §2, Lemma 3.1, [§3.2, p. 5](https://arxiv.org/pdf/1410.6148v1#page=5) | Four orientable choices per band, Euler characteristic, the authors' enumerations and Conjectures 3.2–3.4 |
| Proposition 4.1 and [Lemma 4.4, pp. 7–8](https://arxiv.org/pdf/1410.6148v1#page=7) | The interval property and the obstruction from a chord with a complete chord on either side |
| Lemmas 4.3, 5.1 and the [proof of Lemma 5.2, p. 9](https://arxiv.org/pdf/1410.6148v1#page=9) | Existence of the two standard families with the required ranges |

The [formal classification for Conjectures 3.2–3.4](chord-genus/formal.md) uses the binary nullity formula of **M. Cohn and A. Lempel**, [*Cycle decomposition by disjoint transpositions*](https://doi.org/10.1016/0097-3165%2872%2990010-6), *Journal of Combinatorial Theory, Series A* 13 (1972), 83–89. See **Lorenzo Traldi**, [*Binary nullity, Euler circuits and interlace polynomials*, Theorem 1](https://arxiv.org/pdf/0903.4405v2#page=1) for the permutation statement. The [Lean derivation](formal/MathResearch/Chord/Circuit.lean) proves the disk case by counting binary boundary colorings.

The draft derives a cyclic ordering of endpoints, constructs a genus-one attachment and proves the uniqueness statements by crossing tests. It addresses the missing feasibility condition in Conjecture 3.4 and treats the exceptional sizes separately. All claims use the annulus model of §2.

## Equal frequencies for two consecutive genera

- **Ryan C. Arredondo**, [*Properties of Graphs Used to Model DNA Recombination*](https://digitalcommons.usf.edu/etd/4979/), University of South Florida, MA thesis (2014), **Conjecture 2, p. 43**. The conventions on pp. 6–7 and 23 give the word model. See Definitions 4.1–4.3, Remark 4.1, Definition 4.6 and Proposition 4.1 for the surface and counting conventions. Corollary 4.3 on p. 31 doubles frequencies by adding an adjacent pair. Theorem 4.2 on p. 32 gives the counts for `123123`.
- **Qihang Wang**, [*Genus Ranges and Extremal Rotation Counts of Rigid 4-Regular Graphs*](https://doi.org/10.5281/zenodo.23434456), v2.0, 17 October 2026. **Theorem 6.5, formula (27), pp. 21–22, already implies impossibility at lower genus zero.** The [Lean derivation](balanced/formal.md) recovers the bordered alternating matrix and rank identities in Theorems 5.1 and 5.3, equations (8) and (11), from boundary colorings. The [C++ audit](balanced/audit.cpp) uses the dart convention of §2, equations (2)–(3). Theorem 1.3 concerns the two smallest possible counts at maximum genus.
- **Christopher-Lloyd Simon**, [*Loops in surfaces, chord diagrams, interlace graphs: operad factorisations and generating grammars*](https://arxiv.org/abs/2310.08806v4). [Proposition 1.11, Corollary 1.13 and Theorem 1.14, pp. 11–12](https://arxiv.org/pdf/2310.08806v4#page=11), give the intersection pairing, even-degree condition and framing multiplicity underlying the planar case.

The [manuscript](balanced/proof.pdf) constructs a word at the least possible order for every positive lower genus and gives a two-vertex involution exchanging the genera. The coloring argument in §3 recovers the planar obstruction directly. The rigid graph has one vertex per letter, with two rotations. Burns et al. use four attachments per letter in the annulus model.

## Marked edges at extremal genera

- **Ryan C. Arredondo**, [2014 thesis](https://digitalcommons.usf.edu/etd/4979/), **Question 2, p. 43**. See pp. 6–7, 23–25, Definition 4.5, Lemma 4.1 and Theorem 4.1 on gluing. Corollaries 4.3–4.4 treat loops. Definition 4.9 and Theorem 4.2 on p. 32 give the generalized frequencies for a marked closure edge and the repeat and return examples. Theorem 4.3 treats concatenation.
- **Dorothy Buck, Egor Dolzhenko, Nataša Jonoska, Masahico Saito and Karin Valencia**, [*Genus Ranges of 4-Regular Rigid Vertex Graphs*](https://doi.org/10.37236/3825), *Electronic Journal of Combinatorics* 22(3) (2015), P3.43. See Lemmas 4, 12, 14, 15 and the proof of Lemma 17. The [2012 version, Lemma 3.7(ii), p. 11](https://arxiv.org/pdf/1211.4939v1#page=11), uses existence at some genus. **The published Lemma 14 already specifies minimum genus.** The example `ABACBC` illustrates why the distinction is necessary.
- **Qihang Wang**, [v2.0](https://doi.org/10.5281/zenodo.23434456), Theorems 5.1–5.4, Lemma 5.6 and Theorem 6.1. The [proof](edges/proof.pdf) uses Wang's form, border argument, affine mask systems and weighted subspace recurrence. Theorems 6.2 and 6.5 give rank-two counts and the maximum-one classification including the four-vertex argument. Theorems 7.2 and 8.1 supply the multilinear Pfaffian and complementary-minor arguments. The [direct audit](edges/check.py) uses the dart indexing of §2.
- **Hayden Hunter, Nataša Jonoska and Masahico Saito**, [*Changes in genus ranges of 4-regular graphs by insertions of certain subgraphs*](https://zbmath.org/7953852), *Congressus Numerantium* 232 (2019), 165–188. The bibliographic record and Wang's discussion were available. We could not inspect the full text for overlap with the edge questions.

The [marked recurrence](edges/) shifts exactly the straddling rows and keeps the root separate until the final two rank evaluations. The [Lean guide](edges/formal.md) covers the general table criteria and part of the low-genus classification. The subspace optimization, symbolic kernel criterion, full structural arguments and star counts appear in the manuscript.

## Minimum length at fixed nesting index

- **Ryan C. Arredondo**, [*Properties of Graphs Used to Model DNA Recombination*](https://digitalcommons.usf.edu/etd/4979/), University of South Florida, MA thesis (2014). The [manuscript](nesting/proof.pdf) uses §3.3, pp. 11–15, for the rules, maximality and nesting index. See Corollary 3.1, Lemmas 3.2–3.3, Table 1 on p. 16 and Theorem 3.1 on the forbidden configuration. **Conjecture 1, p. 42**, is the precise target. The 5- and 11-letter words are Arredondo's examples from pp. 42–43.
- **Ryan Arredondo**, [*Reductions on Double Occurrence Words*](https://arxiv.org/abs/1311.3543v1) (2013), Definition 6, Theorem 1 and §4.3. The [last paragraph of p. 13](https://arxiv.org/pdf/1311.3543v1#page=13) has a minus sign. We use the plus sign explicitly stated in the 2014 thesis. [Page 14](https://arxiv.org/pdf/1311.3543v1#page=14) asks the separate bounded-multiplicity question about words with the same circle graph and nesting index.
- **Lukas Nabergall**, [*Patterns in Words Related to DNA Rearrangements*](https://digitalcommons.usf.edu/etd/6912/), University of South Florida, MA thesis (2017). See Definitions 3.4.1–3.4.4, pp. 43–44, and the first open question on p. 55 for the later statement.

The cut argument in §4 uses the monotone subsequence theorem of P. Erdős and G. Szekeres, [*A combinatorial problem in geometry*](https://www.numdam.org/item/CM_1935__2__463_0/), *Compositio Mathematica* 2 (1935), 463–470, especially pp. 467–468. For a classical proof by ranks see A. Seidenberg, [*A Simple Proof of a Theorem of Erdös and Szekeres*](https://doi.org/10.1112/jlms/s1-34.3.352), *Journal of the London Mathematical Society* 34 (1959), 352. The draft includes the rank argument for intervals meeting a cut.

The [Lean proof](formal/MathResearch/Minimum.lean) verifies the first failure, including all exact minimum sizes for indices 1 through 17. Its formalization of the two deletion rules is documented [here](formal/).

The 20-letter witness in [witnesses.txt](nesting/witnesses.txt) came from a satisfiability search. The proof checks its nesting index and shows why no smaller positive index violates the proposed formula. The separate construction on edgeless graphs concerns the question on p. 14.

## The nesting index under insertion

- **Ryan Arredondo**, [*Reductions on Double Occurrence Words*](https://arxiv.org/abs/1311.3543v1), 13 November 2013. Definitions 4–9 give the reduction rules. The [question on p. 7](https://arxiv.org/pdf/1311.3543v1#page=7) asks for a more efficient algorithm after a greedy approach fails. Lemma 2 gives the upper bound of one on an increase.
- **Ryan C. Arredondo**, [*Properties of Graphs Used to Model DNA Recombination*](https://digitalcommons.usf.edu/etd/4979/), University of South Florida, MA thesis (2014). See **Question 1, pp. 42–43**, for the characterization problem, the examples of orders 1, 5 and 11 and the claim about adjacent pairs. Definitions 3.4–3.9, Corollary 3.1 and Lemmas 3.2–3.3 appear on pp. 11–15. The algorithm question recurs on p. 15. The [independent enumeration](insertion/checks.txt) checks the positive-size histograms through order seven against Table 1 on p. 16.
- The proof of existence for each prescribed saving uses [Erdős and Szekeres (1935), pp. 467–468](https://www.numdam.org/item/CM_1935__2__463_0/) with the [rank proof of Seidenberg (1959)](https://doi.org/10.1112/jlms/s1-34.3.352), cited above. The order-20 example uses the [witness and index proof](nesting/) from the companion note.

The [manuscript](insertion/proof.pdf) proves the converse to the necessary timing tests, the characterization by coverage, the adjacent-pair correction, the existence theorem and the algorithms. The [Lean guide](insertion/formal.md) distinguishes the formalized scalar recurrence from the reverse pass for all insertions. Both problems here use **contiguous** repeat and return factors. The [gapped pattern index](double-words/) uses different operations.

## Literature check for the 2014 problems

On 14 December 2026 we checked the cited versions and searched for follow-up results using arXiv, OpenAlex citation records and Zenodo. Search terms included the titles above, “genus ranges of chord diagrams”, “nesting index”, “double occurrence words”, “genus spectrum” and “assembly graphs”. The search located the planar obstruction above. We did not locate an earlier proof of the positive equal-frequency construction, of the two-value chord classification, of the failure of the minimum-length formula, of the polynomial nesting-index algorithm, of the insertion characterization or of both marked-edge criteria in the results examined. Searches can miss unpublished work, different terminology and unindexed papers. This is a record of the search, with no claim of priority.

## Exact distance for gapped pattern moves

- **Lukas Nabergall**, [*Patterns in Words Related to DNA Rearrangements*](https://digitalcommons.usf.edu/etd/6912/), University of South Florida, MA thesis (2017). The original problem is **Conjecture 2.2.9, p. 23**. The alphabet and reversal conventions are on p. 6. See Definitions 2.1.1, 2.1.7–2.1.8, 2.1.10 and 2.2.1–2.2.2 on pp. 8–11. The parity construction follows Lemma 2.2.6 on p. 13. The Python solver uses the insertion-first observation on pp. 23–24. The questions about general families, components, confluence and restrictions appear on p. 55.
- **Nataša Jonoska, Lukas Nabergall and Masahico Saito**, [*Patterns and Distances in Words Related to DNA Rearrangement*](https://doi.org/10.3233/FI-2017-1563), *Fundamenta Informaticae* 154 (2017), 225–238. The abstract reports computability for double occurrence words. Only the abstract and bibliographic record were available for this comparison. We use the thesis for the precise conjecture.
- **Anthony W. Lin and Rupak Majumdar**, [*Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility*](https://doi.org/10.46298/LMCS-17%284%3A4%292021), *Logical Methods in Computer Science* 17(4), article 4 (2021). [Section 3.1, Proposition 3.1](https://arxiv.org/pdf/2007.15478#page=5) reviews the classical Nielsen transformations and their finite-state argument for quadratic equations. The [Lean development](distance/formal.md) proves the rules with protected separators.
- **Volker Diekert, Claudio Gutiérrez and Christian Hagenah**, [*The existential theory of equations with rational constraints in free groups is PSPACE-complete*](https://doi.org/10.1016/j.ic.2005.04.002), *Information and Computation* 202 (2005), 105–140. [Preprint v1, §4, pp. 7–8](https://arxiv.org/pdf/cs/0103018v1#page=7), **Theorem 4** is the result for free monoids with involution. Allowing fixed constant letters is important for reversal.
- **Joel David Hamkins and Theodor Nenu**, [*Did Turing prove the undecidability of the halting problem?*](https://doi.org/10.1093/logcom/exaf075), *Journal of Logic and Computation* 36(1), exaf075 (2026). [Section 1](https://arxiv.org/pdf/2407.00680v3#page=2) gives the diagonal argument used in the undecidability proof.

The [manuscript](distance/proof.pdf) encodes consecutive move interfaces without auxiliary variables for the intermediate words. It derives the gcd and confluence criteria, the finite-family polynomial bound on the number of moves, and a unary infinite-family reduction. Searches of the OpenAlex citation records for the thesis and article and title and topic searches in arXiv, OpenAlex and Zenodo found no earlier solution to the unrestricted conjecture. These searches may miss relevant work. The 2017 conjecture is younger than the 2014 problems above.

## Central binomial coefficients

**Chan-Liang Chung**, [*On the greatest common divisor of central binomial coefficients with coprime lower and upper indices*](https://arxiv.org/abs/2612.11603v1), 7 December 2026.

| Source | Use |
| --- | --- |
| [pp. 1–4](https://arxiv.org/pdf/2612.11603v1#page=1) | Central interval, coprime indices, the borrow formulation of Kummer's theorem and the valuation identity in Lemma 3.1 |
| [pp. 8–9](https://arxiv.org/pdf/2612.11603v1#page=8) | Theorem 4.5 for other prime factors of $2^r+2$ |
| [p. 10](https://arxiv.org/pdf/2612.11603v1#page=10) | Conjecture 5.2, the target of the [Lean formalization](formal/) |
| [p. 11](https://arxiv.org/pdf/2612.11603v1#page=11) | Conjecture 5.3, ternary condition $k=c+9m$, prior computations and a question for even numbers. Chung already gives the example 42. |

The [first manuscript](binomial/proof.pdf) gives a counterexample, two infinite families and a density estimate. The [second](ternary/proof.pdf) uses Chung's digit condition for a power saving, finite certificates and a prime-parameter criterion. Conjecture 5.3 remains unresolved here in general.

- E. E. Kummer, [1852 paper](https://doi.org/10.1515/crll.1852.44.93), *J. Reine Angew. Math.* 44, 93–146. We use the modern borrow formulation as in Chung.
- D. J. Newman, [*Simple Analytic Proof of the Prime Number Theorem*](https://doi.org/10.1080/00029890.1980.11995126), *American Mathematical Monthly* 87 (1980), 693–696. The prime number theorem gives $n-P=o(n)$.
- Jitsuro Nagura, [*On the interval containing at least one prime number*](https://doi.org/10.3792/pja/1195570997), *Proc. Japan Acad.* 28 (1952), 177–181. The interval $(y,6y/5)$ contains a prime for $y\ge25$.

## Locally colored rooted forests

- **Eunmi Kim and Seonjeong Park**, [*Inequalities and asymptotics for locally colored rooted forests and forest-type Fano generalized Bott manifolds*](https://arxiv.org/abs/2612.15972v1), 10 December 2026. [Theorems 1.2–1.3, p. 2](https://arxiv.org/pdf/2612.15972v1#page=2) and surrounding remarks give two-color upper bounds, eventual log-convexity at fixed palette and small three-color cases. [Proposition 3.3 and §4, pp. 11–15](https://arxiv.org/pdf/2612.15972v1#page=11) give color groups, stability and generating functions. See [Conjecture 4.2, p. 16](https://arxiv.org/pdf/2612.15972v1#page=16).
- **Emile Bunel Horriere**, [*The Kim–Park inequalities for locally coloured rooted forests*](https://doi.org/10.5281/zenodo.25151000), version 1.0.1, 13 December 2026. **Theorem 1 already proves the uniform inequalities**, including sharper bounds on the ratio.
- **Yunhyung Cho, Eunjeong Lee, Mikiya Masuda and Seonjeong Park**, [*On the enumeration of Fano Bott manifolds*](https://arxiv.org/abs/2106.12788v1), 24 June 2021. [Question 4.5 and Table 1, pp. 7–8](https://arxiv.org/pdf/2106.12788v1#page=7) give the two-color question and first ten values. [Published chapter](https://doi.org/10.1007/978-3-031-57204-3_6) in *Toric Topology and Polyhedral Products* (2024), 107–119.
- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://doi.org/10.1017/CBO9780511801655), Cambridge University Press (2009). See the [authors' edition](https://ac.cs.princeton.edu/home/AC.pdf) for the multiset formula, Theorem I.1 on p. 27, and the contour methods in Chapter VI.

The [forest note](forest/proof.pdf) uses uniform analytic continuation, explicit contour errors and a finite cutoff to classify the thresholds by palette and the indices where ratios fall.

## Double partitions

- **William J. Keith**, [*Multisets of partitions, or, double partitions*](https://arxiv.org/abs/2612.09320v1), 6 December 2026. See pp. 1–2 for definitions, [Theorems 17–18 on p. 10](https://arxiv.org/pdf/2612.09320v1#page=10) for both generating functions and the treatment of the zeroth factor, and [p. 19](https://arxiv.org/pdf/2612.09320v1#page=19) for the reported crossing at 1126 and the question about further sign changes.
- G. H. Hardy and S. Ramanujan, [*Asymptotic Formulae in Combinatory Analysis*](https://doi.org/10.1112/plms/s2-17.1.75), *Proc. London Math. Soc.* (2) 17 (1918), 75–115. For the ordinary partition asymptotic used in the growth argument see also [Flajolet and Sedgewick](https://ac.cs.princeton.edu/home/AC.pdf), p. 578, Proposition VIII.6, equation (72).

The [double partition note](partitions/proof.pdf), pp. 1–4, analyzes the sign for both conventions concerning the empty partition. Pages 5–6 derive growth estimates. The [online proof](partitions/proof.en.md) covers the sign argument.

## Partitions into powers of an algebraic number

- **Vítězslav Kala and Mikuláš Zindulka**, [*Partitions into powers of an algebraic number*](https://arxiv.org/abs/2305.16688v2), v2, 30 January 2024. [Published article](https://doi.org/10.1007/s11139-024-00845-2) in *The Ramanujan Journal* 64 (2024), 537–551. Theorem 2 on p. 2 gives a known case attaining every positive count. [Pages 6–7](https://arxiv.org/pdf/2305.16688v2#page=6) compare coefficients using the minimal polynomial. On [p. 8](https://arxiv.org/pdf/2305.16688v2#page=8), Proposition 11 treats special inputs, Question 2 names $2+\sqrt2$ and Question 3 discusses negative conjugates and higher degrees.
- **Mikuláš Zindulka**, [*Counting representations in a rational base with unbounded digits*](https://arxiv.org/abs/2612.06707v1), 4 December 2026. Theorem 1.1, Lemma 5.1 and Proposition 5.6 give rewriting methods and sparsity bounds for rational bases. [Problem 4 on p. 10](https://arxiv.org/pdf/2612.06707v1#page=10) asks for a classification for quadratic integer bases.

The [algebraic-base note](quadratic/proof.pdf) treats positive conjugates below 1, negative conjugates, examples in every degree and the first missing count for the named base. Only powers of a fixed base are allowed as parts. The case of two conjugates above 2 is unclassified here.

## Pattern recurrence index

- **Tristan Cohen-Rider, Manda Riehl and Kaelin Wang Hu**, [*Pattern Recurrence Indices of Double Occurrence Words*](https://arxiv.org/abs/2612.00880v1), 1 December 2026. The [reproduction](double-words/proof.pdf) uses Lemma 3.2 and Theorem 3.3 on pp. 4–5 and compares with Table 1 on p. 8. See §6 for reverse insertions, [Conjecture 6.1, p. 15](https://arxiv.org/pdf/2612.00880v1#page=15), and §7 for larger indices.
- **Zixuan He**, [*Exact enumeration of double-occurrence words at fixed reduction index*](https://doi.org/10.5281/zenodo.24796019), 3 December 2026. **Theorems 1–3 already prove the formulas and polynomiality revisited here**, using the same information in tagged templates. Theorem 3 gives the polynomial for index three from $n=5$. Our forward-difference calculation starts at $n=8$.
- See [Nabergall](https://digitalcommons.usf.edu/etd/6912/), Definition 3.3.1, p. 36, for the earlier index and [Arredondo](https://arxiv.org/abs/1311.3543v1), pp. 3–6, for the different consecutive-block convention.
- Daniel A. Cruz, Margherita Maria Ferrari, Nataša Jonoska, Lukas Nabergall and Masahico Saito, [*Insertions Yielding Equivalent Double Occurrence Words*](https://doi.org/10.3233/FI-2020-1875), *Fundamenta Informaticae* 171, 113–132. [Preprint v3](https://arxiv.org/abs/1811.11739v3), Theorem 4.1, concerns equivalent insertions into a fixed word.

## Software, attribution and review

- A. Ignatiev, A. Morgado and J. Marques-Silva, [*PySAT*](https://doi.org/10.1007/978-3-319-94144-8_26), SAT 2018, pp. 428–437, and [CaDiCaL 1.9.5](https://github.com/arminbiere/cadical/releases/tag/rel-1.9.5) supported the search for the nesting-index witness. The proof and checks use the resulting word directly.
- Aaron Meurer et al., [*SymPy: symbolic computing in Python*](https://doi.org/10.7717/peerj-cs.103), *PeerJ Computer Science* 3 (2017), e103. SymPy 1.14.0 helped generate ternary candidate exponents. [GNU MP](https://gmplib.org/manual/) provides integer arithmetic for several C++ checks. No discovery tools are needed to rerun the checks.
- [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) and [mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) are pinned in [formal/](formal/). Its README gives the exact theorem statements and scope.

AI assisted with the derivations, writing, typesetting, programming and checks. Separate implementations can detect programming errors while sharing a mistaken mathematical premise. When citing these notes, identify the file and commit and cite the original sources for their questions, definitions, theorems and examples.
