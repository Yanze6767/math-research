# Lean verification

[Near-Langford sequences](../near-langford/formal.md) · [Two prescribed vacancies](../two-holes/formal.md) · [Two missing distances](../two-defects/formal.md) · [Permutation X-rays](../xrays/formal.md) · [Skolem-type sequences](../skolem/formal.md) · [Genus ranges](../chord-genus/formal.md) · [Equal genus frequencies](../balanced/formal.md) · [Marked edges](../edges/formal.md) · [Arredondo's Conjecture 1](MathResearch/Minimum.lean) · [Insertion stability](../insertion/formal.md) · [Nabergall's Conjecture 2.2.9](../distance/formal.md) · [Chung's Conjecture 5.2](MathResearch/Counterexample.lean) · [Axiom report](MathResearch.lean) · [All notes](../README.md) · [Contributions and AI use](../AUTHORSHIP.md)

The project pins [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) and [mathlib 4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). With Elan installed, run the following from the repository root.

```sh
cd formal
lake build
lake env lean MathResearch.lean
```

The first build downloads the dependencies in `lake-manifest.json`. Compiling mathlib from source can take time. The final command explicitly prints the axiom dependencies of the named results.

## Near-Langford sequences

[Nordh (2005), p. 16](https://arxiv.org/pdf/math/0506155v1#page=16) · [Formal guide](../near-langford/formal.md) · [Proof](../near-langford/proof.pdf)

[`MathResearch.Langford.near_langford`](MathResearch/Langford/Nordh.lean) proves that the parity and total-distance tests suffice as well as being necessary for an interval with one internal distance removed. The theorem `sum_tests` includes endpoint omissions. [Plan](MathResearch/Langford/Plan.lean) verifies block pairings, [Branches](MathResearch/Langford/Branches.lean) proves that the case splits cover each family and [All](MathResearch/Langford/All.lean) assembles the residue classes. Build this topic with `lake build MathResearch.Langford.Nordh` from `formal/`.

## Two prescribed vacancies

[Reid and Shalaby, Conjecture 2 (2006), p. 930](https://www.m-hikari.com/imf-password/17-20-2006/shalabyIMF17-20-2006.pdf#page=22) · [Formal guide](../two-holes/formal.md) · [Proof](../two-holes/proof.pdf)

[`MathResearch.Hooks.small` and `obstruction`](MathResearch/Hooks/Small.lean) verify the classification through order six and the necessary conditions at every order. The unbounded [displacement lemma](MathResearch/Hooks/Swing.lean), [two-vacancy correction](MathResearch/Hooks/Relay.lean), [placement](MathResearch/Hooks/Placement.lean) and [assembly](MathResearch/Hooks/Assembly.lean) are formalized. Sufficiency above order six uses the [separate computer-assisted argument](../two-holes/). Build these modules with `lake build MathResearch.Hooks.Assembly MathResearch.Hooks.Small` from `formal/`.

## Two missing distances

[Nordh, Conjecture 9 (2005), p. 5](https://arxiv.org/pdf/math/0506155v1#page=5) · [Formal guide](../two-defects/formal.md) · [Proof](../two-defects/proof.pdf)

[`MathResearch.Near.conjecture_9`](MathResearch/Near/Nordh.lean) proves the exact condition for a word with lengths $1,\ldots,n$ except $a,b$. [Necessary](MathResearch/Near/Necessary.lean) gives parity and the total-distance bound. The [replacement lemma](MathResearch/Near/Skip.lean) and [coverage proof](MathResearch/Near/Coverage.lean) supply a word in every admissible case with $n\ge8$. [Small](MathResearch/Near/Small.lean) handles the remaining orders. Build this topic with `lake build MathResearch.Near.Nordh` from `formal/`.

## Permutation X-rays

[Bebeacua et al. (2005), end of §3](https://arxiv.org/pdf/math/0506334v1#page=5) · [Formal guide](../xrays/formal.md) · [Proof](../xrays/proof.pdf)

[`MathResearch.XRay.refutation` and `unbounded`](MathResearch/XRay/Unbounded.lean) prove that unique permutation X-rays can contain arbitrarily long runs of positive entries. [`unique_doubly`](MathResearch/XRay/Doubly.lean) extends the construction to uniqueness among doubly stochastic matrices. [`first_order` and `classification`](MathResearch/XRay/Classification.lean) prove minimality at order nine and exhibit the two counterexamples at this order. The finite proof uses `decide +kernel`. Build this topic with `lake build MathResearch.XRay.Classification` from `formal/`.

## Perfect Skolem-type sequences

[Nordh, Conjecture 13 (2005), p. 8](https://arxiv.org/pdf/math/0506155v1#page=8) · [Formal guide](../skolem/formal.md) · [Proof](../skolem/proof.pdf)

[`MathResearch.Skolem.conjecture_13`](MathResearch/Skolem/Nordh.lean) proves that the number of perfect Skolem-type sequences of order $n$ is one modulo four for all $n$. The [definition](MathResearch/Skolem/Words.lean) requires each used letter to appear exactly twice at its own distance. [`bucket_eq`](MathResearch/Skolem/Bijection.lean) proves the bijection to row assignments for every ordering of the length set.

The proof uses [paired Vandermonde columns](MathResearch/Skolem/Paired.lean), a [second determinant](MathResearch/Skolem/Odd.lean) and a [difference equation](MathResearch/Skolem/Wave.lean). The theorems `residue` and `refined_count` in [Nordh.lean](MathResearch/Skolem/Nordh.lean) give the complete rule by set and the exact number of sets with remainder two. Build just this proof with `lake build MathResearch.Skolem.Nordh` from `formal/`.

## Genus ranges of chord diagrams

[Burns, Jonoska and Saito, Conjectures 3.2–3.4](https://arxiv.org/pdf/1410.6148v1#page=5) · [Formal model](../chord-genus/formal.md) · [Geometric proof](../chord-genus/proof.pdf)

[`MathResearch.Chord.Diagram.conjecture_3_2`](MathResearch/Chord/Two.lean) proves the two-value range theorem for an arbitrary number of chords. The quantified choices allow both feet of each chord to be placed independently on the two sides. Genus is computed from the number of boundary components by Euler characteristic. The [model guide](../chord-genus/formal.md) explains the geometric interpretation.

[Boundary.lean](MathResearch/Chord/Boundary.lean) identifies the arcs joined by a boundary walk. [Circuit.lean](MathResearch/Chord/Circuit.lean) proves the Cohn–Lempel equality for this model by a bijection between colorings and a binary kernel with one free bit. [Separated.lean](MathResearch/Chord/Separated.lean) proves the separated-triple obstruction and [Mixed.lean](MathResearch/Chord/Mixed.lean) constructs the genus-one attachment. [Parity.lean](MathResearch/Chord/Parity.lean) proves even rank and the exact Euler identity $2g+b=n+2$. These proofs are independent of the C++ and Python enumeration in the manuscript.

All of the following declarations are in `MathResearch.Chord.Diagram`.

| Theorem | Statement |
| --- | --- |
| [`conjecture_3_2`](MathResearch/Chord/Two.lean) | The only two-value ranges are $\{0,1\}$ and $\{1,2\}$. |
| [`conjecture_3_3`](MathResearch/Chord/Tail.lean) | For $n\ge1$, $n\ne2$, the word of consecutive pairs realizes $\{0,1\}$ and every realization agrees with it up to rotation and relabeling. |
| [`conjecture_3_4`](MathResearch/Chord/Triangle.lean) | For $n\ge3$, $n\ne4$, the same existence and uniqueness hold for $\{1,2\}$ with `123123` followed by consecutive pairs. |
| [`no_small`](MathResearch/Chord/Families.lean) | No diagram on fewer than three chords realizes $\{1,2\}$. This explains the domain in the preceding line. |
| [`exceptional_two` and `exceptional_four`](MathResearch/Chord/Exceptions.lean) | Two classes for $\{0,1\}$ at order two and four for $\{1,2\}$ at order four. Distinct representatives remain inequivalent when reflection is allowed. |

The [formal model guide](../chord-genus/formal.md) relates the boundary rules to the geometric problem, describes the encoding of canonical words and explains the finite checks for the two small orders.

## Equal frequencies for consecutive genera

[Arredondo, Conjecture 2, p. 43](https://digitalcommons.usf.edu/etd/4979/) · [Formal model and theorem statements](../balanced/formal.md) · [Mathematical proof](../balanced/proof.pdf)

In `MathResearch.Rigid`, [`word_classification`](MathResearch/Rigid/Positions.lean) proves that there exists a double occurrence word on $n>0$ letters with the requested equal spectrum exactly when $m>0$ and $n\ge2m+1$. The two genera are $m$ and $m+1$. [`word_zero_case`](MathResearch/Rigid/Positions.lean) supplies both the premise and the impossibility of any balanced replacement at every $n\ge3$. The [original implication](MathResearch/Rigid/Arredondo.lean) is proved for positive $m$ and refuted when zero is included.

[`genus_exists_unique`](MathResearch/Rigid/Euler.lean) derives the exact Euler equation for all masks from boundary walks and a binary kernel. [`matched_chain`](MathResearch/Rigid/Pairing.lean) pairs all masks of a family at the smallest possible order. [`pad_count`](MathResearch/Rigid/Padding.lean) extends it to larger orders. [`no_half`](MathResearch/Rigid/Obstruction.lean) excludes a planar fraction of one half. The word `123123` has precisely [two planar and six genus-one masks](MathResearch/Rigid/Three.lean).

## Marked edges at extremal genera

[Arredondo, Question 2, p. 43](https://digitalcommons.usf.edu/etd/4979/) · [Formal model and theorem statements](../edges/formal.md) · [Mathematical proof](../edges/proof.pdf)

[`MathResearch.Rigid.Edge.word_criteria`](MathResearch/Edge/Question.lean) proves both decisions for every word. [`cut_handles`](MathResearch/Edge/AtEdge.lean) detects a single boundary by the loss of one unit of half-rank. [`Model.frequencies`](MathResearch/Edge/Profile.lean) counts the two boundary types using a weighted recurrence. [`clique_of_minimum`](MathResearch/Edge/Clique.lean) gives the structural implication in genus one under the hypotheses stated in the [guide](../edges/formal.md).

## Arredondo's minimum-length conjecture

[Ryan C. Arredondo, 2014 thesis, §3.3 and p. 42](https://digitalcommons.usf.edu/etd/4979/) · [Mathematical proof](../nesting/proof.pdf) · [Sources](../SOURCES.md)

In `MathResearch.Nesting`, a word of size $n$ is represented by distinct pairs of positions in $[0,2n)$. We number the letters A through T from 0 to 19. The [left and right endpoint lists](MathResearch/Witness.lean) encode `ABCDEFGHIJKLMNOPDCQIGRSTLKBAPOSFEQJHTRNM`. All bounds and distinctness conditions are checked in Lean.

| File | Role |
| --- | --- |
| [Nesting.lean](MathResearch/Nesting.lean) | The two rules, exact index, minimum size and `Conjecture1` using $k+\lfloor\sqrt{k-1}\rfloor$ distinct letters |
| [Blocks.lean](MathResearch/Blocks.lean) | `block_iff_literal` proves equivalence to contiguous equal or reversed halves. `round_iff_maximal` proves that the deleted union is precisely the union of maximal blocks. |
| [Schedule.lean](MathResearch/Schedule.lean) | Extracts round times and the cost identity from an arbitrary sequence of both operations |
| [SubsetCheck.lean](MathResearch/SubsetCheck.lean) | Proves a finite search sound for any target set on which the rejection rule cannot fire |
| [Witness.lean](MathResearch/Witness.lean) | Checks the endpoint data and a 17-step reduction, then certifies the two triple tests |
| [ThreeRounds.lean](MathResearch/ThreeRounds.lean) | Proves that the surviving six-letter sets need at least three rounds by exhibiting two strict time inequalities |
| [Arredondo.lean](MathResearch/Arredondo.lean) | Executes three finite checks with `decide +kernel` and proves `index_seventeen` and `refutation` |
| [Packing.lean](MathResearch/Packing.lean), [Layers.lean](MathResearch/Layers.lean), [Cut.lean](MathResearch/Cut.lean) | Lower bounds on size for arbitrary words, via a cut at the penultimate first occurrence and a monotone subsequence argument |
| [Restrictions.lean](MathResearch/Restrictions.lean) | Compresses positions, transports both reduction rules and proves that restricting a word cannot increase the number of steps saved |
| [EarlierWords.lean](MathResearch/EarlierWords.lean) | Checks the two smaller examples from Arredondo, pp. 42–43 |
| [Minimum.lean](MathResearch/Minimum.lean) | Combines the three witnesses and the universal lower bounds to prove `first_failure` |

The three checks bound the number of letters deleted in rounds by 4 for one round, 5 for two rounds and 6 without a round limit. If $b$ rounds remove $s$ letters, the total cost is $20-s+b$. Thus 16 steps are impossible. A 40-character word of index 17 contradicts the conjectured minimum of 42 characters.

**The complete minimum table through 17 is formalized.** The declaration `minimum_seventeen` proves that 20 distinct letters are necessary and sufficient. The joint theorem `first_failure` proves the conjectured formula for $1\le k<17$, the exact minimum at 17 and failure of the prediction there. The separate multiplicity question in the manuscript is outside that theorem.

## The nesting index under insertion

[Arredondo's algorithm question, p. 7](https://arxiv.org/pdf/1311.3543v1#page=7) · [Question 1, pp. 42–43](https://digitalcommons.usf.edu/etd/4979/) · [Proof](../insertion/proof.pdf) · [Lean guide](../insertion/formal.md)

In `MathResearch.Nesting.Word`, [`question_one`](MathResearch/Insertion/Stability.lean) proves the all-insertions criterion. [`stable_every_saving`](MathResearch/Insertion/Infinite.lean) gives arbitrarily large stable examples. [`stable_one_iff`](MathResearch/Insertion/Unit.lean) characterizes stable words of index one, and [`pairs_count`](MathResearch/Insertion/Count.lean) counts all preserving gap pairs for the adjacent-pair family.

[`Intervals.fast_correct`](MathResearch/Insertion/Fast.lean) proves that an array-backed recurrence computes the exact index of every double occurrence word. Run `make lean-index` from the repository root to reproduce the [six evaluations](RunIndex.lean). The [scope statement](../insertion/formal.md) identifies the results that have separate mathematical arguments.

## Exact distance for gapped patterns

[Nabergall's 2017 thesis, Conjecture 2.2.9, p. 23](https://digitalcommons.usf.edu/etd/6912/) · [Complete verification guide](../distance/formal.md) · [Mathematical proof](../distance/proof.pdf)

[`MathResearch.Distance.conjecture_2_2_9`](MathResearch/Distance/Distance.lean) proves the correctness of a total function on arbitrary words. A finite output is the exact minimum number of gapped repeat moves. The output `none` means there is no path. The proof develops the [quadratic equation algorithm](MathResearch/Distance/Search.lean) and verifies the [encoding of every move](MathResearch/Distance/Encode.lean).

For families of signed patterns, [`Pattern.components`](MathResearch/Distance/Components.lean) proves the gcd criterion for connectivity and [`Pattern.confluence_iff`](MathResearch/Distance/Confluence.lean) characterizes confluence in the thesis sense. The [component count](MathResearch/Distance/Cardinality.lean) is exact on every finite alphabet. The [single repeat](MathResearch/Distance/Repeat.lean) gives a confluent example with infinitely many components on an infinite alphabet.

## Chung's central gcd conjecture

[Formal proof](MathResearch/Counterexample.lean) · [Mathematical proof](../binomial/proof.pdf)

In the namespace `MathResearch.Chung`, the source statement is [C.-L. Chung, pp. 2–3 and Conjecture 5.2 on p. 10](https://arxiv.org/pdf/2612.11603v1#page=10).

- `IsLargest n p e` requires a prime $p$, a positive exponent $e$, and the maximum property of $p^e$ among all prime powers at most $n$.
- `G n u` is the finite gcd of $\binom nk$ with $n-u<k<u$ and $\gcd(k,n)=1$. The second argument is the prime power $u=p^e$.
- `refutation` proves `¬ Conjecture52`. It specializes the statement to $n=10460353935$, $p=10460353873$ and $e=1$.
- `numerical_gcd` proves $G(10460353935,10460353873)=328257011390784120765$. The five upper bounds use concrete indices. All other primes are covered by a single argument.

[Primes.lean](MathResearch/Primes.lean) uses mathlib's Lucas primality test. It excludes every larger prime power in the gap using 62 coprime factorizations checked in Lean. [Band.lean](MathResearch/Band.lean) uses `Nat.factorization_choose`, mathlib's version of Kummer's theorem. The formal proof detects a carry at position 1 and one at position 6 or 21, giving the factor 9 without expanding any central binomial coefficient.

The reported axiom lists are `[propext, Classical.choice, Quot.sound]`. There are no proof placeholders. The Python and C++ checks in other folders are independent of these proofs. The infinite families, density estimates and Conjecture 5.3 are outside this formalization.
