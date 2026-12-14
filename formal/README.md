# Lean verification

[Genus ranges](MathResearch/Chord/Two.lean) · [Arredondo's Conjecture 1](MathResearch/Minimum.lean) · [Chung's Conjecture 5.2](MathResearch/Counterexample.lean) · [Axiom report](MathResearch.lean) · [All notes](../README.md)

The project pins [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) and [mathlib 4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). With Elan installed, run the following from the repository root.

```sh
cd formal
lake build
lake env lean MathResearch.lean
```

The first build downloads the dependencies in `lake-manifest.json`. Compiling mathlib from source can take time. The final command explicitly prints the axiom dependencies of the named results.

## Genus ranges of chord diagrams

[Burns, Jonoska and Saito, Conjecture 3.2](https://arxiv.org/pdf/1410.6148v1#page=5) · [Formal model](../chord-genus/formal.md) · [Geometric proof](../chord-genus/proof.pdf)

[`MathResearch.Chord.Diagram.conjecture_3_2`](MathResearch/Chord/Two.lean) proves the two-value range theorem for an arbitrary number of chords. The quantified choices allow both feet of each chord to be placed independently on the two sides. Genus is computed from the number of boundary components by Euler characteristic. The [model guide](../chord-genus/formal.md) explains the geometric interpretation.

[Boundary.lean](MathResearch/Chord/Boundary.lean) identifies the arcs joined by a boundary walk. [Circuit.lean](MathResearch/Chord/Circuit.lean) proves the Cohn–Lempel equality for this model by a bijection between colorings and a binary kernel with one free bit. [Separated.lean](MathResearch/Chord/Separated.lean) proves the separated-triple obstruction and [Mixed.lean](MathResearch/Chord/Mixed.lean) constructs the genus-one attachment. The proof is independent of the finite enumeration in the manuscript.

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

## Chung's central gcd conjecture

[Formal proof](MathResearch/Counterexample.lean) · [Mathematical proof](../binomial/proof.pdf)

In the namespace `MathResearch.Chung`, the source statement is [C.-L. Chung, pp. 2–3 and Conjecture 5.2 on p. 10](https://arxiv.org/pdf/2612.11603v1#page=10).

- `IsLargest n p e` requires a prime $p$, a positive exponent $e$, and the maximum property of $p^e$ among all prime powers at most $n$.
- `G n u` is the finite gcd of $\binom nk$ with $n-u<k<u$ and $\gcd(k,n)=1$. The second argument is the prime power $u=p^e$.
- `refutation` proves `¬ Conjecture52`. It specializes the statement to $n=10460353935$, $p=10460353873$ and $e=1$.
- `numerical_gcd` proves $G(10460353935,10460353873)=328257011390784120765$. The five upper bounds use concrete indices. All other primes are covered by a single argument.

[Primes.lean](MathResearch/Primes.lean) uses mathlib's Lucas primality test. It excludes every larger prime power in the gap using 62 coprime factorizations checked in Lean. [Band.lean](MathResearch/Band.lean) uses `Nat.factorization_choose`, mathlib's version of Kummer's theorem. The formal proof detects a carry at position 1 and one at position 6 or 21, giving the factor 9 without expanding any central binomial coefficient.

The reported axiom lists are `[propext, Classical.choice, Quot.sound]`. There are no proof placeholders. The Python and C++ checks in other folders are independent of these proofs. The infinite families, density estimates and Conjecture 5.3 are outside this formalization.
