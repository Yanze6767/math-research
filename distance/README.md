# Exact distance for gapped pattern moves

[9-page proof](proof.pdf) · [LaTeX](proof.tex) · [Lean guide](formal.md) · [Reference solver](solver.py) · [Checks](checks.txt) · [Sources](../SOURCES.md#exact-distance-for-gapped-pattern-moves) · [All notes](../README.md) · [Contributions and AI use](../AUTHORSHIP.md)

**Nabergall's Conjecture 2.2.9 has an affirmative answer in the model of the thesis.** The [Lean theorem](../formal/MathResearch/Distance/Distance.lean) specifies a total function computing the exact distance for arbitrary finite words. These are AI-assisted drafts awaiting independent review.

## One move

Insert or delete two equal, nonempty, contiguous blocks. The gap between the blocks may be any word, including the empty word.

$$
L X M X R \longleftrightarrow L M R,\qquad X\ne\varepsilon .
$$

There is no limit on how often a letter can occur. For example, `ab → bbab → ba` first inserts two copies of `b` and then removes the first and last letters. Distinct words of equal length cannot be one move apart, so the distance is two. A search confined to deletions from either endpoint would miss this path.

[Lukas Nabergall's thesis](https://digitalcommons.usf.edu/etd/6912/) states the conjecture on p. 23 (2017). Its Chapter 2 specifies the moves. The [related article](https://doi.org/10.3233/FI-2017-1563) reports a result for double occurrence words in its abstract.

## Why the algorithm terminates

1. A path exists exactly when each letter has the same parity of occurrence in both words. Insert $vv$ before $u$, then delete equal single letters in pairs from the suffix $vu$. This gives at most $1+(|u|+|v|)/2$ moves. When $v$ is empty, omit the insertion. This uses [Nabergall's Lemma 2.2.6](https://digitalcommons.usf.edu/etd/6912/).
2. For a budget $k$, fix an orientation for each move. Give move $i$ fresh variables and let $(U_i,V_i)$ be the two sides of its move, in the chosen order. Require $u=U_1$, $V_i=U_{i+1}$ and $V_k=v$. Allow $X_i$ to be empty for padding. Remove identity steps after solving.
3. **Every variable occurs exactly twice in the full system.** Each context appears on both sides of one move and the block variable appears twice on its longer side. This is a quadratic system of word equations.
4. Use the classical Nielsen transformations, as reviewed by [Lin and Majumdar, §3.1](https://arxiv.org/pdf/2007.15478#page=5). A substitution that expands $X$ to $YX$ adds at most two tokens and cancels two leading copies of $Y$. The same reasoning applies to a letter prefix. There are finitely many residual systems. The [proof on p. 2](proof.pdf#page=2) shows that some branch succeeds for every solution, even when intermediate words have unbounded length a priori.

The first feasible budget is the distance. A path can be recovered by following the substitutions backwards. The [formalization](formal.md) uses a protected separator to combine the system into one equation.

## Other patterns

For each pattern count the occurrences of each underlying variable, combining the forward and reversed forms. Write $g$ for the gcd of all positive counts across the family. Assume at least one nonempty pattern. All occurrences are separated by arbitrary gaps.

| Result | Scope |
| --- | --- |
| [Component criterion](proof.pdf#page=3) | Two words are connected exactly when their letter counts agree modulo $g$. This holds for infinite families too. For a finite alphabet of size $q$ there are exactly $g^q$ components. |
| [Confluence](proof.pdf#page=4) | On a nonempty alphabet, the property in Definition 2.1.10 is equivalent to the presence of a pattern of length $g$. A confluent family can have infinitely many components over a countably infinite alphabet. |
| [Finite families](proof.pdf#page=5) | Exact distance is computable in polynomial space for any explicit finite list, including reversed variables. The proof uses [Diekert, Gutiérrez and Hagenah, Theorem 4](https://arxiv.org/pdf/cs/0103018v1#page=8). |
| [Infinite family](proof.pdf#page=6) | A fixed decidable set of unary power patterns has a connected graph of diameter three. Distinguishing distances two and three on certain inputs would decide halting. |
| [Strict and literal variants](proof.pdf#page=7) | For the single repeat, all three restrictions are decidable. The literal case with gaps admits a [common subsequence formula](proof.pdf#page=8). |

The component and confluence results are also [proved in Lean](formal.md). The complexity statement, undecidability reduction and restricted variants have mathematical proofs in the manuscript.

## Run the solver

From the repository root with Python 3.8 or later, try

```sh
python3 distance/solver.py ab ba
python3 distance/solver.py abcabd cd
python3 distance/solver.py abc ab
python3 distance/solver.py aabbcc ""
make check-distance
```

The solver treats each Unicode code point as a letter. It searches for shortest paths for the gapped repeat alone and sets no cutoff on the length of an inserted block. The number of residual systems can grow very quickly. The breadth-first Python search stores parent pointers and can use much more memory than the space bound in Theorem 4.

The [tests](check.py) independently verify distances on all 496 unordered pairs of binary words through length four, checking returned paths in both directions. They also check the prime divisibility pattern in Theorem 5 for the first 64 indices. The undecidability conclusion relies on the proof, independently of finite checks.
