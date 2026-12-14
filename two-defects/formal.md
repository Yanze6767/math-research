# Lean guide for Nordh's Conjecture 9

[Statement and construction](README.md) · [Proof](proof.pdf) · [Lean sources](../formal/MathResearch/Near/) · [Build instructions](../formal/README.md) · [Axiom report](../formal/MathResearch.lean)

## Exact statement

In [Nordh.lean](../formal/MathResearch/Near/Nordh.lean), `MathResearch.Near.conjecture_9` quantifies over all natural numbers $1\le a<b\le n$. The left side is

```lean
∃ w : Skolem.Word (n-2), Skolem.Perfect w ∧ Skolem.letters w = lengths n a b
```

The word uses the [same definition](../formal/MathResearch/Skolem/Words.lean) as [the count modulo four](../skolem/). The length set is the integer interval $[1,n]$ with $a,b$ deleted. The right side spells out equal parity for $n\equiv0,1\pmod4$ and opposite parity for $n\equiv2,3\pmod4$, together with exclusion of the four triples. The theorem `reid_shalaby` gives the parity equivalence for $n\ge7$.

## Proof map

| Step | Source and role |
| --- | --- |
| Pairing model | [Pack](../formal/MathResearch/Near/Pack.lean) represents a placement by an integer-valued function on positions. Each required length has two endpoints with that label, which prevents collisions across distinct lengths. |
| Nested pairs | [Strip](../formal/MathResearch/Near/Strip.lean) supplies the progression and insertion of an outer pair. [Skip](../formal/MathResearch/Near/Skip.lean) proves `replace_left`. [Recipe](../formal/MathResearch/Near/Recipe.lean) proves the reflected version and the two-rank construction. |
| Placement | [Frame](../formal/MathResearch/Near/Frame.lean) encodes sites as affine coordinates. [Close](../formal/MathResearch/Near/Close.lean) separates the closing links from the nested pairs. [Scheme](../formal/MathResearch/Near/Scheme.lean) assembles a complete placement from site and residue data. |
| Cases | [Rows](../formal/MathResearch/Near/Rows.lean) numbers the tags `123OEABC` from 1 to 8. [Rows1](../formal/MathResearch/Near/Rows1.lean), [Rows2](../formal/MathResearch/Near/Rows2.lean), [Rows3](../formal/MathResearch/Near/Rows3.lean) and [Rows4](../formal/MathResearch/Near/Rows4.lean) treat rows 01–26, 27–47, 48–74 and 75–90, respectively. |
| Exhaustion | [Coverage](../formal/MathResearch/Near/Coverage.lean) proves `large` for every $n\ge8$. [Small](../formal/MathResearch/Near/Small.lean) verifies all words below order eight, including the empty case. |
| From pairs to words | [Words](../formal/MathResearch/Near/Words.lean) counts $n-2$ distinct positive labels and turns the packing into a perfect word on $2n-4$ positions. Cardinality forces every position to be used exactly once. |
| Converse | [Necessary](../formal/MathResearch/Near/Necessary.lean) proves the parity test and the total-distance bound. [Nordh](../formal/MathResearch/Near/Nordh.lean) joins the two directions. |

Each `rowXY` theorem treats a whole category, with `X` and `Y` the two category numbers. For example `row45` covers the mixed central case `OE`. The finite predicate `Scheme.ready` checks disjoint available sites and which affine lengths are supplied. Its proofs use `decide +kernel`. The variable predicate `Scheme.valid` checks the actual omitted ranks and residues. The `omega` tactic handles linear integer arithmetic and remainders by fixed moduli. No computation by an external solver is needed for the proof.

## Build

```sh
cd formal
lake build MathResearch.Near.Nordh
lake build
lake env lean MathResearch.lean
```

The last command prints the dependencies of the named results. The main theorem uses `propext`, `Classical.choice` and `Quot.sound`. The proof has no dependence on the Python program, the order-89 reduction, the offline search for candidate rows, or any claim about the prior literature. The running-time analysis is mathematical.
