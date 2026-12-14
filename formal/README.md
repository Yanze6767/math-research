# Lean verification

[Counterexample](MathResearch/Counterexample.lean) · [Definitions](MathResearch/Band.lean) · [Primality](MathResearch/Primes.lean) · [Mathematical proof](../binomial/proof.pdf) · [All notes](../README.md)

The project pins [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) and [mathlib 4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). With Elan installed, run the following from the repository root.

```sh
cd formal
lake build
lake env lean MathResearch.lean
```

The first build downloads the dependencies in `lake-manifest.json`. Compiling mathlib from source can take time. The final command explicitly prints the axiom dependencies of the named results.

## What is proved

In the namespace `MathResearch.Chung`, the source statement is [C.-L. Chung, pp. 2–3 and Conjecture 5.2 on p. 10](https://arxiv.org/pdf/2612.11603v1#page=10).

- `IsLargest n p e` requires a prime $p$, a positive exponent $e$, and the maximum property of $p^e$ among all prime powers at most $n$.
- `G n u` is the finite gcd of $\binom nk$ with $n-u<k<u$ and $\gcd(k,n)=1$. The second argument is the prime power $u=p^e$.
- `refutation` proves `¬ Conjecture52`. It specializes the statement to $n=10460353935$, $p=10460353873$ and $e=1$.
- `numerical_gcd` proves $G(10460353935,10460353873)=328257011390784120765$. The five upper bounds use concrete indices. All other primes are covered by a single argument.

[Primes.lean](MathResearch/Primes.lean) uses mathlib's Lucas primality test. It excludes every larger prime power in the gap using 62 coprime factorizations checked in Lean. [Band.lean](MathResearch/Band.lean) uses `Nat.factorization_choose`, mathlib's version of Kummer's theorem. The formal proof detects a carry at position 1 and one at position 6 or 21, giving the factor 9 without expanding any central binomial coefficient.

The two reported axiom lists are `[propext, Classical.choice, Quot.sound]`. There are no proof placeholders. The Python and C++ checks in other folders are independent of these proofs. The infinite families, density estimates and Conjecture 5.3 are outside this formalization.
