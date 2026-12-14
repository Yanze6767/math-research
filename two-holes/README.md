# Two prescribed vacancies in a near-Skolem sequence

[12-page proof](proof.pdf) · [Source](proof.tex) · [Lean scope](formal.md) · [Reproducible counts](checks.txt) · [Citations](../SOURCES.md#two-prescribed-vacancies-and-one-missing-distance) · [Contributions and AI use](../AUTHORSHIP.md)

Given $1\le m\le n$ and $1\le p<q\le 2n$, leave positions $p,q$ empty. Can each remaining distance $d\in[1,n]\setminus\{m\}$ occur once in a matching of the other positions?

**At every order $n\ge7$ the answer is yes exactly when $m+p+q\equiv\lfloor n/2\rfloor\pmod2$.** The table below completes the classification. This answers the corrected version of [Reid and Shalaby, Conjecture 2 (2006), p. 930](https://www.m-hikari.com/imf-password/17-20-2006/shalabyIMF17-20-2006.pdf#page=22). [Reid's 2005 thesis](https://hdl.handle.net/20.500.14783/1948) gives the definition, necessary conditions and question on pp. 14 and 52–54.

The printed conjecture overlooks small counterexamples. Two were already known from the extended Rosa case $m=n$ through Linek and Shalaby, as reported in Reid's Theorem 2.4. The [literature notes](../SOURCES.md#two-prescribed-vacancies-and-one-missing-distance) distinguish those results from the all-orders argument here. This is an AI-assisted research draft awaiting independent review.

## Exceptions

After testing parity, exclude the following triples $(m,p,q)$ and their reversals $(m,2n+1-q,2n+1-p)$. There are 19 representatives and 27 distinct exceptions.

| Order | Representatives |
| --- | --- |
| 2 | (2,2,3) |
| 3 | (2,1,4), (1,2,4), (2,2,5), (2,3,4) |
| 4 | (2,1,5), (2,2,6), (1,2,7), (1,3,4), (3,3,4), (1,3,6), (1,4,5) |
| 5 | (1,4,5), (1,4,7), (1,5,6), (5,5,6) |
| 6 | (1,5,7), (2,6,7), (4,6,7) |

At order one the only word is `0 0`.

## Try a word

Run the commands in the repository root. The arguments are `n m p q`, with **one-based** positions. Zero denotes a blank.

```sh
make build/holes-construct
./build/holes-construct 6 1 5 7
./build/holes-construct 7 1 5 7
```

```text
No solution
Word: 3 7 5 3 0 6 0 5 7 4 2 6 2 4
```

For an example using the unbounded construction, try `./build/holes-construct 119 1 24 60`. The [printer](construct.cpp) checks the entire word before writing it. It takes inputs up to ten million for memory and arithmetic limits. The mathematical result has no size limit. Search failures and invalid inputs exit with an error.

## What the computer proves

The large-order proof has two parts. The [mathematical lemmas](proof.pdf#page=4) move an arbitrary vacancy along a progression, handle two interacting vacancies, and omit an assigned distance. A **finite symbolic check** shows that these operations and a bounded number of additional pairs suffice everywhere. For example, [page 8](proof.pdf#page=8) gives all 14 closing pairs for an infinite family.

| Step | How to review it |
| --- | --- |
| Orders 1 to 6 | [Lean](../formal/MathResearch/Hooks/Small.lean) proves the exception list by exhaustive recursion. |
| Orders 7 to 99 | [Direct enumeration](small.hpp) checks a word for each of 24,337,903 parity-admissible inputs. It checks endpoints independently of the search. |
| Orders 100 and above | [Partition](cases.hpp) and [symbolic verifier](audit.hpp) check all 6,888,000 root classes and 9,273,459 leaves after subdivision. |
| Construction | [Rank operations](expand.hpp) generate the actual words. [Word validation](word.hpp) checks both multiplicities and distances on concrete instances. These tests supplement the symbolic argument. |

The [Lean files](formal.md) establish several all-orders lemmas. The large finite cover is verified in C++. Readers of the proof can ignore the search heuristics.

## Reproduce the check

Requirements are GNU Make, a C++17 compiler supporting 128-bit unsigned integers and GCC-compatible bit operations, and Python 3.8+ with the standard `lzma` module. Run from the repository root. The check needs no network connection.

```sh
make -j2 check-two-holes
```

This command rebuilds both sides of the certificate pipeline and compares all counts with [checks.txt](checks.txt). The default run reads [optional search hints](hints.xz). A hint selects a candidate layout and a search branch, or requests the next search pass. The generator still constructs all remaining pairs. The verifier receives only the resulting certificates and recomputes all classes and inequalities. The test suite also rejects corrupted or incomplete streams.

To search from scratch without reading any hints, run the longer target below. It writes a local archive to `build/hints.xz`. The check never overwrites the source archive.

```sh
make -j2 check-two-holes-fresh
```

To inspect one small table, take slab 0 and label index 0, corresponding to $H=50+24j$, $n=2H$ and $m=1$.

```sh
make build/holes-produce build/holes-verify
./build/holes-produce 0 0 > build/example.cert
./build/holes-verify 0 0 < build/example.cert
```

The first argument ranges from 0 to 47. Slab $s$ has $H_0=50+\lfloor s/2\rfloor$ and $e=s\bmod2$. The second argument may be omitted to test all 41 label choices in a slab. Indices 0–11 give $m=1,\ldots,12$, indices 12–35 give the 24 residues of the middle interval, and indices 36–40 give $n-4,\ldots,n$. The order in the proof and both executables agrees.

## Certificate stream

[produce.cpp](produce.cpp) and [verify.cpp](verify.cpp) are separate programs. The producer uses a bounded exact-cover search with [Knuth's dancing links](https://arxiv.org/abs/cs/0011047v1). No negative search result is evidence for the theorem.

Each table starts with the slab and label indices. Root cases follow in lexicographic order of the two position indices. Each node begins with an integer.

- `-1` requires a subtree for **every** child computed by the verifier.
- `0` defines a new rule. [certificate.hpp](certificate.hpp) lists its fields in order.
- A positive integer refers to an earlier rule in the same table, numbered from one. Reuse entails rechecking it for the new input class.

A rule specifies the two strips, the operations on each arm, the missing distance and optional bridge cuts, and the list of closing pairs. Positions inside the checker are zero-based. Each remaining coordinate is a line $aH+b$ encoded by $aC+b$ for $C=H_0+50Q$. The verifier decodes lines and checks their coefficients, congruences and bounds on the entire progression. A passing numerical sample cannot establish these conditions. The [proof, pp. 9–11](proof.pdf#page=9), explains all tests.

The hint archive expands to sections headed `Slab i`, with one decimal integer per call of `attempt` in [search.hpp](search.hpp). Zero skips an unsuccessful call. A positive integer is $64(4(100r+c)+v)+s$ for the layout index across passes $r$, stride pair index $c$, offset choice $v$, and remaining search counter $s$. Neither these numbers nor the search algorithm enter the proof checker.
