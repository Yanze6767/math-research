# Near-Langford sequences of arbitrary defect

**Project initiated by Yanze Liu** · 14 December 2026 · [Citation and license](../README.md#citation-and-license)

OpenAI Codex developed the construction, drafted the argument, wrote the programs and Lean proof, and ran the checks. The draft awaits independent review. [Contributions and AI use](../AUTHORSHIP.md)

[Seven-page proof](proof.pdf) · [LaTeX](proof.tex) · [Lean guide](formal.md) · [Constructor](construct.py) · [Check results](checks.txt) · [Sources](../SOURCES.md#near-langford-sequences)

[Gustav Nordh, *Perfect Skolem sets* (2005), p. 16](https://arxiv.org/pdf/math/0506155v1#page=16) asks when an interval of positive integers with one internal value missing can be the set of distances in a perfect matching of consecutive positions. The first integer $a$ is called the defect. The omitted value is $m$. There are no blank positions.

## Existence criterion

Let $1\le a\le m\le b$ and $a<b$. Put $D=\{a,a+1,\ldots,b\}\setminus\{m\}$ and $n=b-a$. The required word has length $2n$. Every $d\in D$ occurs exactly twice, at positions whose difference is $d$.

**A word exists exactly when the sum of the distances has the same parity as the number of pairs and is at most the square of that number.**

$$
S=\sum_{d\in D}d=\frac{(a+b)(n+1)}{2}-m,\qquad
S\equiv n\pmod 2,\qquad S\le n^2.
$$

[Nordh's question](https://arxiv.org/pdf/math/0506155v1#page=16) has $a<m<b$. His Theorem 28 handles $S=n^2$ in that setting. The sum tests here also cover both endpoint deletions. [Earlier results](../SOURCES.md#near-langford-sequences) include defect one, defect two and the ordinary Langford problem obtained by deleting an endpoint. The general conjecture for arbitrary distance sets [on p. 4](https://arxiv.org/pdf/math/0506155v1#page=4) is outside this result.

## Construct a word

Run these commands from the repository root with Python 3.8 or later. The arguments are the lower endpoint, the omitted distance and the upper endpoint, in that order.

```sh
python3 near-langford/construct.py 4 10 17
```

```text
Word 12 6 17 15 13 8 4 6 16 11 4 14 12 8 9 7 5 13 15 17 11 5 7 9 16 14
```

Here $n=13$ and $S=137$. The two copies of $17$ occupy positions 3 and 20. The three letters $17,15,13$ beginning at position 3 reappear in reverse order beginning at position 18.

```sh
python3 near-langford/construct.py 4 10 17 --at 20
python3 near-langford/construct.py 4 10 17 --blocks
python3 near-langford/construct.py 3 7 13
python3 near-langford/construct.py 4 6 12
```

The first command reads one position, numbered from one. The second prints the block widths and their starting positions. Both avoid allocating the entire word. The last two examples fail parity and the sum bound, respectively.

## Why a finite table is enough

Pairing two blocks of equal length in reverse order realizes distances in steps of two. A gap of $g$ positions between the blocks gives the smallest distance $g+1$. We use three lists of such progressions. Two lists skip over the missing distance on its parity class. The third covers the other parity class.

Each row of the [electronic appendix](../formal/MathResearch/Langford/) describes a tree of cases. At a leaf every width has the form $c+iu+jv+kw$ with nonnegative integer coefficients and free parameters $u,v,w$. Checking the coefficients proves the required identities for every parameter value. [Page 4](proof.pdf#page=4) gives the covering argument. [Page 5](proof.pdf#page=5) works out the family for the example above in [row 1211](../formal/MathResearch/Langford/Cases12.lean#L148-L157).

## PDF supplement

The [paper](proof.pdf) includes `near-langford-certificate.txt` as a plain-text attachment. It contains every tree used in the classification. Page 6 explains the format. Use the attachments panel in a PDF reader or run the following command from the repository root with Poppler installed.

```sh
pdfdetach -savefile near-langford-certificate.txt near-langford/proof.pdf
```

The [exporter](export_certificate.py) reads the thirteen Lean case files in [the electronic appendix](../formal/MathResearch/Langford/) and preserves the order and coefficients in each tree. Run `make check-near-langford-pdf` to extract the attachment into `build/` and compare it byte for byte with a fresh export. Run `make pdf-near-langford` to regenerate both the export and the paper. The original manuscript is under [CC BY 4.0](../LICENSES/CC-BY-4.0.txt) and the certificate is under [MIT](../LICENSES/MIT.txt).

## Reproduce the checks

```sh
make check-near-langford
make pdf-near-langford
cd formal
lake build MathResearch.Langford.Nordh
```

The first command uses only Make, the Python standard library and the checked-in files. The second uses XeLaTeX. The [Lean project](../formal/) pins the theorem prover and mathlib. See the [formal guide](formal.md) for the proof and the axiom report.

The [Python check](check.py) reads the same trees as the constructor. It verifies the gap identities independently of Lean's interval removal argument. It checks all 104 roots and 1,713 leaves and rejects a deliberate change to a growth coefficient at each leaf. It also checks two parameter triples per leaf and compares all letter queries with the expanded words there.

A separate matching search checks all 714 inputs with $1\le n\le9$, $1\le a\le2n+1$ and $a\le m\le a+n$. The construction tests extend through $n=80$, using $1\le a\le\lfloor(n+1)/2\rfloor+2$ for $n>9$. Across these 96,446 inputs, 43,520 full words are checked. The [recorded output](checks.txt) includes position queries at defect $10^{100}$.

The [literature notes](../SOURCES.md#near-langford-sequences) describe the search and its limits. No priority claim is made.
