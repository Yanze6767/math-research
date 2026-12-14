# Contributions and use of AI

[Research overview](README.md) · [Manuscript index](README.en.md) · [Sources and prior work](SOURCES.md)

This statement covers the 17 research drafts, programs and formal proofs in version 0.1.0, dated 14 December 2026.

## Who did what

**Yanze Liu initiated the project.** Liu set the research goals, asked for complete solutions to long-standing problems, and directed the work on attribution, verification and public release.

**OpenAI Codex generated substantial parts of the mathematics and the manuscripts.** Its work included locating candidate problems and prior results, developing proof strategies, deriving arguments, searching for constructions and counterexamples, drafting the text and preparing figures. Codex also wrote programs and Lean formalizations, ran checks and assembled the research materials.

For example, in the [near-Langford draft](near-langford/), Codex developed the block construction, wrote search programs to find the case layouts, produced the [Lean proof](formal/MathResearch/Langford/Nordh.lean) and [Python checks](near-langford/check.py), and wrote the [manuscript](near-langford/proof.pdf). The [source notes](SOURCES.md#near-langford-sequences) identify Nordh's question, the known cases, and the software used in the search.

## What has been checked

The drafts await independent peer review. This release does not document a line-by-line human review of the arguments or an independent human check of every citation. It makes no claim of priority.

- **Lean** checks the formal statements under the assumptions listed in the [formal project](formal/). A reader still needs to compare each statement and its definitions with the original question.
- **Programs** check the instances, identities or certificates described in each manuscript. Separate programs can share an incorrect assumption. For example, the [two-vacancy result](two-holes/formal.md) relies on a C++ verification step beyond the scope of its Lean proof.
- **Literature searches** have limits. [SOURCES.md](SOURCES.md) records prior solutions, cases where a source was consulted indirectly and limits of the searches. Earlier results remain attributable to their original authors.

## How to credit this work

Credit **Yanze Liu as project initiator**, identify the draft or program and version used, and include [https://github.com/Yanze6767/math-research](https://github.com/Yanze6767/math-research). The [citation metadata](CITATION.cff) identifies the project as the source of the software. The [BibTeX entries](CITATION.bib) distinguish the manuscript from the collection. Cite earlier work directly for the questions, methods and results you use.

The attribution describes Liu's role in this project. It makes no claim of independent human derivation or authorship of the proofs or code. Codex is identified as a tool. Anyone submitting a manuscript for publication must meet the venue's authorship and AI disclosure requirements and take responsibility for the submitted work. See the Committee on Publication Ethics position on [authorship and AI tools](https://publicationethics.org/guidance/cope-position/authorship-and-ai-tools).

For reuse of the text, code and data, see the [license terms](LICENSE).
