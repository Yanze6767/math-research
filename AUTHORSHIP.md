# Contributions and use of AI

[Research overview](README.md) · [Manuscript index](README.en.md) · [Sources and prior work](SOURCES.md)

This statement covers the 17 research drafts, programs and formal proofs in version 0.1.0, dated 14 December 2026.

## Who did what

**Yanze Liu initiated the project.** Liu set the research goals, asked for complete solutions to long-standing problems, and directed the work on attribution, verification and public release.

**OpenAI Codex generated substantial parts of the mathematics and the manuscripts.** Its work included locating candidate problems and prior results, developing proof strategies, deriving arguments, searching for constructions and counterexamples, drafting the text and preparing figures. Codex also wrote programs and Lean formalizations, ran checks and assembled the research materials.

**Model information.** OpenAI Codex running GPT-6 prepared this release disclosure and reran the verification suite. The earlier research files and commit messages do not identify the model version for each proof search, program or manuscript.

## How the near-Langford result was produced

1. **Problem and prior work.** Codex located Nordh's existence question and compiled the references. The [source notes](SOURCES.md#near-langford-sequences) identify known cases, including results cited through secondary sources.
2. **Construction.** Codex developed the reverse-block construction and wrote exploratory programs to search for layouts. Numerical heuristics guided the search. The proof uses only the resulting integer tables, which are in the [Lean sources](formal/MathResearch/Langford/) and embedded in the [seven-page manuscript](near-langford/proof.pdf).
3. **Verification.** Codex wrote the [Lean proof](formal/MathResearch/Langford/Nordh.lean) and a [Python checker](near-langford/check.py). Both use the same 104 classification trees. Python checks coefficient identities for all 1,713 terminal cases. Lean proves the formal equivalence for all parameters in its stated domain.
4. **Presentation.** Codex drafted the manuscript, prepared its diagram and worked examples, and documented [how to extract and check the tables](near-langford/#pdf-supplement). The [manuscript index](README.en.md) gives the different verification methods used in the other drafts.

## What has been checked

The drafts await independent peer review. This release does not document a line-by-line human review of the arguments or an independent human check of every citation. It makes no claim of priority.

- **Lean** checks the formal statements under the assumptions listed in the [formal project](formal/). A reader still needs to compare each statement and its definitions with the original question.
- **Programs** check the instances, identities or certificates described in each manuscript. Separate programs can share an incorrect assumption. For example, the [two-vacancy result](two-holes/formal.md) relies on a C++ verification step beyond the scope of its Lean proof.
- **Literature searches** have limits. [SOURCES.md](SOURCES.md) records prior solutions, cases where a source was consulted indirectly and limits of the searches. Earlier results remain attributable to their original authors.

## How to credit this work

Credit **Yanze Liu as project initiator**, identify the draft or program and version used, and include [https://github.com/Yanze6767/math-research](https://github.com/Yanze6767/math-research). The [citation metadata](CITATION.cff) identifies the project as the source of the software. The [BibTeX entries](CITATION.bib) distinguish the manuscript from the collection. Cite earlier work directly for the questions, methods and results you use.

The attribution describes Liu's role in this project. It makes no claim of independent human derivation or authorship of the proofs or code. Codex is identified as a tool. Anyone submitting a manuscript for publication must meet the venue's authorship and AI disclosure requirements and take responsibility for the submitted work. For guidance, see the [Committee on Publication Ethics position on authorship and AI tools](https://publicationethics.org/guidance/cope-position/authorship-and-ai-tools) and the London Mathematical Society’s [authorship criteria, §2.1.1](https://www.lms.ac.uk/publications/policies/ethicalpolicy) and [AI policy](https://www.lms.ac.uk/publications/policies/ai).

For reuse of the text, code and data, see the [license terms](LICENSE).
