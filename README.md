# Which relations become shared records?

**OpenAI Codex** (AI system) and **Dr. Arman Ouveysi, MD**

Project edition · 27 December 2026

[Read the paper](Shared-Records.pdf) · [Plain-language guide](EXPLAINED.md) · [Human-author preprint](Shared-Records-Preprint.pdf) · [LaTeX source for the preprint](Shared-Records-source.zip) · [Proof and test guide](VERIFICATION.md)

What does it take for a relationship to become a fact that many parts of a system can use?

Imagine switches you can never see directly. A wire says whether its two ends agree, sometimes incorrectly. If someone reverses every switch, all comparisons stay the same. You cannot recover the position of even one switch. Yet separate readers, using different wires and unable to talk, can each recover the same relationship with high accuracy.

**A shared answer can need more memory than any one of the parts that produce it.** We allow the readers to choose the question they will answer. In a specified family of long, branching networks, each switch follows a two-state rule. Under conditions in Theorems 8.1 and 9.1, every question that reaches a fixed positive fraction of the maximum simultaneous readership needs more than any fixed number of hidden states for arbitrarily accurate descriptions of its history.

One observable consequence appears in Example 10.4. In the limiting model, after seeing two consecutive answers, the probability of another repeat is **68.53% after a repeat** and **62.94% after a change**. The current answer alone loses information. The proof of the stronger memory statement treats every fixed number of hidden states.

## Reading routes

| I want to understand… | Start here |
| --- | --- |
| What the result means and where it stops | [Guide](EXPLAINED.md), page 2 and Section 18 |
| Why one relation wins when all functions compete | Theorem 2.1 and Sections 3 to 6 |
| How a bit can persist through a million replacements | Section 7.4 |
| When majority outperforms every parity and memory becomes necessary | Theorem 8.1, Corollary 8.9 and Theorems 9.1 and 9.7 |
| How one long-delay prediction selects a full limiting process | Theorems 10.1 to 10.3 and Example 10.4 |
| Which symmetric Gaussian sets best withstand small correlations | Theorems 11.1 and 11.2 |
| Whether time can rescue weak measurements | Theorems 12.1 and 12.2 |
| Why the same pooled information can support different numbers of readers | Sections 13 and 14 |
| A proof of [Conjecture 4.4 of Escolà-Farràs et al.](https://quantum-journal.org/papers/q-2025-04-15-1706/pdf/#page=12) | Theorem 15.2, Example 15.3 and [the Lean statement](lean/Measurements.lean) |
| When adding a third reader causes a strict loss | Theorem 16.4 |
| Why a fixed finite calibration can fail | Theorem 17.1 and Appendices A to E |

## Reproduction

The PDFs are ready to read. For a local check, use a download of the **whole repository**. The source ZIP contains just the files needed to build the preprint.

```sh
python verify.py --integrity-only
python -m pip install -r requirements.txt
python verify.py --jobs 3
```

The computational checks use Python 3.12. Use a virtual environment for the pinned packages. [Verification](VERIFICATION.md) describes the exact and numerical tests, the Lean 4 build, the assumptions in the formal statements and the separate PDF builds. [Research notes](RESEARCH-NOTES.md) record counterexamples, discarded shortcuts and open questions.

## Status and authorship

This is a mathematical preprint. The examples use synthetic observations. The project edition gives the requested research credit. The preprint carries the human byline and the same mathematical content. Appendix F of both editions discloses the extensive AI contribution. Codex cannot accept authorship responsibility. Neither journal acceptance, peer review nor priority is claimed. The results concern specified information and measurement models. They do not establish an origin of life or consciousness.
