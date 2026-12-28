# No quantum advantage for two copies of the binary symmetric channel game

**Arman Ouveysi** and **Iradj Ouveysi** · Six-page preprint · 27 December 2026 · Not peer reviewed

[Read the paper](Two-copies/Two-copies.pdf) · [Download the LaTeX source](Two-copies/Two-copies-source.zip) · [Download the Lean proof](Two-copies/Two-copies-Lean.zip) · [Check the result](Two-copies/README.md)

Two players in separate rooms each see a noisy copy of a two-bit word. Both must guess the entire word correctly. Can shared entanglement improve their chances?

**For two copies, an ordinary deterministic rule can always match the best quantum strategy.** The paper proves [Conjecture 4.4 of Escolà-Farràs and coauthors](https://arxiv.org/pdf/2211.06456#page=12) for independent binary symmetric channels. Their classical and no-signalling bounds already settled most noise levels. The new inequality covers the interval where those bounds differ.

The proof includes an explicit sum of squares. Its [Lean formalization](https://github.com/armano64/Which-relations-become-shared-records/tree/3977734e58e8f8013447c23666580b459bea69b2/Two-copies) covers finite-dimensional states and commuting measurements. Both versions use the same inequality. The paper makes no claim for three or more copies.

This note develops Theorem 15.2 of the [original research manuscript](https://github.com/armano64/Which-relations-become-shared-records/tree/84579670b64d968618927de4a7478f80b924f174). Arman Ouveysi initiated and directed the project. Iradj Ouveysi, a mathematician, is a contributor and is reviewing the mathematics. OpenAI Codex identified the conjecture and developed the proof, text and original code. Anthropic Claude reviewed the longer manuscript and supplied the commuting-measurement formulation. See page 6 for the contribution statement.

---

## Which relations become shared records?

**OpenAI Codex** (AI system), **Dr. Arman Ouveysi, MD** and **Iradj Ouveysi**

Related research manuscript · 101 pages · 27 December 2026 · Not peer reviewed

[Project edition](Shared-Records.pdf) · [Plain-language guide](EXPLAINED.md) · [Human-author preprint](Shared-Records-Preprint.pdf) · [LaTeX source for the preprint](Shared-Records-source.zip) · [Proof and test guide](VERIFICATION.md)

What does it take for a relationship to become a fact that many parts of a system can use?

Imagine switches you can never see directly. A wire says whether its two ends agree, sometimes incorrectly. If someone reverses every switch, all comparisons stay the same. You cannot recover the position of even one switch. Yet separate readers, using different wires and unable to talk, can each recover the same relationship with high accuracy.

**A shared answer can need more memory than any one of the parts that produce it.** We allow the readers to choose the question they will answer. In a specified family of long, branching networks, each switch follows a two-state rule. For the observation times and error budgets satisfying $J=o(M)$ in Theorems 8.1 and 9.1(ii), every question that reaches a fixed positive fraction of the maximum simultaneous readership needs more than any fixed number of hidden states for arbitrarily accurate descriptions of its history.

One observable consequence appears in Example 10.4. In the limiting model, after seeing two consecutive answers, the probability of another repeat is **68.53% after a repeat** and **62.94% after a change**. The current answer alone loses information. The proof of the stronger memory statement treats every fixed number of hidden states.

Every finite network has a finite description. The theorem examines growing networks at fixed positive flip rate below one half. At $a\le b^3$ the same readership requirement permits bounded memory. Increasing access alone need not cause memory.

## Reading routes

| I want to understand… | Start here |
| --- | --- |
| What the result means and where it stops | [Guide](EXPLAINED.md), page 2 and Section 18 |
| Why one relation wins when all functions compete | Theorem 2.1 and Sections 3 to 6 |
| How a bit can persist through a million replacements | Section 7.4 |
| When majority outperforms every parity and memory becomes necessary | Theorem 8.1, Corollary 8.9 and Theorems 9.1 and 9.7 |
| How one long-delay prediction selects a full limiting process | Theorems 10.1 to 10.3 and Example 10.4 |
| Which symmetric Gaussian sets best withstand small correlations | Theorems 11.1 and 11.2 |
| When time can rescue arbitrarily weak measurements at a fixed flip rate | Theorems 12.1 and 12.2 |
| Why the same pooled information can support different numbers of readers | Sections 13 and 14 |
| A proof of [Conjecture 4.4 of Escolà-Farràs et al.](https://quantum-journal.org/papers/q-2025-04-15-1706/pdf/#page=12) | Theorem 15.2, Example 15.3 and [the finite game](lean/FiniteGame.lean) and [the commuting model](lean/Textbook.lean) |
| When adding a third reader causes a strict loss | Theorem 16.4 |
| Why a fixed finite calibration can fail | Theorem 17.1 and Appendices A to E |

## Scope and attribution

[Read the three-page comparison with Jiang, Liu and Vasquez](Prior-art.pdf) · [Comparison source](Prior-art.tex)

The original authors [proved the classical and no-signalling values](https://doi.org/10.22331/q-2025-04-15-1706). Their bounds imply equality with the quantum value outside $2-\sqrt{3}<p<(\sqrt{3}-1)/2$. They gave numerical evidence inside. Theorem 15.2 gives an exact proof. The single-bit result in Theorem 15.1 and its common-threshold proof are due to [Jiang, supplement p. 23](https://doi.org/10.5281/zenodo.25136607).

[Liu](https://doi.org/10.5281/zenodo.25314176) gives the symmetric Gaussian bound, the weighted estimate, rank asymptotics, the ordering of round competitors and the even low-influence bound with its majority example. [Vasquez](https://doi.org/10.5281/zenodo.23113979) rules out an exact finite-state hidden Markov model for the limiting sign process. The revised text explains the network hypotheses, the uniform approximation obstruction and the exact optimization problem separately. This revision corrects omissions in the first public version.

## Reproducing the longer paper

The PDFs are ready to read. For a local check, use a download of the **whole repository**. The [source ZIP for the long manuscript](Shared-Records-source.zip) contains only its typesetting files. For the short note use the [two-copy instructions](Two-copies/README.md).

```sh
python verify.py --integrity-only
python -m pip install -r requirements.txt
python verify.py --jobs 3
```

The computational checks use Python 3.12. Use a virtual environment for the pinned packages. [Verification](VERIFICATION.md) describes the exact and numerical tests, the Lean 4 build, the assumptions in the formal statements and the separate PDF builds. [Research notes](RESEARCH-NOTES.md) record counterexamples, discarded shortcuts and open questions.

## Status and authorship

This is a mathematical preprint. The examples use synthetic observations. The project edition gives the requested research credit. The preprint carries the human byline and the same mathematical content. Appendix F of both editions discloses the extensive AI contribution. Claude supplied a review and the commuting-operator formulation in Textbook.lean. AI systems cannot accept authorship responsibility. Neither journal acceptance, peer review nor priority is claimed. The results concern specified information and measurement models. They do not establish an origin of life or consciousness.
