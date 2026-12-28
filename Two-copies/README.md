# No quantum advantage for two copies of the binary symmetric channel game

[Read the six-page preprint](Two-copies.pdf) · [LaTeX](Two-copies-source.zip) · [Lean project](Two-copies-Lean.zip)

**Arman Ouveysi** and **Iradj Ouveysi** · Preprint · 27 December 2026 · Not peer reviewed

This note develops Theorem 15.2 in the [original research manuscript](https://github.com/armano64/Which-relations-become-shared-records/tree/84579670b64d968618927de4a7478f80b924f174). The first page explains the relation to [Conjecture 4.4](https://arxiv.org/pdf/2211.06456#page=12). The last page discloses the participation of Codex and Claude. The [proof archive](https://github.com/armano64/Which-relations-become-shared-records/tree/3977734e58e8f8013447c23666580b459bea69b2/Two-copies) is pinned to the revision cited on page 6.

Two separated players each get a noisy copy of the same two-bit word. They win only when both recover the entire word. The paper proves that any strategy using entanglement can be matched or beaten by an ordinary deterministic rule. It does so for two repetitions and every crossover probability from 0 to 1/2. More repetitions are a separate problem.

## Inspect the two statements

* [FiniteGame](lean/FiniteGame.lean) proves the exact optimum and attainment from finite tensor-product measurements and states. [Probability](lean/Probability.lean) spells out the channel, the score and the three-branch formula.
* [Textbook](lean/Textbook.lean), supplied with Claude's review, starts with Boolean pairs, the Born rule and a unit vector in a complex Hilbert space, allowing commuting effects without a dimension bound. It proves one deterministic map for both players suffices. The two formulations share the proof in [Measurements](lean/Measurements.lean). The two versions test how the game is translated into Lean.
* [GameAudit](lean/GameAudit.lean) prints definitions, theorem signatures and axiom dependencies. The reference output is [expected.txt](lean/expected.txt). The example with a hidden crossover rate on page 5 is outside the formal theorem.

With elan and the pinned dependencies, run from the extracted Lean project or the lean folder.

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true GameAudit.lean > actual.txt
diff -u expected.txt actual.txt
~~~

The finite checks use Python 3.12 and SymPy 1.14.0. From this directory run the following.

~~~sh
python3 checks/simultaneous.py
python3 checks/examples.py
python3 checks/grid.py
~~~

The first two outputs together appear in [checks/expected.txt](checks/expected.txt). The [last output](checks/grid-expected.txt) checks every deterministic pair at each grid point with exact integer weights. The grid cannot prove the quantum upper bound.

To rebuild the PDF with the reference timestamp, use TeX Live 2023 with latexmk in the extracted LaTeX archive or this folder.

~~~sh
export SOURCE_DATE_EPOCH=1798372800 FORCE_SOURCE_DATE=1 TZ=UTC
latexmk -pdf -pdflatex='pdflatex -no-shell-escape %O %S' -halt-on-error -interaction=nonstopmode twocopies.tex
~~~
