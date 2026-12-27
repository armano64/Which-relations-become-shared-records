# Proof of Conjecture 4.4 for the two-copy binary symmetric channel game

[Download the Lean project](Two-copies-Lean.zip) · [Conjecture in the original paper](https://arxiv.org/pdf/2211.06456#page=12)

The formalization covers two separated players who must both recover an entire two-bit word. The independent crossover probability ranges from 0 through 1/2. Arman Ouveysi directed the research project. OpenAI Codex developed the proof, calculations and original Lean files. Anthropic Claude supplied the commuting-measurement formulation in Textbook.lean.

## Inspect the two statements

* [FiniteGame](lean/FiniteGame.lean) proves the exact optimum and attainment from finite tensor-product measurements and states. [Probability](lean/Probability.lean) spells out the channel, the score and the three-branch formula.
* [Textbook](lean/Textbook.lean), supplied with Claude's review, starts with Boolean pairs, the Born rule and a unit vector in a complex Hilbert space, allowing commuting effects without a dimension bound. It proves one deterministic map for both players suffices. The two formulations share the proof in [Measurements](lean/Measurements.lean). Both versions check how the game is encoded. They share the same mathematical argument.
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
