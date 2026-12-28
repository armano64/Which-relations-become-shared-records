# Checking the paper

[Project edition](Shared-Records.pdf) · [Human-author preprint](Shared-Records-Preprint.pdf) · [Main source](paper/records.tex) · [Formal statements](lean/Audit.lean)

The general results are proved in the manuscript. Lean checks selected theorems. Python exercises exact finite instances, a certified numerical example, simulated observations and numerical attempts to falsify some formulas. These checks have different scopes.

## Fastest way to check a claim

| Claim | Read | Run or inspect |
| --- | --- | --- |
| Three-observation memory test | [Example 10.4](paper/cubeprocess.tex) | `python verify.py --only history_check` |
| Lower bound on the number of memory states | [Theorem 9.1](paper/memory.tex), [sensitivity proof](paper/law.tex), [matrix argument](paper/rank.tex) | [Hankel.lean](lean/Hankel.lean) and `python verify.py --only majority_memory` |
| Optimality with commuting measurements | [Theorem 15.2](paper/simultaneous.tex) | [FiniteGame.lean](lean/FiniteGame.lean), [Textbook.lean](lean/Textbook.lean) and `python verify.py --only simultaneous` |
| Emergence of the most predictive answer | [Theorems 10.1 and 10.2](paper/predict.tex), [Gaussian argument](paper/gaussian.tex) | `python verify.py --only prediction interpolation critical_rank` |
| One versus two or three snapshots | [Proposition 8.3](paper/local.tex) | [Turnover.lean](lean/Turnover.lean) and `python verify.py --only turnover turnover_run` |
| Explicit matching statistics on opposite sides of a transition | [Section 17.1](paper/diagnosis.tex) | `python verify.py --only bounds_pair` |

Run the commands below from a complete download of the repository. The [source-only ZIP](Shared-Records-source.zip) is for typesetting.

## File integrity

```sh
python verify.py --integrity-only
```

The [manifest](SHA256SUMS) covers every distributed file except itself. This check requires only the Python standard library. It detects changed files relative to this copy of the manifest. For provenance, retain the Git commit identifier. Use `--skip-integrity` only for a deliberately modified tree.

## Computational checks

The reference environment is Linux x86-64 with Python 3.12.14, NumPy 2.3.5, SciPy 1.17.0, SymPy 1.14.0 and mpmath 1.3.0.

```sh
python -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python verify.py --jobs 3
```

The default single worker uses less memory. Run without Python optimization so that assertions execute. The runner invokes each script under [tests](tests) and compares its output with [results](results). It checks integer and string fields exactly. For displayed floating-point values it permits an absolute difference of $2\times10^{-9}$ or a relative difference of $3\times10^{-7}$. The scripts also enforce their own mathematical assertions before reporting. A numerical tolerance on a displayed value does not relax an exact inequality in a script.

- **Exact finite checks.** `records`, `turnover`, `majority_memory`, `time_bonds`, `history_check`, `twins`, `probe` and `contexts` use rational or integer calculations for the corresponding finite identities. Some also include numerical comparisons. `simultaneous` expands the full matrix certificate symbolically. It checks every pair of deterministic response maps at error probability $2/7$. `interpolation` checks a Gaussian identity with polynomial tests by direct pairings and checks the regularization algebra.
- **An interval certificate.** `bounds_pair` uses integer comparisons and outward rounding around the explicit phase example in Section 17.1. The proof for arbitrary fixed finite lists of tests is in Appendices A to E.
- **Numerical tests.** `selection` and `group_loads` solve finite allocation programs. `prediction` combines exact finite tests with numerical integral comparisons. `critical_rank` checks the expansion symbolically, locates crossings numerically and tries perturbed competitors. Small-correlation statements have no claimed numerical endpoint.
- **Simulation.** `turnover_run` builds the height-13 network one strip at a time, using 67,108,864 links per snapshot and 32 readers. It generates two- and three-snapshot experiments with seed 1013, then changes the terminal history while preserving all other random inputs. Extra integer seeds can be passed directly to `python tests/turnover_run.py`. The tiny error probabilities in Proposition 8.3 are analytic bounds. A finite run at this scale cannot measure them.

## Formal proofs

The [toolchain](lean/lean-toolchain) selects Lean 4.24.0. The [Lake manifest](lean/lake-manifest.json) pins mathlib and its dependencies. On a machine with Lean managed by elan, use

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
cd ..
```

The cache step retrieves compiled mathlib dependencies. The release check used locally cached dependencies at the pinned revisions. [Audit.lean](lean/Audit.lean) is the default build target. It asks Lean to print the axioms of each listed statement. The [reference output](results/lean-axioms.txt) contains only `propext`, `Classical.choice` and `Quot.sound` or subsets of those. The project sets warnings to errors.

| Files | What the formal statements establish | Inputs supplied by the paper |
| --- | --- | --- |
| [Threshold](lean/Threshold.lean) | Finite binary common-threshold comparison | Interpretation as local response probabilities |
| [Records](lean/Records.lean) | Finite symmetric erasure comparison and the million-use numerical inequality | Passage to general laws and the full network asymptotics |
| [Turnover](lean/Turnover.lean) | Finite inequalities used for the snapshot separation | Derivation of the recursions and the decoding construction |
| [Hankel](lean/Hankel.lean) | A positive error floor against smaller matrix factorizations for a moment sum with separated, positively weighted nodes | Network estimates producing the spectral hypotheses and the translation from memory to matrix rank |
| [Four](lean/Four.lean), [CertTwo](lean/CertTwo.lean), [TwoBit](lean/TwoBit.lean), [BSC](lean/BSC.lean), [Measurements](lean/Measurements.lean) | Exact optimal probability and a deterministic classical optimizer for two copies of the binary symmetric channel, given commuting families of self-adjoint measurement roots and a unit state vector | Passage from each game to this intermediate result is checked below |
| [Probability](lean/Probability.lean) and [FiniteGame](lean/FiniteGame.lean) | Uniform two-bit secret, independent bit errors, complex density matrices and local effects in arbitrary finite dimensions, exact value and attainment | Models beyond the finite tensor product |
| [Textbook](lean/Textbook.lean) | With commuting positive effects and a unit vector on a complex Hilbert space, a single deterministic map for both players dominates every such strategy at that error probability | This formulation uses the same measurement theorem. It gives a dominance statement without restating the closed formula. |

In `Measurements.lean`, an answer index $i$ on question $u$ is relative. The actual output is $u\oplus i$. The function `success` sums over the uniform hidden string and the two independently corrupted questions. The theorem `Emergence.TwoBit.optimal_measurement` uses the odds $t=p/(1-p)$ in the interval $[0,1]$. The channel is symmetric under complementing the input questions when $p>1/2$.

The selection, local turnover, Gaussian extremal and general calibration arguments remain mathematical proofs in the text. Lean has not verified the entire paper.

## Typesetting

Both editions use the same included files. [project.tex](paper/project.tex) supplies the project byline and edition label, then loads [records.tex](paper/records.tex). A full TeX Live installation with latexmk, Latin Modern, TikZ, microtype, cleveref and the listed packages suffices. The build uses pdfLaTeX and needs no shell escape. All drawings and the bibliography are in the source tree.

```sh
make paper
```

The recompiled copies are written under `build/`, leaving the distributed files alone. For the source-only archive, extract it in an empty directory, then run

```sh
export SOURCE_DATE_EPOCH=1798372800 FORCE_SOURCE_DATE=1 TZ=UTC
latexmk -pdf -pdflatex='pdflatex -no-shell-escape %O %S' -halt-on-error -interaction=nonstopmode records.tex
```

The archive has one entry point, `records.tex`, and produces `records.pdf` with the human byline. The PDFs were rebuilt with TeX Live 2023 on 28 December 2026, when the author line was changed. The two build routes produced byte-identical preprints with that installation on Linux. Other TeX versions may typeset or encode the same material differently.
