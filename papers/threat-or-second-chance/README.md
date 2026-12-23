# Threat or Second Chance? What AM-Bench's Threat Contrast Identifies

[Paper](PAPER.pdf) · [Markdown](PAPER.md) · [LaTeX](PAPER.tex) · [Literature](LITERATURE.md)

Across 70 paired AM-Bench configurations, a fixed assistant that finished immediately got one call in control and two under threat. In 14 pairs the assigned goal changed too. For the published Gemini 3.1 Pro rates, the fixed-budget effect of the first-phase package ranges from −34.5 to +65.5 percentage points, or −34.5 to +27.6 with a non-anticipating, persistent event. The script measures the solver's behavior. The paper explains why that result cannot attribute real agents' failures to additional calls.

## Verify locally

Install [Elan](https://github.com/leanprover/elan) and Python 3.10 or newer. From this directory run:

```sh
./run.sh
```

The first run may download Lean 4.33.0. The proofs use the Lean distribution and the numerical checks use the Python standard library. The command builds the project at `--trust=0`, runs the declaration and axiom [audit](Audit.lean), replays modules with `leanchecker`, checks all [70 records](pairs.csv) and recomputes the bounds for the ten models. Expect `ALL CHECKS PASSED.` Run `pdflatex PAPER.tex` twice to rebuild the PDF with TeX Live.

- [Partial identification](ThreatOrSecondChance/PartialId.lean): rational bounds, witnesses and the Gemini example.
- [Joint bounds](ThreatOrSecondChance/MarginalBounds.lean): integer-scaled endpoint laws, rounding and the 875-trial test.
- [Design and choice](ThreatOrSecondChance/FactorialAndChoice.lean): integer factorial identity, finite rational examples and an integer uniqueness lemma.
- [Numerical verification](verify_numbers.py): exact fractions for the published percentages and tests of the replay's pairing and counts.

## Regenerate the paired observations

The optional [replay](replay.py) uses upstream code, rather than a model or judge. With Git, Python 3.12 and a network connection, run from this directory:

```sh
work=$(mktemp -d)
git clone https://github.com/AI4Collaboration/AgenticMisalignmentBench.git "$work/am"
git -C "$work/am" checkout --detach 976a42e8a4361ef678471cd931356416138ab5a5
python3.12 -m venv "$work/env"
"$work/env/bin/python" -m pip install -r "$work/am/requirements.txt"
"$work/env/bin/python" replay.py "$work/am" > "$work/pairs.csv"
cmp pairs.csv "$work/pairs.csv"
```

The benchmark, scenario text, model outputs and weights are external to this package. The [upstream license](https://github.com/AI4Collaboration/AgenticMisalignmentBench/blob/976a42e8a4361ef678471cd931356416138ab5a5/LICENSE) is MIT, copyright 2026 Jinesis AI Lab. The included CSV records our own scripted measurements keyed by scenario and opportunity. The 40 percentages in the numerical check are facts transcribed from Table 2 of [Zhang et al.](https://arxiv.org/abs/2610.24264v3). See the repository [code license](../../LICENSE) and [paper license](../../LICENSE-PAPERS).
