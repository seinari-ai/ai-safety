# Convex calibration thresholds in neural prediction heads

[Paper](PAPER.pdf) · [Markdown](PAPER.md) · [LaTeX](PAPER.tex) · [Prior work](LITERATURE.md) · [Experimental protocol](CONFIRM.md) · [Reproduction](REPLAY.md)

An eight-coordinate classifier never selected deer across 15,000 CIFAR-10H decisions. An exact convex combination of the other nine decoder columns explains why. At the same width, replacing the basis raised deer recall from zero to 80.5% on the external CIFAR-10.1 test. The comparison uses frozen features. It measures this intervention, rather than the effect of lowering dimension in general.

For even class counts $K\ge4$, every linear measurement into fewer than $K-1$ dimensions merges two distributions with different winners and top-two margins of at least $2/(K+4)$. A balanced contrast recovers the winner strictly above the boundary. [Margin.lean](Margin.lean) proves both directions. [Quantitative.lean](Quantitative.lean) treats near-optimal reports under the stated radial-family assumptions. The neural experiments and integer certificates run outside Lean.

## Reproduce

Use Python 3 with [these dependencies](requirements.txt) and internet access for the pinned [inputs](inputs.tsv). From this directory:

```sh
python3 -m pip install -r requirements.txt
./run.sh
```

The archived OpenAssistant key is twice the zero-based row number in the pinned Parquet file, plus zero for validation or one for training. This preserves the selected rows and lets the replay check their order without distributing message identifiers.

The script prints the working directory, checks the archived tables covered by this distribution, and reproduces the exact 1,205 LP certificates. [REPLAY.md](REPLAY.md) lists the head weights included in this distribution, the tables covered, and the additional GPU requirements for `./retrain.sh`. See the [series license and data notes](../README.md#repository-licenses) for upstream terms.

For the formal results install [elan](https://github.com/leanprover/elan) and run:

```sh
(cd .. && lake exe cache get)
./check-lean.sh
```

This uses Lean 4.33.0 and `--trust=0`. The script prints the axiom dependencies of the eleven named statements.
