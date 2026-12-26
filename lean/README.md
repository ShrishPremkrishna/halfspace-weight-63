# Fourier weight of affine halfspaces

[Half/GMain.lean](Half/GMain.lean) proves `Halfspace.weight_ge_63`. For any real coefficients, any threshold, and either fixed sign on ties, the sum of the squared mean and the squared first-order Fourier coefficients is at least $63/100$. The dimension can be zero. [PROOF.md](PROOF.md) maps the argument to the modules.

## Verify the proof

Install Elan, Git, Bash and Python 3.10 or later. In this directory run

```bash
lake exe cache get
./check.sh
./second-kernel.sh
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and mathlib to `v4.37.0-rc2`. If you already have these compiled packages, set `LEAN_PACKAGE_DIR` to the folder containing `mathlib` and its siblings and skip the first command. Set `JOBS` to limit parallelism. The scripts use Elan’s default toolchain directory.

[check.sh](check.sh) clears `.out`, builds the files in [Half](Half), rejects warnings and proof placeholders, and compares the definitions, statement and axioms with [audit.txt](audit.txt). The only axioms are `propext`, `Classical.choice` and `Quot.sound`. The finite checks use `decide +kernel`.

Leave `.out` intact for [second-kernel.sh](second-kernel.sh). Con-leche compares the proof with [Challenge.lean](Challenge.lean), which imports only mathlib. Its single `sorry` marks the statement the proof must supply. Nanoda checks the proof export independently. Three further comparisons must reject changing the bound to $13/20$, dropping the linear coefficients, or allowing zero as the second tie value. Only these negative comparisons use con-leche’s `--trusted` mode.

## Compare with the exact Python replay

```bash
python3 -B ../global_630_check.py
python3 -B ../test_certificate.py
```

The first command checks the [JSON certificate](../global_630.json) with integers and rational numbers. The second compares all weight rows, block scores, witnesses and tree cuts with the Lean sources. Each Lean leaf also records a choice of weight row and product bounds. Lean checks those choices and the distance tables as part of the proof. It reads no JSON and runs no Python to establish the mathematical inequalities.
