# Boxes in tall blocks: an exact formula, with a Lean proof

Take a block of cells, `a` long, `b` wide and `c` tall. Fill as many cells as you can, but never all
8 corners of a box. (A box is any two lengths, two widths and two heights. They need not be next to
each other.) How many cells can you fill?

For many tall blocks we give the exact answer. Write `C(n,2) = n(n-1)/2`.

> If `a ≥ 2`, `b > C(a,2)` and `c ≥ C(a,2)·C(b,2)`, the answer is exactly
> **`c·(b + C(a,2)) + C(a,2)·C(b,2)`**.

For example, a 3 × 4 × 18 block can have 144 filled cells and no more.

Every theorem below is proved in Lean 4, a program that checks each step of a proof.

- **[Tall_boxes_proof.pdf](Tall_boxes_proof.pdf)**: the proof in ordinary mathematics. Start here.
- **[Tall_boxes_Lean_proof.pdf](Tall_boxes_Lean_proof.pdf)**: the same proof, with the Lean lemma and line numbers for each step, and all the Lean files.

## Results

| Lean name | What it says |
|---|---|
| `card_le_formula` | An upper bound for every block, in any number of dimensions and for any box shape |
| `isGreatest_formula` | The bound is the exact answer when each side is long enough compared with the ones before it |
| `card_le_layers` | A bound for stacking layers on any base whose best value is known |
| `isGreatest_layers_iff` | For tall blocks, that bound is reached exactly when some set in the base, one cell larger than the best, has exactly one filled box |
| `isGreatest_sizes3` | The three-dimensional formula above |
| `sizes3_3_4_18` | The example: 144 for 3 × 4 × 18 |

The exact conditions are in `Check.lean`.

## What is new, and what is known

- The flat version (rectangles in a grid) is Zarankiewicz's problem. K. Čulík found the exact value for long grids in 1956 (*Ann. Polon. Math.* 3).
- P. Erdős studied the box problem in any number of dimensions in 1964 (*Israel J. Math.* 2). Most later work is about cubes and rough growth rates, not exact values.
- We have not found the exact formula for three or more dimensions, or the "exactly when" theorem, in the literature. Our search was limited, and the proof is short, so it may be known. If you know an earlier source, please open an issue.

## How it was checked

- `TallBox/Defs.lean` (the definitions) and `Check.lean` (the exact statements) were written and frozen before any proof was started. If a proof proved anything weaker or different, `Check.lean` would not compile.
- The proofs use only Lean's three standard axioms.
- `check_examples.py` is a separate small program. It builds the filled blocks for several sizes and checks them directly.

## What could still be wrong

- Lean checks the proofs, not the meaning of the definitions. Please read `TallBox/Defs.lean`; it is short.
- No mathematician has reviewed this work.
- The formula does not cover every block. On bases such as 3 × 3 and 4 × 4 the answer for tall blocks is smaller than the layer bound.
- The remark about 3 × 3 and 4 × 4 bases rests on `check_examples.py`, not on Lean.

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```bash
sha256sum -c SHA256SUMS
lake exe cache get
lake build
lake env lean Check.lean
python3 check_examples.py
```

`Check.lean` must print `[propext, Classical.choice, Quot.sound]` for each of the six theorems.
Lean version 4.36.0, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Who did what

- **Robert Foster** directed the project and is responsible for this release.
- **Claude** (Anthropic) chose the problem, found the formula and the paper proofs, wrote the frozen statements, the lemma statements and the step plans, checked each Lean proof, and wrote the documents.
- **Clyde**, a local agent (OpenClaw running Qwen4-35B-A3B on a DGX Spark), wrote and compiled the Lean proofs.

## License

MIT, see `LICENSE`.
