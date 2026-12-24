# Boxes in tall blocks: an exact formula and seven small bases, with Lean proofs

Take a block of cells, `a` long, `b` wide and `c` tall. Fill as many cells as you can, but never all
8 corners of a box. (A box is any two lengths, two widths and two heights. They need not be next to
each other.) How many cells can you fill?

For many tall blocks we give the exact answer. Write `C(n,2) = n(n-1)/2`.

> If `a ≥ 2`, `b > C(a,2)` and `c ≥ C(a,2)·C(b,2)`, the answer is exactly
> **`c·(b + C(a,2)) + C(a,2)·C(b,2)`**.

For example, a 3 × 4 × 18 block can have 144 filled cells and no more.

> **Correction (v1.1, 24 December 2026).** This formula was published before our work, by
> E. Mulrenin and B. Nagle, *Some imbalanced hypergraph Zarankiewicz numbers*, Bulletin of the ICA 102
> (2024), 116–128 ([PDF](https://bica.the-ica.org/Volumes/102//Reprints/BICA2023-56-Reprint.pdf)), for any
> number of dimensions and any box shape. We did not know their paper when we released v1.0, which said
> we had not found the formula in the literature. See "What is new, and what is known" below.

**New in v1.1: seven small bases.** On some small bases the usual bound for tall blocks is not reached.
With both sides from 2 to 7 there are exactly seven of them. Here are the exact answers for all seven:

| Base | Most filled cells | Proved for |
|---|---|---|
| 3 × 3 | `6c + 4` | `c ≥ 3` |
| 4 × 4 | `9c + 18` | `c ≥ 8` |
| 4 × 6 | `12c + 45` | `c ≥ 40` |
| 5 × 6 | `14c + 75` | `c ≥ 70` |
| 6 × 6 | `16c + 150` | `c ≥ 75` |
| 6 × 7 | `18c + 157` | `c ≥ 69` |
| 7 × 7 | `21c + 147` | `c ≥ 21` |

The heights are where our examples start. We do not claim they are the smallest possible.

Every numbered result in `Check.lean` is proved in Lean 4, a program that checks each step of a proof.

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
| `sizes3_3_3`, `sizes3_4_4`, `sizes3_4_6`, `sizes3_5_6`, `sizes3_6_6`, `sizes3_6_7`, `sizes3_7_7` | The seven small bases (new in v1.1) |

The exact conditions are in `Check.lean`.

## What is new, and what is known

- The flat version (rectangles in a grid) is Zarankiewicz's problem. K. Čulík found the exact value for long grids in 1956 (*Ann. Polon. Math.* 3).
- **The formula and the upper bound for every block are due to Mulrenin and Nagle (2024)**, in any number of dimensions. Our proof was found separately and is different in detail.
- They prove that the bound is exact for a different range of blocks. In three dimensions they need `b ≥ 2C(a,2) + 4` and `c ≥ 2C(b,2) + 4`; we need `b > C(a,2)` and `c ≥ C(a,2)·C(b,2)`. Neither range contains the other: 3 × 4 × 18 is only in ours, 3 × 10 × 94 only in theirs.
- P. Erdős studied the box problem in any number of dimensions in 1964 (*Israel J. Math.* 2).
- We have not found the "exactly when" theorem or the seven small bases in the literature. The arguments are short, so they may be known. If you know an earlier source, please open an issue.

## How it was checked

- `TallBox/Defs.lean` (the definitions) and the statements in `Check.lean` were written before the proofs. If a proof proved anything weaker or different, `Check.lean` would not compile. Version 1.1 adds statements 7 to 13; statements 1 to 6 and the proofs from v1.0 are unchanged.
- The proofs use only Lean's three standard axioms.
- `check_examples.py` is a separate small program. It builds the filled blocks for several sizes, reads the seven small-base examples out of the Lean files, and checks them all directly.

## What could still be wrong

- Lean checks the proofs, not the meaning of the definitions. Please read `TallBox/Defs.lean`; it is short.
- No mathematician has reviewed this work.
- The formula does not cover every block, and the small-base answers say nothing about lower heights.
- The claim that there are exactly seven such bases with sides 2 to 7 rests on a short argument in the PDF and on `check_examples.py`, not on Lean.

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```bash
sha256sum -c SHA256SUMS
lake exe cache get
lake build
lake env lean Check.lean
python3 check_examples.py
```

`Check.lean` must print `[propext, Classical.choice, Quot.sound]` for each of the 13 theorems.
Lean version 4.36.0, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Who did what

- **Robert Foster** directed the project and is responsible for this release.
- **Claude** (Anthropic) chose the problem, found the formula, the small-base answers, the example blocks and the paper proofs, wrote the definitions, the statements, the lemma statements and the step plans, checked each Lean proof, and wrote the documents. In Lean, Claude also wrote the proofs that check the example blocks (`wit33_ok`, `wit44_ok`, `base33_ok`, `base44_ok`, `check46`, `check56`, `check66`, `check67`, `check77`).
- **Clyde**, a local agent (OpenClaw running Qwen4-35B-A3B on a DGX Spark), wrote and compiled the other Lean proofs.

## License

MIT, see `LICENSE`.
