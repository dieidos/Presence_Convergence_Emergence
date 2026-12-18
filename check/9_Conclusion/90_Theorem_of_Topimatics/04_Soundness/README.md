# Soundness: the Lean readers of the engine's pieces

The 381 distinct pieces read here (the 281 pieces of the band, among which the hundred pieces of f of the receipt theorem, and the hundred pieces of f′) come from the practice of the engine. Under the protocol of the engine's practised coverage, fixed before the run (zero numbers 1 to 101, up to height 238; [`../02_The_converse/protocols/practised_coverage.md`](../02_The_converse/protocols/practised_coverage.md)), the public programs build each piece from the prime powers, without a table of zeros: [`../02_The_converse/02_Verified_height_238/up_to_height.py`](../02_The_converse/02_Verified_height_238/up_to_height.py) for the 281 pieces of the band, [`../01_The_receipt_theorem/hundred_receipts.py`](../01_The_receipt_theorem/hundred_receipts.py) for the hundred pieces of f′, the pieces of f being those of the band ([table](../01_The_receipt_theorem/data/f_pieces_in_up_to_238.json)), and [`../01_The_receipt_theorem/binary_piece.py`](../01_The_receipt_theorem/binary_piece.py) for their binary form. The engine seals the outcomes of the first hundred in its receipt ([`../../../7z_The_engine/`](../../../7z_The_engine/README.md)).

The readers of this folder make these pieces verifiable by anyone: each is compiled by Lean against `proof/` and reads the pieces through the readers of the library.

| Reader | What it reads | Expected output |
|---|---|---|
| [`CheckHundredReceipts.lean`](lean/CheckHundredReceipts.lean) | the hundred pieces of f and their twins of f′ (`receiveScaled`, `receiveDerivative`) | [`run_hundred_receipts.log`](results/run_hundred_receipts.log) |
| [`CheckBinaryReceipts.lean`](lean/CheckBinaryReceipts.lean) | the hundred binary pieces of f (`receiveBin`, round trip proved) | [`run_binary_receipts.log`](results/run_binary_receipts.log) |
| [`CheckVerifiedHeight.lean`](lean/CheckVerifiedHeight.lean) | the 281 pieces of the band: every zero of the band up to height 238 is on the line (`verified_up_to_of_cuts`) | [`run_verified_height.log`](results/run_verified_height.log) |
| [`CheckVerificationRectanglePiece.lean`](lean/CheckVerificationRectanglePiece.lean) | the pieces of the cells 20–26, 26–34 and 20–34 | `run_verification_rectangle_*.log` |
| [`CheckContourPiece.lean`](lean/CheckContourPiece.lean), [`CheckPalindromeReceipt.lean`](lean/CheckPalindromeReceipt.lean) | the palindrome receipt of the cell 20–26 and its piece | [`run_contour_piece.log`](results/run_contour_piece.log), [`run_palindrome_receipt.log`](results/run_palindrome_receipt.log) |
| [`CheckHeadAxioms.lean`](lean/CheckHeadAxioms.lean) | the axioms of the head statements: `propext`, `Classical.choice` and `Quot.sound` only | [`compile_HeadAxioms.log`](results/compile_HeadAxioms.log) |

`check.py` runs every reader and compares its output with the log (steps of [`../../../_tools/steps/lean.json`](../../../_tools/steps/lean.json)). For a manual check, start in `proof/` after the build. Compile `CheckHeadAxioms.lean` with `lake env lean ../check/9_Conclusion/90_Theorem_of_Topimatics/04_Soundness/lean/CheckHeadAxioms.lean`. For an executable reader use `lake env lean --run` with the reader path and the arguments specified at the top of its file.

## The boxes of the pieces, replayed by the Lean kernel

The binary pieces ([`../01_The_receipt_theorem/hundred_binary/`](../01_The_receipt_theorem/hundred_binary/), [`../02_The_converse/02_Verified_height_238/up_to_238_binary/`](../02_The_converse/02_Verified_height_238/up_to_238_binary/)) carry, on every panel of their contours, boxes for `(s−1)ζ(s)` (or its derivative) and the next derivative.

**What is proved, for every piece.** `VerifyBoxesBin bytes = true → BinSound bytes`, and `VerifyBoxesDeriv bytes = true → BinDerivSound bytes` for a piece of the derivative (label `DZ`). In words: if the test accepts the bytes of a piece, the boxes of every cut read from those bytes hold the true values on their panels, and the declared enclosure holds `1/(2π)`. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`. It does not assume the Riemann hypothesis.

The test recomputes ζ by Euler–Maclaurin, in fixed-point balls, independently of the method that built the boxes. Its parameters follow from the height `top` of the cut by a fixed rule. With T = ⌊top⌋ + 1: cut N = ⌊T/2⌋ + 24; order 2·(9 + ⌊T/26⌋); 8 terms of the exponential around each centre; 96 bits; slices of 16 panels. Lean recomputes them from the bytes.

**[`kernel_boxes.py`](tools/kernel_boxes.py).** Run the following commands from `tools/`.

```
python kernel_boxes.py sample --pieces <dir> <dir> --draw-pieces 25 --draw-panels 3 --jobs 4 --proof <lake root> --module <module>
python kernel_boxes.py piece  FILE.bin [FILE.bin ...] --jobs 1 --proof <lake root> --module <module>
python kernel_boxes.py full   --pieces <dir> <dir> --jobs N --proof <lake root> --module <module> --out kernel_boxes_full.json
```

For each piece it writes Lean files with the bytes of the piece as literals, has Lean compare them with the `.bin` on disk, and states the test with `decide +kernel` (no native evaluation). It prints one JSON line per piece, then `failures = K`. In `sample` mode it first prints `seed N` and, at the end, `all drawn panels accepted: true|false`.

**The short check: a random sample.** `sample` draws 25 pieces, then 3 panels in each (75 panels, on 4 processes), with a seed taken from `--seed`, else `CHECK_SEED`, else at random, and printed. Each drawn panel is checked by the kernel. The draw takes only pieces of at most 100 KiB: 375 of the 381 distinct pieces qualify. The 6 larger ones (2 048 or 8 192 panels, 181 to 734 KiB) are left out of the sample. Their Lean files first stopped on Lean's default recursion depth, which kernel_boxes.py now raises; then the kernel needs more memory than a laptop has available. Measured on 1 December 2026 on a 31 GiB laptop ([`kernel_measure.json`](kernel_measure.json)): one panel of fine_093.bin (188 KiB) is accepted by the kernel in about 1.5 minutes with a peak of 10 GiB; a slice of 16 of its panels, and one panel of wide_0146.0_0150.0.bin (728 KiB), were stopped above 11 and 12 GiB before they finished. This is a limit of the kernel replay on this machine, not a refused panel.

**The full replay.** The replay of every panel of every distinct piece is not part of the checks, and it has not been run: on the machine of preparation (31 GiB), the kernel replay of the 6 pieces above 100 KiB needs more memory than was available (above). `full` mode is provided for a machine with more memory; it has not been run at this scale. What has been replayed in full by the kernel, through the test above: `zero_001_f_prime.bin` (64 panels) and `zero_001_f.bin` (128 panels; today `fine_000.bin` of `../02_The_converse/02_Verified_height_238/up_to_238_binary/`, by `../01_The_receipt_theorem/data/f_pieces_in_up_to_238.json`), both accepted; one panel, then one slice of 16 panels, of `wide_0234.0_0238.0.bin`, the highest piece of the set (height 238), both accepted. Replayed again on 13 December 2026, on this deposit, by `kernel_boxes.py piece` (`--per-file 1 --only-first` for the slice): all three accepted, no failure; for the two whole pieces, axioms `propext`, `Classical.choice`, `Quot.sound` ([`kernel_boxes_zero_001_f_prime.log`](results/kernel_boxes_zero_001_f_prime.log), [`kernel_boxes_zero_001_f.log`](results/kernel_boxes_zero_001_f.log), [`kernel_boxes_wide_0234_slice16.log`](results/kernel_boxes_wide_0234_slice16.log)).

[`gen_pi.py`](tools/gen_pi.py) recomputes, in exact fractions, the witnesses of the enclosure of π at 30 decimals declared by the pieces, which the Lean proof checks.

## Scripts by role

**Lean readers of the pieces and receipts.**
- [`CheckBinaryReceipts.lean`](lean/CheckBinaryReceipts.lean): Reads the binary piece for each of the first hundred zeros with `receiveBin`, using the map to the band pieces.
- [`CheckContourPiece.lean`](lean/CheckContourPiece.lean): Reads a contour supplement (`lake env lean --run ../check/9_Conclusion/90_Theorem_of_Topimatics/04_Soundness/lean/CheckContourPiece.lean [receipt] <supplement>`, from `proof/`).
- [`CheckHundredReceipts.lean`](lean/CheckHundredReceipts.lean): Reads the pieces for f and f′ over the requested range of zero numbers (1–100 by default).
- [`CheckPalindromeReceipt.lean`](lean/CheckPalindromeReceipt.lean): Reads the counts of a palindrome receipt (`lake env lean --run ../check/9_Conclusion/90_Theorem_of_Topimatics/04_Soundness/lean/CheckPalindromeReceipt.lean <receipt>`, from `proof/`).
- [`CheckVerificationRectanglePiece.lean`](lean/CheckVerificationRectanglePiece.lean): Second Hand (cycle C, reception); edge served: A10.
- [`CheckVerifiedHeight.lean`](lean/CheckVerifiedHeight.lean): Reads the pieces in a directory and checks that the thin cuts tile the wide cuts with compatible counts.
- [`CheckHeadAxioms.lean`](lean/CheckHeadAxioms.lean): Prints the axioms used by each of the 30 head declarations.
- [`RequestCalendar.lean`](lean/RequestCalendar.lean): Command-line decoder of the request calendar (`requestAt`): one canonical decimal natural per line on standard input, one JSON reply per line on standard output. From `proof/`: `printf '0\n1\n2\n3\n10\n100\n' | lake env lean --run ../check/9_Conclusion/90_Theorem_of_Topimatics/04_Soundness/lean/RequestCalendar.lean` returns six lines: `{"request":{"m":"0","terms":[]},"s":"0"}`, `{"request":{"m":"1","terms":[]},"s":"1"}`, `{"request":null,"s":"2"}`, `{"request":null,"s":"3"}`, `{"request":null,"s":"10"}`, `{"request":{"m":"10","terms":[]},"s":"100"}`.

**Lean readers of the converse.**
- [`AliciaMajorityFibre.lean`](lean/AliciaMajorityFibre.lean): - This finite set uses the analytic zero and its order as mathematical inputs.
- [`CountRemainder.lean`](lean/CountRemainder.lean): - Independent witnesses may cover any set of distinct labels of the block.
- [`FairSearch.lean`](lean/FairSearch.lean): Formalises the interleaving of finite attempts with a terminating local checker.
- [`PowerCopies.lean`](lean/PowerCopies.lean): - Every slot belongs to a block of n in the chosen zero-based numbering.
- [`ZeroAndFibre.lean`](lean/ZeroAndFibre.lean): - A certified finite prefix suffices. The count can stay unchanged on empty bands.

**Replays.**
- [`kernel_boxes.py`](tools/kernel_boxes.py): Replay of the boxes of the binary pieces by the Lean kernel.
- [`gen_pi.py`](tools/gen_pi.py): Witnesses for pi_lower_bound / pi_upper_bound (Mathlib) at 30 decimals. Exact checks in Fraction.

## Layout

- [`lean/`](lean/): the 13 Lean readers and statements
- [`tools/`](tools/): the kernel replay of the boxes (kernel_boxes.py) and gen_pi.py
- [`results/`](results/): the logs that the steps compare
