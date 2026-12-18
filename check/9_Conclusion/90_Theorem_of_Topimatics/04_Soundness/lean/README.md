# lean

The Lean readers and statements of the soundness, run from proof/ by the steps of lean.json.

- [`AliciaMajorityFibre.lean`](AliciaMajorityFibre.lean): Builds the finite fibre of occurrences above a named zero from its analytic order.
- [`CheckBinaryReceipts.lean`](CheckBinaryReceipts.lean): Lean reads the 100 binary pieces (CheckBinaryReceipts)
- [`CheckContourPiece.lean`](CheckContourPiece.lean): Lean reads the contour supplement of cell 20-26 against its receipt (CheckContourPiece)
- [`CheckHeadAxioms.lean`](CheckHeadAxioms.lean): Lean prints the axioms of the 30 head statements (CheckHeadAxioms); they must match the log: propext, Classical.choice and Quot.sound only
- [`CheckHundredReceipts.lean`](CheckHundredReceipts.lean): Lean reads the 100 pieces for f and their 100 twins for f' (CheckHundredReceipts)
- [`CheckPalindromeReceipt.lean`](CheckPalindromeReceipt.lean): Lean reads the palindrome receipt of cell 20-26 (CheckPalindromeReceipt)
- [`CheckVerificationRectanglePiece.lean`](CheckVerificationRectanglePiece.lean): Lean reads the verification-rectangle piece cell_20_26/generic_piece.json (CheckVerificationRectanglePiece)
- [`CheckVerifiedHeight.lean`](CheckVerifiedHeight.lean): Lean reads the 281 band pieces up to height 238 (CheckVerifiedHeight)
- [`CountRemainder.lean`](CountRemainder.lean): Lean compiles CountRemainder.lean; its printed axioms must match the log
- [`FairSearch.lean`](FairSearch.lean): Formalises the interleaving of finite attempts with a terminating local checker.
- [`PowerCopies.lean`](PowerCopies.lean): Lean checks the replay journal of the cube copies at height 21 (PowerCopies)
- [`RequestCalendar.lean`](RequestCalendar.lean): Decodes natural-number indices from standard input into JSON requests.
- [`ZeroAndFibre.lean`](ZeroAndFibre.lean): Proves uniqueness of the crossing rank for a certified finite prefix of counts.
