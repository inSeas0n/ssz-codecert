/-
  neg_02_ssz_decreasing_offset_accepted — Intentional Failing Negative Control.
  Asserts that the canonical Tier-2 SSZ offset validator accepts non-monotonic
  decreasing offsets (`[12, 24, 20]`). MUST fail with Lean kernel refutation.
-/

import SszMerkleCodeCert.Spec.SszOffsets

open SszMerkleCodeCert.Spec

example : checkSszOffsets 12 32 [12, 24, 20] = true := by decide
