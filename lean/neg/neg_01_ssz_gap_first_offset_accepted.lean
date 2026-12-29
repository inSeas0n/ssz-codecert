/-
  neg_01_ssz_gap_first_offset_accepted — Intentional Failing Negative Control.
  Asserts that the canonical Tier-2 SSZ offset validator accepts a gap-skipping
  first offset (`off_0 = 16 != fixedLen = 12`). MUST fail with Lean kernel refutation.
-/

import SszMerkleCodeCert.Spec.SszOffsets

open SszMerkleCodeCert.Spec

example : checkSszOffsets 12 32 [16, 20, 24] = true := by decide
