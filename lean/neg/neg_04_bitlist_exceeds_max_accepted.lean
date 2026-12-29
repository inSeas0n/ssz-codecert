/-
  neg_04_bitlist_exceeds_max_accepted — Intentional Failing Negative Control.
  Asserts that the canonical Tier-2 SSZ `Bitlist[8]` validator accepts a 9-bit
  bitlist (`[0x00, 0x02]`). MUST fail with Lean kernel refutation.
-/

import SszMerkleCodeCert.Spec.BitlistModel

open SszMerkleCodeCert.Spec

example : checkBitlist 8 [0, 2] = true := by decide
