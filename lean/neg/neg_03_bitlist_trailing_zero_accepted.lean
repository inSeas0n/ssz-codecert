/-
  neg_03_bitlist_trailing_zero_accepted — Intentional Failing Negative Control.
  Asserts that the canonical Tier-2 SSZ `Bitlist[16]` validator accepts a non-canonical
  trailing zero sentinel byte (`[0x01, 0x00]`). MUST fail with Lean kernel refutation.
-/

import SszMerkleCodeCert.Spec.BitlistModel

open SszMerkleCodeCert.Spec

example : checkBitlist 16 [1, 0] = true := by decide
