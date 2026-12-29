/-
  neg_06_gindex_zero_accepted — Intentional Failing Negative Control.
  Asserts that canonical Tier-2 `verifyMerkleBranch` accepts generalized index `g = 0`.
  MUST fail with Lean kernel refutation.
-/

import SszMerkleCodeCert.Spec.GindexModel

open SszMerkleCodeCert.Spec

example : verifyMerkleBranch (MerkleNode.chunk 0) 0 [] (MerkleNode.chunk 0) = true := by decide
