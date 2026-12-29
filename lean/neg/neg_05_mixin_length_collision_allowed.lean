/-
  neg_05_mixin_length_collision_allowed — Intentional Failing Negative Control.
  Asserts that canonical `VariableList` `mix_in_length` collides `[0]` (len 1) and
  `[0, 0]` (len 2) to the same root. MUST fail with Lean kernel refutation.
-/

import SszMerkleCodeCert.Spec.MerkleizeModel

open SszMerkleCodeCert.Spec

example : merkleNodeEq (variableListRoot witnessZeroChunkRoot 1) (variableListRoot witnessZeroChunkRoot 2) = true := by decide
