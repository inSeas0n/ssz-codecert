/-
  SszMerkleCodeCert.Spec.GindexModel — Tier-2 Executable Model of SSZ Generalized Indices & Branches
  Mirrors Ethereum Consensus Specs Merkle Proofs (`get_generalized_index_length`, `get_parent`,
  `is_valid_merkle_branch`) and `sigp/tree_hash` (`merkle_hasher.rs::get_depth`, `get_parent`,
  `MerkleHasher::with_leaves`).
  Pure-Init Lean 4.37.0 (zero Mathlib, zero axioms).
-/

import SszMerkleCodeCert.Spec.SecuritySpec
import SszMerkleCodeCert.Spec.MerkleizeModel

namespace SszMerkleCodeCert.Spec

open ConstellationCore.Protocol

/-- Structural recursion for `floor(log2(g))` using explicit fuel `fuel`.
    For `g >= 1` and `fuel >= g`, returns exact `d` such that `2^d <= g < 2^(d+1)`. -/
def floorLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, g => if g ≤ 1 then 0 else 1 + floorLog2Aux fuel (g / 2)

/-- Exact `floor(log2(g))` for `g >= 1` (`0` for `g <= 1`). -/
def floorLog2 (g : Nat) : Nat :=
  floorLog2Aux g g

/-- Canonical SSZ generalized-index depth (`get_generalized_index_length` / `get_depth`):
    - Rejects invalid `g = 0` (`none`).
    - Returns `some (floorLog2 g)` for `g >= 1`. -/
def gindexDepth (g : Nat) : Option Nat :=
  if g = 0 then none else some (floorLog2 g)

/-- Canonical SSZ generalized-index parent (`get_parent`):
    - Rejects `g = 0` (`none`) and root `g = 1` (`none`, no parent above root).
    - Returns `some (g / 2)` for `g >= 2`. -/
def gindexParent (g : Nat) : Option Nat :=
  if g ≤ 1 then none else some (g / 2)

/-- `ConstellationCore.Protocol.TransSys Nat` capturing arbitrary generalized-index parent descent
    starting from any valid index `g >= 1` (`init g := 1 <= g`, `step g p := g >= 2 ∧ p = g / 2`). -/
def gindexDescentSys : TransSys Nat :=
  { init := fun g => 1 ≤ g
    step := fun g p => 2 ≤ g ∧ p = g / 2 }

/-- Reconstruct a Merkle root bottom-up from a leaf and sibling branch `[(sib, isRightChild)]`.
    When `isRightChild = true`, `cur` is the right child (`hashPair sib cur`);
    when `isRightChild = false`, `cur` is the left child (`hashPair cur sib`). -/
def reconstructMerkleRoot (cur : MerkleNode) : List (MerkleNode × Bool) → MerkleNode
  | [] => cur
  | (sib, isRight) :: rest =>
    let parent := if isRight then MerkleNode.hashPair sib cur else MerkleNode.hashPair cur sib
    reconstructMerkleRoot parent rest

/-- Extract the exact bottom-up right-child orientation bits for generalized index `g >= 1`
    at each of its `d = floorLog2 g` levels (`g % 2 == 1` means right child). -/
def gindexPathBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | d + 1, g => decide (g % 2 = 1) :: gindexPathBitsAux d (g / 2)

/-- Exact path bit sequence of length `floorLog2 g` for `g >= 1`. -/
def gindexPathBits (g : Nat) : List Bool :=
  match gindexDepth g with
  | none => []
  | some d => gindexPathBitsAux d g

/-- Check that every branch step's direction bit matches the generalized index `g` (zero axioms). -/
def branchDirsMatch : List (MerkleNode × Bool) → List Bool → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | (_, dir) :: bs, ys =>
    match ys with
    | [] => false
    | bit :: bits => decide (dir = bit) && branchDirsMatch bs bits

/-- Canonical SSZ Merkle branch verifier:
    - Rejects `g = 0`.
    - Requires `branch.length == floorLog2 g` AND every step direction bit matches `g`.
    - Checks reconstructed root equals `expectedRoot`. -/
def verifyMerkleBranch (leaf : MerkleNode) (g : Nat)
    (branch : List (MerkleNode × Bool)) (expectedRoot : MerkleNode) : Bool :=
  match gindexDepth g with
  | none => false
  | some d =>
    if decide (branch.length = d) && branchDirsMatch branch (gindexPathBits g) then
      merkleNodeEq (reconstructMerkleRoot leaf branch) expectedRoot
    else
      false

/-- Canonical `MerkleHasher::with_leaves(numLeaves)` layer depth (`floor(log2(nextPow2 numLeaves)) + 1`). -/
def merkleHasherTreeDepth (numLeaves : Nat) : Nat :=
  floorLog2 (nextPow2 numLeaves) + 1

/-- Canonical `MerkleHasher::with_leaves(numLeaves)` maximum leaf capacity (`2^(depth - 1)`). -/
def merkleHasherLeafCapacity (numLeaves : Nat) : Nat :=
  2 ^ (merkleHasherTreeDepth numLeaves - 1)

/-- Buggy M04 generalized-index depth & `MerkleHasher::with_leaves` model matching
    `mutants/m04_gindex_allow_zero_or_wrong_depth.diff`:
    adds an off-by-one depth shift (`+ 2` instead of `+ 1`, doubling leaf capacity from `2^(d-1)`
    to `2^d` and allowing `chunks > limit` as well as shifting leaf generalized indices by 1 level). -/
def buggyGindexDepthWrongShift (g : Nat) : Option Nat :=
  if g = 0 then some 0 else some (floorLog2 g + 1)

/-- Buggy M04 `MerkleHasher::with_leaves` depth (`+ 2` instead of `+ 1`). -/
def buggyMerkleHasherTreeDepth (numLeaves : Nat) : Nat :=
  floorLog2 (nextPow2 numLeaves) + 2

/-- Buggy M04 leaf capacity (`2^(buggyDepth - 1) = 2 * nextPow2 numLeaves`), permitting overflow
    past the declared `numLeaves` power-of-2 ceiling! -/
def buggyMerkleHasherAdmit (chunks numLeaves : Nat) : Bool :=
  decide (chunks ≤ 2 ^ (buggyMerkleHasherTreeDepth numLeaves - 1))

end SszMerkleCodeCert.Spec
