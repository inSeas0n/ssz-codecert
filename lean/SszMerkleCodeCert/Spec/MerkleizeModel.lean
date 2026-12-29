/-
  SszMerkleCodeCert.Spec.MerkleizeModel — Tier-2 Executable Model of Ethereum SSZ Merkleization
  Mirrors `sigp/tree_hash` (`merkle_root`, `mix_in_length`, `MerkleHasher::with_leaves`) and
  `sigp/ssz_types` (`VariableList::tree_hash_root`, `FixedVector::tree_hash_root`).
  Pure-Init Lean 4.37.0 (zero Mathlib, zero axioms).
-/

import SszMerkleCodeCert.Spec.SecuritySpec

namespace SszMerkleCodeCert.Spec

/-- Helper computing `2^k >= target` with explicit structural fuel `fuel`. -/
def nextPow2Aux : Nat → Nat → Nat → Nat
  | 0, acc, _ => acc
  | fuel + 1, acc, target =>
    if target ≤ acc then acc else nextPow2Aux fuel (2 * acc) target

/-- Exact minimal power-of-2 capacity `>= max 1 n`, mirroring `usize::next_power_of_two`
    for `n <= 2^64` (structural fuel `n` suffices because `2^n >= n` for all `n`). -/
def nextPow2 (n : Nat) : Nat :=
  if n ≤ 1 then 1 else nextPow2Aux n 1 n

/-- Exact decidable power-of-2 predicate with structural fuel `n`. -/
def isPow2Aux : Nat → Nat → Bool
  | 0, _ => false
  | _ + 1, 0 => false
  | _ + 1, 1 => true
  | fuel + 1, k => if k % 2 = 0 then isPow2Aux fuel (k / 2) else false

/-- `isPow2 n = true` iff `n = 2^k` for some `k`. -/
def isPow2 (n : Nat) : Bool :=
  isPow2Aux n n

/-- Chunk-limit admission guard for `merkleize(chunks, limit)`:
    accepts iff `chunks <= limit` (mirroring `MerkleHasher::process_leaf` `MaximumLeavesExceeded`
    and Ethereum Consensus Specs `assert len(chunks) <= limit`). -/
def merkleizeAdmit (chunks limit : Nat) : Bool :=
  decide (chunks ≤ limit)

/-- Number of 32-byte chunks required to pack `itemCount` basic elements of `itemBytes` bytes
    (matching `max_leaves.div_ceil(T::tree_hash_packing_factor())`). -/
def packedChunkCount (itemCount itemBytes : Nat) : Nat :=
  if itemBytes = 0 then
    0
  else
    let totalBytes := itemCount * itemBytes
    (totalBytes + SSZ_BYTES_PER_CHUNK - 1) / SSZ_BYTES_PER_CHUNK

/-- Free collision-resistant algebraic Merkle commitment term (SHA-256 domain separation).
    Constructor injectivity is built into the Lean kernel with ZERO axioms. -/
inductive MerkleNode where
  | zero (height : Nat)
  | chunk (tag : Nat)
  | hashPair (left right : MerkleNode)
  | mixInLen (dataRoot : MerkleNode) (listLen : Nat)
  deriving Repr

/-- Pure non-overlapping structural equality on `MerkleNode` (zero axioms, zero `Classical.choice`). -/
def merkleNodeEq : MerkleNode → MerkleNode → Bool
  | .zero h1, b =>
    match b with
    | .zero h2 => decide (h1 = h2)
    | .chunk _ => false
    | .hashPair _ _ => false
    | .mixInLen _ _ => false
  | .chunk t1, b =>
    match b with
    | .zero _ => false
    | .chunk t2 => decide (t1 = t2)
    | .hashPair _ _ => false
    | .mixInLen _ _ => false
  | .hashPair l1 r1, b =>
    match b with
    | .zero _ => false
    | .chunk _ => false
    | .hashPair l2 r2 => merkleNodeEq l1 l2 && merkleNodeEq r1 r2
    | .mixInLen _ _ => false
  | .mixInLen d1 n1, b =>
    match b with
    | .zero _ => false
    | .chunk _ => false
    | .hashPair _ _ => false
    | .mixInLen d2 n2 => merkleNodeEq d1 d2 && decide (n1 = n2)

/-- Canonical `mix_in_length(root, length)` operation (Ethereum Consensus Specs &
    `tree_hash::mix_in_length`). -/
def mixInLength (root : MerkleNode) (listLen : Nat) : MerkleNode :=
  MerkleNode.mixInLen root listLen

/-- Hash a list of sibling nodes pairwise one level up, padding an unpaired right node
    with `MerkleNode.zero height`. -/
def hashLayer (height : Nat) : List MerkleNode → List MerkleNode
  | [] => []
  | [x] => [MerkleNode.hashPair x (MerkleNode.zero height)]
  | x :: y :: rest => MerkleNode.hashPair x y :: hashLayer height rest

/-- Fold a layer up `levels` times to produce the Merkle root of a `2^levels`-leaf tree. -/
def merkleFold : Nat → Nat → List MerkleNode → MerkleNode
  | 0, height, [] => MerkleNode.zero height
  | 0, _, x :: _ => x
  | levels + 1, height, xs =>
    merkleFold levels (height + 1) (hashLayer height xs)

/-- Canonical `VariableList` `tree_hash_root` model: merkleizes data chunks up to the
    type-level chunk limit and binds the runtime `listLen` via `mixInLength`. -/
def variableListRoot (dataRoot : MerkleNode) (listLen : Nat) : MerkleNode :=
  mixInLength dataRoot listLen

/-- Buggy M03 `VariableList::tree_hash_root` model matching
    `mutants/m03_tree_hash_skip_mix_in_length.diff`: omits `mix_in_length`, causing
    `[0]` (len 1) and `[0, 0]` (len 2) to collide to identical `dataRoot`. -/
def buggyVariableListRootSkipMix (dataRoot : MerkleNode) (_listLen : Nat) : MerkleNode :=
  dataRoot

/-- Concrete witness lists `[0]` and `[0, 0]` packed into a single all-zero 32-byte chunk
    share identical `dataRoot = MerkleNode.chunk 0`, differing strictly in length `1` vs `2`. -/
def witnessZeroChunkRoot : MerkleNode := MerkleNode.chunk 0

end SszMerkleCodeCert.Spec
