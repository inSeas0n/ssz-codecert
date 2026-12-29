/-
  SszMerkleCodeCert.Proofs.GindexProofs — Constructive Zero-Axiom Proofs for SSZ Generalized Indices
  Pure-Init Lean 4.37.0 (zero local definitions -> Kernel #6 PASS_TRUSTED_CLOSURE, zero axioms).
-/

import SszMerkleCodeCert.Spec.GindexModel
import SszMerkleCodeCert.Proofs.MerkleizeProofs

namespace SszMerkleCodeCert.Proofs

open ConstellationCore.Protocol
open SszMerkleCodeCert.Spec

private theorem div2_lt_of_ge2 (g : Nat) (hg : 2 ≤ g) : g / 2 < g := by
  have hpos : 0 < g := Nat.lt_of_lt_of_le (by decide : 0 < 2) hg
  have h2g : g < g * 2 := by
    rw [Nat.mul_two]
    exact Nat.lt_add_of_pos_right hpos
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h2g

/-- Exact `floor(log2(g))` bracket invariant: for `1 <= g <= fuel`,
    `2 ^ (floorLog2Aux fuel g) <= g < 2 ^ (floorLog2Aux fuel g + 1)`. -/
theorem floorLog2Aux_bounds : ∀ (fuel g : Nat),
    1 ≤ g → g ≤ fuel →
    2 ^ (floorLog2Aux fuel g) ≤ g ∧ g < 2 ^ (floorLog2Aux fuel g + 1)
  | 0, g, hg, hf => False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans hg hf))
  | fuel + 1, g, hg, hf => by
    dsimp only [floorLog2Aux]
    split
    · rename_i h1
      exact ⟨hg, Nat.lt_succ_of_le h1⟩
    · rename_i hnot
      have hge2 : 2 ≤ g := Nat.gt_of_not_le hnot
      have hdiv_ge1 : 1 ≤ g / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hge2
      have hdiv_lt : g / 2 < g := div2_lt_of_ge2 g hge2
      have hdiv_le : g / 2 ≤ fuel := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hdiv_lt hf)
      have ⟨hlo, hhi⟩ := floorLog2Aux_bounds fuel (g / 2) hdiv_ge1 hdiv_le
      have hpow1 : 2 ^ (1 + floorLog2Aux fuel (g / 2)) = 2 ^ (floorLog2Aux fuel (g / 2)) * 2 := by
        rw [Nat.add_comm 1 (floorLog2Aux fuel (g / 2))]
        rfl
      have hpow2 : 2 ^ (1 + floorLog2Aux fuel (g / 2) + 1) =
          2 ^ (floorLog2Aux fuel (g / 2) + 1) * 2 := by
        rw [Nat.add_comm 1 (floorLog2Aux fuel (g / 2))]
        rfl
      refine ⟨?_, ?_⟩
      · rw [hpow1]
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hlo
      · rw [hpow2]
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp hhi

/-- Exact `floor(log2(g))` bracket for every generalized index `g >= 1`. -/
theorem floorLog2_exact (g : Nat) (hg : 1 ≤ g) :
    2 ^ (floorLog2 g) ≤ g ∧ g < 2 ^ (floorLog2 g + 1) :=
  floorLog2Aux_bounds g g hg (Nat.le_refl g)

/-- On any exact power of two `2 ^ m`, `floorLog2 (2 ^ m) = m`. -/
theorem floorLog2_two_pow (m : Nat) : floorLog2 (2 ^ m) = m := by
  have hpos : 1 ≤ 2 ^ m := one_le_two_pow m
  have ⟨hlo, hhi⟩ := floorLog2_exact (2 ^ m) hpos
  cases Nat.lt_or_ge (floorLog2 (2 ^ m)) m with
  | inl hlt =>
    have hmono : 2 ^ (floorLog2 (2 ^ m) + 1) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hlt
    exact False.elim (Nat.not_lt_of_ge hmono hhi)
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq => exact heq.symm
    | inr hgt =>
      have hmono : 2 ^ (m + 1) ≤ 2 ^ (floorLog2 (2 ^ m)) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hgt
      have h2m_lt : 2 ^ m < 2 ^ (m + 1) := by
        have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
          show 2 ^ m * 2 = 2 ^ m + 2 ^ m
          exact Nat.mul_two (2 ^ m)
        rw [hpow]
        exact Nat.lt_add_of_pos_right hpos
      exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le h2m_lt hmono) hlo)

/-- Generalized index `0` is rejected by both `gindexDepth` and `gindexParent`. -/
theorem gindex_rejects_zero : gindexDepth 0 = none ∧ gindexParent 0 = none :=
  ⟨rfl, rfl⟩

/-- Root generalized index `1` has depth `0` and no parent (`none`). -/
theorem gindex_root_depth_zero : gindexDepth 1 = some 0 ∧ gindexParent 1 = none :=
  ⟨rfl, rfl⟩

/-- Every valid generalized index `g >= 1` has exact depth `d = floorLog2 g` satisfying
    `2 ^ d <= g < 2 ^ (d + 1)`. -/
theorem gindexDepth_exact (g : Nat) (hg : 1 ≤ g) :
    ∃ d, gindexDepth g = some d ∧ 2 ^ d ≤ g ∧ g < 2 ^ (d + 1) := by
  cases g with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hg)
  | succ g' =>
    have ⟨hlo, hhi⟩ := floorLog2_exact (g' + 1) hg
    exact ⟨floorLog2 (g' + 1), rfl, hlo, hhi⟩

/-- Every non-root generalized index `g >= 2` descends strictly to parent `g / 2` with
    `1 <= g / 2 < g`. -/
theorem gindexParent_strict_descent (g : Nat) (hg : 2 ≤ g) :
    gindexParent g = some (g / 2) ∧ g / 2 < g ∧ 1 ≤ g / 2 := by
  dsimp only [gindexParent]
  split
  · rename_i hle
    exact False.elim (Nat.not_le_of_gt hg hle)
  · have hdiv_ge1 : 1 ≤ g / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hg
    have hdiv_lt : g / 2 < g := div2_lt_of_ge2 g hg
    exact ⟨rfl, hdiv_lt, hdiv_ge1⟩

/-- Reachability safety via `ConstellationCore.Protocol.inv_holds_all_reachable`:
    no parent-descent trace from any valid generalized index `g >= 1` ever reaches `0`. -/
theorem gindexDescentSys_reachable_ge_one (g : Nat) (hr : Reachable gindexDescentSys g) :
    1 ≤ g := by
  refine inv_holds_all_reachable gindexDescentSys (fun x => 1 ≤ x) ?_ g hr
  refine ⟨?_, ?_⟩
  · intro s hinit
    exact hinit
  · intro s s' _ hstep
    have ⟨hge2, hdiv⟩ := hstep
    rw [hdiv]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hge2

/-- `verifyMerkleBranch` rejects generalized index `0`. -/
theorem verifyMerkleBranch_rejects_zero (leaf root : MerkleNode) :
    verifyMerkleBranch leaf 0 [] root = false := rfl

/-- At root `g = 1` with empty branch `[]`, `verifyMerkleBranch` succeeds iff `leaf = root`. -/
theorem verifyMerkleBranch_root_iff (leaf root : MerkleNode) :
    verifyMerkleBranch leaf 1 [] root = true ↔ leaf = root := by
  show merkleNodeEq leaf root = true ↔ leaf = root
  exact merkleNodeEq_iff leaf root

/-- Any Merkle branch whose length differs from `floor(log2(g))` is rejected. -/
theorem verifyMerkleBranch_rejects_wrong_depth (leaf : MerkleNode) (g : Nat)
    (branch : List (MerkleNode × Bool)) (root : MerkleNode) (d : Nat)
    (hd : gindexDepth g = some d) (hne : branch.length ≠ d) :
    verifyMerkleBranch leaf g branch root = false := by
  unfold verifyMerkleBranch
  rw [hd]
  dsimp only
  rw [decide_eq_false hne]
  rfl

/-- Exact depth-2 Merkle branch verification soundness for leaf `g = 5` (binary `101`:
    right child of node `2`, which is left child of root `1`). -/
theorem verifyMerkleBranch_depth2_leaf5_sound (leaf sibL sibR : MerkleNode) :
    let expected := MerkleNode.hashPair (MerkleNode.hashPair sibL leaf) sibR
    verifyMerkleBranch leaf 5 [(sibL, true), (sibR, false)] expected = true := by
  intro expected
  show merkleNodeEq expected expected = true
  exact merkleNodeEq_refl expected

/-- Exact `MerkleHasher::with_leaves(numLeaves)` leaf capacity equals `nextPow2 numLeaves`
    universally (`2 ^ (floor(log2(nextPow2 n)) + 1 - 1) = nextPow2 n`). -/
theorem merkleHasherLeafCapacity_eq_nextPow2 (numLeaves : Nat) :
    merkleHasherLeafCapacity numLeaves = nextPow2 numLeaves := by
  have ⟨m, heq, _, _, _⟩ := nextPow2_is_pow2_witness numLeaves
  unfold merkleHasherLeafCapacity merkleHasherTreeDepth
  rw [heq, floorLog2_two_pow m]
  rfl

/-- `MerkleHasher::with_leaves` always constructs a tree of layer depth `>= 1`. -/
theorem merkleHasherTreeDepth_ge_one (numLeaves : Nat) :
    1 ≤ merkleHasherTreeDepth numLeaves := by
  unfold merkleHasherTreeDepth
  exact Nat.succ_le_succ (Nat.zero_le (floorLog2 (nextPow2 numLeaves)))

/-- Tier-1 Normative Spec 4 Crown: `gindexDepth`, `gindexParent`, `gindexDescentSys`, and
    `verifyMerkleBranch` satisfy `GeneralizedIndexBranchSoundSpec` universally. -/
theorem generalizedIndexBranchSound_sound :
    GeneralizedIndexBranchSoundSpec gindexDepth gindexParent gindexDescentSys verifyMerkleBranch := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact gindex_rejects_zero
  · intro g hg
    exact gindexDepth_exact g hg
  · intro g hg
    exact gindexParent_strict_descent g hg
  · intro g hr
    exact gindexDescentSys_reachable_ge_one g hr
  · intro leaf root
    exact verifyMerkleBranch_rejects_zero leaf root
  · intro leaf root
    exact verifyMerkleBranch_root_iff leaf root
  · intro leaf g branch root d hd hne
    exact verifyMerkleBranch_rejects_wrong_depth leaf g branch root d hd hne

end SszMerkleCodeCert.Proofs
