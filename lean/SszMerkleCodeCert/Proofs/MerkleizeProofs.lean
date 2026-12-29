/-
  SszMerkleCodeCert.Proofs.MerkleizeProofs — Constructive Zero-Axiom Proofs for SSZ Merkleization
  Pure-Init Lean 4.37.0 (zero local definitions -> Kernel #6 PASS_TRUSTED_CLOSURE, zero axioms).
-/

import SszMerkleCodeCert.Spec.MerkleizeModel

namespace SszMerkleCodeCert.Proofs

open SszMerkleCodeCert.Spec

private theorem ite_of_true {α : Type} {c : Prop} [h : Decidable c] (hc : c) (a b : α) :
    (if c then a else b) = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse hnc => exact False.elim (hnc hc)

private theorem ite_of_false {α : Type} {c : Prop} [h : Decidable c] (hnc : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  cases h with
  | isTrue hc => exact False.elim (hnc hc)
  | isFalse _ => rfl

/-- Reflexivity of structural `merkleNodeEq` (zero axioms). -/
theorem merkleNodeEq_refl : ∀ a : MerkleNode, merkleNodeEq a a = true
  | .zero _ => decide_eq_true rfl
  | .chunk _ => decide_eq_true rfl
  | .hashPair l r => by
    show (merkleNodeEq l l && merkleNodeEq r r) = true
    rw [merkleNodeEq_refl l, merkleNodeEq_refl r]
    rfl
  | .mixInLen d _ => by
    show (merkleNodeEq d d && decide (_ = _)) = true
    rw [merkleNodeEq_refl d, decide_eq_true rfl]
    rfl

/-- Soundness of structural `merkleNodeEq`: `merkleNodeEq a b = true → a = b` (zero axioms). -/
theorem merkleNodeEq_sound : ∀ (a b : MerkleNode), merkleNodeEq a b = true → a = b
  | .zero h1, .zero h2, h => congrArg MerkleNode.zero (of_decide_eq_true h)
  | .chunk t1, .chunk t2, h => congrArg MerkleNode.chunk (of_decide_eq_true h)
  | .hashPair l1 r1, .hashPair l2 r2, h => by
    dsimp only [merkleNodeEq] at h
    cases hl : merkleNodeEq l1 l2 with
    | false => rw [hl] at h; cases h
    | true =>
      rw [hl] at h
      have heql := merkleNodeEq_sound l1 l2 hl
      have heqr := merkleNodeEq_sound r1 r2 h
      rw [heql, heqr]
  | .mixInLen d1 n1, .mixInLen d2 n2, h => by
    dsimp only [merkleNodeEq] at h
    cases hd : merkleNodeEq d1 d2 with
    | false => rw [hd] at h; cases h
    | true =>
      rw [hd] at h
      have heqd := merkleNodeEq_sound d1 d2 hd
      have heqn := of_decide_eq_true h
      rw [heqd, heqn]
  | .zero _, .chunk _, h => Bool.noConfusion h
  | .zero _, .hashPair _ _, h => Bool.noConfusion h
  | .zero _, .mixInLen _ _, h => Bool.noConfusion h
  | .chunk _, .zero _, h => Bool.noConfusion h
  | .chunk _, .hashPair _ _, h => Bool.noConfusion h
  | .chunk _, .mixInLen _ _, h => Bool.noConfusion h
  | .hashPair _ _, .zero _, h => Bool.noConfusion h
  | .hashPair _ _, .chunk _, h => Bool.noConfusion h
  | .hashPair _ _, .mixInLen _ _, h => Bool.noConfusion h
  | .mixInLen _ _, .zero _, h => Bool.noConfusion h
  | .mixInLen _ _, .chunk _, h => Bool.noConfusion h
  | .mixInLen _ _, .hashPair _ _, h => Bool.noConfusion h

/-- Exact iff characterization of `merkleNodeEq` (zero axioms). -/
theorem merkleNodeEq_iff (a b : MerkleNode) : merkleNodeEq a b = true ↔ a = b :=
  ⟨merkleNodeEq_sound a b, fun h => h ▸ merkleNodeEq_refl a⟩

/-- Every power of two `2 ^ k` is positive (`1 <= 2 ^ k`). -/
theorem one_le_two_pow : ∀ k : Nat, 1 ≤ 2 ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    have ih := one_le_two_pow k
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := rfl
    rw [hpow, Nat.mul_two]
    exact Nat.le_trans ih (Nat.le_add_right (2 ^ k) (2 ^ k))

/-- Strict exponential dominance `k < 2 ^ k` for every `k : Nat`. -/
theorem lt_two_pow_self : ∀ k : Nat, k < 2 ^ k
  | 0 => Nat.lt_succ_self 0
  | k + 1 => by
    have ih := lt_two_pow_self k
    have hpos := one_le_two_pow k
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := rfl
    rw [hpow, Nat.mul_two]
    exact Nat.add_lt_add_of_lt_of_le ih hpos

/-- `isPow2Aux fuel (2 ^ k) = true` whenever `2 ^ k <= fuel`. -/
theorem isPow2Aux_two_pow : ∀ (k fuel : Nat), 2 ^ k ≤ fuel → isPow2Aux fuel (2 ^ k) = true
  | 0, fuel, h => by
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 h)
    | succ f => rfl
  | k + 1, fuel, h => by
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (one_le_two_pow (k + 1)) h))
    | succ f =>
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := rfl
      have hpos : 1 ≤ 2 ^ k := one_le_two_pow k
      have hge2 : 2 ≤ 2 ^ (k + 1) := by
        rw [hpow, Nat.mul_two]
        exact Nat.add_le_add hpos hpos
      have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
        rw [hpow]
        exact Nat.mul_div_cancel (2 ^ k) (by decide : 0 < 2)
      have hmod : 2 ^ (k + 1) % 2 = 0 := by
        rw [hpow]
        exact Nat.mul_mod_left (2 ^ k) 2
      have hle_succ : 2 ^ k + 1 ≤ f + 1 := by
        have h1 : 2 ^ k + 1 ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left hpos (2 ^ k)
        have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [hpow, Nat.mul_two]
        rw [h2] at h1
        exact Nat.le_trans h1 h
      have hsub : 2 ^ k ≤ f := Nat.le_of_succ_le_succ hle_succ
      cases hv : 2 ^ (k + 1) with
      | zero =>
        rw [hv] at hge2
        exact False.elim (Nat.not_succ_le_zero 1 hge2)
      | succ m =>
        cases m with
        | zero =>
          rw [hv] at hge2
          exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hge2))
        | succ m' =>
          show (if (m' + 2) % 2 = 0 then isPow2Aux f ((m' + 2) / 2) else false) = true
          have hmod' : (m' + 2) % 2 = 0 := by rw [← hv]; exact hmod
          have hdiv' : (m' + 2) / 2 = 2 ^ k := by rw [← hv]; exact hdiv
          split
          · rw [hdiv']
            exact isPow2Aux_two_pow k f hsub
          · exact False.elim (‹¬ (m' + 2) % 2 = 0› hmod')

/-- Every power of two `2 ^ k` satisfies `isPow2 (2 ^ k) = true`. -/
theorem isPow2_two_pow (k : Nat) : isPow2 (2 ^ k) = true :=
  isPow2Aux_two_pow k (2 ^ k) (Nat.le_refl (2 ^ k))

/-- Inductive invariant of `nextPow2Aux`: produces an exact power `2 ^ m >= target`
    with minimal tightness `2 ^ m < 2 * target` whenever `2 <= target`. -/
theorem nextPow2Aux_exact : ∀ (fuel k target : Nat),
    target ≤ 2 ^ (k + fuel) →
    (k = 0 ∨ 2 ^ (k - 1) < target) →
    ∃ m, nextPow2Aux fuel (2 ^ k) target = 2 ^ m ∧
      target ≤ 2 ^ m ∧
      (2 ≤ target → 2 ^ m < 2 * target)
  | 0, k, target, hfuel, hlt => by
    have hf0 : target ≤ 2 ^ k := by rw [Nat.add_zero] at hfuel; exact hfuel
    refine ⟨k, rfl, hf0, ?_⟩
    intro h2
    cases hlt with
    | inl hk0 =>
      rw [hk0] at hf0
      exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2) hf0)
    | inr hprev =>
      cases k with
      | zero =>
        exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2) hf0)
      | succ k' =>
        have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by
          show 2 ^ k' * 2 = 2 * 2 ^ k'
          exact Nat.mul_comm (2 ^ k') 2
        rw [hpow]
        exact Nat.mul_lt_mul_of_pos_left hprev (by decide : 0 < 2)
  | fuel + 1, k, target, hfuel, hlt => by
    dsimp only [nextPow2Aux]
    cases hdec : decide (target ≤ 2 ^ k) with
    | true =>
      have hle : target ≤ 2 ^ k := of_decide_eq_true hdec
      rw [ite_of_true hle]
      refine ⟨k, rfl, hle, ?_⟩
      intro h2
      cases hlt with
      | inl hk0 =>
        rw [hk0] at hle
        exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2) hle)
      | inr hprev =>
        cases k with
        | zero =>
          exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2) hle)
        | succ k' =>
          have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by
            show 2 ^ k' * 2 = 2 * 2 ^ k'
            exact Nat.mul_comm (2 ^ k') 2
          rw [hpow]
          exact Nat.mul_lt_mul_of_pos_left hprev (by decide : 0 < 2)
    | false =>
      have hnot : ¬ (target ≤ 2 ^ k) := of_decide_eq_false hdec
      rw [ite_of_false hnot]
      have hmul : 2 * 2 ^ k = 2 ^ (k + 1) := by
        show 2 * 2 ^ k = 2 ^ k * 2
        exact Nat.mul_comm 2 (2 ^ k)
      rw [hmul]
      have hfuel' : target ≤ 2 ^ (k + 1 + fuel) := by
        have heq : k + 1 + fuel = k + (fuel + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 fuel]
        rw [heq]
        exact hfuel
      have hlt' : k + 1 = 0 ∨ 2 ^ (k + 1 - 1) < target :=
        Or.inr (Nat.gt_of_not_le hnot)
      exact nextPow2Aux_exact fuel (k + 1) target hfuel' hlt'

/-- Universal power-of-2 witness theorem for `nextPow2 n`. -/
theorem nextPow2_is_pow2_witness (n : Nat) :
    ∃ m, nextPow2 n = 2 ^ m ∧ 1 ≤ 2 ^ m ∧ n ≤ 2 ^ m ∧ (2 ≤ n → 2 ^ m < 2 * n) := by
  dsimp only [nextPow2]
  cases hdec : decide (n ≤ 1) with
  | true =>
    have hle1 : n ≤ 1 := of_decide_eq_true hdec
    rw [ite_of_true hle1]
    refine ⟨0, rfl, Nat.le_refl 1, hle1, ?_⟩
    intro h2
    exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2) hle1)
  | false =>
    have hnot : ¬ (n ≤ 1) := of_decide_eq_false hdec
    rw [ite_of_false hnot]
    have hdom : n ≤ 2 ^ (0 + n) := by
      rw [Nat.zero_add]
      exact Nat.le_of_lt (lt_two_pow_self n)
    have ⟨m, heq, hge, hmin⟩ := nextPow2Aux_exact n 0 n hdom (Or.inl rfl)
    exact ⟨m, heq, one_le_two_pow m, hge, hmin⟩

/-- `nextPow2 n` satisfies `1 <= nextPow2 n`, `n <= nextPow2 n`, and `isPow2 (nextPow2 n) = true`. -/
theorem nextPow2_bounds_and_isPow2 (n : Nat) :
    1 ≤ nextPow2 n ∧ n ≤ nextPow2 n ∧ isPow2 (nextPow2 n) = true := by
  have ⟨m, heq, h1, hge, _⟩ := nextPow2_is_pow2_witness n
  rw [heq]
  exact ⟨h1, hge, isPow2_two_pow m⟩

/-- Minimality of `nextPow2 n`: for every `n >= 2`, `nextPow2 n < 2 * n`. -/
theorem nextPow2_minimal (n : Nat) (h2 : 2 ≤ n) : nextPow2 n < 2 * n := by
  have ⟨m, heq, _, _, hmin⟩ := nextPow2_is_pow2_witness n
  rw [heq]
  exact hmin h2

/-- `merkleizeAdmit` rejects any chunk count exceeding `limit`. -/
theorem merkleizeAdmit_rejects_over_limit (chunks limit : Nat) (hgt : limit < chunks) :
    merkleizeAdmit chunks limit = false := by
  unfold merkleizeAdmit
  exact decide_eq_false (Nat.not_le_of_gt hgt)

/-- `merkleizeAdmit` accepts any chunk count within `limit`. -/
theorem merkleizeAdmit_accepts_within_limit (chunks limit : Nat) (hle : chunks ≤ limit) :
    merkleizeAdmit chunks limit = true := by
  unfold merkleizeAdmit
  exact decide_eq_true hle

/-- `mixInLength` is strictly injective in list length: distinct lengths NEVER collide
    even on identical underlying Merkle data roots. -/
theorem mixInLength_anti_collision (r : MerkleNode) (len1 len2 : Nat) (hne : len1 ≠ len2) :
    mixInLength r len1 ≠ mixInLength r len2 := by
  intro heq
  unfold mixInLength at heq
  injection heq with _ hlen
  exact hne hlen

/-- `mixInLength` is also injective in data root: distinct data roots never collide at equal length. -/
theorem mixInLength_injective_root (r1 r2 : MerkleNode) (len : Nat) (hne : r1 ≠ r2) :
    mixInLength r1 len ≠ mixInLength r2 len := by
  intro heq
  unfold mixInLength at heq
  injection heq with hroot _
  exact hne hroot

/-- Canonical `VariableList` separates `[0]` (len 1) from `[0, 0]` (len 2) despite identical
    zero-chunk data root. -/
theorem variableListRoot_separates_zero_lists :
    variableListRoot witnessZeroChunkRoot 1 ≠ variableListRoot witnessZeroChunkRoot 2 :=
  mixInLength_anti_collision witnessZeroChunkRoot 1 2 (by decide)

/-- Packing ceiling check: `itemCount = 0` produces `0` chunks; `1..4` `u64` items pack into `1`
    chunk, while `5` `u64` items require `2` chunks (`tree_hash_packing_factor = 4`). -/
theorem packedChunkCount_u64_boundaries :
    packedChunkCount 0 8 = 0 ∧
    packedChunkCount 1 8 = 1 ∧
    packedChunkCount 4 8 = 1 ∧
    packedChunkCount 5 8 = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Tier-1 Normative Spec 3 Crown: `merkleizeAdmit`, `nextPow2`, `isPow2`, and `mixInLength`
    satisfy `MerkleizePow2AndMixInLenSpec` universally. -/
theorem merkleizePow2AndMixInLen_sound :
    MerkleizePow2AndMixInLenSpec merkleizeAdmit nextPow2 isPow2 mixInLength := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro chunks limit hgt
    exact merkleizeAdmit_rejects_over_limit chunks limit hgt
  · intro chunks limit hle
    exact merkleizeAdmit_accepts_within_limit chunks limit hle
  · intro n
    exact nextPow2_bounds_and_isPow2 n
  · intro n h2
    exact nextPow2_minimal n h2
  · intro r len1 len2 hne
    exact mixInLength_anti_collision r len1 len2 hne

end SszMerkleCodeCert.Proofs
