/-
  SszMerkleCodeCert.Proofs.SszOffsetsProofs — Constructive Zero-Axiom Proofs for SSZ Canonical Offsets
  Pure-Init Lean 4.37.0 (zero local definitions -> Kernel #6 PASS_TRUSTED_CLOSURE, zero axioms).
-/

import SszMerkleCodeCert.Spec.SszOffsets

namespace SszMerkleCodeCert.Proofs

open SszMerkleCodeCert.Spec

/-- Fixed-length containers with `offsets = []` reject any length mismatch. -/
theorem checkSszOffsets_empty_rejects_mismatch (fixedLen totalLen : Nat)
    (hne : fixedLen ≠ totalLen) :
    checkSszOffsets fixedLen totalLen [] = false := by
  unfold checkSszOffsets
  exact decide_eq_false hne

/-- Fixed-length containers with `offsets = []` accept exact `fixedLen = totalLen`. -/
theorem checkSszOffsets_empty_accepts_exact (fixedLen : Nat) :
    checkSszOffsets fixedLen fixedLen [] = true := by
  unfold checkSszOffsets
  exact decide_eq_true rfl

/-- Variable-length containers reject any first offset not equal to `fixedLen`
    (blocking both overlap into fixed bytes and skipped unparsed gap bytes). -/
theorem checkSszOffsets_rejects_bad_first_offset (fixedLen totalLen off0 : Nat)
    (rest : List Nat) (hne : off0 ≠ fixedLen) :
    checkSszOffsets fixedLen totalLen (off0 :: rest) = false := by
  dsimp only [checkSszOffsets]
  rw [decide_eq_false hne]
  rfl

/-- Variable-length containers reject any strictly decreasing adjacent offset pair `o1 < o0`. -/
theorem checkSszOffsets_rejects_decreasing (fixedLen totalLen o0 o1 : Nat)
    (rest : List Nat) (hlt : o1 < o0) :
    checkSszOffsets fixedLen totalLen (o0 :: o1 :: rest) = false := by
  dsimp only [checkSszOffsets]
  cases h1 : decide (o0 = fixedLen) with
  | false => rfl
  | true =>
    cases h2 : decide (o0 ≤ totalLen) with
    | false => rfl
    | true =>
      dsimp only [Bool.and_true, ↓reduceIte, checkOffsetChain]
      rw [decide_eq_false (Nat.not_le_of_gt hlt)]
      rfl

/-- Variable-length containers reject any offset exceeding `totalLen` (out-of-bounds). -/
theorem checkSszOffsets_rejects_oob (fixedLen totalLen o0 o1 : Nat)
    (rest : List Nat) (hoob : totalLen < o1) :
    checkSszOffsets fixedLen totalLen (o0 :: o1 :: rest) = false := by
  dsimp only [checkSszOffsets]
  cases h1 : decide (o0 = fixedLen) with
  | false => rfl
  | true =>
    cases h2 : decide (o0 ≤ totalLen) with
    | false => rfl
    | true =>
      dsimp only [Bool.and_true, ↓reduceIte, checkOffsetChain]
      rw [decide_eq_false (Nat.not_le_of_gt hoob)]
      cases decide (o0 ≤ o1) <;> rfl

/-- Single variable-length field container accepts canonical `[fixedLen]` when `fixedLen <= totalLen`. -/
theorem checkSszOffsets_accepts_single (fixedLen totalLen : Nat) (hle : fixedLen ≤ totalLen) :
    checkSszOffsets fixedLen totalLen [fixedLen] = true := by
  dsimp only [checkSszOffsets]
  rw [decide_eq_true rfl, decide_eq_true hle]
  dsimp only [Bool.and_true, ↓reduceIte, checkOffsetChain]
  exact decide_eq_true hle

/-- Universal zero-gap partition lemma for any valid offset chain of arbitrary length. -/
theorem sumNat_sliceWidthsFrom_exact (totalLen : Nat) :
    ∀ (rest : List Nat) (prev : Nat),
      checkOffsetChain prev totalLen rest = true →
      prev + sumNat (sliceWidthsFrom prev totalLen rest) = totalLen
  | [], prev, h => by
    dsimp only [checkOffsetChain] at h
    have hle : prev ≤ totalLen := of_decide_eq_true h
    show prev + ((totalLen - prev) + 0) = totalLen
    rw [Nat.add_zero]
    exact Nat.add_sub_of_le hle
  | o :: tail, prev, h => by
    dsimp only [checkOffsetChain] at h
    cases h1 : decide (prev ≤ o) with
    | false => rw [h1] at h; cases h
    | true =>
      cases h2 : decide (o ≤ totalLen) with
      | false => rw [h1, h2] at h; cases h
      | true =>
        rw [h1, h2] at h
        have hpo : prev ≤ o := of_decide_eq_true h1
        have htail : checkOffsetChain o totalLen tail = true := h
        have ih := sumNat_sliceWidthsFrom_exact totalLen tail o htail
        show prev + ((o - prev) + sumNat (sliceWidthsFrom o totalLen tail)) = totalLen
        rw [← Nat.add_assoc, Nat.add_sub_of_le hpo]
        exact ih

/-- Every accepted SSZ offset table forms an exact zero-gap partition summing to `totalLen`. -/
theorem sszPartitionSpan_exact_of_valid (fixedLen totalLen : Nat) (offsets : List Nat)
    (h : checkSszOffsets fixedLen totalLen offsets = true) :
    sszPartitionSpan fixedLen totalLen offsets = some totalLen := by
  dsimp only [sszPartitionSpan]
  rw [h]
  cases offsets with
  | nil =>
    dsimp only [checkSszOffsets] at h
    exact congrArg some (of_decide_eq_true h)
  | cons off0 rest =>
    dsimp only [checkSszOffsets] at h
    cases h1 : decide (off0 = fixedLen) with
    | false => rw [h1] at h; cases h
    | true =>
      cases h2 : decide (off0 ≤ totalLen) with
      | false => rw [h1, h2] at h; cases h
      | true =>
        rw [h1, h2] at h
        have heq : off0 = fixedLen := of_decide_eq_true h1
        have hsum := sumNat_sliceWidthsFrom_exact totalLen rest off0 h
        rw [← heq]
        exact congrArg some hsum

/-- Two-field variable container liveness and exact zero-gap span proof. -/
theorem checkSszOffsets_accepts_pair_with_span (fixedLen totalLen o1 : Nat)
    (h1 : fixedLen ≤ o1) (h2 : o1 ≤ totalLen) :
    checkSszOffsets fixedLen totalLen [fixedLen, o1] = true ∧
    sszPartitionSpan fixedLen totalLen [fixedLen, o1] = some totalLen := by
  have hft : fixedLen ≤ totalLen := Nat.le_trans h1 h2
  have hvalid : checkSszOffsets fixedLen totalLen [fixedLen, o1] = true := by
    dsimp only [checkSszOffsets]
    rw [decide_eq_true rfl, decide_eq_true hft]
    dsimp only [Bool.and_true, ↓reduceIte, checkOffsetChain]
    rw [decide_eq_true h1, decide_eq_true h2]
    rfl
  exact ⟨hvalid, sszPartitionSpan_exact_of_valid fixedLen totalLen [fixedLen, o1] hvalid⟩

/-- `sanitizeOffset` rejects offsets pointing backwards into the fixed-length portion. -/
theorem sanitizeOffset_rejects_into_fixed (offset numBytes fixed : Nat) (prev : Option Nat)
    (hlt : offset < fixed) :
    sanitizeOffset offset prev numBytes (some fixed) = .error .offsetIntoFixedPortion := by
  dsimp only [sanitizeOffset]
  split
  · rfl
  · contradiction

/-- `sanitizeOffset` rejects a first offset that skips variable bytes (`offset > fixed`). -/
theorem sanitizeOffset_rejects_skip_variable (offset numBytes fixed : Nat)
    (hgt : fixed < offset) :
    sanitizeOffset offset none numBytes (some fixed) = .error .offsetSkipsVariableBytes := by
  dsimp only [sanitizeOffset]
  split
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt hgt) ‹offset < fixed›)
  · split
    · rfl
    · have hne : (offset != fixed) = true := by
        show (!decide (offset = fixed)) = true
        rw [decide_eq_false (Nat.ne_of_gt hgt)]
        rfl
      exact False.elim (‹¬ ((Option.none : Option Nat).isNone && (offset != fixed)) = true› hne)

/-- `sanitizeOffset` rejects out-of-bounds offsets (`offset > numBytes`). -/
theorem sanitizeOffset_rejects_oob (offset numBytes : Nat) (prev : Option Nat)
    (hoob : numBytes < offset) :
    sanitizeOffset offset prev numBytes none = .error .offsetOutOfBounds := by
  dsimp only [sanitizeOffset]
  split
  · rfl
  · contradiction

/-- `sanitizeOffset` rejects decreasing offsets (`prev > offset`). -/
theorem sanitizeOffset_rejects_decreasing (offset prev numBytes : Nat)
    (hle : offset ≤ numBytes) (hdec : offset < prev) :
    sanitizeOffset offset (some prev) numBytes none = .error .offsetsAreDecreasing := by
  dsimp only [sanitizeOffset]
  split
  · exact False.elim (Nat.not_lt_of_ge hle ‹offset > numBytes›)
  · rfl

/-- `sanitizeOffset` accepts a canonical monotonic in-bounds offset. -/
theorem sanitizeOffset_accepts_canonical (offset prev numBytes fixed : Nat)
    (h1 : fixed ≤ prev) (h2 : prev ≤ offset) (h3 : offset ≤ numBytes) :
    sanitizeOffset offset (some prev) numBytes (some fixed) = .ok offset := by
  dsimp only [sanitizeOffset]
  have hfo : fixed ≤ offset := Nat.le_trans h1 h2
  split
  · exact False.elim (Nat.not_lt_of_ge hfo ‹offset < fixed›)
  · split
    · rename_i hbad
      exact Bool.noConfusion hbad
    · split
      · exact False.elim (Nat.not_lt_of_ge h3 ‹offset > numBytes›)
      · split
        · exact False.elim (Nat.not_lt_of_ge h2 ‹prev > offset›)
        · rfl

/-- Empty variable-length list accepts `0` bytes and rejects non-zero trailing bytes. -/
theorem checkVarListOffsets_empty_iff_zero (totalLen : Nat) :
    checkVarListOffsets totalLen [] = decide (totalLen = 0) := rfl

/-- Variable-length list rejects any first offset `< 4` (cannot encode even 1 offset). -/
theorem checkVarListOffsets_rejects_small_first (totalLen firstOff : Nat) (rest : List Nat)
    (hlt : firstOff < SSZ_BYTES_PER_OFFSET) :
    checkVarListOffsets totalLen (firstOff :: rest) = false := by
  dsimp only [checkVarListOffsets]
  rw [decide_eq_false (Nat.not_le_of_gt hlt)]
  rfl

/-- Variable-length list rejects any first offset not divisible by `4`. -/
theorem checkVarListOffsets_rejects_unaligned (totalLen firstOff : Nat) (rest : List Nat)
    (hmod : firstOff % SSZ_BYTES_PER_OFFSET ≠ 0) :
    checkVarListOffsets totalLen (firstOff :: rest) = false := by
  dsimp only [checkVarListOffsets]
  rw [decide_eq_false hmod]
  cases decide (SSZ_BYTES_PER_OFFSET ≤ firstOff) <;> rfl

/-- Tier-1 Normative Spec 1 Crown: `checkSszOffsets` & `sszPartitionSpan` satisfy
    `SszCanonicalOffsetsSpec` universally across all container lengths and offset lists. -/
theorem sszCanonicalOffsets_sound :
    SszCanonicalOffsetsSpec checkSszOffsets sszPartitionSpan := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fixedLen totalLen hne
    exact checkSszOffsets_empty_rejects_mismatch fixedLen totalLen hne
  · intro fixedLen
    exact checkSszOffsets_empty_accepts_exact fixedLen
  · intro fixedLen totalLen off0 rest hne
    exact checkSszOffsets_rejects_bad_first_offset fixedLen totalLen off0 rest hne
  · intro fixedLen totalLen o0 o1 rest hlt
    exact checkSszOffsets_rejects_decreasing fixedLen totalLen o0 o1 rest hlt
  · intro fixedLen totalLen o0 o1 rest hoob
    exact checkSszOffsets_rejects_oob fixedLen totalLen o0 o1 rest hoob
  · intro fixedLen totalLen hle
    exact checkSszOffsets_accepts_single fixedLen totalLen hle
  · intro fixedLen totalLen o1 h1 h2
    exact checkSszOffsets_accepts_pair_with_span fixedLen totalLen o1 h1 h2

end SszMerkleCodeCert.Proofs
