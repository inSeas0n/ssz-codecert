/-
  SszMerkleCodeCert.Proofs.BitlistProofs — Constructive Zero-Axiom Proofs for SSZ `Bitlist[N]`
  Pure-Init Lean 4.37.0 (zero local definitions -> Kernel #6 PASS_TRUSTED_CLOSURE, zero axioms).
-/

import SszMerkleCodeCert.Spec.BitlistModel

namespace SszMerkleCodeCert.Proofs

open SszMerkleCodeCert.Spec

/-- Helper: `lastOptAux` over `xs ++ [a]` always evaluates to `a`. -/
theorem lastOptAux_append_singleton : ∀ (cur : Nat) (xs : List Nat) (a : Nat),
    lastOptAux cur (xs ++ [a]) = a
  | _, [], _ => rfl
  | _, x :: xs, a => lastOptAux_append_singleton x xs a

/-- Appending a single trailing element `a` always makes `lastOpt` return `some a`. -/
theorem lastOpt_append_singleton : ∀ (xs : List Nat) (a : Nat),
    lastOpt (xs ++ [a]) = some a
  | [], _ => rfl
  | x :: xs, a => congrArg some (lastOptAux_append_singleton x xs a)

/-- `highestBitPosByte` always lies strictly below `8`. -/
theorem highestBitPosByte_lt_eight (b : Nat) : highestBitPosByte b < 8 := by
  unfold highestBitPosByte
  split
  · decide
  · split
    · decide
    · split
      · decide
      · split
        · decide
        · split
          · decide
          · split
            · decide
            · split
              · decide
              · decide

/-- Empty byte sequence has no sentinel bit and fails `bitlistDecodedBitLen`. -/
theorem bitlistDecodedBitLen_empty : bitlistDecodedBitLen [] = none := rfl

/-- Empty byte sequence is rejected by `checkBitlist` for every capacity `maxBits`. -/
theorem checkBitlist_rejects_empty (maxBits : Nat) : checkBitlist maxBits [] = false := rfl

/-- Any byte sequence ending with a trailing `0x00` byte is rejected as non-canonical. -/
theorem bitlistDecodedBitLen_rejects_trailing_zero (prefixBytes : List Nat) :
    bitlistDecodedBitLen (prefixBytes ++ [0]) = none := by
  unfold bitlistDecodedBitLen
  cases h : allValidBytes (prefixBytes ++ [0]) with
  | false => rfl
  | true =>
    show (match lastOpt (prefixBytes ++ [0]) with
      | none => none
      | some last => if last = 0 then none else some (((prefixBytes ++ [0]).length - 1) * 8 + highestBitPosByte last)) = none
    rw [lastOpt_append_singleton]
    rfl

/-- `checkBitlist` rejects every byte sequence with a trailing `0x00` byte (blocks malleability). -/
theorem checkBitlist_rejects_trailing_zero (maxBits : Nat) (prefixBytes : List Nat) :
    checkBitlist maxBits (prefixBytes ++ [0]) = false := by
  unfold checkBitlist
  rw [bitlistDecodedBitLen_rejects_trailing_zero]

/-- `checkBitlist` rejects any out-of-range byte (`b >= 256`). -/
theorem checkBitlist_rejects_byte_oob (maxBits b : Nat) (hb : 256 ≤ b) :
    checkBitlist maxBits [b] = false := by
  unfold checkBitlist bitlistDecodedBitLen allValidBytes
  rw [decide_eq_false (Nat.not_lt_of_ge hb)]
  rfl

/-- `checkBitlist` rejects any bitlist whose sentinel-decoded length exceeds `maxBits`. -/
theorem checkBitlist_rejects_exceeding_max (maxBits : Nat) (bytes : List Nat) (bitLen : Nat)
    (hdec : bitlistDecodedBitLen bytes = some bitLen) (hgt : maxBits < bitLen) :
    checkBitlist maxBits bytes = false := by
  unfold checkBitlist
  rw [hdec]
  exact decide_eq_false (Nat.not_le_of_gt hgt)

/-- Canonical empty bitlist `[0x01]` is accepted for every `maxBits` with decoded length `0`. -/
theorem checkBitlist_accepts_canonical_empty (maxBits : Nat) :
    checkBitlist maxBits [1] = true ∧ bitlistDecodedBitLen [1] = some 0 := by
  have hdec : bitlistDecodedBitLen [1] = some 0 := rfl
  refine ⟨?_, hdec⟩
  unfold checkBitlist
  rw [hdec]
  exact decide_eq_true (Nat.zero_le maxBits)

/-- Every accepted bitlist has a well-defined decoded bit length `bitLen <= maxBits`. -/
theorem checkBitlist_sound_extract (maxBits : Nat) (bytes : List Nat)
    (h : checkBitlist maxBits bytes = true) :
    ∃ bitLen, bitlistDecodedBitLen bytes = some bitLen ∧ bitLen ≤ maxBits := by
  unfold checkBitlist at h
  cases hdec : bitlistDecodedBitLen bytes with
  | none => rw [hdec] at h; cases h
  | some bitLen =>
    rw [hdec] at h
    exact ⟨bitLen, rfl, of_decide_eq_true h⟩

/-- Exact formula: `bitlistEncodedByteLen bitLen = bitLen / 8 + 1` matching
    `sigp/ethereum_ssz` (`len / 8 + 1 == bytes_len`). -/
theorem bitlistEncodedByteLen_eq_div_add_one (bitLen : Nat) :
    bitlistEncodedByteLen bitLen = bitLen / 8 + 1 := by
  unfold bitlistEncodedByteLen
  show (bitLen + 1 + 7) / 8 = bitLen / 8 + 1
  rw [Nat.add_assoc, show (1 : Nat) + 7 = 8 from rfl]
  exact Nat.add_div_right bitLen (by decide : 0 < 8)

/-- Encoded `Bitlist` byte length is always at least `1` (sentinel bit occupies at least 1 byte). -/
theorem bitlistEncodedByteLen_ge_one (bitLen : Nat) : 1 ≤ bitlistEncodedByteLen bitLen := by
  rw [bitlistEncodedByteLen_eq_div_add_one]
  exact Nat.succ_le_succ (Nat.zero_le (bitLen / 8))

/-- Exact byte-boundary step: `7` data bits fit in `1` byte (`0x80..0xff`), while `8` data bits
    require `2` bytes (`[data, 0x01]`). -/
theorem bitlistEncodedByteLen_eight_bit_boundary :
    bitlistEncodedByteLen 0 = 1 ∧
    bitlistEncodedByteLen 7 = 1 ∧
    bitlistEncodedByteLen 8 = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Tier-1 Normative Spec 2 Crown: `checkBitlist` & `bitlistDecodedBitLen` satisfy
    `SszBitlistSentinelCanonicalSpec` universally. -/
theorem sszBitlistSentinelCanonical_sound :
    SszBitlistSentinelCanonicalSpec checkBitlist bitlistDecodedBitLen := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro maxBits
    exact checkBitlist_rejects_empty maxBits
  · intro maxBits prefixBytes
    exact checkBitlist_rejects_trailing_zero maxBits prefixBytes
  · intro maxBits b hb
    exact checkBitlist_rejects_byte_oob maxBits b hb
  · intro maxBits bytes bitLen hdec hgt
    exact checkBitlist_rejects_exceeding_max maxBits bytes bitLen hdec hgt
  · intro maxBits
    exact checkBitlist_accepts_canonical_empty maxBits
  · intro maxBits bytes h
    exact checkBitlist_sound_extract maxBits bytes h

end SszMerkleCodeCert.Proofs
