/-
  SszMerkleCodeCert.Spec.BitlistModel — Tier-2 Executable Model of Ethereum SSZ `Bitlist[N]`
  Mirrors `sigp/ethereum_ssz` (`ssz/src/bitfield.rs::Bitfield<Variable<N>>::from_bytes`).
  Pure-Init Lean 4.37.0 (zero Mathlib, zero axioms).
-/

import SszMerkleCodeCert.Spec.SecuritySpec

namespace SszMerkleCodeCert.Spec

/-- Highest set bit position `0..7` in a nonzero byte `1 <= b <= 255`.
    Returns `0` for `b = 0` or `b = 1` (callers guard `1 <= b <= 255`). -/
def highestBitPosByte (b : Nat) : Nat :=
  if 128 ≤ b then 7
  else if 64 ≤ b then 6
  else if 32 ≤ b then 5
  else if 16 ≤ b then 4
  else if 8 ≤ b then 3
  else if 4 ≤ b then 2
  else if 2 ≤ b then 1
  else 0

/-- Check that every element of a byte list is a valid `u8` (`< 256`). -/
def allValidBytes : List Nat → Bool
  | [] => true
  | b :: rest => decide (b < 256) && allValidBytes rest

/-- Pure structural tail-recursive helper returning the final element of a non-empty list. -/
def lastOptAux (cur : Nat) : List Nat → Nat
  | [] => cur
  | x :: xs => lastOptAux x xs

/-- Last element of a list, if non-empty (100% structural, zero axioms). -/
def lastOpt : List Nat → Option Nat
  | [] => none
  | x :: xs => some (lastOptAux x xs)

/-- Canonical SSZ `Bitlist` decoded bit-length from raw serialized bytes:
    - Rejects empty list `[]`.
    - Rejects any byte `>= 256`.
    - Rejects trailing zero sentinel byte (`last == 0`).
    - Otherwise returns `some ((bytes.length - 1) * 8 + highestBitPosByte last)`. -/
def bitlistDecodedBitLen (bytes : List Nat) : Option Nat :=
  if !allValidBytes bytes then
    none
  else
    match lastOpt bytes with
    | none => none
    | some last =>
      if last = 0 then
        none
      else
        some ((bytes.length - 1) * 8 + highestBitPosByte last)

/-- Canonical SSZ `Bitlist[maxBits]` validator matching `BitList<N>::from_ssz_bytes`. -/
def checkBitlist (maxBits : Nat) (bytes : List Nat) : Bool :=
  match bitlistDecodedBitLen bytes with
  | none => false
  | some bitLen => decide (bitLen ≤ maxBits)

/-- Minimal byte count required to encode a `Bitlist` of `bitLen` data bits plus sentinel bit. -/
def bitlistEncodedByteLen (bitLen : Nat) : Nat :=
  (bitLen + 1 + 7) / 8

/-- Scan backwards for the highest nonzero byte (ignoring trailing `0x00` bytes).
    Used strictly by the buggy M02 mutant model. -/
def lastNonZeroRev : List Nat → Nat → Option (Nat × Nat)
  | [], _ => none
  | b :: rest, idx =>
    match lastNonZeroRev rest (idx + 1) with
    | some res => some res
    | none => if b = 0 then none else some (idx, b)

/-- Buggy M02 bitlist validator modeling `mutants/m02_bitlist_allow_trailing_zero_sentinel.diff`:
    omits the `len / 8 + 1 == bytes_len` trailing-zero sentinel check, accepting
    non-canonical trailing `0x00` padding bytes (e.g., `[0x01, 0x00]`). -/
def buggyCheckBitlistAllowTrailingZero (maxBits : Nat) (bytes : List Nat) : Bool :=
  if !allValidBytes bytes then
    false
  else
    match lastNonZeroRev bytes 0 with
    | none => false
    | some (idx, b) => decide (idx * 8 + highestBitPosByte b ≤ maxBits)

end SszMerkleCodeCert.Spec
