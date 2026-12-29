/-
  SszMerkleCodeCert.Spec.SszOffsets — Tier-2 Executable Model of Ethereum SSZ Canonical Offsets
  Mirrors `sigp/ethereum_ssz` (`ssz/src/decode.rs::sanitize_offset` & `SszDecoderBuilder::finalize`,
  and `ssz/src/decode/impls.rs::decode_list_of_variable_length_items`).
  Pure-Init Lean 4.37.0 (zero Mathlib, zero axioms).
-/

import SszMerkleCodeCert.Spec.SecuritySpec

namespace SszMerkleCodeCert.Spec

/-- Structured error codes matching `ssz::DecodeError` offset diagnostics. -/
inductive SszOffsetErr where
  | invalidByteLength
  | offsetIntoFixedPortion
  | offsetSkipsVariableBytes
  | offsetsAreDecreasing
  | offsetOutOfBounds
  | invalidListFixedBytesLen
  deriving DecidableEq, Repr

/-- Exact mirror of `ssz::decode::sanitize_offset`. -/
def sanitizeOffset (offset : Nat) (prevOffset : Option Nat)
    (numBytes : Nat) (numFixedBytes : Option Nat) : Except SszOffsetErr Nat :=
  match numFixedBytes with
  | some fixed =>
    if offset < fixed then
      .error .offsetIntoFixedPortion
    else if prevOffset.isNone && offset != fixed then
      .error .offsetSkipsVariableBytes
    else if offset > numBytes then
      .error .offsetOutOfBounds
    else
      match prevOffset with
      | some prev =>
        if prev > offset then .error .offsetsAreDecreasing else .ok offset
      | none => .ok offset
  | none =>
    if offset > numBytes then
      .error .offsetOutOfBounds
    else
      match prevOffset with
      | some prev =>
        if prev > offset then .error .offsetsAreDecreasing else .ok offset
      | none => .ok offset

/-- Check monotonicity and upper bound for the tail offsets `[o1, o2, ...]` starting from `prev`. -/
def checkOffsetChain (prev totalLen : Nat) : List Nat → Bool
  | [] => prev ≤ totalLen
  | o :: rest =>
    if decide (prev ≤ o) && decide (o ≤ totalLen) then
      checkOffsetChain o totalLen rest
    else
      false

/-- Canonical SSZ container variable-length offset validator:
    - If `offsets = []`, container is fixed-length and MUST satisfy `fixedLen == totalLen`.
    - If `offsets = off0 :: rest`, `off0 == fixedLen`, `off0 <= totalLen`, and every
      consecutive pair satisfies `off_i <= off_{i+1} <= totalLen`. -/
def checkSszOffsets (fixedLen totalLen : Nat) : List Nat → Bool
  | [] => decide (fixedLen = totalLen)
  | off0 :: rest =>
    if decide (off0 = fixedLen) && decide (off0 ≤ totalLen) then
      checkOffsetChain off0 totalLen rest
    else
      false

/-- Compute variable-length slice widths `[o1 - o0, o2 - o1, ..., totalLen - o_{k-1}]`. -/
def sliceWidthsFrom (prev totalLen : Nat) : List Nat → List Nat
  | [] => [totalLen - prev]
  | o :: rest => (o - prev) :: sliceWidthsFrom o totalLen rest

/-- Sum of a `List Nat`. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-- Exact zero-gap partition span evaluator: returns `some (fixedLen + sum(sliceWidths))`
    whenever `checkSszOffsets fixedLen totalLen offsets = true`, else `none`. -/
def sszPartitionSpan (fixedLen totalLen : Nat) (offsets : List Nat) : Option Nat :=
  if checkSszOffsets fixedLen totalLen offsets then
    match offsets with
    | [] => some fixedLen
    | off0 :: rest => some (fixedLen + sumNat (sliceWidthsFrom off0 totalLen rest))
  else
    none

/-- Canonical variable-length list header validator matching
    `ssz::decode::impls::decode_list_of_variable_length_items`:
    - Empty bytes (`totalLen == 0`, `offsets == []`) is valid empty list.
    - Non-empty list requires `firstOffset >= 4`, `firstOffset % 4 == 0`,
      `offsets.length == firstOffset / 4`, and canonical offset chain from `firstOffset`. -/
def checkVarListOffsets (totalLen : Nat) (offsets : List Nat) : Bool :=
  match offsets with
  | [] => decide (totalLen = 0)
  | firstOff :: _ =>
    decide (SSZ_BYTES_PER_OFFSET ≤ firstOff) &&
    decide (firstOff % SSZ_BYTES_PER_OFFSET = 0) &&
    decide (offsets.length = firstOff / SSZ_BYTES_PER_OFFSET) &&
    checkSszOffsets firstOff totalLen offsets

/-- Buggy M01 offset validator modeling `mutants/m01_ssz_allow_non_monotonic_or_gap_offset.diff`:
    drops the `off0 == fixedLen` gap guard (`OffsetSkipsVariableBytes`) and drops monotonicity
    (`OffsetsAreDecreasing`), checking only `fixedLen <= o <= totalLen`. -/
def buggyCheckSszOffsetsAllowGapOrNonMono (fixedLen totalLen : Nat) : List Nat → Bool
  | [] => decide (fixedLen = totalLen)
  | off0 :: rest =>
    decide (fixedLen ≤ off0) && decide (off0 ≤ totalLen) &&
    rest.all (fun o => decide (fixedLen ≤ o) && decide (o ≤ totalLen))

end SszMerkleCodeCert.Spec
