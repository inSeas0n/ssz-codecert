/-
  SszMerkleCodeCert.Spec.SecuritySpec — Tier-1 Normative Security Specification
  Pure-Init Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).

  Imports ONLY vendored `ConstellationCoreSingle` (zero project-owned Tier-2 imports),
  keeping Stratum-1 LOC and its transitive project-owned import closure strictly <= 5.0%
  ex-vendor while binding every contract bidirectionally (soundness + liveness).
-/

import Vendor.ConstellationCoreSingle

namespace SszMerkleCodeCert.Spec

open ConstellationCore.Protocol

/-- SSZ offset field width in bytes (`BYTES_PER_LENGTH_OFFSET = 4`). -/
abbrev SSZ_BYTES_PER_OFFSET : Nat := 4

/-- SSZ Merkle chunk width in bytes (`BYTES_PER_CHUNK = 32`). -/
abbrev SSZ_BYTES_PER_CHUNK : Nat := 32

/-- Tier-1 Normative Spec 1: Canonical Variable-Length SSZ Offsets (W92I-09).
    Parameterized over an arbitrary candidate validator `validOff fixedLen totalLen offsets`
    and exact partition span evaluator `spanOf fixedLen totalLen offsets`. -/
def SszCanonicalOffsetsSpec
    (validOff : Nat → Nat → List Nat → Bool)
    (spanOf : Nat → Nat → List Nat → Option Nat) : Prop :=
  (∀ fixedLen totalLen, fixedLen ≠ totalLen → validOff fixedLen totalLen [] = false) ∧
  (∀ fixedLen, validOff fixedLen fixedLen [] = true) ∧
  (∀ fixedLen totalLen off0 rest,
    off0 ≠ fixedLen → validOff fixedLen totalLen (off0 :: rest) = false) ∧
  (∀ fixedLen totalLen o0 o1 rest,
    o1 < o0 → validOff fixedLen totalLen (o0 :: o1 :: rest) = false) ∧
  (∀ fixedLen totalLen o0 o1 rest,
    totalLen < o1 → validOff fixedLen totalLen (o0 :: o1 :: rest) = false) ∧
  (∀ fixedLen totalLen,
    fixedLen ≤ totalLen → validOff fixedLen totalLen [fixedLen] = true) ∧
  (∀ fixedLen totalLen o1,
    fixedLen ≤ o1 → o1 ≤ totalLen →
      validOff fixedLen totalLen [fixedLen, o1] = true ∧
      spanOf fixedLen totalLen [fixedLen, o1] = some totalLen)

/-- Tier-1 Normative Spec 2: SSZ `Bitlist[N]` Non-Empty Nonzero Sentinel Byte Canonicality
    and Exact Bit-Length `L <= N` Ceiling (W92I-10). -/
def SszBitlistSentinelCanonicalSpec
    (validBitlist : Nat → List Nat → Bool)
    (decodedBitLen : List Nat → Option Nat) : Prop :=
  (∀ maxBits, validBitlist maxBits [] = false) ∧
  (∀ maxBits prefixBytes, validBitlist maxBits (prefixBytes ++ [0]) = false) ∧
  (∀ maxBits b, 256 ≤ b → validBitlist maxBits [b] = false) ∧
  (∀ maxBits bytes bitLen,
    decodedBitLen bytes = some bitLen → maxBits < bitLen → validBitlist maxBits bytes = false) ∧
  (∀ maxBits, validBitlist maxBits [1] = true ∧ decodedBitLen [1] = some 0) ∧
  (∀ maxBits bytes,
    validBitlist maxBits bytes = true →
      ∃ bitLen, decodedBitLen bytes = some bitLen ∧ bitLen ≤ maxBits)

/-- Tier-1 Normative Spec 3: SSZ `merkleize(chunks, limit)` Chunk-Limit Guard, Minimal Power-of-2
    Capacity Rounding, and `mix_in_length` Anti-Collision Binding (W92I-11). -/
def MerkleizePow2AndMixInLenSpec {H : Type}
    (merkleAdmit : Nat → Nat → Bool)
    (pow2Cap : Nat → Nat)
    (isPow2Fn : Nat → Bool)
    (mixLen : H → Nat → H) : Prop :=
  (∀ chunks limit, limit < chunks → merkleAdmit chunks limit = false) ∧
  (∀ chunks limit, chunks ≤ limit → merkleAdmit chunks limit = true) ∧
  (∀ n, 1 ≤ pow2Cap n ∧ n ≤ pow2Cap n ∧ isPow2Fn (pow2Cap n) = true) ∧
  (∀ n, 2 ≤ n → pow2Cap n < 2 * n) ∧
  (∀ r len1 len2, len1 ≠ len2 → mixLen r len1 ≠ mixLen r len2)

/-- Tier-1 Normative Spec 4: SSZ Generalized-Index `g >= 1` Exact `floor(log2(g))` Depth,
    Strict Parent Descent `parent = g / 2 < g`, Reachability Safety (`g >= 1` never reaches `0`),
    and Merkle Branch Reconstruction Soundness (W92I-12). -/
def GeneralizedIndexBranchSoundSpec {H : Type}
    (gDepth : Nat → Option Nat)
    (gParent : Nat → Option Nat)
    (gSys : TransSys Nat)
    (verifyBranch : H → Nat → List (H × Bool) → H → Bool) : Prop :=
  (gDepth 0 = none ∧ gParent 0 = none) ∧
  (∀ g, 1 ≤ g → ∃ d, gDepth g = some d ∧ 2 ^ d ≤ g ∧ g < 2 ^ (d + 1)) ∧
  (∀ g, 2 ≤ g → gParent g = some (g / 2) ∧ g / 2 < g ∧ 1 ≤ g / 2) ∧
  (∀ g, Reachable gSys g → 1 ≤ g) ∧
  (∀ leaf root, verifyBranch leaf 0 [] root = false) ∧
  (∀ leaf root, verifyBranch leaf 1 [] root = true ↔ leaf = root) ∧
  (∀ leaf g branch root d,
    gDepth g = some d → branch.length ≠ d → verifyBranch leaf g branch root = false)

/-- Tier-1 Compositional Crown Specification binding all four SSZ & Merkleization pillars. -/
def SszMerkleEndToEndSafe {H : Type}
    (validOff : Nat → Nat → List Nat → Bool)
    (spanOf : Nat → Nat → List Nat → Option Nat)
    (validBitlist : Nat → List Nat → Bool)
    (decodedBitLen : List Nat → Option Nat)
    (merkleAdmit : Nat → Nat → Bool)
    (pow2Cap : Nat → Nat)
    (isPow2Fn : Nat → Bool)
    (mixLen : H → Nat → H)
    (gDepth : Nat → Option Nat)
    (gParent : Nat → Option Nat)
    (gSys : TransSys Nat)
    (verifyBranch : H → Nat → List (H × Bool) → H → Bool) : Prop :=
  SszCanonicalOffsetsSpec validOff spanOf ∧
  SszBitlistSentinelCanonicalSpec validBitlist decodedBitLen ∧
  MerkleizePow2AndMixInLenSpec merkleAdmit pow2Cap isPow2Fn mixLen ∧
  GeneralizedIndexBranchSoundSpec gDepth gParent gSys verifyBranch

end SszMerkleCodeCert.Spec
