/-
  SszMerkleCodeCert.Spec.VectorSchema — 128 Balanced Golden Parity Vectors (64 Accept, 64 Reject)
  Covers all four SSZ & Merkleization domains (32 vectors each: 16 accept, 16 reject) and
  reuses `ConstellationCore.WireJson` serializers for deterministic LF JSON emission.
  Pure-Init Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound).
-/

import Vendor.ConstellationCoreSingle
import SszMerkleCodeCert.Spec.SszOffsets
import SszMerkleCodeCert.Spec.BitlistModel
import SszMerkleCodeCert.Spec.MerkleizeModel
import SszMerkleCodeCert.Spec.GindexModel

namespace SszMerkleCodeCert.Spec

open ConstellationCore.WireJson

/-- Golden vector domain tag. -/
inductive SszDomain where
  | sszOffsets
  | bitlistSentinel
  | merkleizeMixin
  | gindexBranch
  deriving DecidableEq, Repr

/-- String tag for JSON serialization. -/
def SszDomain.toTag : SszDomain → String
  | .sszOffsets => "ssz_offsets"
  | .bitlistSentinel => "bitlist_sentinel"
  | .merkleizeMixin => "merkleize_mixin"
  | .gindexBranch => "gindex_branch"

/-- Structured golden parity vector row shared between Lean Tier-2 and live Rust harness. -/
structure SszGoldenVector where
  id : String
  domain : SszDomain
  mode : Nat
  arg1 : Nat
  arg2 : Nat
  arg3 : Nat
  nums : List Nat
  expectedAccept : Bool
  note : String
  deriving DecidableEq, Repr

/-- Build a canonical `2^d`-leaf Merkle tree (`d <= 4`) with leaf tags `0, 1, ..., 2^d - 1`. -/
def mkCanonicalLeaves (count : Nat) : List MerkleNode :=
  (List.range count).map MerkleNode.chunk

/-- Compute node at generalized index `idx` inside a full binary tree of `2^d` leaves. -/
def subtreeRootAt : Nat → Nat → Nat → MerkleNode
  | 0, offset, _ => MerkleNode.chunk offset
  | h + 1, offset, _ =>
    let half := 2 ^ h
    MerkleNode.hashPair (subtreeRootAt h offset 0) (subtreeRootAt h (offset + half) 0)

/-- Extract the genuine bottom-up sibling branch for leaf `pos` (`0 <= pos < 2^d`) in a tree
    of depth `d` (`subH` starts at `0`). -/
def extractBranchAux : Nat → Nat → Nat → List (MerkleNode × Bool)
  | 0, _, _ => []
  | rem + 1, subH, nodeIdx =>
    let isRight := decide (nodeIdx % 2 = 1)
    let sibNodeIdx := if isRight then nodeIdx - 1 else nodeIdx + 1
    let sibOffset := sibNodeIdx * (2 ^ subH)
    let sibRoot := subtreeRootAt subH sibOffset 0
    (sibRoot, isRight) :: extractBranchAux rem (subH + 1) (nodeIdx / 2)

/-- Extract the canonical `(leaf, branch, expectedRoot)` for generalized index `g` and tree
    depth `branchDepth` (`tamper`: `0` = honest, `1` = tampered leaf, `2` = flipped dir bit,
    `3` = tampered sibling). -/
def evalGindexVector (g branchDepth tamper : Nat) : Bool :=
  let treeDepth := if g = 0 then branchDepth else floorLog2 g
  let leafOffset := if g ≥ 2 ^ treeDepth then g - 2 ^ treeDepth else 0
  let realLeaf := MerkleNode.chunk leafOffset
  let expectedRoot := subtreeRootAt treeDepth 0 0
  let rawBranch := extractBranchAux branchDepth 0 leafOffset
  let branch :=
    match rawBranch with
    | [] => []
    | (sib, dir) :: rest =>
      if tamper = 2 then (sib, !dir) :: rest
      else if tamper = 3 then (MerkleNode.chunk 999, dir) :: rest
      else (sib, dir) :: rest
  let leaf := if tamper = 1 then MerkleNode.chunk 888 else realLeaf
  verifyMerkleBranch leaf g branch expectedRoot

/-- Evaluate a single `SszGoldenVector` directly through the Lean Tier-2 executable models. -/
def evalSszVector (v : SszGoldenVector) : Bool :=
  match v.domain with
  | .sszOffsets =>
    match v.mode with
    | 1 => checkVarListOffsets v.arg2 v.nums
    | _ => checkSszOffsets v.arg1 v.arg2 v.nums
  | .bitlistSentinel =>
    checkBitlist v.arg1 v.nums
  | .merkleizeMixin =>
    match v.mode with
    | 2 => !merkleNodeEq (variableListRoot witnessZeroChunkRoot v.arg1)
                         (variableListRoot witnessZeroChunkRoot v.arg2)
    | _ => merkleizeAdmit v.arg1 v.arg2
  | .gindexBranch =>
    evalGindexVector v.arg1 v.arg2 v.arg3

/-- Helper checking that every vector in a list agrees with its `expectedAccept` flag. -/
def allVectorsMatch : List SszGoldenVector → Bool
  | [] => true
  | v :: vs => decide (evalSszVector v = v.expectedAccept) && allVectorsMatch vs

/-- Count vectors with `expectedAccept = target`. -/
def countExpected (target : Bool) : List SszGoldenVector → Nat
  | [] => 0
  | v :: vs => (if v.expectedAccept = target then 1 else 0) + countExpected target vs

/-- Domain 1: 32 SSZ Canonical Offset Vectors (`16` accept, `16` reject).
    - `mode = 0`: container with variable `Vec<u8>` fields (`arg1 = fixedLen`, `arg2 = totalLen`, `nums = offsets`).
    - `mode = 1`: `Vec<Vec<u8>>` variable-length list (`arg1 = firstOff`, `arg2 = totalLen`, `nums = offsets`).
    - `mode = 2`: fixed-length container (`arg1 = fixedLen`, `arg2 = totalLen`, `nums = []`). -/
def offsetsVectors : List SszGoldenVector :=
  [ -- 16 ACCEPT
    { id := "OFF-01", domain := .sszOffsets, mode := 2, arg1 := 0,  arg2 := 0,  arg3 := 0, nums := [],             expectedAccept := true,  note := "fixed_empty_exact" }
  , { id := "OFF-02", domain := .sszOffsets, mode := 2, arg1 := 4,  arg2 := 4,  arg3 := 0, nums := [],             expectedAccept := true,  note := "fixed_4b_exact" }
  , { id := "OFF-03", domain := .sszOffsets, mode := 2, arg1 := 12, arg2 := 12, arg3 := 0, nums := [],             expectedAccept := true,  note := "fixed_12b_exact" }
  , { id := "OFF-04", domain := .sszOffsets, mode := 0, arg1 := 4,  arg2 := 4,  arg3 := 0, nums := [4],            expectedAccept := true,  note := "var1_empty_payload" }
  , { id := "OFF-05", domain := .sszOffsets, mode := 0, arg1 := 4,  arg2 := 10, arg3 := 0, nums := [4],            expectedAccept := true,  note := "var1_6b_payload" }
  , { id := "OFF-06", domain := .sszOffsets, mode := 0, arg1 := 12, arg2 := 20, arg3 := 0, nums := [12],           expectedAccept := true,  note := "fixed8_plus_var1" }
  , { id := "OFF-07", domain := .sszOffsets, mode := 0, arg1 := 8,  arg2 := 8,  arg3 := 0, nums := [8, 8],         expectedAccept := true,  note := "var2_both_empty" }
  , { id := "OFF-08", domain := .sszOffsets, mode := 0, arg1 := 8,  arg2 := 16, arg3 := 0, nums := [8, 12],        expectedAccept := true,  note := "var2_4b_4b" }
  , { id := "OFF-09", domain := .sszOffsets, mode := 0, arg1 := 8,  arg2 := 14, arg3 := 0, nums := [8, 14],        expectedAccept := true,  note := "var2_6b_0b" }
  , { id := "OFF-10", domain := .sszOffsets, mode := 0, arg1 := 12, arg2 := 32, arg3 := 0, nums := [12, 16, 24],   expectedAccept := true,  note := "var3_canonical_partition" }
  , { id := "OFF-11", domain := .sszOffsets, mode := 0, arg1 := 16, arg2 := 28, arg3 := 0, nums := [16, 16, 20, 28], expectedAccept := true, note := "var4_zero_and_tail_empty" }
  , { id := "OFF-12", domain := .sszOffsets, mode := 1, arg1 := 0,  arg2 := 0,  arg3 := 0, nums := [],             expectedAccept := true,  note := "varlist_empty" }
  , { id := "OFF-13", domain := .sszOffsets, mode := 1, arg1 := 4,  arg2 := 4,  arg3 := 0, nums := [4],            expectedAccept := true,  note := "varlist_1_empty_elem" }
  , { id := "OFF-14", domain := .sszOffsets, mode := 1, arg1 := 8,  arg2 := 14, arg3 := 0, nums := [8, 11],        expectedAccept := true,  note := "varlist_2_elems_3b_3b" }
  , { id := "OFF-15", domain := .sszOffsets, mode := 1, arg1 := 12, arg2 := 18, arg3 := 0, nums := [12, 12, 15],   expectedAccept := true,  note := "varlist_3_elems_0_3_3" }
  , { id := "OFF-16", domain := .sszOffsets, mode := 1, arg1 := 16, arg2 := 20, arg3 := 0, nums := [16, 17, 18, 19], expectedAccept := true, note := "varlist_4_elems_1b_each" }
    -- 16 REJECT
  , { id := "OFF-17", domain := .sszOffsets, mode := 2, arg1 := 4,  arg2 := 3,  arg3 := 0, nums := [],             expectedAccept := false, note := "fixed_truncated" }
  , { id := "OFF-18", domain := .sszOffsets, mode := 2, arg1 := 4,  arg2 := 5,  arg3 := 0, nums := [],             expectedAccept := false, note := "fixed_trailing_byte" }
  , { id := "OFF-19", domain := .sszOffsets, mode := 0, arg1 := 12, arg2 := 32, arg3 := 0, nums := [16, 20, 24],   expectedAccept := false, note := "w92i09_first_offset_gap_skip" }
  , { id := "OFF-20", domain := .sszOffsets, mode := 0, arg1 := 12, arg2 := 32, arg3 := 0, nums := [8, 16, 24],    expectedAccept := false, note := "first_offset_into_fixed_portion" }
  , { id := "OFF-21", domain := .sszOffsets, mode := 0, arg1 := 12, arg2 := 32, arg3 := 0, nums := [12, 24, 20],   expectedAccept := false, note := "w92i09_decreasing_offsets" }
  , { id := "OFF-22", domain := .sszOffsets, mode := 0, arg1 := 8,  arg2 := 20, arg3 := 0, nums := [8, 21],        expectedAccept := false, note := "second_offset_oob" }
  , { id := "OFF-23", domain := .sszOffsets, mode := 0, arg1 := 8,  arg2 := 6,  arg3 := 0, nums := [8, 8],         expectedAccept := false, note := "first_offset_exceeds_total" }
  , { id := "OFF-24", domain := .sszOffsets, mode := 0, arg1 := 8,  arg2 := 16, arg3 := 0, nums := [9, 12],        expectedAccept := false, note := "first_offset_skips_1_byte" }
  , { id := "OFF-25", domain := .sszOffsets, mode := 0, arg1 := 8,  arg2 := 16, arg3 := 0, nums := [0, 12],        expectedAccept := false, note := "first_offset_zero_into_fixed" }
  , { id := "OFF-26", domain := .sszOffsets, mode := 0, arg1 := 12, arg2 := 20, arg3 := 0, nums := [12, 15, 14],   expectedAccept := false, note := "var3_decreasing_tail" }
  , { id := "OFF-27", domain := .sszOffsets, mode := 0, arg1 := 12, arg2 := 20, arg3 := 0, nums := [12, 15, 25],   expectedAccept := false, note := "var3_oob_tail" }
  , { id := "OFF-28", domain := .sszOffsets, mode := 1, arg1 := 0,  arg2 := 4,  arg3 := 0, nums := [0],            expectedAccept := false, note := "varlist_zero_first_offset" }
  , { id := "OFF-29", domain := .sszOffsets, mode := 1, arg1 := 2,  arg2 := 4,  arg3 := 0, nums := [2],            expectedAccept := false, note := "varlist_first_offset_lt_4" }
  , { id := "OFF-30", domain := .sszOffsets, mode := 1, arg1 := 10, arg2 := 10, arg3 := 0, nums := [10, 10],       expectedAccept := false, note := "varlist_unaligned_first_offset" }
  , { id := "OFF-31", domain := .sszOffsets, mode := 1, arg1 := 12, arg2 := 16, arg3 := 0, nums := [12, 14, 12],   expectedAccept := false, note := "varlist_decreasing_offsets" }
  , { id := "OFF-32", domain := .sszOffsets, mode := 1, arg1 := 8,  arg2 := 8,  arg3 := 0, nums := [8, 9],         expectedAccept := false, note := "varlist_oob_second_offset" }
  ]

/-- Domain 2: 32 SSZ `Bitlist[N]` Sentinel Canonicality Vectors (`16` accept, `16` reject).
    `arg1 = maxBits` (`8`, `16`, or `32`), `nums = raw SSZ bytes`. -/
def bitlistVectors : List SszGoldenVector :=
  [ -- 16 ACCEPT
    { id := "BIT-01", domain := .bitlistSentinel, mode := 0, arg1 := 8,  arg2 := 0,  arg3 := 0, nums := [1],                  expectedAccept := true,  note := "u8_empty_bitlist_0x01" }
  , { id := "BIT-02", domain := .bitlistSentinel, mode := 0, arg1 := 8,  arg2 := 1,  arg3 := 0, nums := [2],                  expectedAccept := true,  note := "u8_1bit_false" }
  , { id := "BIT-03", domain := .bitlistSentinel, mode := 0, arg1 := 8,  arg2 := 1,  arg3 := 0, nums := [3],                  expectedAccept := true,  note := "u8_1bit_true" }
  , { id := "BIT-04", domain := .bitlistSentinel, mode := 0, arg1 := 8,  arg2 := 4,  arg3 := 0, nums := [21],                 expectedAccept := true,  note := "u8_4bits_0x15" }
  , { id := "BIT-05", domain := .bitlistSentinel, mode := 0, arg1 := 8,  arg2 := 7,  arg3 := 0, nums := [128],                expectedAccept := true,  note := "u8_7bits_zeros_0x80" }
  , { id := "BIT-06", domain := .bitlistSentinel, mode := 0, arg1 := 8,  arg2 := 7,  arg3 := 0, nums := [255],                expectedAccept := true,  note := "u8_7bits_ones_0xff" }
  , { id := "BIT-07", domain := .bitlistSentinel, mode := 0, arg1 := 8,  arg2 := 8,  arg3 := 0, nums := [0, 1],               expectedAccept := true,  note := "u8_exact_max_8bits_zeros" }
  , { id := "BIT-08", domain := .bitlistSentinel, mode := 0, arg1 := 8,  arg2 := 8,  arg3 := 0, nums := [170, 1],             expectedAccept := true,  note := "u8_exact_max_8bits_alt" }
  , { id := "BIT-09", domain := .bitlistSentinel, mode := 0, arg1 := 16, arg2 := 0,  arg3 := 0, nums := [1],                  expectedAccept := true,  note := "u16_empty_bitlist" }
  , { id := "BIT-10", domain := .bitlistSentinel, mode := 0, arg1 := 16, arg2 := 9,  arg3 := 0, nums := [255, 2],             expectedAccept := true,  note := "u16_9bits" }
  , { id := "BIT-11", domain := .bitlistSentinel, mode := 0, arg1 := 16, arg2 := 15, arg3 := 0, nums := [85, 255],            expectedAccept := true,  note := "u16_15bits" }
  , { id := "BIT-12", domain := .bitlistSentinel, mode := 0, arg1 := 16, arg2 := 16, arg3 := 0, nums := [18, 52, 1],          expectedAccept := true,  note := "u16_exact_max_16bits" }
  , { id := "BIT-13", domain := .bitlistSentinel, mode := 0, arg1 := 32, arg2 := 0,  arg3 := 0, nums := [1],                  expectedAccept := true,  note := "u32_empty_bitlist" }
  , { id := "BIT-14", domain := .bitlistSentinel, mode := 0, arg1 := 32, arg2 := 17, arg3 := 0, nums := [1, 2, 2],            expectedAccept := true,  note := "u32_17bits" }
  , { id := "BIT-15", domain := .bitlistSentinel, mode := 0, arg1 := 32, arg2 := 24, arg3 := 0, nums := [222, 173, 190, 1],   expectedAccept := true,  note := "u32_24bits" }
  , { id := "BIT-16", domain := .bitlistSentinel, mode := 0, arg1 := 32, arg2 := 32, arg3 := 0, nums := [255, 0, 255, 0, 1],  expectedAccept := true,  note := "u32_exact_max_32bits" }
    -- 16 REJECT
  , { id := "BIT-17", domain := .bitlistSentinel, mode := 0, arg1 := 8,  arg2 := 0,  arg3 := 0, nums := [],                   expectedAccept := false, note := "u8_empty_bytes" }
  , { id := "BIT-18", domain := .bitlistSentinel, mode := 0, arg1 := 16, arg2 := 0,  arg3 := 0, nums := [],                   expectedAccept := false, note := "u16_empty_bytes" }
  , { id := "BIT-19", domain := .bitlistSentinel, mode := 0, arg1 := 8,  arg2 := 0,  arg3 := 0, nums := [0],                  expectedAccept := false, note := "u8_single_zero_byte" }
  , { id := "BIT-20", domain := .bitlistSentinel, mode := 0, arg1 := 16, arg2 := 0,  arg3 := 0, nums := [0, 0],               expectedAccept := false, note := "u16_double_zero_bytes" }
  , { id := "BIT-21", domain := .bitlistSentinel, mode := 0, arg1 := 16, arg2 := 0,  arg3 := 0, nums := [1, 0],               expectedAccept := false, note := "w92i10_trailing_zero_sentinel" }
  , { id := "BIT-22", domain := .bitlistSentinel, mode := 0, arg1 := 16, arg2 := 0,  arg3 := 0, nums := [128, 0],             expectedAccept := false, note := "trailing_zero_after_0x80" }
  , { id := "BIT-23", domain := .bitlistSentinel, mode := 0, arg1 := 16, arg2 := 0,  arg3 := 0, nums := [255, 0],             expectedAccept := false, note := "trailing_zero_after_0xff" }
  , { id := "BIT-24", domain := .bitlistSentinel, mode := 0, arg1 := 32, arg2 := 0,  arg3 := 0, nums := [1, 0, 0],            expectedAccept := false, note := "two_trailing_zero_bytes" }
  , { id := "BIT-25", domain := .bitlistSentinel, mode := 0, arg1 := 32, arg2 := 0,  arg3 := 0, nums := [21, 2, 0],           expectedAccept := false, note := "multibyte_trailing_zero" }
  , { id := "BIT-26", domain := .bitlistSentinel, mode := 0, arg1 := 8,  arg2 := 0,  arg3 := 0, nums := [0, 2],               expectedAccept := false, note := "u8_exceeds_max_9bits" }
  , { id := "BIT-27", domain := .bitlistSentinel, mode := 0, arg1 := 8,  arg2 := 0,  arg3 := 0, nums := [255, 3],             expectedAccept := false, note := "u8_exceeds_max_9bits_set" }
  , { id := "BIT-28", domain := .bitlistSentinel, mode := 0, arg1 := 8,  arg2 := 0,  arg3 := 0, nums := [0, 128],             expectedAccept := false, note := "u8_exceeds_max_15bits" }
  , { id := "BIT-29", domain := .bitlistSentinel, mode := 0, arg1 := 8,  arg2 := 0,  arg3 := 0, nums := [0, 0, 1],            expectedAccept := false, note := "u8_exceeds_max_16bits" }
  , { id := "BIT-30", domain := .bitlistSentinel, mode := 0, arg1 := 16, arg2 := 0,  arg3 := 0, nums := [0, 0, 2],            expectedAccept := false, note := "u16_exceeds_max_17bits" }
  , { id := "BIT-31", domain := .bitlistSentinel, mode := 0, arg1 := 16, arg2 := 0,  arg3 := 0, nums := [255, 255, 128],      expectedAccept := false, note := "u16_exceeds_max_23bits" }
  , { id := "BIT-32", domain := .bitlistSentinel, mode := 0, arg1 := 32, arg2 := 0,  arg3 := 0, nums := [0, 0, 0, 0, 2],      expectedAccept := false, note := "u32_exceeds_max_33bits" }
  ]

/-- Domain 3: 32 SSZ Merkleization & `mix_in_length` Vectors (`16` accept, `16` reject).
    - `mode = 0`: `VariableList<B256, U8>` chunk-limit admission (`arg1 = chunks`, `arg2 = 8`).
    - `mode = 1`: `MerkleHasher::with_leaves(limit)` power-of-2 capacity (`arg1 = chunks`, `arg2 = pow2 limit`).
    - `mode = 2`: `mix_in_length` zero-list separation (`VariableList<u64, U16>` of len `arg1` vs `arg2`). -/
def merkleizeVectors : List SszGoldenVector :=
  [ -- 16 ACCEPT
    { id := "MRK-01", domain := .merkleizeMixin, mode := 0, arg1 := 0,  arg2 := 8,  arg3 := 0, nums := [], expectedAccept := true,  note := "varlist_u8_0_chunks" }
  , { id := "MRK-02", domain := .merkleizeMixin, mode := 0, arg1 := 1,  arg2 := 8,  arg3 := 0, nums := [], expectedAccept := true,  note := "varlist_u8_1_chunk" }
  , { id := "MRK-03", domain := .merkleizeMixin, mode := 0, arg1 := 3,  arg2 := 8,  arg3 := 0, nums := [], expectedAccept := true,  note := "varlist_u8_3_chunks" }
  , { id := "MRK-04", domain := .merkleizeMixin, mode := 0, arg1 := 8,  arg2 := 8,  arg3 := 0, nums := [], expectedAccept := true,  note := "varlist_u8_exact_8_chunks" }
  , { id := "MRK-05", domain := .merkleizeMixin, mode := 1, arg1 := 0,  arg2 := 1,  arg3 := 0, nums := [], expectedAccept := true,  note := "hasher_cap1_0_leaves" }
  , { id := "MRK-06", domain := .merkleizeMixin, mode := 1, arg1 := 1,  arg2 := 1,  arg3 := 0, nums := [], expectedAccept := true,  note := "hasher_cap1_1_leaf" }
  , { id := "MRK-07", domain := .merkleizeMixin, mode := 1, arg1 := 2,  arg2 := 2,  arg3 := 0, nums := [], expectedAccept := true,  note := "hasher_cap2_2_leaves" }
  , { id := "MRK-08", domain := .merkleizeMixin, mode := 1, arg1 := 3,  arg2 := 4,  arg3 := 0, nums := [], expectedAccept := true,  note := "hasher_cap4_3_leaves_padded" }
  , { id := "MRK-09", domain := .merkleizeMixin, mode := 1, arg1 := 4,  arg2 := 4,  arg3 := 0, nums := [], expectedAccept := true,  note := "hasher_cap4_4_leaves_full" }
  , { id := "MRK-10", domain := .merkleizeMixin, mode := 1, arg1 := 5,  arg2 := 8,  arg3 := 0, nums := [], expectedAccept := true,  note := "hasher_cap8_5_leaves_padded" }
  , { id := "MRK-11", domain := .merkleizeMixin, mode := 1, arg1 := 16, arg2 := 16, arg3 := 0, nums := [], expectedAccept := true,  note := "hasher_cap16_16_leaves_full" }
  , { id := "MRK-12", domain := .merkleizeMixin, mode := 2, arg1 := 1,  arg2 := 2,  arg3 := 0, nums := [], expectedAccept := true,  note := "w92i11_mixin_0_vs_00_distinct" }
  , { id := "MRK-13", domain := .merkleizeMixin, mode := 2, arg1 := 0,  arg2 := 1,  arg3 := 0, nums := [], expectedAccept := true,  note := "mixin_empty_vs_0_distinct" }
  , { id := "MRK-14", domain := .merkleizeMixin, mode := 2, arg1 := 0,  arg2 := 4,  arg3 := 0, nums := [], expectedAccept := true,  note := "mixin_empty_vs_full_chunk_distinct" }
  , { id := "MRK-15", domain := .merkleizeMixin, mode := 2, arg1 := 3,  arg2 := 4,  arg3 := 0, nums := [], expectedAccept := true,  note := "mixin_len3_vs_len4_distinct" }
  , { id := "MRK-16", domain := .merkleizeMixin, mode := 2, arg1 := 5,  arg2 := 8,  arg3 := 0, nums := [], expectedAccept := true,  note := "mixin_len5_vs_len8_distinct" }
    -- 16 REJECT
  , { id := "MRK-17", domain := .merkleizeMixin, mode := 0, arg1 := 9,  arg2 := 8,  arg3 := 0, nums := [], expectedAccept := false, note := "varlist_u8_9_exceeds_8" }
  , { id := "MRK-18", domain := .merkleizeMixin, mode := 0, arg1 := 10, arg2 := 8,  arg3 := 0, nums := [], expectedAccept := false, note := "varlist_u8_10_exceeds_8" }
  , { id := "MRK-19", domain := .merkleizeMixin, mode := 0, arg1 := 16, arg2 := 8,  arg3 := 0, nums := [], expectedAccept := false, note := "varlist_u8_16_exceeds_8" }
  , { id := "MRK-20", domain := .merkleizeMixin, mode := 0, arg1 := 32, arg2 := 8,  arg3 := 0, nums := [], expectedAccept := false, note := "varlist_u8_32_exceeds_8" }
  , { id := "MRK-21", domain := .merkleizeMixin, mode := 1, arg1 := 2,  arg2 := 1,  arg3 := 0, nums := [], expectedAccept := false, note := "hasher_cap1_overflow_2" }
  , { id := "MRK-22", domain := .merkleizeMixin, mode := 1, arg1 := 3,  arg2 := 2,  arg3 := 0, nums := [], expectedAccept := false, note := "hasher_cap2_overflow_3" }
  , { id := "MRK-23", domain := .merkleizeMixin, mode := 1, arg1 := 4,  arg2 := 2,  arg3 := 0, nums := [], expectedAccept := false, note := "hasher_cap2_overflow_4" }
  , { id := "MRK-24", domain := .merkleizeMixin, mode := 1, arg1 := 5,  arg2 := 4,  arg3 := 0, nums := [], expectedAccept := false, note := "hasher_cap4_overflow_5" }
  , { id := "MRK-25", domain := .merkleizeMixin, mode := 1, arg1 := 8,  arg2 := 4,  arg3 := 0, nums := [], expectedAccept := false, note := "hasher_cap4_overflow_8" }
  , { id := "MRK-26", domain := .merkleizeMixin, mode := 1, arg1 := 9,  arg2 := 8,  arg3 := 0, nums := [], expectedAccept := false, note := "hasher_cap8_overflow_9" }
  , { id := "MRK-27", domain := .merkleizeMixin, mode := 1, arg1 := 17, arg2 := 16, arg3 := 0, nums := [], expectedAccept := false, note := "hasher_cap16_overflow_17" }
  , { id := "MRK-28", domain := .merkleizeMixin, mode := 2, arg1 := 0,  arg2 := 0,  arg3 := 0, nums := [], expectedAccept := false, note := "mixin_equal_len_0_0_not_distinct" }
  , { id := "MRK-29", domain := .merkleizeMixin, mode := 2, arg1 := 1,  arg2 := 1,  arg3 := 0, nums := [], expectedAccept := false, note := "mixin_equal_len_1_1_not_distinct" }
  , { id := "MRK-30", domain := .merkleizeMixin, mode := 2, arg1 := 2,  arg2 := 2,  arg3 := 0, nums := [], expectedAccept := false, note := "mixin_equal_len_2_2_not_distinct" }
  , { id := "MRK-31", domain := .merkleizeMixin, mode := 2, arg1 := 4,  arg2 := 4,  arg3 := 0, nums := [], expectedAccept := false, note := "mixin_equal_len_4_4_not_distinct" }
  , { id := "MRK-32", domain := .merkleizeMixin, mode := 2, arg1 := 8,  arg2 := 8,  arg3 := 0, nums := [], expectedAccept := false, note := "mixin_equal_len_8_8_not_distinct" }
  ]

/-- Domain 4: 32 SSZ Generalized-Index & Merkle Branch Vectors (`16` accept, `16` reject).
    `arg1 = gindex`, `arg2 = branchDepth`, `arg3 = tamper` (`0`=honest, `1`=bad leaf, `2`=bad dir, `3`=bad sib). -/
def gindexVectors : List SszGoldenVector :=
  [ -- 16 ACCEPT
    { id := "GIX-01", domain := .gindexBranch, mode := 0, arg1 := 1,  arg2 := 0, arg3 := 0, nums := [], expectedAccept := true,  note := "root_g1_depth0" }
  , { id := "GIX-02", domain := .gindexBranch, mode := 0, arg1 := 2,  arg2 := 1, arg3 := 0, nums := [], expectedAccept := true,  note := "left_child_g2_depth1" }
  , { id := "GIX-03", domain := .gindexBranch, mode := 0, arg1 := 3,  arg2 := 1, arg3 := 0, nums := [], expectedAccept := true,  note := "right_child_g3_depth1" }
  , { id := "GIX-04", domain := .gindexBranch, mode := 0, arg1 := 4,  arg2 := 2, arg3 := 0, nums := [], expectedAccept := true,  note := "leaf_g4_depth2" }
  , { id := "GIX-05", domain := .gindexBranch, mode := 0, arg1 := 5,  arg2 := 2, arg3 := 0, nums := [], expectedAccept := true,  note := "leaf_g5_depth2" }
  , { id := "GIX-06", domain := .gindexBranch, mode := 0, arg1 := 6,  arg2 := 2, arg3 := 0, nums := [], expectedAccept := true,  note := "leaf_g6_depth2" }
  , { id := "GIX-07", domain := .gindexBranch, mode := 0, arg1 := 7,  arg2 := 2, arg3 := 0, nums := [], expectedAccept := true,  note := "leaf_g7_depth2" }
  , { id := "GIX-08", domain := .gindexBranch, mode := 0, arg1 := 8,  arg2 := 3, arg3 := 0, nums := [], expectedAccept := true,  note := "leaf_g8_depth3" }
  , { id := "GIX-09", domain := .gindexBranch, mode := 0, arg1 := 9,  arg2 := 3, arg3 := 0, nums := [], expectedAccept := true,  note := "leaf_g9_depth3" }
  , { id := "GIX-10", domain := .gindexBranch, mode := 0, arg1 := 11, arg2 := 3, arg3 := 0, nums := [], expectedAccept := true,  note := "leaf_g11_depth3" }
  , { id := "GIX-11", domain := .gindexBranch, mode := 0, arg1 := 14, arg2 := 3, arg3 := 0, nums := [], expectedAccept := true,  note := "leaf_g14_depth3" }
  , { id := "GIX-12", domain := .gindexBranch, mode := 0, arg1 := 15, arg2 := 3, arg3 := 0, nums := [], expectedAccept := true,  note := "leaf_g15_depth3" }
  , { id := "GIX-13", domain := .gindexBranch, mode := 0, arg1 := 16, arg2 := 4, arg3 := 0, nums := [], expectedAccept := true,  note := "leaf_g16_depth4" }
  , { id := "GIX-14", domain := .gindexBranch, mode := 0, arg1 := 19, arg2 := 4, arg3 := 0, nums := [], expectedAccept := true,  note := "leaf_g19_depth4" }
  , { id := "GIX-15", domain := .gindexBranch, mode := 0, arg1 := 25, arg2 := 4, arg3 := 0, nums := [], expectedAccept := true,  note := "leaf_g25_depth4" }
  , { id := "GIX-16", domain := .gindexBranch, mode := 0, arg1 := 31, arg2 := 4, arg3 := 0, nums := [], expectedAccept := true,  note := "leaf_g31_depth4" }
    -- 16 REJECT
  , { id := "GIX-17", domain := .gindexBranch, mode := 0, arg1 := 0,  arg2 := 0, arg3 := 0, nums := [], expectedAccept := false, note := "w92i12_gindex_zero_depth0" }
  , { id := "GIX-18", domain := .gindexBranch, mode := 0, arg1 := 0,  arg2 := 1, arg3 := 0, nums := [], expectedAccept := false, note := "gindex_zero_depth1" }
  , { id := "GIX-19", domain := .gindexBranch, mode := 0, arg1 := 1,  arg2 := 1, arg3 := 0, nums := [], expectedAccept := false, note := "root_g1_wrong_depth1" }
  , { id := "GIX-20", domain := .gindexBranch, mode := 0, arg1 := 2,  arg2 := 0, arg3 := 0, nums := [], expectedAccept := false, note := "g2_truncated_branch_depth0" }
  , { id := "GIX-21", domain := .gindexBranch, mode := 0, arg1 := 2,  arg2 := 2, arg3 := 0, nums := [], expectedAccept := false, note := "g2_overlong_branch_depth2" }
  , { id := "GIX-22", domain := .gindexBranch, mode := 0, arg1 := 5,  arg2 := 1, arg3 := 0, nums := [], expectedAccept := false, note := "g5_truncated_branch_depth1" }
  , { id := "GIX-23", domain := .gindexBranch, mode := 0, arg1 := 5,  arg2 := 3, arg3 := 0, nums := [], expectedAccept := false, note := "g5_overlong_branch_depth3" }
  , { id := "GIX-24", domain := .gindexBranch, mode := 0, arg1 := 9,  arg2 := 2, arg3 := 0, nums := [], expectedAccept := false, note := "g9_truncated_branch_depth2" }
  , { id := "GIX-25", domain := .gindexBranch, mode := 0, arg1 := 16, arg2 := 3, arg3 := 0, nums := [], expectedAccept := false, note := "g16_truncated_branch_depth3" }
  , { id := "GIX-26", domain := .gindexBranch, mode := 0, arg1 := 1,  arg2 := 0, arg3 := 1, nums := [], expectedAccept := false, note := "root_g1_tampered_leaf" }
  , { id := "GIX-27", domain := .gindexBranch, mode := 0, arg1 := 4,  arg2 := 2, arg3 := 1, nums := [], expectedAccept := false, note := "g4_tampered_leaf" }
  , { id := "GIX-28", domain := .gindexBranch, mode := 0, arg1 := 11, arg2 := 3, arg3 := 1, nums := [], expectedAccept := false, note := "g11_tampered_leaf" }
  , { id := "GIX-29", domain := .gindexBranch, mode := 0, arg1 := 3,  arg2 := 1, arg3 := 2, nums := [], expectedAccept := false, note := "g3_flipped_direction_bit" }
  , { id := "GIX-30", domain := .gindexBranch, mode := 0, arg1 := 5,  arg2 := 2, arg3 := 2, nums := [], expectedAccept := false, note := "g5_flipped_direction_bit" }
  , { id := "GIX-31", domain := .gindexBranch, mode := 0, arg1 := 6,  arg2 := 2, arg3 := 3, nums := [], expectedAccept := false, note := "g6_tampered_sibling" }
  , { id := "GIX-32", domain := .gindexBranch, mode := 0, arg1 := 25, arg2 := 4, arg3 := 3, nums := [], expectedAccept := false, note := "g25_tampered_sibling" }
  ]

/-- Full balanced 128-vector golden corpus (`64` accept + `64` reject). -/
def allGoldenVectors : List SszGoldenVector :=
  offsetsVectors ++ bitlistVectors ++ merkleizeVectors ++ gindexVectors

/-- Render a single `SszGoldenVector` as a compact JSON object using `ConstellationCore.WireJson`. -/
def renderSszVectorJson (v : SszGoldenVector) : String :=
  jObj
    [ "\"id\":" ++ jStr v.id
    , "\"domain\":" ++ jStr v.domain.toTag
    , "\"mode\":" ++ jNat v.mode
    , "\"arg1\":" ++ jNat v.arg1
    , "\"arg2\":" ++ jNat v.arg2
    , "\"arg3\":" ++ jNat v.arg3
    , "\"nums\":" ++ jNatList v.nums
    , "\"expected_accept\":" ++ jBool v.expectedAccept
    , "\"lean_accept\":" ++ jBool (evalSszVector v)
    , "\"note\":" ++ jStr v.note
    ]

/-- Render the complete `artifacts/golden_vectors.json` document with single trailing LF. -/
def renderGoldenCorpusJson : String :=
  let vecs := allGoldenVectors
  let total := vecs.length
  let acc := countExpected true vecs
  let rej := countExpected false vecs
  let rows := String.intercalate ",\n    " (vecs.map renderSszVectorJson)
  "{\n" ++
  "  \"schema_version\": \"ssz-golden-vectors-v1\",\n" ++
  "  \"project\": \"SszMerkleCodeCert\",\n" ++
  "  \"total_vectors\": " ++ jNat total ++ ",\n" ++
  "  \"accept_vectors\": " ++ jNat acc ++ ",\n" ++
  "  \"reject_vectors\": " ++ jNat rej ++ ",\n" ++
  "  \"vectors\": [\n    " ++ rows ++ "\n  ]\n" ++
  "}\n"

end SszMerkleCodeCert.Spec
