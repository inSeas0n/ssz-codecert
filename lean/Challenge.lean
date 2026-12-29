/-
  Challenge — Palomar Flagship Theorem & Axiom-Pin Suite for SszMerkleCodeCert.
  Contains 84 flagship theorems mirrored 1:1 with anonymous `example` blocks and `#guard_msgs` axiom pins.
  Axiom ceiling: strictly <= {propext} (0 Classical.choice, 0 Quot.sound, 0 sorryAx).
-/

import SszMerkleCodeCert

example := @SszMerkleCodeCert.BugInjection.M01_SszNonMonotonicOrGapOffset.disproof_buggy_violates_spec
/-- info: 'SszMerkleCodeCert.BugInjection.M01_SszNonMonotonicOrGapOffset.disproof_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.BugInjection.M01_SszNonMonotonicOrGapOffset.disproof_buggy_violates_spec

example := @SszMerkleCodeCert.BugInjection.M02_BitlistTrailingZeroSentinel.disproof_buggy_violates_spec
/-- info: 'SszMerkleCodeCert.BugInjection.M02_BitlistTrailingZeroSentinel.disproof_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.BugInjection.M02_BitlistTrailingZeroSentinel.disproof_buggy_violates_spec

example := @SszMerkleCodeCert.BugInjection.M03_TreeHashSkipMixInLength.disproof_buggy_violates_spec
/-- info: 'SszMerkleCodeCert.BugInjection.M03_TreeHashSkipMixInLength.disproof_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.BugInjection.M03_TreeHashSkipMixInLength.disproof_buggy_violates_spec

example := @SszMerkleCodeCert.BugInjection.M04_GindexZeroOrWrongDepth.disproof_buggy_hasher_violates_merkleize_spec
/-- info: 'SszMerkleCodeCert.BugInjection.M04_GindexZeroOrWrongDepth.disproof_buggy_hasher_violates_merkleize_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.BugInjection.M04_GindexZeroOrWrongDepth.disproof_buggy_hasher_violates_merkleize_spec

example := @SszMerkleCodeCert.BugInjection.M04_GindexZeroOrWrongDepth.disproof_buggy_violates_spec
/-- info: 'SszMerkleCodeCert.BugInjection.M04_GindexZeroOrWrongDepth.disproof_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.BugInjection.M04_GindexZeroOrWrongDepth.disproof_buggy_violates_spec

example := @SszMerkleCodeCert.BugInjection.all_bug_slots_pass
/-- info: 'SszMerkleCodeCert.BugInjection.all_bug_slots_pass' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.BugInjection.all_bug_slots_pass

example := @SszMerkleCodeCert.Proofs.allVectorsMatch_append
/-- info: 'SszMerkleCodeCert.Proofs.allVectorsMatch_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.allVectorsMatch_append

example := @SszMerkleCodeCert.Proofs.bitlistDecodedBitLen_empty
/-- info: 'SszMerkleCodeCert.Proofs.bitlistDecodedBitLen_empty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.bitlistDecodedBitLen_empty

example := @SszMerkleCodeCert.Proofs.bitlistDecodedBitLen_rejects_trailing_zero
/-- info: 'SszMerkleCodeCert.Proofs.bitlistDecodedBitLen_rejects_trailing_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.bitlistDecodedBitLen_rejects_trailing_zero

example := @SszMerkleCodeCert.Proofs.bitlistEncodedByteLen_eight_bit_boundary
/-- info: 'SszMerkleCodeCert.Proofs.bitlistEncodedByteLen_eight_bit_boundary' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.bitlistEncodedByteLen_eight_bit_boundary

example := @SszMerkleCodeCert.Proofs.bitlistEncodedByteLen_eq_div_add_one
/-- info: 'SszMerkleCodeCert.Proofs.bitlistEncodedByteLen_eq_div_add_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.bitlistEncodedByteLen_eq_div_add_one

example := @SszMerkleCodeCert.Proofs.bitlistEncodedByteLen_ge_one
/-- info: 'SszMerkleCodeCert.Proofs.bitlistEncodedByteLen_ge_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.bitlistEncodedByteLen_ge_one

example := @SszMerkleCodeCert.Proofs.bitlistVectors_stats
/-- info: 'SszMerkleCodeCert.Proofs.bitlistVectors_stats' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.bitlistVectors_stats

example := @SszMerkleCodeCert.Proofs.checkBitlist_accepts_canonical_empty
/-- info: 'SszMerkleCodeCert.Proofs.checkBitlist_accepts_canonical_empty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.checkBitlist_accepts_canonical_empty

example := @SszMerkleCodeCert.Proofs.checkBitlist_rejects_byte_oob
/-- info: 'SszMerkleCodeCert.Proofs.checkBitlist_rejects_byte_oob' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.checkBitlist_rejects_byte_oob

example := @SszMerkleCodeCert.Proofs.checkBitlist_rejects_empty
/-- info: 'SszMerkleCodeCert.Proofs.checkBitlist_rejects_empty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.checkBitlist_rejects_empty

example := @SszMerkleCodeCert.Proofs.checkBitlist_rejects_exceeding_max
/-- info: 'SszMerkleCodeCert.Proofs.checkBitlist_rejects_exceeding_max' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.checkBitlist_rejects_exceeding_max

example := @SszMerkleCodeCert.Proofs.checkBitlist_rejects_trailing_zero
/-- info: 'SszMerkleCodeCert.Proofs.checkBitlist_rejects_trailing_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.checkBitlist_rejects_trailing_zero

example := @SszMerkleCodeCert.Proofs.checkBitlist_sound_extract
/-- info: 'SszMerkleCodeCert.Proofs.checkBitlist_sound_extract' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.checkBitlist_sound_extract

example := @SszMerkleCodeCert.Proofs.checkSszOffsets_accepts_pair_with_span
/-- info: 'SszMerkleCodeCert.Proofs.checkSszOffsets_accepts_pair_with_span' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.checkSszOffsets_accepts_pair_with_span

example := @SszMerkleCodeCert.Proofs.checkSszOffsets_accepts_single
/-- info: 'SszMerkleCodeCert.Proofs.checkSszOffsets_accepts_single' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.checkSszOffsets_accepts_single

example := @SszMerkleCodeCert.Proofs.checkSszOffsets_empty_accepts_exact
/-- info: 'SszMerkleCodeCert.Proofs.checkSszOffsets_empty_accepts_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.checkSszOffsets_empty_accepts_exact

example := @SszMerkleCodeCert.Proofs.checkSszOffsets_empty_rejects_mismatch
/-- info: 'SszMerkleCodeCert.Proofs.checkSszOffsets_empty_rejects_mismatch' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.checkSszOffsets_empty_rejects_mismatch

example := @SszMerkleCodeCert.Proofs.checkSszOffsets_rejects_bad_first_offset
/-- info: 'SszMerkleCodeCert.Proofs.checkSszOffsets_rejects_bad_first_offset' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.checkSszOffsets_rejects_bad_first_offset

example := @SszMerkleCodeCert.Proofs.checkSszOffsets_rejects_decreasing
/-- info: 'SszMerkleCodeCert.Proofs.checkSszOffsets_rejects_decreasing' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.checkSszOffsets_rejects_decreasing

example := @SszMerkleCodeCert.Proofs.checkSszOffsets_rejects_oob
/-- info: 'SszMerkleCodeCert.Proofs.checkSszOffsets_rejects_oob' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.checkSszOffsets_rejects_oob

example := @SszMerkleCodeCert.Proofs.checkVarListOffsets_empty_iff_zero
/-- info: 'SszMerkleCodeCert.Proofs.checkVarListOffsets_empty_iff_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.checkVarListOffsets_empty_iff_zero

example := @SszMerkleCodeCert.Proofs.checkVarListOffsets_rejects_small_first
/-- info: 'SszMerkleCodeCert.Proofs.checkVarListOffsets_rejects_small_first' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.checkVarListOffsets_rejects_small_first

example := @SszMerkleCodeCert.Proofs.checkVarListOffsets_rejects_unaligned
/-- info: 'SszMerkleCodeCert.Proofs.checkVarListOffsets_rejects_unaligned' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.checkVarListOffsets_rejects_unaligned

example := @SszMerkleCodeCert.Proofs.countExpected_append
/-- info: 'SszMerkleCodeCert.Proofs.countExpected_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.countExpected_append

example := @SszMerkleCodeCert.Proofs.floorLog2Aux_bounds
/-- info: 'SszMerkleCodeCert.Proofs.floorLog2Aux_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.floorLog2Aux_bounds

example := @SszMerkleCodeCert.Proofs.floorLog2_exact
/-- info: 'SszMerkleCodeCert.Proofs.floorLog2_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.floorLog2_exact

example := @SszMerkleCodeCert.Proofs.floorLog2_two_pow
/-- info: 'SszMerkleCodeCert.Proofs.floorLog2_two_pow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.floorLog2_two_pow

example := @SszMerkleCodeCert.Proofs.generalizedIndexBranchSound_sound
/-- info: 'SszMerkleCodeCert.Proofs.generalizedIndexBranchSound_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.generalizedIndexBranchSound_sound

example := @SszMerkleCodeCert.Proofs.gindexDepth_exact
/-- info: 'SszMerkleCodeCert.Proofs.gindexDepth_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.gindexDepth_exact

example := @SszMerkleCodeCert.Proofs.gindexDescentSys_reachable_ge_one
/-- info: 'SszMerkleCodeCert.Proofs.gindexDescentSys_reachable_ge_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.gindexDescentSys_reachable_ge_one

example := @SszMerkleCodeCert.Proofs.gindexParent_strict_descent
/-- info: 'SszMerkleCodeCert.Proofs.gindexParent_strict_descent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.gindexParent_strict_descent

example := @SszMerkleCodeCert.Proofs.gindexVectors_stats
/-- info: 'SszMerkleCodeCert.Proofs.gindexVectors_stats' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.gindexVectors_stats

example := @SszMerkleCodeCert.Proofs.gindex_rejects_zero
/-- info: 'SszMerkleCodeCert.Proofs.gindex_rejects_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.gindex_rejects_zero

example := @SszMerkleCodeCert.Proofs.gindex_root_depth_zero
/-- info: 'SszMerkleCodeCert.Proofs.gindex_root_depth_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.gindex_root_depth_zero

example := @SszMerkleCodeCert.Proofs.golden_vectors_all_match_expected
/-- info: 'SszMerkleCodeCert.Proofs.golden_vectors_all_match_expected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.golden_vectors_all_match_expected

example := @SszMerkleCodeCert.Proofs.golden_vectors_balanced_64_accept
/-- info: 'SszMerkleCodeCert.Proofs.golden_vectors_balanced_64_accept' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.golden_vectors_balanced_64_accept

example := @SszMerkleCodeCert.Proofs.golden_vectors_balanced_64_reject
/-- info: 'SszMerkleCodeCert.Proofs.golden_vectors_balanced_64_reject' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.golden_vectors_balanced_64_reject

example := @SszMerkleCodeCert.Proofs.golden_vectors_total_128
/-- info: 'SszMerkleCodeCert.Proofs.golden_vectors_total_128' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.golden_vectors_total_128

example := @SszMerkleCodeCert.Proofs.highestBitPosByte_lt_eight
/-- info: 'SszMerkleCodeCert.Proofs.highestBitPosByte_lt_eight' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.highestBitPosByte_lt_eight

example := @SszMerkleCodeCert.Proofs.isPow2Aux_two_pow
/-- info: 'SszMerkleCodeCert.Proofs.isPow2Aux_two_pow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.isPow2Aux_two_pow

example := @SszMerkleCodeCert.Proofs.isPow2_two_pow
/-- info: 'SszMerkleCodeCert.Proofs.isPow2_two_pow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.isPow2_two_pow

example := @SszMerkleCodeCert.Proofs.lastOptAux_append_singleton
/-- info: 'SszMerkleCodeCert.Proofs.lastOptAux_append_singleton' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.lastOptAux_append_singleton

example := @SszMerkleCodeCert.Proofs.lastOpt_append_singleton
/-- info: 'SszMerkleCodeCert.Proofs.lastOpt_append_singleton' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.lastOpt_append_singleton

example := @SszMerkleCodeCert.Proofs.lt_two_pow_self
/-- info: 'SszMerkleCodeCert.Proofs.lt_two_pow_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.lt_two_pow_self

example := @SszMerkleCodeCert.Proofs.merkleHasherLeafCapacity_eq_nextPow2
/-- info: 'SszMerkleCodeCert.Proofs.merkleHasherLeafCapacity_eq_nextPow2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.merkleHasherLeafCapacity_eq_nextPow2

example := @SszMerkleCodeCert.Proofs.merkleHasherTreeDepth_ge_one
/-- info: 'SszMerkleCodeCert.Proofs.merkleHasherTreeDepth_ge_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.merkleHasherTreeDepth_ge_one

example := @SszMerkleCodeCert.Proofs.merkleNodeEq_iff
/-- info: 'SszMerkleCodeCert.Proofs.merkleNodeEq_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.merkleNodeEq_iff

example := @SszMerkleCodeCert.Proofs.merkleNodeEq_refl
/-- info: 'SszMerkleCodeCert.Proofs.merkleNodeEq_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.merkleNodeEq_refl

example := @SszMerkleCodeCert.Proofs.merkleNodeEq_sound
/-- info: 'SszMerkleCodeCert.Proofs.merkleNodeEq_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.merkleNodeEq_sound

example := @SszMerkleCodeCert.Proofs.merkleizeAdmit_accepts_within_limit
/-- info: 'SszMerkleCodeCert.Proofs.merkleizeAdmit_accepts_within_limit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.merkleizeAdmit_accepts_within_limit

example := @SszMerkleCodeCert.Proofs.merkleizeAdmit_rejects_over_limit
/-- info: 'SszMerkleCodeCert.Proofs.merkleizeAdmit_rejects_over_limit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.merkleizeAdmit_rejects_over_limit

example := @SszMerkleCodeCert.Proofs.merkleizePow2AndMixInLen_sound
/-- info: 'SszMerkleCodeCert.Proofs.merkleizePow2AndMixInLen_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.merkleizePow2AndMixInLen_sound

example := @SszMerkleCodeCert.Proofs.merkleizeVectors_stats
/-- info: 'SszMerkleCodeCert.Proofs.merkleizeVectors_stats' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.merkleizeVectors_stats

example := @SszMerkleCodeCert.Proofs.mixInLength_anti_collision
/-- info: 'SszMerkleCodeCert.Proofs.mixInLength_anti_collision' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.mixInLength_anti_collision

example := @SszMerkleCodeCert.Proofs.mixInLength_injective_root
/-- info: 'SszMerkleCodeCert.Proofs.mixInLength_injective_root' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.mixInLength_injective_root

example := @SszMerkleCodeCert.Proofs.nextPow2Aux_exact
/-- info: 'SszMerkleCodeCert.Proofs.nextPow2Aux_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.nextPow2Aux_exact

example := @SszMerkleCodeCert.Proofs.nextPow2_bounds_and_isPow2
/-- info: 'SszMerkleCodeCert.Proofs.nextPow2_bounds_and_isPow2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.nextPow2_bounds_and_isPow2

example := @SszMerkleCodeCert.Proofs.nextPow2_is_pow2_witness
/-- info: 'SszMerkleCodeCert.Proofs.nextPow2_is_pow2_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.nextPow2_is_pow2_witness

example := @SszMerkleCodeCert.Proofs.nextPow2_minimal
/-- info: 'SszMerkleCodeCert.Proofs.nextPow2_minimal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.nextPow2_minimal

example := @SszMerkleCodeCert.Proofs.offsetsVectors_stats
/-- info: 'SszMerkleCodeCert.Proofs.offsetsVectors_stats' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.offsetsVectors_stats

example := @SszMerkleCodeCert.Proofs.one_le_two_pow
/-- info: 'SszMerkleCodeCert.Proofs.one_le_two_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.one_le_two_pow

example := @SszMerkleCodeCert.Proofs.packedChunkCount_u64_boundaries
/-- info: 'SszMerkleCodeCert.Proofs.packedChunkCount_u64_boundaries' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.packedChunkCount_u64_boundaries

example := @SszMerkleCodeCert.Proofs.sanitizeOffset_accepts_canonical
/-- info: 'SszMerkleCodeCert.Proofs.sanitizeOffset_accepts_canonical' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.sanitizeOffset_accepts_canonical

example := @SszMerkleCodeCert.Proofs.sanitizeOffset_rejects_decreasing
/-- info: 'SszMerkleCodeCert.Proofs.sanitizeOffset_rejects_decreasing' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.sanitizeOffset_rejects_decreasing

example := @SszMerkleCodeCert.Proofs.sanitizeOffset_rejects_into_fixed
/-- info: 'SszMerkleCodeCert.Proofs.sanitizeOffset_rejects_into_fixed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.sanitizeOffset_rejects_into_fixed

example := @SszMerkleCodeCert.Proofs.sanitizeOffset_rejects_oob
/-- info: 'SszMerkleCodeCert.Proofs.sanitizeOffset_rejects_oob' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.sanitizeOffset_rejects_oob

example := @SszMerkleCodeCert.Proofs.sanitizeOffset_rejects_skip_variable
/-- info: 'SszMerkleCodeCert.Proofs.sanitizeOffset_rejects_skip_variable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.sanitizeOffset_rejects_skip_variable

example := @SszMerkleCodeCert.Proofs.sszBitlistSentinelCanonical_sound
/-- info: 'SszMerkleCodeCert.Proofs.sszBitlistSentinelCanonical_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.sszBitlistSentinelCanonical_sound

example := @SszMerkleCodeCert.Proofs.sszCanonicalOffsets_sound
/-- info: 'SszMerkleCodeCert.Proofs.sszCanonicalOffsets_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.sszCanonicalOffsets_sound

example := @SszMerkleCodeCert.Proofs.sszPartitionSpan_exact_of_valid
/-- info: 'SszMerkleCodeCert.Proofs.sszPartitionSpan_exact_of_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.sszPartitionSpan_exact_of_valid

example := @SszMerkleCodeCert.Proofs.ssz_merkle_end_to_end_security_sound
/-- info: 'SszMerkleCodeCert.Proofs.ssz_merkle_end_to_end_security_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.ssz_merkle_end_to_end_security_sound

example := @SszMerkleCodeCert.Proofs.ssz_merkle_nonvacuity_full_spec_inhabited
/-- info: 'SszMerkleCodeCert.Proofs.ssz_merkle_nonvacuity_full_spec_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.ssz_merkle_nonvacuity_full_spec_inhabited

example := @SszMerkleCodeCert.Proofs.sumNat_sliceWidthsFrom_exact
/-- info: 'SszMerkleCodeCert.Proofs.sumNat_sliceWidthsFrom_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.sumNat_sliceWidthsFrom_exact

example := @SszMerkleCodeCert.Proofs.variableListRoot_separates_zero_lists
/-- info: 'SszMerkleCodeCert.Proofs.variableListRoot_separates_zero_lists' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.variableListRoot_separates_zero_lists

example := @SszMerkleCodeCert.Proofs.verifyMerkleBranch_depth2_leaf5_sound
/-- info: 'SszMerkleCodeCert.Proofs.verifyMerkleBranch_depth2_leaf5_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.verifyMerkleBranch_depth2_leaf5_sound

example := @SszMerkleCodeCert.Proofs.verifyMerkleBranch_rejects_wrong_depth
/-- info: 'SszMerkleCodeCert.Proofs.verifyMerkleBranch_rejects_wrong_depth' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.verifyMerkleBranch_rejects_wrong_depth

example := @SszMerkleCodeCert.Proofs.verifyMerkleBranch_rejects_zero
/-- info: 'SszMerkleCodeCert.Proofs.verifyMerkleBranch_rejects_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.verifyMerkleBranch_rejects_zero

example := @SszMerkleCodeCert.Proofs.verifyMerkleBranch_root_iff
/-- info: 'SszMerkleCodeCert.Proofs.verifyMerkleBranch_root_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SszMerkleCodeCert.Proofs.verifyMerkleBranch_root_iff
