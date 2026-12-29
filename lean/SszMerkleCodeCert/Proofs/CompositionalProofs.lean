/-
  SszMerkleCodeCert.Proofs.CompositionalProofs — End-to-End Crown Theorem, Full-Spec Non-Vacuity
  Inhabitant (ESC-05), and Balanced 128-Vector Corpus Proofs.
  Pure-Init Lean 4.37.0 (zero local definitions -> Kernel #6 PASS_TRUSTED_CLOSURE, <= {propext}).
-/

import SszMerkleCodeCert.Proofs.SszOffsetsProofs
import SszMerkleCodeCert.Proofs.BitlistProofs
import SszMerkleCodeCert.Proofs.MerkleizeProofs
import SszMerkleCodeCert.Proofs.GindexProofs
import SszMerkleCodeCert.Spec.VectorSchema

namespace SszMerkleCodeCert.Proofs

open ConstellationCore.Protocol
open SszMerkleCodeCert.Spec

/-- Compositional End-to-End Crown Theorem binding all four Ethereum Consensus SSZ &
    Merkleization Tier-1 specifications simultaneously within `<= {propext}`. -/
theorem ssz_merkle_end_to_end_security_sound :
    SszMerkleEndToEndSafe
      checkSszOffsets
      sszPartitionSpan
      checkBitlist
      bitlistDecodedBitLen
      merkleizeAdmit
      nextPow2
      isPow2
      mixInLength
      gindexDepth
      gindexParent
      gindexDescentSys
      verifyMerkleBranch :=
  ⟨sszCanonicalOffsets_sound,
   sszBitlistSentinelCanonical_sound,
   merkleizePow2AndMixInLen_sound,
   generalizedIndexBranchSound_sound⟩

/-- Full-Spec ESC-05 Non-Vacuity Inhabitant: explicitly instantiates the entire Tier-1
    compositional specification `SszMerkleEndToEndSafe` with concrete executable Tier-2 functions. -/
theorem ssz_merkle_nonvacuity_full_spec_inhabited :
    ∃ (validOff : Nat → Nat → List Nat → Bool)
      (spanOf : Nat → Nat → List Nat → Option Nat)
      (validBitlist : Nat → List Nat → Bool)
      (decodedBitLen : List Nat → Option Nat)
      (mAdmit : Nat → Nat → Bool)
      (p2Cap : Nat → Nat)
      (p2Fn : Nat → Bool)
      (mixLen : MerkleNode → Nat → MerkleNode)
      (gDepth : Nat → Option Nat)
      (gParent : Nat → Option Nat)
      (gSys : TransSys Nat)
      (vBranch : MerkleNode → Nat → List (MerkleNode × Bool) → MerkleNode → Bool),
      SszMerkleEndToEndSafe validOff spanOf validBitlist decodedBitLen
        mAdmit p2Cap p2Fn mixLen gDepth gParent gSys vBranch :=
  ⟨checkSszOffsets, sszPartitionSpan, checkBitlist, bitlistDecodedBitLen,
   merkleizeAdmit, nextPow2, isPow2, mixInLength,
   gindexDepth, gindexParent, gindexDescentSys, verifyMerkleBranch,
   ssz_merkle_end_to_end_security_sound⟩

/-- Helper lemma: `countExpected` distributes over list concatenation (zero axioms). -/
theorem countExpected_append (target : Bool) :
    ∀ (xs ys : List SszGoldenVector),
      countExpected target (xs ++ ys) = countExpected target xs + countExpected target ys
  | [], _ => (Nat.zero_add _).symm
  | v :: vs, ys => by
    show (if v.expectedAccept = target then 1 else 0) + countExpected target (vs ++ ys) =
         ((if v.expectedAccept = target then 1 else 0) + countExpected target vs) + countExpected target ys
    rw [countExpected_append target vs ys, Nat.add_assoc]

/-- Helper lemma: `allVectorsMatch` distributes over list concatenation (zero axioms). -/
theorem allVectorsMatch_append :
    ∀ (xs ys : List SszGoldenVector),
      allVectorsMatch (xs ++ ys) = (allVectorsMatch xs && allVectorsMatch ys)
  | [], ys => (Bool.true_and (allVectorsMatch ys)).symm
  | v :: vs, ys => by
    show (decide (evalSszVector v = v.expectedAccept) && allVectorsMatch (vs ++ ys)) =
         ((decide (evalSszVector v = v.expectedAccept) && allVectorsMatch vs) && allVectorsMatch ys)
    rw [allVectorsMatch_append vs ys]
    cases decide (evalSszVector v = v.expectedAccept) <;> rfl

/-- Domain 1 (`ssz_offsets`): 32 vectors (`16` accept, `16` reject), 100% Lean-verified. -/
theorem offsetsVectors_stats :
    offsetsVectors.length = 32 ∧
    countExpected true offsetsVectors = 16 ∧
    countExpected false offsetsVectors = 16 ∧
    allVectorsMatch offsetsVectors = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Domain 2 (`bitlist_sentinel`): 32 vectors (`16` accept, `16` reject), 100% Lean-verified. -/
theorem bitlistVectors_stats :
    bitlistVectors.length = 32 ∧
    countExpected true bitlistVectors = 16 ∧
    countExpected false bitlistVectors = 16 ∧
    allVectorsMatch bitlistVectors = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Domain 3 (`merkleize_mixin`): 32 vectors (`16` accept, `16` reject), 100% Lean-verified. -/
theorem merkleizeVectors_stats :
    merkleizeVectors.length = 32 ∧
    countExpected true merkleizeVectors = 16 ∧
    countExpected false merkleizeVectors = 16 ∧
    allVectorsMatch merkleizeVectors = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Domain 4 (`gindex_branch`): 32 vectors (`16` accept, `16` reject), 100% Lean-verified. -/
theorem gindexVectors_stats :
    gindexVectors.length = 32 ∧
    countExpected true gindexVectors = 16 ∧
    countExpected false gindexVectors = 16 ∧
    allVectorsMatch gindexVectors = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Full golden corpus has exact cardinality `128`. -/
theorem golden_vectors_total_128 : allGoldenVectors.length = 128 := by
  unfold allGoldenVectors
  rw [List.length_append, List.length_append, List.length_append,
      offsetsVectors_stats.1, bitlistVectors_stats.1,
      merkleizeVectors_stats.1, gindexVectors_stats.1]

/-- Full golden corpus has exactly `64` accept vectors (`50%`). -/
theorem golden_vectors_balanced_64_accept : countExpected true allGoldenVectors = 64 := by
  unfold allGoldenVectors
  rw [countExpected_append, countExpected_append, countExpected_append,
      offsetsVectors_stats.2.1, bitlistVectors_stats.2.1,
      merkleizeVectors_stats.2.1, gindexVectors_stats.2.1]

/-- Full golden corpus has exactly `64` reject vectors (`50%`). -/
theorem golden_vectors_balanced_64_reject : countExpected false allGoldenVectors = 64 := by
  unfold allGoldenVectors
  rw [countExpected_append, countExpected_append, countExpected_append,
      offsetsVectors_stats.2.2.1, bitlistVectors_stats.2.2.1,
      merkleizeVectors_stats.2.2.1, gindexVectors_stats.2.2.1]

/-- Every single one of the `128` golden vectors matches its Lean Tier-2 executable verdict. -/
theorem golden_vectors_all_match_expected : allVectorsMatch allGoldenVectors = true := by
  unfold allGoldenVectors
  rw [allVectorsMatch_append, allVectorsMatch_append, allVectorsMatch_append,
      offsetsVectors_stats.2.2.2, bitlistVectors_stats.2.2.2,
      merkleizeVectors_stats.2.2.2, gindexVectors_stats.2.2.2]
  rfl

end SszMerkleCodeCert.Proofs
