import SszMerkleCodeCert.Spec.SecuritySpec
import SszMerkleCodeCert.Proofs.GindexProofs
import SszMerkleCodeCert.Proofs.MerkleizeProofs
import SszMerkleCodeCert.BugInjection.Mutants.M04_GindexZeroOrWrongDepth.Witness

namespace SszMerkleCodeCert.BugInjection.M04_GindexZeroOrWrongDepth

open SszMerkleCodeCert.Spec
open SszMerkleCodeCert.Proofs

theorem clean_satisfies_spec :
    GeneralizedIndexBranchSoundSpec cleanGindexDepth gindexParent gindexDescentSys verifyMerkleBranch :=
  generalizedIndexBranchSound_sound

theorem disproof_buggy_violates_spec :
    ¬ GeneralizedIndexBranchSoundSpec buggyGindexDepth gindexParent gindexDescentSys verifyMerkleBranch := by
  intro h
  have hz := h.1.1
  have hbug : buggyGindexDepth 0 = some 0 := rfl
  rw [hbug] at hz
  cases hz

theorem disproof_buggy_hasher_violates_merkleize_spec :
    ¬ MerkleizePow2AndMixInLenSpec buggyHasherAdmit nextPow2 isPow2 mixInLength := by
  intro h
  have hlim := h.1 witnessOverflowChunks witnessLeafLimit (by decide : witnessLeafLimit < witnessOverflowChunks)
  have hbug : buggyHasherAdmit witnessOverflowChunks witnessLeafLimit = true := rfl
  rw [hbug] at hlim
  exact Bool.noConfusion hlim

end SszMerkleCodeCert.BugInjection.M04_GindexZeroOrWrongDepth
