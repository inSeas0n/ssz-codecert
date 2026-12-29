import SszMerkleCodeCert.Spec.SecuritySpec
import SszMerkleCodeCert.Proofs.MerkleizeProofs
import SszMerkleCodeCert.BugInjection.Mutants.M03_TreeHashSkipMixInLength.Witness

namespace SszMerkleCodeCert.BugInjection.M03_TreeHashSkipMixInLength

open SszMerkleCodeCert.Spec
open SszMerkleCodeCert.Proofs

theorem clean_satisfies_spec :
    MerkleizePow2AndMixInLenSpec merkleizeAdmit nextPow2 isPow2 cleanMixLen :=
  merkleizePow2AndMixInLen_sound

theorem disproof_buggy_violates_spec :
    ¬ MerkleizePow2AndMixInLenSpec merkleizeAdmit nextPow2 isPow2 buggyMixLen := by
  intro h
  have hsep := h.2.2.2.2 witnessRoot witnessLen1 witnessLen2 (by decide : witnessLen1 ≠ witnessLen2)
  exact hsep rfl

end SszMerkleCodeCert.BugInjection.M03_TreeHashSkipMixInLength
