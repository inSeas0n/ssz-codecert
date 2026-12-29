import SszMerkleCodeCert.Spec.SecuritySpec
import SszMerkleCodeCert.Proofs.SszOffsetsProofs
import SszMerkleCodeCert.BugInjection.Mutants.M01_SszNonMonotonicOrGapOffset.Witness

namespace SszMerkleCodeCert.BugInjection.M01_SszNonMonotonicOrGapOffset

open SszMerkleCodeCert.Spec
open SszMerkleCodeCert.Proofs

theorem clean_satisfies_spec :
    SszCanonicalOffsetsSpec cleanValidOff sszPartitionSpan :=
  sszCanonicalOffsets_sound

theorem disproof_buggy_violates_spec :
    ¬ SszCanonicalOffsetsSpec buggyValidOff sszPartitionSpan := by
  intro h
  have hgap := h.2.2.1 witnessFixedLen witnessTotalLen 16 [20, 24] (by decide : (16 : Nat) ≠ 12)
  have hbug : buggyValidOff witnessFixedLen witnessTotalLen [16, 20, 24] = true := rfl
  rw [hbug] at hgap
  exact Bool.noConfusion hgap

end SszMerkleCodeCert.BugInjection.M01_SszNonMonotonicOrGapOffset
