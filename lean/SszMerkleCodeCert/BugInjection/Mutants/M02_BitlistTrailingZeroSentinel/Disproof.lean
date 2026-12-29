import SszMerkleCodeCert.Spec.SecuritySpec
import SszMerkleCodeCert.Proofs.BitlistProofs
import SszMerkleCodeCert.BugInjection.Mutants.M02_BitlistTrailingZeroSentinel.Witness

namespace SszMerkleCodeCert.BugInjection.M02_BitlistTrailingZeroSentinel

open SszMerkleCodeCert.Spec
open SszMerkleCodeCert.Proofs

theorem clean_satisfies_spec :
    SszBitlistSentinelCanonicalSpec cleanBitlist bitlistDecodedBitLen :=
  sszBitlistSentinelCanonical_sound

theorem disproof_buggy_violates_spec :
    ¬ SszBitlistSentinelCanonicalSpec buggyBitlist bitlistDecodedBitLen := by
  intro h
  have htz := h.2.1 witnessMaxBits [1]
  have hbug : buggyBitlist witnessMaxBits ([1] ++ [0]) = true := rfl
  rw [hbug] at htz
  exact Bool.noConfusion htz

end SszMerkleCodeCert.BugInjection.M02_BitlistTrailingZeroSentinel
