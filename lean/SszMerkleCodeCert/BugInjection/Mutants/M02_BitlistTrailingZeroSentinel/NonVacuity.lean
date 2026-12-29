import SszMerkleCodeCert.BugInjection.Mutants.M02_BitlistTrailingZeroSentinel.Witness

namespace SszMerkleCodeCert.BugInjection.M02_BitlistTrailingZeroSentinel

private theorem m02_clean_rejects :
    cleanBitlist witnessMaxBits witnessTrailingZeroBytes = false := rfl

private theorem m02_buggy_accepts :
    buggyBitlist witnessMaxBits witnessTrailingZeroBytes = true := rfl

theorem nonvacuity_clean_ne_buggy :
    cleanBitlist witnessMaxBits witnessTrailingZeroBytes = false ∧
    buggyBitlist witnessMaxBits witnessTrailingZeroBytes = true ∧
    cleanBitlist ≠ buggyBitlist := by
  refine ⟨m02_clean_rejects, m02_buggy_accepts, ?_⟩
  intro heq
  have h := congrArg (fun f => f witnessMaxBits witnessTrailingZeroBytes) heq
  rw [m02_clean_rejects, m02_buggy_accepts] at h
  exact Bool.noConfusion h

end SszMerkleCodeCert.BugInjection.M02_BitlistTrailingZeroSentinel
