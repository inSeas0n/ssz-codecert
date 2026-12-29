import SszMerkleCodeCert.BugInjection.Mutants.M01_SszNonMonotonicOrGapOffset.Witness

namespace SszMerkleCodeCert.BugInjection.M01_SszNonMonotonicOrGapOffset

private theorem m01_clean_rejects_gap :
    cleanValidOff witnessFixedLen witnessTotalLen witnessGapOffsets = false := rfl

private theorem m01_buggy_accepts_gap :
    buggyValidOff witnessFixedLen witnessTotalLen witnessGapOffsets = true := rfl

private theorem m01_clean_rejects_dec :
    cleanValidOff witnessFixedLen witnessTotalLen witnessDecOffsets = false := rfl

private theorem m01_buggy_accepts_dec :
    buggyValidOff witnessFixedLen witnessTotalLen witnessDecOffsets = true := rfl

theorem nonvacuity_clean_ne_buggy :
    cleanValidOff witnessFixedLen witnessTotalLen witnessGapOffsets = false ∧
    buggyValidOff witnessFixedLen witnessTotalLen witnessGapOffsets = true ∧
    cleanValidOff witnessFixedLen witnessTotalLen witnessDecOffsets = false ∧
    buggyValidOff witnessFixedLen witnessTotalLen witnessDecOffsets = true ∧
    cleanValidOff ≠ buggyValidOff := by
  refine ⟨m01_clean_rejects_gap, m01_buggy_accepts_gap,
          m01_clean_rejects_dec, m01_buggy_accepts_dec, ?_⟩
  intro heq
  have h := congrArg (fun f => f witnessFixedLen witnessTotalLen witnessGapOffsets) heq
  rw [m01_clean_rejects_gap, m01_buggy_accepts_gap] at h
  exact Bool.noConfusion h

end SszMerkleCodeCert.BugInjection.M01_SszNonMonotonicOrGapOffset
