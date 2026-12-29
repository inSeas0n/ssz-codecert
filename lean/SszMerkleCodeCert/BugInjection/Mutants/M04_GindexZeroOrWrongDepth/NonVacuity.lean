import SszMerkleCodeCert.BugInjection.Mutants.M04_GindexZeroOrWrongDepth.Witness

namespace SszMerkleCodeCert.BugInjection.M04_GindexZeroOrWrongDepth

private theorem m04_clean_depth_zero : cleanGindexDepth witnessZeroGindex = none := rfl
private theorem m04_buggy_depth_zero : buggyGindexDepth witnessZeroGindex = some 0 := rfl
private theorem m04_clean_rejects_overflow :
    cleanHasherAdmit witnessOverflowChunks witnessLeafLimit = false := rfl
private theorem m04_buggy_accepts_overflow :
    buggyHasherAdmit witnessOverflowChunks witnessLeafLimit = true := rfl

theorem nonvacuity_clean_ne_buggy :
    cleanGindexDepth witnessZeroGindex = none ∧
    buggyGindexDepth witnessZeroGindex = some 0 ∧
    cleanHasherAdmit witnessOverflowChunks witnessLeafLimit = false ∧
    buggyHasherAdmit witnessOverflowChunks witnessLeafLimit = true ∧
    cleanGindexDepth ≠ buggyGindexDepth ∧
    cleanHasherAdmit ≠ buggyHasherAdmit := by
  refine ⟨m04_clean_depth_zero, m04_buggy_depth_zero,
          m04_clean_rejects_overflow, m04_buggy_accepts_overflow, ?_, ?_⟩
  · intro heq
    have h := congrArg (fun f => f witnessZeroGindex) heq
    rw [m04_clean_depth_zero, m04_buggy_depth_zero] at h
    cases h
  · intro heq
    have h := congrArg (fun f => f witnessOverflowChunks witnessLeafLimit) heq
    rw [m04_clean_rejects_overflow, m04_buggy_accepts_overflow] at h
    exact Bool.noConfusion h

end SszMerkleCodeCert.BugInjection.M04_GindexZeroOrWrongDepth
