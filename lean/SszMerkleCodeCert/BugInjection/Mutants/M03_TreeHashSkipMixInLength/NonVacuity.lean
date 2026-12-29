import SszMerkleCodeCert.BugInjection.Mutants.M03_TreeHashSkipMixInLength.Witness

namespace SszMerkleCodeCert.BugInjection.M03_TreeHashSkipMixInLength

open SszMerkleCodeCert.Spec

private theorem m03_clean_separates :
    cleanMixLen witnessRoot witnessLen1 ≠ cleanMixLen witnessRoot witnessLen2 := by
  intro h
  injection h with _ hlen
  exact (by decide : (1 : Nat) ≠ 2) hlen

theorem nonvacuity_clean_ne_buggy :
    cleanMixLen witnessRoot witnessLen1 ≠ cleanMixLen witnessRoot witnessLen2 ∧
    buggyMixLen witnessRoot witnessLen1 = buggyMixLen witnessRoot witnessLen2 ∧
    cleanMixLen ≠ buggyMixLen := by
  refine ⟨m03_clean_separates, rfl, ?_⟩
  intro heq
  have h1 := congrArg (fun f => f witnessRoot witnessLen1) heq
  have h2 := congrArg (fun f => f witnessRoot witnessLen2) heq
  have hcol : cleanMixLen witnessRoot witnessLen1 = cleanMixLen witnessRoot witnessLen2 := by
    rw [h1, h2]
    rfl
  exact m03_clean_separates hcol

end SszMerkleCodeCert.BugInjection.M03_TreeHashSkipMixInLength
