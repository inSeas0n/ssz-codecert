/-
  SszMerkleCodeCert.BugInjection.All — Aggregated Re-Export & Computed Slot Summary
  for all 4 BugInjection Mutant Slots (M01..M04) via `ConstellationCore.BugCert`.
  Pure-Init Lean 4.37.0; strictly <= {propext}.
-/

import Vendor.ConstellationCoreSingle
import SszMerkleCodeCert.BugInjection.Mutants.M01_SszNonMonotonicOrGapOffset.Witness
import SszMerkleCodeCert.BugInjection.Mutants.M01_SszNonMonotonicOrGapOffset.NonVacuity
import SszMerkleCodeCert.BugInjection.Mutants.M01_SszNonMonotonicOrGapOffset.Disproof
import SszMerkleCodeCert.BugInjection.Mutants.M02_BitlistTrailingZeroSentinel.Witness
import SszMerkleCodeCert.BugInjection.Mutants.M02_BitlistTrailingZeroSentinel.NonVacuity
import SszMerkleCodeCert.BugInjection.Mutants.M02_BitlistTrailingZeroSentinel.Disproof
import SszMerkleCodeCert.BugInjection.Mutants.M03_TreeHashSkipMixInLength.Witness
import SszMerkleCodeCert.BugInjection.Mutants.M03_TreeHashSkipMixInLength.NonVacuity
import SszMerkleCodeCert.BugInjection.Mutants.M03_TreeHashSkipMixInLength.Disproof
import SszMerkleCodeCert.BugInjection.Mutants.M04_GindexZeroOrWrongDepth.Witness
import SszMerkleCodeCert.BugInjection.Mutants.M04_GindexZeroOrWrongDepth.NonVacuity
import SszMerkleCodeCert.BugInjection.Mutants.M04_GindexZeroOrWrongDepth.Disproof

namespace SszMerkleCodeCert.BugInjection

open ConstellationCore.BugCert

/-- Convert a live computed separation boolean into a `ConstellationCore.BugCert.ClauseResult`. -/
def sszSlotClause (ok : Bool) (code : Nat) : ClauseResult :=
  match ok with
  | true => .pass
  | false => .fail code

/-- Dynamically computed `ConstellationCore.BugCert.SlotSummary` across all 4 mutant slots
    (each clause evaluates the actual clean-vs-buggy witness pair rather than hardcoded `.pass`). -/
def allBugSlotSummaries : List SlotSummary :=
  [ { slotId := 1, clauses := [
      sszSlotClause
        (!M01_SszNonMonotonicOrGapOffset.cleanValidOff
            M01_SszNonMonotonicOrGapOffset.witnessFixedLen
            M01_SszNonMonotonicOrGapOffset.witnessTotalLen
            M01_SszNonMonotonicOrGapOffset.witnessGapOffsets &&
          M01_SszNonMonotonicOrGapOffset.buggyValidOff
            M01_SszNonMonotonicOrGapOffset.witnessFixedLen
            M01_SszNonMonotonicOrGapOffset.witnessTotalLen
            M01_SszNonMonotonicOrGapOffset.witnessGapOffsets &&
         !M01_SszNonMonotonicOrGapOffset.cleanValidOff
            M01_SszNonMonotonicOrGapOffset.witnessFixedLen
            M01_SszNonMonotonicOrGapOffset.witnessTotalLen
            M01_SszNonMonotonicOrGapOffset.witnessDecOffsets &&
          M01_SszNonMonotonicOrGapOffset.buggyValidOff
            M01_SszNonMonotonicOrGapOffset.witnessFixedLen
            M01_SszNonMonotonicOrGapOffset.witnessTotalLen
            M01_SszNonMonotonicOrGapOffset.witnessDecOffsets) 101 ] }
  , { slotId := 2, clauses := [
      sszSlotClause
        (!M02_BitlistTrailingZeroSentinel.cleanBitlist
            M02_BitlistTrailingZeroSentinel.witnessMaxBits
            M02_BitlistTrailingZeroSentinel.witnessTrailingZeroBytes &&
          M02_BitlistTrailingZeroSentinel.buggyBitlist
            M02_BitlistTrailingZeroSentinel.witnessMaxBits
            M02_BitlistTrailingZeroSentinel.witnessTrailingZeroBytes) 102 ] }
  , { slotId := 3, clauses := [
      sszSlotClause
        (!SszMerkleCodeCert.Spec.merkleNodeEq
            (M03_TreeHashSkipMixInLength.cleanMixLen
              M03_TreeHashSkipMixInLength.witnessRoot
              M03_TreeHashSkipMixInLength.witnessLen1)
            (M03_TreeHashSkipMixInLength.cleanMixLen
              M03_TreeHashSkipMixInLength.witnessRoot
              M03_TreeHashSkipMixInLength.witnessLen2) &&
          SszMerkleCodeCert.Spec.merkleNodeEq
            (M03_TreeHashSkipMixInLength.buggyMixLen
              M03_TreeHashSkipMixInLength.witnessRoot
              M03_TreeHashSkipMixInLength.witnessLen1)
            (M03_TreeHashSkipMixInLength.buggyMixLen
              M03_TreeHashSkipMixInLength.witnessRoot
              M03_TreeHashSkipMixInLength.witnessLen2)) 103 ] }
  , { slotId := 4, clauses := [
      sszSlotClause
        (decide (M04_GindexZeroOrWrongDepth.cleanGindexDepth
            M04_GindexZeroOrWrongDepth.witnessZeroGindex = none) &&
         decide (M04_GindexZeroOrWrongDepth.buggyGindexDepth
            M04_GindexZeroOrWrongDepth.witnessZeroGindex = some 0) &&
         !M04_GindexZeroOrWrongDepth.cleanHasherAdmit
            M04_GindexZeroOrWrongDepth.witnessOverflowChunks
            M04_GindexZeroOrWrongDepth.witnessLeafLimit &&
          M04_GindexZeroOrWrongDepth.buggyHasherAdmit
            M04_GindexZeroOrWrongDepth.witnessOverflowChunks
            M04_GindexZeroOrWrongDepth.witnessLeafLimit) 104 ] }
  ]

/-- All 4 live-computed BugInjection witness slots pass via `ConstellationCore.BugCert.allSlotsPass`. -/
theorem all_bug_slots_pass : allSlotsPass allBugSlotSummaries = true := by decide

/-- Exact bug-injection slot count (`4` Mutants: `M01`..`M04`). -/
theorem all_bug_slots_count_4 : allBugSlotSummaries.length = 4 := rfl

end SszMerkleCodeCert.BugInjection
