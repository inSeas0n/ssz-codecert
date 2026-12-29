import SszMerkleCodeCert.Spec.SecuritySpec
import SszMerkleCodeCert.Spec.SszOffsets

namespace SszMerkleCodeCert.BugInjection.M01_SszNonMonotonicOrGapOffset

open SszMerkleCodeCert.Spec

/-- Clean canonical SSZ variable-length offset validator. -/
abbrev cleanValidOff : Nat → Nat → List Nat → Bool := checkSszOffsets

/-- Buggy M01 offset validator omitting first-offset gap check and monotonicity check. -/
abbrev buggyValidOff : Nat → Nat → List Nat → Bool := buggyCheckSszOffsetsAllowGapOrNonMono

abbrev witnessFixedLen : Nat := 12
abbrev witnessTotalLen : Nat := 32
abbrev witnessGapOffsets : List Nat := [16, 20, 24]
abbrev witnessDecOffsets : List Nat := [12, 24, 20]

end SszMerkleCodeCert.BugInjection.M01_SszNonMonotonicOrGapOffset
