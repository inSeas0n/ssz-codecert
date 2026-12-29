import SszMerkleCodeCert.Spec.SecuritySpec
import SszMerkleCodeCert.Spec.GindexModel

namespace SszMerkleCodeCert.BugInjection.M04_GindexZeroOrWrongDepth

open SszMerkleCodeCert.Spec

/-- Clean canonical generalized-index depth function (`g = 0 -> none`, `g >= 1 -> some (floorLog2 g)`). -/
abbrev cleanGindexDepth : Nat → Option Nat := gindexDepth

/-- Buggy M04 generalized-index depth function accepting `g = 0` and shifting depth off by 1. -/
abbrev buggyGindexDepth : Nat → Option Nat := buggyGindexDepthWrongShift

/-- Clean canonical `merkleize(chunks, limit)` admission predicate. -/
abbrev cleanHasherAdmit : Nat → Nat → Bool := merkleizeAdmit

/-- Buggy M04 `MerkleHasher::with_leaves` capacity predicate with off-by-one depth (`+ 2`). -/
abbrev buggyHasherAdmit : Nat → Nat → Bool := buggyMerkleHasherAdmit

abbrev witnessZeroGindex : Nat := 0
abbrev witnessOverflowChunks : Nat := 3
abbrev witnessLeafLimit : Nat := 2

end SszMerkleCodeCert.BugInjection.M04_GindexZeroOrWrongDepth
