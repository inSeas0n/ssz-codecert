import SszMerkleCodeCert.Spec.SecuritySpec
import SszMerkleCodeCert.Spec.MerkleizeModel

namespace SszMerkleCodeCert.BugInjection.M03_TreeHashSkipMixInLength

open SszMerkleCodeCert.Spec

/-- Clean canonical `VariableList` length-mixed root function. -/
abbrev cleanMixLen : MerkleNode → Nat → MerkleNode := mixInLength

/-- Buggy M03 `VariableList::tree_hash_root` omitting `mix_in_length`. -/
abbrev buggyMixLen : MerkleNode → Nat → MerkleNode := buggyVariableListRootSkipMix

abbrev witnessRoot : MerkleNode := witnessZeroChunkRoot
abbrev witnessLen1 : Nat := 1
abbrev witnessLen2 : Nat := 2

end SszMerkleCodeCert.BugInjection.M03_TreeHashSkipMixInLength
