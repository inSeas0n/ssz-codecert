import SszMerkleCodeCert.Spec.SecuritySpec
import SszMerkleCodeCert.Spec.BitlistModel

namespace SszMerkleCodeCert.BugInjection.M02_BitlistTrailingZeroSentinel

open SszMerkleCodeCert.Spec

/-- Clean canonical SSZ `Bitlist[N]` sentinel validator. -/
abbrev cleanBitlist : Nat → List Nat → Bool := checkBitlist

/-- Buggy M02 bitlist validator omitting the `len / 8 + 1 == bytes_len` trailing-zero check. -/
abbrev buggyBitlist : Nat → List Nat → Bool := buggyCheckBitlistAllowTrailingZero

abbrev witnessMaxBits : Nat := 16
abbrev witnessTrailingZeroBytes : List Nat := [1, 0]

end SszMerkleCodeCert.BugInjection.M02_BitlistTrailingZeroSentinel
