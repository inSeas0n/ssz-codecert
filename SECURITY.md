# Security Policy

## Scope & Upstream Audit Status

`SszMerkleCodeCert` is an independent formal verification and differential parity suite targeting Sigma Prime's Rust Ethereum Consensus SSZ & Merkleization stack:

- `sigp/ethereum_ssz` (`v0.10.4`, commit `974f78f421fbf70cba4e8f84e0fa28c23ad54f34`, Apache-2.0)
- `sigp/tree_hash` (`v0.12.1`, commit `e5ea1875edddf12438506c3751cbb313f9c52d08`, Apache-2.0)
- `sigp/ssz_types` (`v0.14.1`, commit `b721193399d065fd863e9e05c06d39a9b9a9b105`, Apache-2.0)

**Live Upstream Audit Verdict:** **Zero (`0`) unpatched live upstream vulnerabilities** were discovered at the pinned HEAD commits across all four formally verified security surfaces (`W92I-09` canonical SSZ variable-length offsets, `W92I-10` `Bitlist[N]` sentinel canonicality, `W92I-11` `merkleize(chunks, limit)` + `mix_in_length` anti-collision, and `W92I-12` generalized-index depth & `MerkleHasher` leaf-limit bounds). All four `mutants/m01..m04.diff` patches are synthetic regression mutants executed strictly inside disposable `TemporaryDirectory()` copies to verify non-vacuity of the Lean specifications and live Rust test harness.

## Reporting Security Issues

- **Upstream Sigma Prime / Lighthouse SSZ Vulnerabilities:** Please follow Sigma Prime's official security policy and coordinated disclosure process via [Lighthouse Security](https://github.com/sigp/lighthouse/security/policy) or the Ethereum Foundation Bug Bounty Program (<https://ethereum.org/en/bug-bounty/>). Do not open public GitHub issues for unpatched consensus vulnerabilities.
- **Verification Harness or Proof Soundness Issues in `SszMerkleCodeCert`:** Please report soundness defects, proof-boundary gaps, or TCB bypasses directly via private contact to Jordan D. Endres (`https://jordanendres.com`).
