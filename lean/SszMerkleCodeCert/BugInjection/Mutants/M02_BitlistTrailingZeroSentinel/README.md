# M02: SSZ `Bitlist[N]` Trailing-Zero Sentinel Byte Canonicality Mutant

- **Law**: `W92I-10` (`SszBitlistSentinelCanonicalSpec`)
- **Upstream Surface**: `sigp/ethereum_ssz` — `ssz/src/bitfield.rs` (`Bitfield<Variable<N>>::from_bytes`)
- **Unified Diff**: `mutants/m02_bitlist_allow_trailing_zero_sentinel.diff`
- **Failure Mode**: Removes the `len / 8 + 1 != bytes_len` sentinel-byte check, allowing non-canonical trailing `0x00` padding bytes (`[0x01, 0x00]`) to decode as valid `BitList` values.
- **Canonical Witness Token**: `WITNESS_M02_BITLIST_TRAILING_ZERO_SENTINEL_ACCEPTED`
