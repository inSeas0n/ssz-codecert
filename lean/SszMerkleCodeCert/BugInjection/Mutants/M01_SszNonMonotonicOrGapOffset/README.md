# M01: SSZ Non-Monotonic or Gap-Skipping Variable-Length Offset Mutant

- **Law**: `W92I-09` (`SszCanonicalOffsetsSpec`)
- **Upstream Surface**: `sigp/ethereum_ssz` — `ssz/src/decode.rs` (`sanitize_offset` & `SszDecoderBuilder::finalize`)
- **Unified Diff**: `mutants/m01_ssz_allow_non_monotonic_or_gap_offset.diff`
- **Failure Mode**: Weakens `first_offset == fixed_len` (`OffsetSkipsVariableBytes`) and monotonic offset ordering (`OffsetsAreDecreasing`), allowing consensus-split malleable SSZ container encodings with unparsed gaps or inverted offsets.
- **Canonical Witness Token**: `WITNESS_M01_SSZ_NON_MONOTONIC_OR_GAP_OFFSET_ACCEPTED`
