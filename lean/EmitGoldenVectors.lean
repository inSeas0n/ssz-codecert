/-
  EmitGoldenVectors — Deterministic LF JSON Emitter for SszMerkleCodeCert (`128` Golden Vectors).
  Supports `--stdout` (prints directly with single trailing LF via `IO.print`, never `IO.println`)
  or writes `../artifacts/golden_vectors.json` by default.
-/

import SszMerkleCodeCert.Spec.VectorSchema

open SszMerkleCodeCert.Spec

def main (args : List String) : IO Unit := do
  let out := renderGoldenCorpusJson
  if args.contains "--stdout" then
    IO.print out
  else
    IO.FS.writeFile "../artifacts/golden_vectors.json" out
    IO.print "Wrote ../artifacts/golden_vectors.json\n"
