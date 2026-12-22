module

import KrakenSDM.Diff

open Kraken.X64

/-! `lake exe kraken_sdm_diff [seed] [count]`: run the differential test and print a report.
`lake exe kraken_sdm_diff encodings [seed] [count]`: print random instructions and their encodings.
`lake exe kraken_sdm_diff hw [seed] [count]`: print random tests for `hw-diff.py`.
The same commands on instructions from Kraken's fuzzer: `fuzz-feed.lean`.
Both scripts are in `bugfinders/KrakenSDM/tool/`. -/

public def main (args : List String) : IO UInt32 :=
  KrakenSDM.Diff.cli KrakenSDM.Diff.ownSource args
