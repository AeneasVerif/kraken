/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG0
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG0
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1

/-! # Pass-1 Sketch Shard 0/2 for Amd64 `NativeAriscaWasm` (`ds0..ds70`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sketch_shard sk0 := ds0
x64_sketch_shard sk1 := ds1
x64_sketch_shard sk2 := ds2
x64_sketch_shard sk3 := ds3
x64_sketch_shard sk4 := ds4
x64_sketch_shard sk5 := ds5
x64_sketch_shard sk6 := ds6
x64_sketch_shard sk7 := ds7
x64_sketch_shard sk8 := ds8
x64_sketch_shard sk9 := ds9
x64_sketch_shard sk10 := ds10
x64_sketch_shard sk11 := ds11
x64_sketch_shard sk12 := ds12
x64_sketch_shard sk13 := ds13
x64_sketch_shard sk14 := ds14
x64_sketch_shard sk15 := ds15
x64_sketch_shard sk16 := ds16
x64_sketch_shard sk17 := ds17
x64_sketch_shard sk18 := ds18
x64_sketch_shard sk19 := ds19
x64_sketch_shard sk20 := ds20
x64_sketch_shard sk21 := ds21
x64_sketch_shard sk22 := ds22
x64_sketch_shard sk23 := ds23
x64_sketch_shard sk24 := ds24
x64_sketch_shard sk25 := ds25
x64_sketch_shard sk26 := ds26
x64_sketch_shard sk27 := ds27
x64_sketch_shard sk28 := ds28
x64_sketch_shard sk29 := ds29
x64_sketch_shard sk30 := ds30
x64_sketch_shard sk31 := ds31
x64_sketch_shard sk32 := ds32
x64_sketch_shard sk33 := ds33
x64_sketch_shard sk34 := ds34
x64_sketch_shard sk35 := ds35
x64_sketch_shard sk36 := ds36
x64_sketch_shard sk37 := ds37
x64_sketch_shard sk38 := ds38
x64_sketch_shard sk39 := ds39
x64_sketch_shard sk40 := ds40
x64_sketch_shard sk41 := ds41
x64_sketch_shard sk42 := ds42
x64_sketch_shard sk43 := ds43
x64_sketch_shard sk44 := ds44
x64_sketch_shard sk45 := ds45
x64_sketch_shard sk46 := ds46
x64_sketch_shard sk47 := ds47
x64_sketch_shard sk48 := ds48
x64_sketch_shard sk49 := ds49
x64_sketch_shard sk50 := ds50
x64_sketch_shard sk51 := ds51
x64_sketch_shard sk52 := ds52
x64_sketch_shard sk53 := ds53
x64_sketch_shard sk54 := ds54
x64_sketch_shard sk55 := ds55
x64_sketch_shard sk56 := ds56
x64_sketch_shard sk57 := ds57
x64_sketch_shard sk58 := ds58
x64_sketch_shard sk59 := ds59
x64_sketch_shard sk60 := ds60
x64_sketch_shard sk61 := ds61
x64_sketch_shard sk62 := ds62
x64_sketch_shard sk63 := ds63
x64_sketch_shard sk64 := ds64
x64_sketch_shard sk65 := ds65
x64_sketch_shard sk66 := ds66
x64_sketch_shard sk67 := ds67
x64_sketch_shard sk68 := ds68
x64_sketch_shard sk69 := ds69
x64_sketch_shard sk70 := ds70

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
