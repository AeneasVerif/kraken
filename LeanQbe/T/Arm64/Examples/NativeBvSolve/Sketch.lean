/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Examples.NativeBvSolve.Chunks
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Chunks

/-!
# Pass-1 Sketch Shards (`sk0..sk53`) for Arm64 `NativeBvSolve`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeBvSolve

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_meta_shard sk0 := ds0
arm64_meta_shard sk1 := ds1
arm64_meta_shard sk2 := ds2
arm64_meta_shard sk3 := ds3
arm64_meta_shard sk4 := ds4
arm64_meta_shard sk5 := ds5
arm64_meta_shard sk6 := ds6
arm64_meta_shard sk7 := ds7
arm64_meta_shard sk8 := ds8
arm64_meta_shard sk9 := ds9
arm64_meta_shard sk10 := ds10
arm64_meta_shard sk11 := ds11
arm64_meta_shard sk12 := ds12
arm64_meta_shard sk13 := ds13
arm64_meta_shard sk14 := ds14
arm64_meta_shard sk15 := ds15
arm64_meta_shard sk16 := ds16
arm64_meta_shard sk17 := ds17
arm64_meta_shard sk18 := ds18
arm64_meta_shard sk19 := ds19
arm64_meta_shard sk20 := ds20
arm64_meta_shard sk21 := ds21
arm64_meta_shard sk22 := ds22
arm64_meta_shard sk23 := ds23
arm64_meta_shard sk24 := ds24
arm64_meta_shard sk25 := ds25
arm64_meta_shard sk26 := ds26
arm64_meta_shard sk27 := ds27
arm64_meta_shard sk28 := ds28
arm64_meta_shard sk29 := ds29
arm64_meta_shard sk30 := ds30
arm64_meta_shard sk31 := ds31
arm64_meta_shard sk32 := ds32
arm64_meta_shard sk33 := ds33
arm64_meta_shard sk34 := ds34
arm64_meta_shard sk35 := ds35
arm64_meta_shard sk36 := ds36
arm64_meta_shard sk37 := ds37
arm64_meta_shard sk38 := ds38
arm64_meta_shard sk39 := ds39
arm64_meta_shard sk40 := ds40
arm64_meta_shard sk41 := ds41
arm64_meta_shard sk42 := ds42
arm64_meta_shard sk43 := ds43
arm64_meta_shard sk44 := ds44
arm64_meta_shard sk45 := ds45
arm64_meta_shard sk46 := ds46
arm64_meta_shard sk47 := ds47
arm64_meta_shard sk48 := ds48
arm64_meta_shard sk49 := ds49
arm64_meta_shard sk50 := ds50
arm64_meta_shard sk51 := ds51
arm64_meta_shard sk52 := ds52
arm64_meta_shard sk53 := ds53

end LeanQbe.T.Arm64.Examples.NativeBvSolve
