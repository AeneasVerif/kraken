/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.BitblastAriscaNativeCert
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksH

/-! # Master Slice Composition for Amd64 `NativeAriscaWasm` (`151` Shards) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Amd64.BitblastAriscaNativeCert

private theorem allCerts_eq :
    GuestAll.allCerts = certsG0 ++ certsG1 ++ certsG2 ++ certsG3 := by
  simp only [GuestAll.allCerts, certsG0, certsG1, certsG2, certsG3, List.append_assoc]

theorem shippedAriscaCode_eq_flatten :
    shippedAriscaX64Code =
      [ ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13, ds14, ds15, ds16
      , ds17, ds18, ds19, ds20, ds21, ds22, ds23, ds24, ds25, ds26, ds27, ds28, ds29, ds30, ds31
      , ds32, ds33, ds34, ds35, ds36, ds37, ds38, ds39, ds40, ds41, ds42, ds43, ds44, ds45, ds46
      , ds47, ds48, ds49, ds50, ds51, ds52, ds53, ds54, ds55, ds56, ds57, ds58, ds59, ds60, ds61
      , ds62, ds63, ds64, ds65, ds66, ds67, ds68, ds69, ds70, ds71, ds72, ds73, ds74, ds75, ds76
      , ds77, ds78, ds79, ds80, ds81, ds82, ds83, ds84, ds85, ds86, ds87, ds88, ds89, ds90, ds91
      , ds92, ds93, ds94, ds95, ds96, ds97, ds98, ds99, ds100, ds101, ds102, ds103, ds104, ds105
      , ds106, ds107, ds108, ds109, ds110, ds111, ds112, ds113, ds114, ds115, ds116, ds117, ds118
      , ds119, ds120, ds121, ds122, ds123, ds124, ds125, ds126, ds127, ds128, ds129, ds130, ds131
      , ds132, ds133, ds134, ds135, ds136, ds137, ds138, ds139, ds140, ds141, ds142, ds143, ds144
      , ds145, ds146, ds147, ds148, ds149, ds150 ].flatten := by
  change (GuestAll.allCerts.map GuestO0Core.GuestFnCert.code).flatten ++
      (chunksCode (SegChunks.allChunks [CertH0.segPre]) ++
        (CertH0Mp.f_mp.code ++
          chunksCode (SegChunks.allChunks [CertH0.segPost, CertH1.seg, CertH2.seg,
            CertH3.seg]))) = _
  rw [allCerts_eq, List.map_append, List.map_append, List.map_append,
    List.flatten_append, List.flatten_append, List.flatten_append,
    codeG0_eq_flatten, codeG1_eq_flatten, codeG2_eq_flatten, codeG3_eq_flatten,
    hostCode_eq_flatten]
  rw [← List.flatten_append, ← List.flatten_append, ← List.flatten_append,
    ← List.flatten_append]
  rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
