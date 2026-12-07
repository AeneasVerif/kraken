/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH3

/-! # Host Program Slices (`ds144..ds150`, `7` slices, `13178` dirs, `0` `movups`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T LeanQbe.T.Amd64

@[expose] noncomputable def ds144 : _root_.Program :=
  chunksCode (CertH0a.seg.chunks ++ CertH0b.seg.chunks)

@[expose] noncomputable def ds145 : _root_.Program :=
  chunksCode CertH0cPre.seg.chunks ++ CertH0Mp.f_mp.code ++ chunksCode CertH0cPost.seg.chunks

@[expose] noncomputable def ds146 : _root_.Program :=
  chunksCode CertH0d.seg.chunks

@[expose] noncomputable def ds147 : _root_.Program :=
  chunksCode (CertH0e.seg.chunks ++ CertH1a.seg.chunks ++ CertH1b.seg.chunks)

@[expose] noncomputable def ds148 : _root_.Program :=
  chunksCode (CertH2a.seg.chunks ++ CertH2b.seg.chunks ++ CertH2c.seg.chunks)

@[expose] noncomputable def ds149 : _root_.Program :=
  chunksCode (CertH2d.seg.chunks ++ CertH2e.seg.chunks)

@[expose] noncomputable def ds150 : _root_.Program :=
  chunksCode (CertH2f.seg.chunks ++ CertH3.sArt.chunks ++ CertH3.sNat.chunks)

theorem hostCode_eq_flatten :
    chunksCode (SegChunks.allChunks [CertH0.segPre]) ++
      (CertH0Mp.f_mp.code ++
        chunksCode (SegChunks.allChunks [CertH0.segPost, CertH1.seg, CertH2.seg, CertH3.seg])) =
      [ ds144, ds145, ds146, ds147, ds148, ds149, ds150 ].flatten := by
  dsimp only [SegChunks.allChunks, CertH0.segPre, CertH0.segPost, CertH1.seg, CertH2.seg,
    CertH3.seg, SegChunks.ofList, ds144, ds145, ds146, ds147, ds148, ds149, ds150,
    List.flatten_cons, List.flatten_nil]
  simp only [SegChunks.chunksCode_append, List.append_nil, List.append_assoc]

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
