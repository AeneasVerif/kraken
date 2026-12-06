/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.AriscaCertWasmGuestAcc
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS22
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS23
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS24
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS25
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn264
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn265
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS22
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn267
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn269
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn272
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS23
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn277
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn278
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn280
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn282
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn283
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn285
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn288
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS24
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn290
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn298
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn299
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn300
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn301
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn302
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS25
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn309
import LeanQbe.T.FlatLemmas

/-! # Amd64 Wasm Guest Group G7 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestG7

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] noncomputable def segs :
    List (SegChunks x64Target x64LegalTarget [] 0 30720) := [
  AriscaCertWasmGuestFn264.cert, AriscaCertWasmGuestFn265.cert,
  AriscaCertWasmGuestS22.cert.part0, AriscaCertWasmGuestFn267.cert,
  AriscaCertWasmGuestS22.cert.part1, AriscaCertWasmGuestFn269.cert,
  AriscaCertWasmGuestS22.cert.part2, AriscaCertWasmGuestFn272.cert,
  AriscaCertWasmGuestS22.cert.part3, AriscaCertWasmGuestS23.cert.part0,
  AriscaCertWasmGuestFn277.cert, AriscaCertWasmGuestFn278.cert,
  AriscaCertWasmGuestS23.cert.part1, AriscaCertWasmGuestFn280.cert,
  AriscaCertWasmGuestS23.cert.part2, AriscaCertWasmGuestFn282.cert,
  AriscaCertWasmGuestFn283.cert, AriscaCertWasmGuestS23.cert.part3,
  AriscaCertWasmGuestFn285.cert, AriscaCertWasmGuestS23.cert.part4,
  AriscaCertWasmGuestFn288.cert, AriscaCertWasmGuestS24.cert.part0,
  AriscaCertWasmGuestFn290.cert, AriscaCertWasmGuestS24.cert.part1,
  AriscaCertWasmGuestFn298.cert, AriscaCertWasmGuestFn299.cert, AriscaCertWasmGuestFn300.cert,
  AriscaCertWasmGuestFn301.cert, AriscaCertWasmGuestFn302.cert,
  AriscaCertWasmGuestS25.cert.part0, AriscaCertWasmGuestFn309.cert]

@[expose] noncomputable def seg : SegChunks x64Target x64LegalTarget [] 0 30720 :=
  SegChunks.ofList segs

theorem fns_eq :
    GuestFlatS22.fns ++ GuestFlatS23.fns ++ GuestFlatS24.fns ++ GuestFlatS25.fns = seg.fns := by
  t_kernel_rfl

theorem extOk : checkChunksExt AriscaCertWasmGuestAcc.ext7 seg.chunks = true := by
  t_kernel_rfl

theorem nextExt_eq :
    chunksNextExt AriscaCertWasmGuestAcc.ext7 seg.chunks =
      AriscaCertWasmGuestAcc.ext8 := by
  t_kernel_rfl

theorem callsOk :
    checkChunksCalls [] AriscaCertWasmGuestAcc.sigs7 (seg.chunks.map Chunk.acyc) =
      true := by
  t_kernel_rfl

theorem nextSigs_eq :
    chunksNextSigs AriscaCertWasmGuestAcc.sigs7 (seg.chunks.map Chunk.acyc) =
      AriscaCertWasmGuestAcc.sigs8 := by
  t_kernel_rfl

theorem names_eq :
    (chunksFns seg.chunks).map Fn.name = AriscaCertWasmGuestAcc.names7 := by
  t_kernel_rfl

theorem namesOk : AriscaCertWasmGuestAcc.names7.all fnNameOk = true := by
  decide

theorem codeSize_lt :
    ((chunksCode seg.chunks).map x64DirSize).sum < 2 ^ 56 := by
  exact of_decide_eq_true (by t_kernel_rfl)

@[expose] noncomputable def group : GuestGroup x64Target x64LegalTarget 30720 x64DirSize where
  seg := seg
  extIn := AriscaCertWasmGuestAcc.ext7
  extOk := extOk
  sigsIn := AriscaCertWasmGuestAcc.sigs7
  callsOk := callsOk
  names := AriscaCertWasmGuestAcc.names7
  names_eq := names_eq
  namesOk := namesOk
  codeSize_lt := codeSize_lt

end LeanQbe.T.Amd64.AriscaCertWasmGuestG7
