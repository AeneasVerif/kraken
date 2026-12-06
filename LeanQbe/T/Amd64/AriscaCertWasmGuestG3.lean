/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.AriscaCertWasmGuestAcc
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS09
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS10
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS11
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS09
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn110
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn113
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn118
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn120
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn121
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS10
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn124
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn127
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn129
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn132
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn133
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn134
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn135
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS11
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn137
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn139
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn140
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn143
import LeanQbe.T.FlatLemmas

/-! # Amd64 Wasm Guest Group G3 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestG3

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] noncomputable def segs :
    List (SegChunks x64Target x64LegalTarget [] 0 30720) := [
  AriscaCertWasmGuestS09.cert.part0, AriscaCertWasmGuestFn110.cert,
  AriscaCertWasmGuestS09.cert.part1, AriscaCertWasmGuestFn113.cert,
  AriscaCertWasmGuestS09.cert.part2, AriscaCertWasmGuestFn118.cert,
  AriscaCertWasmGuestS09.cert.part3, AriscaCertWasmGuestFn120.cert,
  AriscaCertWasmGuestFn121.cert, AriscaCertWasmGuestS10.cert.part0,
  AriscaCertWasmGuestFn124.cert, AriscaCertWasmGuestS10.cert.part1,
  AriscaCertWasmGuestFn127.cert, AriscaCertWasmGuestS10.cert.part2,
  AriscaCertWasmGuestFn129.cert, AriscaCertWasmGuestS10.cert.part3,
  AriscaCertWasmGuestFn132.cert, AriscaCertWasmGuestFn133.cert, AriscaCertWasmGuestFn134.cert,
  AriscaCertWasmGuestFn135.cert, AriscaCertWasmGuestS11.cert.part0,
  AriscaCertWasmGuestFn137.cert, AriscaCertWasmGuestS11.cert.part1,
  AriscaCertWasmGuestFn139.cert, AriscaCertWasmGuestFn140.cert,
  AriscaCertWasmGuestS11.cert.part2, AriscaCertWasmGuestFn143.cert]

@[expose] noncomputable def seg : SegChunks x64Target x64LegalTarget [] 0 30720 :=
  SegChunks.ofList segs

theorem fns_eq :
    GuestFlatS09.fns ++ GuestFlatS10.fns ++ GuestFlatS11.fns = seg.fns := by
  t_kernel_rfl

theorem extOk : checkChunksExt AriscaCertWasmGuestAcc.ext3 seg.chunks = true := by
  t_kernel_rfl

theorem nextExt_eq :
    chunksNextExt AriscaCertWasmGuestAcc.ext3 seg.chunks =
      AriscaCertWasmGuestAcc.ext4 := by
  t_kernel_rfl

theorem callsOk :
    checkChunksCalls [] AriscaCertWasmGuestAcc.sigs3 (seg.chunks.map Chunk.acyc) =
      true := by
  t_kernel_rfl

theorem nextSigs_eq :
    chunksNextSigs AriscaCertWasmGuestAcc.sigs3 (seg.chunks.map Chunk.acyc) =
      AriscaCertWasmGuestAcc.sigs4 := by
  t_kernel_rfl

theorem names_eq :
    (chunksFns seg.chunks).map Fn.name = AriscaCertWasmGuestAcc.names3 := by
  t_kernel_rfl

theorem namesOk : AriscaCertWasmGuestAcc.names3.all fnNameOk = true := by
  decide

theorem codeSize_lt :
    ((chunksCode seg.chunks).map x64DirSize).sum < 2 ^ 56 := by
  exact of_decide_eq_true (by t_kernel_rfl)

@[expose] noncomputable def group : GuestGroup x64Target x64LegalTarget 30720 x64DirSize where
  seg := seg
  extIn := AriscaCertWasmGuestAcc.ext3
  extOk := extOk
  sigsIn := AriscaCertWasmGuestAcc.sigs3
  callsOk := callsOk
  names := AriscaCertWasmGuestAcc.names3
  names_eq := names_eq
  namesOk := namesOk
  codeSize_lt := codeSize_lt

end LeanQbe.T.Amd64.AriscaCertWasmGuestG3
