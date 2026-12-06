/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.AriscaCertWasmGuestAcc
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS15
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS16
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS17
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn180
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS15
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn185
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn186
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn189
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn190
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn191
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn192
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS16
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn197
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn200
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS17
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn205
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn209
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn211
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn212
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn214
import LeanQbe.T.FlatLemmas

/-! # Amd64 Wasm Guest Group G5 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestG5

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] noncomputable def segs :
    List (SegChunks x64Target x64LegalTarget [] 0 30720) := [
  AriscaCertWasmGuestFn180.cert, AriscaCertWasmGuestS15.cert.part0,
  AriscaCertWasmGuestFn185.cert, AriscaCertWasmGuestFn186.cert,
  AriscaCertWasmGuestS15.cert.part1, AriscaCertWasmGuestFn189.cert,
  AriscaCertWasmGuestFn190.cert, AriscaCertWasmGuestFn191.cert, AriscaCertWasmGuestFn192.cert,
  AriscaCertWasmGuestS16.cert.part0, AriscaCertWasmGuestFn197.cert,
  AriscaCertWasmGuestS16.cert.part1, AriscaCertWasmGuestFn200.cert,
  AriscaCertWasmGuestS16.cert.part2, AriscaCertWasmGuestS17.cert.part0,
  AriscaCertWasmGuestFn205.cert, AriscaCertWasmGuestS17.cert.part1,
  AriscaCertWasmGuestFn209.cert, AriscaCertWasmGuestS17.cert.part2,
  AriscaCertWasmGuestFn211.cert, AriscaCertWasmGuestFn212.cert,
  AriscaCertWasmGuestS17.cert.part3, AriscaCertWasmGuestFn214.cert,
  AriscaCertWasmGuestS17.cert.part4]

@[expose] noncomputable def seg : SegChunks x64Target x64LegalTarget [] 0 30720 :=
  SegChunks.ofList segs

theorem fns_eq :
    GuestFlatS15.fns ++ GuestFlatS16.fns ++ GuestFlatS17.fns = seg.fns := by
  t_kernel_rfl

theorem extOk : checkChunksExt AriscaCertWasmGuestAcc.ext5 seg.chunks = true := by
  t_kernel_rfl

theorem nextExt_eq :
    chunksNextExt AriscaCertWasmGuestAcc.ext5 seg.chunks =
      AriscaCertWasmGuestAcc.ext6 := by
  t_kernel_rfl

theorem callsOk :
    checkChunksCalls [] AriscaCertWasmGuestAcc.sigs5 (seg.chunks.map Chunk.acyc) =
      true := by
  t_kernel_rfl

theorem nextSigs_eq :
    chunksNextSigs AriscaCertWasmGuestAcc.sigs5 (seg.chunks.map Chunk.acyc) =
      AriscaCertWasmGuestAcc.sigs6 := by
  t_kernel_rfl

theorem names_eq :
    (chunksFns seg.chunks).map Fn.name = AriscaCertWasmGuestAcc.names5 := by
  t_kernel_rfl

theorem namesOk : AriscaCertWasmGuestAcc.names5.all fnNameOk = true := by
  decide

theorem codeSize_lt :
    ((chunksCode seg.chunks).map x64DirSize).sum < 2 ^ 56 := by
  exact of_decide_eq_true (by t_kernel_rfl)

@[expose] noncomputable def group : GuestGroup x64Target x64LegalTarget 30720 x64DirSize where
  seg := seg
  extIn := AriscaCertWasmGuestAcc.ext5
  extOk := extOk
  sigsIn := AriscaCertWasmGuestAcc.sigs5
  callsOk := callsOk
  names := AriscaCertWasmGuestAcc.names5
  names_eq := names_eq
  namesOk := namesOk
  codeSize_lt := codeSize_lt

end LeanQbe.T.Amd64.AriscaCertWasmGuestG5
