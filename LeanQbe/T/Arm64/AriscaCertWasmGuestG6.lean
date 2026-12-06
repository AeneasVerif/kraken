/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Arm64.AriscaCertWasmGuestAcc
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS18
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS19
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS20
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS21
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn216
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn217
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn218
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn219
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS18
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn222
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn224
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn227
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn228
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS19
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn230
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn231
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn237
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn238
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn239
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn240
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS20
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn242
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn244
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn248
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn250
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn251
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn252
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn253
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS21
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn255
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn256
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn258
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn260
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn261
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn262
import LeanQbe.T.FlatLemmas

/-! # Arm64 Wasm Guest Group G6 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AriscaCertWasmGuestG6

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] noncomputable def segs :
    List (SegChunks armTarget armLegalTarget [] 0 30720) := [
  AriscaCertWasmGuestFn216.cert, AriscaCertWasmGuestFn217.cert, AriscaCertWasmGuestFn218.cert,
  AriscaCertWasmGuestFn219.cert, AriscaCertWasmGuestS18.cert.part0,
  AriscaCertWasmGuestFn222.cert, AriscaCertWasmGuestS18.cert.part1,
  AriscaCertWasmGuestFn224.cert, AriscaCertWasmGuestS18.cert.part2,
  AriscaCertWasmGuestFn227.cert, AriscaCertWasmGuestFn228.cert,
  AriscaCertWasmGuestS19.cert.part0, AriscaCertWasmGuestFn230.cert,
  AriscaCertWasmGuestFn231.cert, AriscaCertWasmGuestS19.cert.part1,
  AriscaCertWasmGuestFn237.cert, AriscaCertWasmGuestFn238.cert, AriscaCertWasmGuestFn239.cert,
  AriscaCertWasmGuestFn240.cert, AriscaCertWasmGuestS20.cert.part0,
  AriscaCertWasmGuestFn242.cert, AriscaCertWasmGuestS20.cert.part1,
  AriscaCertWasmGuestFn244.cert, AriscaCertWasmGuestS20.cert.part2,
  AriscaCertWasmGuestFn248.cert, AriscaCertWasmGuestS20.cert.part3,
  AriscaCertWasmGuestFn250.cert, AriscaCertWasmGuestFn251.cert, AriscaCertWasmGuestFn252.cert,
  AriscaCertWasmGuestFn253.cert, AriscaCertWasmGuestS21.cert.part0,
  AriscaCertWasmGuestFn255.cert, AriscaCertWasmGuestFn256.cert,
  AriscaCertWasmGuestS21.cert.part1, AriscaCertWasmGuestFn258.cert,
  AriscaCertWasmGuestS21.cert.part2, AriscaCertWasmGuestFn260.cert,
  AriscaCertWasmGuestFn261.cert, AriscaCertWasmGuestFn262.cert,
  AriscaCertWasmGuestS21.cert.part3]

@[expose] noncomputable def seg : SegChunks armTarget armLegalTarget [] 0 30720 :=
  SegChunks.ofList segs

theorem fns_eq :
    GuestFlatS18.fns ++ GuestFlatS19.fns ++ GuestFlatS20.fns ++ GuestFlatS21.fns = seg.fns := by
  t_kernel_rfl

theorem extOk : checkChunksExt AriscaCertWasmGuestAcc.ext6 seg.chunks = true := by
  t_kernel_rfl

theorem nextExt_eq :
    chunksNextExt AriscaCertWasmGuestAcc.ext6 seg.chunks =
      AriscaCertWasmGuestAcc.ext7 := by
  t_kernel_rfl

theorem callsOk :
    checkChunksCalls [] AriscaCertWasmGuestAcc.sigs6 (seg.chunks.map Chunk.acyc) =
      true := by
  t_kernel_rfl

theorem nextSigs_eq :
    chunksNextSigs AriscaCertWasmGuestAcc.sigs6 (seg.chunks.map Chunk.acyc) =
      AriscaCertWasmGuestAcc.sigs7 := by
  t_kernel_rfl

theorem names_eq :
    (chunksFns seg.chunks).map Fn.name = AriscaCertWasmGuestAcc.names6 := by
  t_kernel_rfl

theorem namesOk : AriscaCertWasmGuestAcc.names6.all fnNameOk = true := by
  decide

theorem codeSize_lt :
    ((chunksCode seg.chunks).map armDirSize).sum < 2 ^ 56 := by
  exact of_decide_eq_true (by t_kernel_rfl)

@[expose] noncomputable def group : GuestGroup armTarget armLegalTarget 30720 armDirSize where
  seg := seg
  extIn := AriscaCertWasmGuestAcc.ext6
  extOk := extOk
  sigsIn := AriscaCertWasmGuestAcc.sigs6
  callsOk := callsOk
  names := AriscaCertWasmGuestAcc.names6
  names_eq := names_eq
  namesOk := namesOk
  codeSize_lt := codeSize_lt

end LeanQbe.T.Arm64.AriscaCertWasmGuestG6
