/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Arm64.AriscaCertWasmGuestAcc
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS06
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS07
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS08
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS06
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn073
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn074
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn076
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn077
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn082
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn084
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn085
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS07
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn088
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn089
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn092
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS08
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn097
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFn107
import LeanQbe.T.FlatLemmas

/-! # Arm64 Wasm Guest Group G2 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AriscaCertWasmGuestG2

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] noncomputable def segs :
    List (SegChunks armTarget armLegalTarget [] 0 30720) := [
  AriscaCertWasmGuestS06.cert.part0, AriscaCertWasmGuestFn073.cert,
  AriscaCertWasmGuestFn074.cert, AriscaCertWasmGuestS06.cert.part1,
  AriscaCertWasmGuestFn076.cert, AriscaCertWasmGuestFn077.cert,
  AriscaCertWasmGuestS06.cert.part2, AriscaCertWasmGuestFn082.cert,
  AriscaCertWasmGuestS06.cert.part3, AriscaCertWasmGuestFn084.cert,
  AriscaCertWasmGuestFn085.cert, AriscaCertWasmGuestS07.cert.part0,
  AriscaCertWasmGuestFn088.cert, AriscaCertWasmGuestFn089.cert,
  AriscaCertWasmGuestS07.cert.part1, AriscaCertWasmGuestFn092.cert,
  AriscaCertWasmGuestS07.cert.part2, AriscaCertWasmGuestS08.cert.part0,
  AriscaCertWasmGuestFn097.cert, AriscaCertWasmGuestS08.cert.part1,
  AriscaCertWasmGuestFn107.cert]

@[expose] noncomputable def seg : SegChunks armTarget armLegalTarget [] 0 30720 :=
  SegChunks.ofList segs

theorem fns_eq :
    GuestFlatS06.fns ++ GuestFlatS07.fns ++ GuestFlatS08.fns = seg.fns := by
  t_kernel_rfl

theorem extOk : checkChunksExt AriscaCertWasmGuestAcc.ext2 seg.chunks = true := by
  t_kernel_rfl

theorem nextExt_eq :
    chunksNextExt AriscaCertWasmGuestAcc.ext2 seg.chunks =
      AriscaCertWasmGuestAcc.ext3 := by
  t_kernel_rfl

theorem callsOk :
    checkChunksCalls [] AriscaCertWasmGuestAcc.sigs2 (seg.chunks.map Chunk.acyc) =
      true := by
  t_kernel_rfl

theorem nextSigs_eq :
    chunksNextSigs AriscaCertWasmGuestAcc.sigs2 (seg.chunks.map Chunk.acyc) =
      AriscaCertWasmGuestAcc.sigs3 := by
  t_kernel_rfl

theorem names_eq :
    (chunksFns seg.chunks).map Fn.name = AriscaCertWasmGuestAcc.names2 := by
  t_kernel_rfl

theorem namesOk : AriscaCertWasmGuestAcc.names2.all fnNameOk = true := by
  decide

theorem codeSize_lt :
    ((chunksCode seg.chunks).map armDirSize).sum < 2 ^ 56 := by
  exact of_decide_eq_true (by t_kernel_rfl)

@[expose] noncomputable def group : GuestGroup armTarget armLegalTarget 30720 armDirSize where
  seg := seg
  extIn := AriscaCertWasmGuestAcc.ext2
  extOk := extOk
  sigsIn := AriscaCertWasmGuestAcc.sigs2
  callsOk := callsOk
  names := AriscaCertWasmGuestAcc.names2
  names_eq := names_eq
  namesOk := namesOk
  codeSize_lt := codeSize_lt

end LeanQbe.T.Arm64.AriscaCertWasmGuestG2
