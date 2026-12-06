/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.AriscaCertWasmGuestAcc
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS00
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS01
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS02
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn000
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS00
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn004
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS01
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn017
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn019
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn020
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn023
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS02
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn025
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn027
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn029
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn030
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn031
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn033
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn034
import LeanQbe.T.FlatLemmas

/-! # Amd64 Wasm Guest Group G0 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestG0

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] noncomputable def segs :
    List (SegChunks x64Target x64LegalTarget [] 0 30720) := [
  AriscaCertWasmGuestFn000.cert, AriscaCertWasmGuestS00.cert.part0,
  AriscaCertWasmGuestFn004.cert, AriscaCertWasmGuestS00.cert.part1,
  AriscaCertWasmGuestS01.cert.part0, AriscaCertWasmGuestFn017.cert,
  AriscaCertWasmGuestS01.cert.part1, AriscaCertWasmGuestFn019.cert,
  AriscaCertWasmGuestFn020.cert, AriscaCertWasmGuestS01.cert.part2,
  AriscaCertWasmGuestFn023.cert, AriscaCertWasmGuestS02.cert.part0,
  AriscaCertWasmGuestFn025.cert, AriscaCertWasmGuestS02.cert.part1,
  AriscaCertWasmGuestFn027.cert, AriscaCertWasmGuestS02.cert.part2,
  AriscaCertWasmGuestFn029.cert, AriscaCertWasmGuestFn030.cert, AriscaCertWasmGuestFn031.cert,
  AriscaCertWasmGuestS02.cert.part3, AriscaCertWasmGuestFn033.cert,
  AriscaCertWasmGuestFn034.cert, AriscaCertWasmGuestS02.cert.part4]

@[expose] noncomputable def seg : SegChunks x64Target x64LegalTarget [] 0 30720 :=
  SegChunks.ofList segs

theorem fns_eq :
    GuestFlatS00.fns ++ GuestFlatS01.fns ++ GuestFlatS02.fns = seg.fns := by
  t_kernel_rfl

theorem extOk : checkChunksExt AriscaCertWasmGuestAcc.ext0 seg.chunks = true := by
  t_kernel_rfl

theorem nextExt_eq :
    chunksNextExt AriscaCertWasmGuestAcc.ext0 seg.chunks =
      AriscaCertWasmGuestAcc.ext1 := by
  t_kernel_rfl

theorem callsOk :
    checkChunksCalls [] AriscaCertWasmGuestAcc.sigs0 (seg.chunks.map Chunk.acyc) =
      true := by
  t_kernel_rfl

theorem nextSigs_eq :
    chunksNextSigs AriscaCertWasmGuestAcc.sigs0 (seg.chunks.map Chunk.acyc) =
      AriscaCertWasmGuestAcc.sigs1 := by
  t_kernel_rfl

theorem names_eq :
    (chunksFns seg.chunks).map Fn.name = AriscaCertWasmGuestAcc.names0 := by
  t_kernel_rfl

theorem namesOk : AriscaCertWasmGuestAcc.names0.all fnNameOk = true := by
  decide

theorem codeSize_lt :
    ((chunksCode seg.chunks).map x64DirSize).sum < 2 ^ 56 := by
  exact of_decide_eq_true (by t_kernel_rfl)

@[expose] noncomputable def group : GuestGroup x64Target x64LegalTarget 30720 x64DirSize where
  seg := seg
  extIn := AriscaCertWasmGuestAcc.ext0
  extOk := extOk
  sigsIn := AriscaCertWasmGuestAcc.sigs0
  callsOk := callsOk
  names := AriscaCertWasmGuestAcc.names0
  names_eq := names_eq
  namesOk := namesOk
  codeSize_lt := codeSize_lt

end LeanQbe.T.Amd64.AriscaCertWasmGuestG0
