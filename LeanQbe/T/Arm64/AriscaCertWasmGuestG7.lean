/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Arm64.AriscaCertWasmGuestAcc
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS22
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS23
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS24
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS25
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFnG7
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS22
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS23
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS24
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS25
import LeanQbe.T.FlatLemmas

/-! # Arm64 Wasm Guest Group G7 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AriscaCertWasmGuestG7

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] noncomputable def segs : List (SegChunks armTarget armLegalTarget [] 0 30720) :=
  [AriscaCertWasmGuestFnG7.cert264, AriscaCertWasmGuestFnG7.cert265,
   AriscaCertWasmGuestS22.cert.part0, AriscaCertWasmGuestFnG7.cert267,
   AriscaCertWasmGuestS22.cert.part1, AriscaCertWasmGuestFnG7.cert269,
   AriscaCertWasmGuestS22.cert.part2, AriscaCertWasmGuestFnG7.cert272,
   AriscaCertWasmGuestS22.cert.part3, AriscaCertWasmGuestS23.cert.part0,
   AriscaCertWasmGuestFnG7.cert277, AriscaCertWasmGuestFnG7.cert278,
   AriscaCertWasmGuestS23.cert.part1, AriscaCertWasmGuestFnG7.cert280,
   AriscaCertWasmGuestS23.cert.part2, AriscaCertWasmGuestFnG7.cert282,
   AriscaCertWasmGuestFnG7.cert283, AriscaCertWasmGuestS23.cert.part3,
   AriscaCertWasmGuestFnG7.cert285, AriscaCertWasmGuestS23.cert.part4,
   AriscaCertWasmGuestFnG7.cert288, AriscaCertWasmGuestS24.cert.part0,
   AriscaCertWasmGuestFnG7.cert290, AriscaCertWasmGuestS24.cert.part1,
   AriscaCertWasmGuestFnG7.cert298, AriscaCertWasmGuestFnG7.cert299,
   AriscaCertWasmGuestS25.cert.part0, AriscaCertWasmGuestFnG7.cert301,
   AriscaCertWasmGuestFnG7.cert302, AriscaCertWasmGuestS25.cert.part1,
   AriscaCertWasmGuestFnG7.cert309]

@[expose] noncomputable def seg : SegChunks armTarget armLegalTarget [] 0 30720 :=
  SegChunks.ofList segs

theorem fns_eq :
    GuestFlatS22.fns ++ GuestFlatS23.fns ++ GuestFlatS24.fns ++ GuestFlatS25.fns = seg.fns := by
  t_kernel_rfl
theorem extOk :
    checkChunksExt AriscaCertWasmGuestAcc.ext7 seg.chunks = true := by t_kernel_rfl
theorem nextExt_eq : chunksNextExt AriscaCertWasmGuestAcc.ext7 seg.chunks =
    AriscaCertWasmGuestAcc.ext8 := by t_kernel_rfl
theorem callsOk : checkChunksCalls [] AriscaCertWasmGuestAcc.sigs7
    (seg.chunks.map Chunk.acyc) = true := by t_kernel_rfl
theorem nextSigs_eq : chunksNextSigs AriscaCertWasmGuestAcc.sigs7
    (seg.chunks.map Chunk.acyc) = AriscaCertWasmGuestAcc.sigs8 := by t_kernel_rfl
theorem names_eq : (chunksFns seg.chunks).map Fn.name = guestNames7 := by t_kernel_rfl
theorem codeSize_lt : ((chunksCode seg.chunks).map armDirSize).sum < 2 ^ 56 :=
  of_decide_eq_true (by t_kernel_rfl)

@[expose] noncomputable def group : GuestGroup armTarget armLegalTarget 30720 armDirSize where
  seg := seg; extIn := AriscaCertWasmGuestAcc.ext7; extOk := extOk
  sigsIn := AriscaCertWasmGuestAcc.sigs7; callsOk := callsOk
  names := guestNames7; names_eq := names_eq; namesOk := guestNames7_ok
  codeSize_lt := codeSize_lt

end LeanQbe.T.Arm64.AriscaCertWasmGuestG7
