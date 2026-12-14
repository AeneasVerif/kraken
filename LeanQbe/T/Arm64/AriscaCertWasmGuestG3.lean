/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Arm64.AriscaCertWasmGuestAcc
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS09
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS10
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS11
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS09
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFnG3
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS10
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS11
import LeanQbe.T.FlatLemmas

/-! # Arm64 Wasm Guest Group G3 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AriscaCertWasmGuestG3

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] noncomputable def segs : List (SegChunks armTarget armLegalTarget [] 0 30720) :=
  [AriscaCertWasmGuestS09.cert.part0, AriscaCertWasmGuestFnG3.cert110,
   AriscaCertWasmGuestS09.cert.part1, AriscaCertWasmGuestFnG3.cert113,
   AriscaCertWasmGuestS09.cert.part2, AriscaCertWasmGuestFnG3.cert118,
   AriscaCertWasmGuestS09.cert.part3, AriscaCertWasmGuestFnG3.cert120,
   AriscaCertWasmGuestFnG3.cert121, AriscaCertWasmGuestS10.cert.part0,
   AriscaCertWasmGuestFnG3.cert124, AriscaCertWasmGuestS10.cert.part1,
   AriscaCertWasmGuestFnG3.cert127, AriscaCertWasmGuestS10.cert.part2,
   AriscaCertWasmGuestFnG3.cert129, AriscaCertWasmGuestS10.cert.part3,
   AriscaCertWasmGuestFnG3.cert132, AriscaCertWasmGuestFnG3.cert133,
   AriscaCertWasmGuestFnG3.cert134, AriscaCertWasmGuestFnG3.cert135,
   AriscaCertWasmGuestS11.cert.part0, AriscaCertWasmGuestFnG3.cert137,
   AriscaCertWasmGuestS11.cert.part1, AriscaCertWasmGuestFnG3.cert139,
   AriscaCertWasmGuestFnG3.cert140, AriscaCertWasmGuestS11.cert.part2,
   AriscaCertWasmGuestFnG3.cert143]

@[expose] noncomputable def seg : SegChunks armTarget armLegalTarget [] 0 30720 :=
  SegChunks.ofList segs

theorem fns_eq :
    GuestFlatS09.fns ++ GuestFlatS10.fns ++ GuestFlatS11.fns = seg.fns := by
  t_kernel_rfl
theorem extOk :
    checkChunksExt AriscaCertWasmGuestAcc.ext3 seg.chunks = true := by t_kernel_rfl
theorem nextExt_eq : chunksNextExt AriscaCertWasmGuestAcc.ext3 seg.chunks =
    AriscaCertWasmGuestAcc.ext4 := by t_kernel_rfl
theorem callsOk : checkChunksCalls [] AriscaCertWasmGuestAcc.sigs3
    (seg.chunks.map Chunk.acyc) = true := by t_kernel_rfl
theorem nextSigs_eq : chunksNextSigs AriscaCertWasmGuestAcc.sigs3
    (seg.chunks.map Chunk.acyc) = AriscaCertWasmGuestAcc.sigs4 := by t_kernel_rfl
theorem names_eq : (chunksFns seg.chunks).map Fn.name = guestNames3 := by t_kernel_rfl
theorem codeSize_lt : ((chunksCode seg.chunks).map armDirSize).sum < 2 ^ 56 :=
  of_decide_eq_true (by t_kernel_rfl)

@[expose] noncomputable def group : GuestGroup armTarget armLegalTarget 30720 armDirSize where
  seg := seg; extIn := AriscaCertWasmGuestAcc.ext3; extOk := extOk
  sigsIn := AriscaCertWasmGuestAcc.sigs3; callsOk := callsOk
  names := guestNames3; names_eq := names_eq; namesOk := guestNames3_ok
  codeSize_lt := codeSize_lt

end LeanQbe.T.Arm64.AriscaCertWasmGuestG3
