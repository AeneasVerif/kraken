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
public import LeanQbe.T.Arm64.AriscaCertWasmGuestFnG6
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS18
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS19
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS20
public import LeanQbe.T.Arm64.AriscaCertWasmGuestS21
import LeanQbe.T.FlatLemmas

/-! # Arm64 Wasm Guest Group G6 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.AriscaCertWasmGuestG6

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] noncomputable def segs : List (SegChunks armTarget armLegalTarget [] 0 30720) :=
  [AriscaCertWasmGuestFnG6.cert216, AriscaCertWasmGuestFnG6.cert217,
   AriscaCertWasmGuestFnG6.cert218, AriscaCertWasmGuestFnG6.cert219,
   AriscaCertWasmGuestS18.cert.part0, AriscaCertWasmGuestFnG6.cert222,
   AriscaCertWasmGuestS18.cert.part1, AriscaCertWasmGuestFnG6.cert224,
   AriscaCertWasmGuestS18.cert.part2, AriscaCertWasmGuestFnG6.cert227,
   AriscaCertWasmGuestFnG6.cert228, AriscaCertWasmGuestS19.cert.part0,
   AriscaCertWasmGuestFnG6.cert230, AriscaCertWasmGuestFnG6.cert231,
   AriscaCertWasmGuestS19.cert.part1, AriscaCertWasmGuestFnG6.cert237,
   AriscaCertWasmGuestFnG6.cert238, AriscaCertWasmGuestFnG6.cert239,
   AriscaCertWasmGuestFnG6.cert240, AriscaCertWasmGuestS20.cert.part0,
   AriscaCertWasmGuestFnG6.cert242, AriscaCertWasmGuestS20.cert.part1,
   AriscaCertWasmGuestFnG6.cert244, AriscaCertWasmGuestS20.cert.part2,
   AriscaCertWasmGuestFnG6.cert248, AriscaCertWasmGuestS20.cert.part3,
   AriscaCertWasmGuestFnG6.cert250, AriscaCertWasmGuestFnG6.cert251,
   AriscaCertWasmGuestFnG6.cert252, AriscaCertWasmGuestFnG6.cert253,
   AriscaCertWasmGuestS21.cert.part0, AriscaCertWasmGuestFnG6.cert255,
   AriscaCertWasmGuestFnG6.cert256, AriscaCertWasmGuestS21.cert.part1,
   AriscaCertWasmGuestFnG6.cert258, AriscaCertWasmGuestS21.cert.part2,
   AriscaCertWasmGuestFnG6.cert260, AriscaCertWasmGuestFnG6.cert261,
   AriscaCertWasmGuestFnG6.cert262, AriscaCertWasmGuestS21.cert.part3]

@[expose] noncomputable def seg : SegChunks armTarget armLegalTarget [] 0 30720 :=
  SegChunks.ofList segs

theorem fns_eq :
    GuestFlatS18.fns ++ GuestFlatS19.fns ++ GuestFlatS20.fns ++ GuestFlatS21.fns = seg.fns := by
  t_kernel_rfl
theorem extOk :
    checkChunksExt AriscaCertWasmGuestAcc.ext6 seg.chunks = true := by t_kernel_rfl
theorem nextExt_eq : chunksNextExt AriscaCertWasmGuestAcc.ext6 seg.chunks =
    AriscaCertWasmGuestAcc.ext7 := by t_kernel_rfl
theorem callsOk : checkChunksCalls [] AriscaCertWasmGuestAcc.sigs6
    (seg.chunks.map Chunk.acyc) = true := by t_kernel_rfl
theorem nextSigs_eq : chunksNextSigs AriscaCertWasmGuestAcc.sigs6
    (seg.chunks.map Chunk.acyc) = AriscaCertWasmGuestAcc.sigs7 := by t_kernel_rfl
theorem names_eq : (chunksFns seg.chunks).map Fn.name = guestNames6 := by t_kernel_rfl
theorem codeSize_lt : ((chunksCode seg.chunks).map armDirSize).sum < 2 ^ 56 :=
  of_decide_eq_true (by t_kernel_rfl)

@[expose] noncomputable def group : GuestGroup armTarget armLegalTarget 30720 armDirSize where
  seg := seg; extIn := AriscaCertWasmGuestAcc.ext6; extOk := extOk
  sigsIn := AriscaCertWasmGuestAcc.sigs6; callsOk := callsOk
  names := guestNames6; names_eq := names_eq; namesOk := guestNames6_ok
  codeSize_lt := codeSize_lt

end LeanQbe.T.Arm64.AriscaCertWasmGuestG6
