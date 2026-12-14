/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.AriscaCertWasmGuestAcc
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS06
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS07
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS08
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS06
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFnG2
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS07
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS08
import LeanQbe.T.FlatLemmas

/-! # Amd64 Wasm Guest Group G2 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestG2

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] noncomputable def segs : List (SegChunks x64Target x64LegalTarget [] 0 30720) :=
  [AriscaCertWasmGuestS06.cert.part0, AriscaCertWasmGuestFnG2.cert073,
   AriscaCertWasmGuestFnG2.cert074, AriscaCertWasmGuestFnG2.cert075,
   AriscaCertWasmGuestFnG2.cert076, AriscaCertWasmGuestFnG2.cert077,
   AriscaCertWasmGuestS06.cert.part1, AriscaCertWasmGuestFnG2.cert082,
   AriscaCertWasmGuestS06.cert.part2, AriscaCertWasmGuestFnG2.cert084,
   AriscaCertWasmGuestFnG2.cert085, AriscaCertWasmGuestS07.cert.part0,
   AriscaCertWasmGuestFnG2.cert088, AriscaCertWasmGuestFnG2.cert089,
   AriscaCertWasmGuestS07.cert.part1, AriscaCertWasmGuestFnG2.cert092,
   AriscaCertWasmGuestS07.cert.part2, AriscaCertWasmGuestS08.cert.part0,
   AriscaCertWasmGuestFnG2.cert097, AriscaCertWasmGuestS08.cert.part1,
   AriscaCertWasmGuestFnG2.cert106, AriscaCertWasmGuestFnG2.cert107]

@[expose] noncomputable def seg : SegChunks x64Target x64LegalTarget [] 0 30720 :=
  SegChunks.ofList segs

theorem fns_eq :
    GuestFlatS06.fns ++ GuestFlatS07.fns ++ GuestFlatS08.fns = seg.fns := by
  t_kernel_rfl
theorem extOk :
    checkChunksExt AriscaCertWasmGuestAcc.ext2 seg.chunks = true := by t_kernel_rfl
theorem nextExt_eq : chunksNextExt AriscaCertWasmGuestAcc.ext2 seg.chunks =
    AriscaCertWasmGuestAcc.ext3 := by t_kernel_rfl
theorem callsOk : checkChunksCalls [] AriscaCertWasmGuestAcc.sigs2
    (seg.chunks.map Chunk.acyc) = true := by t_kernel_rfl
theorem nextSigs_eq : chunksNextSigs AriscaCertWasmGuestAcc.sigs2
    (seg.chunks.map Chunk.acyc) = AriscaCertWasmGuestAcc.sigs3 := by t_kernel_rfl
theorem names_eq : (chunksFns seg.chunks).map Fn.name = guestNames2 := by t_kernel_rfl
theorem codeSize_lt : ((chunksCode seg.chunks).map x64DirSize).sum < 2 ^ 56 :=
  of_decide_eq_true (by t_kernel_rfl)

@[expose] noncomputable def group : GuestGroup x64Target x64LegalTarget 30720 x64DirSize where
  seg := seg; extIn := AriscaCertWasmGuestAcc.ext2; extOk := extOk
  sigsIn := AriscaCertWasmGuestAcc.sigs2; callsOk := callsOk
  names := guestNames2; names_eq := names_eq; namesOk := guestNames2_ok
  codeSize_lt := codeSize_lt

end LeanQbe.T.Amd64.AriscaCertWasmGuestG2
