/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.AriscaCertWasmGuestAcc
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS12
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS13
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS14
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS12
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFnG4
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS13
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS14
import LeanQbe.T.FlatLemmas

/-! # Amd64 Wasm Guest Group G4 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestG4

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] noncomputable def segs : List (SegChunks x64Target x64LegalTarget [] 0 30720) :=
  [AriscaCertWasmGuestS12.cert.part0, AriscaCertWasmGuestFnG4.cert146,
   AriscaCertWasmGuestS12.cert.part1, AriscaCertWasmGuestFnG4.cert149,
   AriscaCertWasmGuestFnG4.cert150, AriscaCertWasmGuestFnG4.cert151,
   AriscaCertWasmGuestFnG4.cert152, AriscaCertWasmGuestFnG4.cert153,
   AriscaCertWasmGuestFnG4.cert154, AriscaCertWasmGuestS12.cert.part2,
   AriscaCertWasmGuestS13.cert.part0, AriscaCertWasmGuestFnG4.cert157,
   AriscaCertWasmGuestS13.cert.part1, AriscaCertWasmGuestFnG4.cert160,
   AriscaCertWasmGuestS13.cert.part2, AriscaCertWasmGuestFnG4.cert163,
   AriscaCertWasmGuestFnG4.cert164, AriscaCertWasmGuestS13.cert.part3,
   AriscaCertWasmGuestFnG4.cert167, AriscaCertWasmGuestS14.cert.part0,
   AriscaCertWasmGuestFnG4.cert171, AriscaCertWasmGuestFnG4.cert172,
   AriscaCertWasmGuestS14.cert.part1]

@[expose] noncomputable def seg : SegChunks x64Target x64LegalTarget [] 0 30720 :=
  SegChunks.ofList segs

theorem fns_eq :
    GuestFlatS12.fns ++ GuestFlatS13.fns ++ GuestFlatS14.fns = seg.fns := by
  t_kernel_rfl
theorem extOk :
    checkChunksExt AriscaCertWasmGuestAcc.ext4 seg.chunks = true := by t_kernel_rfl
theorem nextExt_eq : chunksNextExt AriscaCertWasmGuestAcc.ext4 seg.chunks =
    AriscaCertWasmGuestAcc.ext5 := by t_kernel_rfl
theorem callsOk : checkChunksCalls [] AriscaCertWasmGuestAcc.sigs4
    (seg.chunks.map Chunk.acyc) = true := by t_kernel_rfl
theorem nextSigs_eq : chunksNextSigs AriscaCertWasmGuestAcc.sigs4
    (seg.chunks.map Chunk.acyc) = AriscaCertWasmGuestAcc.sigs5 := by t_kernel_rfl
theorem names_eq : (chunksFns seg.chunks).map Fn.name = guestNames4 := by t_kernel_rfl
theorem codeSize_lt : ((chunksCode seg.chunks).map x64DirSize).sum < 2 ^ 56 :=
  of_decide_eq_true (by t_kernel_rfl)

@[expose] noncomputable def group : GuestGroup x64Target x64LegalTarget 30720 x64DirSize where
  seg := seg; extIn := AriscaCertWasmGuestAcc.ext4; extOk := extOk
  sigsIn := AriscaCertWasmGuestAcc.sigs4; callsOk := callsOk
  names := guestNames4; names_eq := names_eq; namesOk := guestNames4_ok
  codeSize_lt := codeSize_lt

end LeanQbe.T.Amd64.AriscaCertWasmGuestG4
