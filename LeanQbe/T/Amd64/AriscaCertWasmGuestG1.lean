/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.AriscaCertWasmGuestAcc
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS03
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS04
public import LeanQbe.T.Examples.Arisca.Build.GuestFlatS05
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFnG1
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS03
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS04
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS05
import LeanQbe.T.FlatLemmas

/-! # Amd64 Wasm Guest Group G1 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestG1

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] noncomputable def segs : List (SegChunks x64Target x64LegalTarget [] 0 30720) :=
  [AriscaCertWasmGuestFnG1.cert036, AriscaCertWasmGuestS03.cert.part0,
   AriscaCertWasmGuestFnG1.cert038, AriscaCertWasmGuestFnG1.cert039,
   AriscaCertWasmGuestS03.cert.part1, AriscaCertWasmGuestFnG1.cert043,
   AriscaCertWasmGuestFnG1.cert044, AriscaCertWasmGuestS03.cert.part2,
   AriscaCertWasmGuestFnG1.cert046, AriscaCertWasmGuestFnG1.cert047,
   AriscaCertWasmGuestS04.cert.part0, AriscaCertWasmGuestFnG1.cert049,
   AriscaCertWasmGuestS04.cert.part1, AriscaCertWasmGuestFnG1.cert051,
   AriscaCertWasmGuestS04.cert.part2, AriscaCertWasmGuestFnG1.cert053,
   AriscaCertWasmGuestFnG1.cert054, AriscaCertWasmGuestS04.cert.part3,
   AriscaCertWasmGuestFnG1.cert056, AriscaCertWasmGuestS04.cert.part4,
   AriscaCertWasmGuestFnG1.cert058, AriscaCertWasmGuestS04.cert.part5,
   AriscaCertWasmGuestS05.cert.part0, AriscaCertWasmGuestFnG1.cert061,
   AriscaCertWasmGuestS05.cert.part1, AriscaCertWasmGuestFnG1.cert063,
   AriscaCertWasmGuestS05.cert.part2, AriscaCertWasmGuestFnG1.cert065,
   AriscaCertWasmGuestFnG1.cert066, AriscaCertWasmGuestFnG1.cert067,
   AriscaCertWasmGuestS05.cert.part3]

@[expose] noncomputable def seg : SegChunks x64Target x64LegalTarget [] 0 30720 :=
  SegChunks.ofList segs

theorem fns_eq :
    GuestFlatS03.fns ++ GuestFlatS04.fns ++ GuestFlatS05.fns = seg.fns := by
  t_kernel_rfl
theorem extOk :
    checkChunksExt AriscaCertWasmGuestAcc.ext1 seg.chunks = true := by t_kernel_rfl
theorem nextExt_eq : chunksNextExt AriscaCertWasmGuestAcc.ext1 seg.chunks =
    AriscaCertWasmGuestAcc.ext2 := by t_kernel_rfl
theorem callsOk : checkChunksCalls [] AriscaCertWasmGuestAcc.sigs1
    (seg.chunks.map Chunk.acyc) = true := by t_kernel_rfl
theorem nextSigs_eq : chunksNextSigs AriscaCertWasmGuestAcc.sigs1
    (seg.chunks.map Chunk.acyc) = AriscaCertWasmGuestAcc.sigs2 := by t_kernel_rfl
theorem names_eq : (chunksFns seg.chunks).map Fn.name = guestNames1 := by t_kernel_rfl
theorem codeSize_lt : ((chunksCode seg.chunks).map x64DirSize).sum < 2 ^ 56 :=
  of_decide_eq_true (by t_kernel_rfl)

@[expose] noncomputable def group : GuestGroup x64Target x64LegalTarget 30720 x64DirSize where
  seg := seg; extIn := AriscaCertWasmGuestAcc.ext1; extOk := extOk
  sigsIn := AriscaCertWasmGuestAcc.sigs1; callsOk := callsOk
  names := guestNames1; names_eq := names_eq; namesOk := guestNames1_ok
  codeSize_lt := codeSize_lt

end LeanQbe.T.Amd64.AriscaCertWasmGuestG1
