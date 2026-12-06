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
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn146
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn149
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn150
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn151
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn152
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn153
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn154
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS13
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn157
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn160
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn163
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn164
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn167
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS14
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn171
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn172
import LeanQbe.T.FlatLemmas

/-! # Amd64 Wasm Guest Group G4 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestG4

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] noncomputable def segs :
    List (SegChunks x64Target x64LegalTarget [] 0 30720) := [
  AriscaCertWasmGuestS12.cert.part0, AriscaCertWasmGuestFn146.cert,
  AriscaCertWasmGuestS12.cert.part1, AriscaCertWasmGuestFn149.cert,
  AriscaCertWasmGuestFn150.cert, AriscaCertWasmGuestFn151.cert, AriscaCertWasmGuestFn152.cert,
  AriscaCertWasmGuestFn153.cert, AriscaCertWasmGuestFn154.cert,
  AriscaCertWasmGuestS12.cert.part2, AriscaCertWasmGuestS13.cert.part0,
  AriscaCertWasmGuestFn157.cert, AriscaCertWasmGuestS13.cert.part1,
  AriscaCertWasmGuestFn160.cert, AriscaCertWasmGuestS13.cert.part2,
  AriscaCertWasmGuestFn163.cert, AriscaCertWasmGuestFn164.cert,
  AriscaCertWasmGuestS13.cert.part3, AriscaCertWasmGuestFn167.cert,
  AriscaCertWasmGuestS14.cert.part0, AriscaCertWasmGuestFn171.cert,
  AriscaCertWasmGuestFn172.cert, AriscaCertWasmGuestS14.cert.part1]

@[expose] noncomputable def seg : SegChunks x64Target x64LegalTarget [] 0 30720 :=
  SegChunks.ofList segs

theorem fns_eq :
    GuestFlatS12.fns ++ GuestFlatS13.fns ++ GuestFlatS14.fns = seg.fns := by
  t_kernel_rfl

theorem extOk : checkChunksExt AriscaCertWasmGuestAcc.ext4 seg.chunks = true := by
  t_kernel_rfl

theorem nextExt_eq :
    chunksNextExt AriscaCertWasmGuestAcc.ext4 seg.chunks =
      AriscaCertWasmGuestAcc.ext5 := by
  t_kernel_rfl

theorem callsOk :
    checkChunksCalls [] AriscaCertWasmGuestAcc.sigs4 (seg.chunks.map Chunk.acyc) =
      true := by
  t_kernel_rfl

theorem nextSigs_eq :
    chunksNextSigs AriscaCertWasmGuestAcc.sigs4 (seg.chunks.map Chunk.acyc) =
      AriscaCertWasmGuestAcc.sigs5 := by
  t_kernel_rfl

theorem names_eq :
    (chunksFns seg.chunks).map Fn.name = AriscaCertWasmGuestAcc.names4 := by
  t_kernel_rfl

theorem namesOk : AriscaCertWasmGuestAcc.names4.all fnNameOk = true := by
  decide

theorem codeSize_lt :
    ((chunksCode seg.chunks).map x64DirSize).sum < 2 ^ 56 := by
  exact of_decide_eq_true (by t_kernel_rfl)

@[expose] noncomputable def group : GuestGroup x64Target x64LegalTarget 30720 x64DirSize where
  seg := seg
  extIn := AriscaCertWasmGuestAcc.ext4
  extOk := extOk
  sigsIn := AriscaCertWasmGuestAcc.sigs4
  callsOk := callsOk
  names := AriscaCertWasmGuestAcc.names4
  names_eq := names_eq
  namesOk := namesOk
  codeSize_lt := codeSize_lt

end LeanQbe.T.Amd64.AriscaCertWasmGuestG4
