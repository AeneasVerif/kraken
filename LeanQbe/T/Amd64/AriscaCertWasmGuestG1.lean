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
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn036
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS03
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn038
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn039
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn043
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn044
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn046
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn047
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS04
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn049
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn051
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn053
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn054
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn056
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn058
public import LeanQbe.T.Amd64.AriscaCertWasmGuestS05
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn061
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn063
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn065
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn066
public import LeanQbe.T.Amd64.AriscaCertWasmGuestFn067
import LeanQbe.T.FlatLemmas

/-! # Amd64 Wasm Guest Group G1 -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AriscaCertWasmGuestG1

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

@[expose] noncomputable def segs :
    List (SegChunks x64Target x64LegalTarget [] 0 30720) := [
  AriscaCertWasmGuestFn036.cert, AriscaCertWasmGuestS03.cert.part0,
  AriscaCertWasmGuestFn038.cert, AriscaCertWasmGuestFn039.cert,
  AriscaCertWasmGuestS03.cert.part1, AriscaCertWasmGuestFn043.cert,
  AriscaCertWasmGuestFn044.cert, AriscaCertWasmGuestS03.cert.part2,
  AriscaCertWasmGuestFn046.cert, AriscaCertWasmGuestFn047.cert,
  AriscaCertWasmGuestS04.cert.part0, AriscaCertWasmGuestFn049.cert,
  AriscaCertWasmGuestS04.cert.part1, AriscaCertWasmGuestFn051.cert,
  AriscaCertWasmGuestS04.cert.part2, AriscaCertWasmGuestFn053.cert,
  AriscaCertWasmGuestFn054.cert, AriscaCertWasmGuestS04.cert.part3,
  AriscaCertWasmGuestFn056.cert, AriscaCertWasmGuestS04.cert.part4,
  AriscaCertWasmGuestFn058.cert, AriscaCertWasmGuestS04.cert.part5,
  AriscaCertWasmGuestS05.cert.part0, AriscaCertWasmGuestFn061.cert,
  AriscaCertWasmGuestS05.cert.part1, AriscaCertWasmGuestFn063.cert,
  AriscaCertWasmGuestS05.cert.part2, AriscaCertWasmGuestFn065.cert,
  AriscaCertWasmGuestFn066.cert, AriscaCertWasmGuestFn067.cert,
  AriscaCertWasmGuestS05.cert.part3]

@[expose] noncomputable def seg : SegChunks x64Target x64LegalTarget [] 0 30720 :=
  SegChunks.ofList segs

theorem fns_eq :
    GuestFlatS03.fns ++ GuestFlatS04.fns ++ GuestFlatS05.fns = seg.fns := by
  t_kernel_rfl

theorem extOk : checkChunksExt AriscaCertWasmGuestAcc.ext1 seg.chunks = true := by
  t_kernel_rfl

theorem nextExt_eq :
    chunksNextExt AriscaCertWasmGuestAcc.ext1 seg.chunks =
      AriscaCertWasmGuestAcc.ext2 := by
  t_kernel_rfl

theorem callsOk :
    checkChunksCalls [] AriscaCertWasmGuestAcc.sigs1 (seg.chunks.map Chunk.acyc) =
      true := by
  t_kernel_rfl

theorem nextSigs_eq :
    chunksNextSigs AriscaCertWasmGuestAcc.sigs1 (seg.chunks.map Chunk.acyc) =
      AriscaCertWasmGuestAcc.sigs2 := by
  t_kernel_rfl

theorem names_eq :
    (chunksFns seg.chunks).map Fn.name = AriscaCertWasmGuestAcc.names1 := by
  t_kernel_rfl

theorem namesOk : AriscaCertWasmGuestAcc.names1.all fnNameOk = true := by
  decide

theorem codeSize_lt :
    ((chunksCode seg.chunks).map x64DirSize).sum < 2 ^ 56 := by
  exact of_decide_eq_true (by t_kernel_rfl)

@[expose] noncomputable def group : GuestGroup x64Target x64LegalTarget 30720 x64DirSize where
  seg := seg
  extIn := AriscaCertWasmGuestAcc.ext1
  extOk := extOk
  sigsIn := AriscaCertWasmGuestAcc.sigs1
  callsOk := callsOk
  names := AriscaCertWasmGuestAcc.names1
  names_eq := names_eq
  namesOk := namesOk
  codeSize_lt := codeSize_lt

end LeanQbe.T.Amd64.AriscaCertWasmGuestG1
