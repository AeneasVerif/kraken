/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0
public import LeanQbe.T.LeanLCNF.LcnfC0Full
public import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Program
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Frontend.C0

/-!
# Pure-C0 Dynamic Multi-Chunk Runtime, `Init`/`Std` Extensions & Standalone `IO` (`Runtime/Io`)

Assembles `rtC0IoMod` (`123` acyclic pure-C0 functions, `<= 6` SysV/AAPCS64 register parameters per
function, `exits = ["lcnf_panic"]`) for Self-Hosting Wave A3 (`SH-3`) without modifying the
80-function `rtC0CoreMod` or `Claims/*`:

1. **`rtR0DynMod` (`7` fns, [lcnf_c0_r0_dyn.c](LeanQbe/T/LeanLCNF/c0/lcnf_c0_r0_dyn.c))**:
   Multi-chunk `mmap` heap expansion (`lcnf_host_grow_heap`) with tail-chunk freelist carving,
   dynamic DFS worklist doubling (`lcnf_host_grow_work`), and external `IO.FS.Handle` (`tag == 247`)
   deterministic close on `m_rc: 1 → 0`.
2. **`rtR1Mod` (`34`) + `rtR2Mod` (`22`) + `rtR2bMod` (`19`)**:
   Reused verbatim from `LcnfC0Full`, resolving `lcnf_alloc` / `lcnf_free_obj` /
   `lcnf_dec_ref_cold` / `lcnf_mark_persistent` to `rtR0DynMod`.
3. **`rtSh3ExtMod` (`24` fns, [lcnf_c0_sh3_ext.c](LeanQbe/T/LeanLCNF/c0/lcnf_c0_sh3_ext.c))**:
   `mixHash`, MurmurHash64A `String.hash` / `String.Slice.hash` / `ByteArray.hash`,
   `String.toByteArray`, RFC-3629 `ByteArray.validateUTF8`, `String.ofByteArray`,
   `ByteArray.copySlice`, `String.Slice.Pattern.Internal.memcmpStr`,
   `String.Pos.{Raw.set,set,Raw.prev}`, `String.Internal.{offsetOfPos,posOf,pushn,isPrefixOf}`,
   `Int64.ofInt` / `Int{8,16,32}.{ofInt,toInt}` / `Int64.{div,mod,shiftLeft,shiftRight}`, and
   `panicCore`.
4. **`rtIoPrimMod` (`17` fns, [lcnf_c0_io_prim.c](LeanQbe/T/LeanLCNF/c0/lcnf_c0_io_prim.c))**:
   Unboxed-`RealWorld` POSIX `IO` (`IO.FS.Handle.{mk,read,write,putStr,flush,getLine,isTty}`,
   `System.FilePath.metadata`, `IO.{getArgs,monoMsNow,monoNanosNow,Process.exit}`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Io

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF

@[expose] public section

local elab "rt_sh3_c0_file! " pfx:ident path:str : command => do
  let content ← IO.FS.readFile (← resolveRepoFilePath path.getString)
  elabC0Module (some pfx.getId) content
    (exits := ["lcnf_panic"]) (forceExpose := true) (emitWf := true)

local elab "rt_sh4_c0_file! " pfx:ident path:str : command => do
  let content ← IO.FS.readFile (← resolveRepoFilePath path.getString)
  let src := "#define LCNF_C0_SH4_ONLY 1\n#define LCNF_C0_SH4_EXT 1\n" ++ content
  elabC0Module (some pfx.getId) src
    (exits := ["lcnf_panic"]) (forceExpose := true) (emitWf := true)

rt_sh3_c0_file! rtR0Dyn "LeanQbe/T/LeanLCNF/c0/lcnf_c0_r0_dyn.c"
rt_sh3_c0_file! rtSh3Ext "LeanQbe/T/LeanLCNF/c0/lcnf_c0_sh3_ext.c"
rt_sh3_c0_file! rtIoPrim "LeanQbe/T/LeanLCNF/c0/lcnf_c0_io_prim.c"
rt_sh4_c0_file! rtSh4Ext "LeanQbe/T/LeanLCNF/c0/lcnf_c0_sh3_ext.c"

/-- Thin POSIX host syscall externs implemented in `test/lcnf/lcnf_io_shim.c`. -/
def rtC0IoHostExterns : List Extern :=
  [ { name := "lcnf_host_grow_heap", as := [i64, i64], rs := [i64] }
  , { name := "lcnf_host_grow_work", as := [i64, i64], rs := [i64] }
  , { name := "lcnf_host_handle_close", as := [i64, i64], rs := [] }
  , { name := "lcnf_host_panic_msg", as := [i64, i64], rs := [] }
  , { name := "lcnf_host_io_open", as := [i64, i64, i64], rs := [i64] }
  , { name := "lcnf_host_io_read", as := [i64, i64, i64], rs := [i64] }
  , { name := "lcnf_host_io_write", as := [i64, i64, i64], rs := [i64] }
  , { name := "lcnf_host_io_flush", as := [i64], rs := [i64] }
  , { name := "lcnf_host_io_read_byte", as := [i64], rs := [i64] }
  , { name := "lcnf_host_io_is_tty", as := [i64], rs := [i64] }
  , { name := "lcnf_host_io_stat", as := [i64, i64, i64], rs := [i64] }
  , { name := "lcnf_host_strerror_len", as := [i64], rs := [i64] }
  , { name := "lcnf_host_strerror_copy", as := [i64, i64, i64], rs := [] }
  , { name := "lcnf_host_argc", as := [i64], rs := [i64] }
  , { name := "lcnf_host_argv_ptr", as := [i64], rs := [i64] }
  , { name := "lcnf_host_argv_len", as := [i64], rs := [i64] }
  , { name := "lcnf_host_mono_ms", as := [i64], rs := [i64] }
  , { name := "lcnf_host_mono_ns", as := [i64], rs := [i64] }
  , { name := "lcnf_host_exit", as := [i64, i64], rs := [] } ]

/-- All `123` acyclic C0 runtime functions of `rtC0IoMod` in strict callees-before-callers order:
`rtR0Dyn` (`7`) ++ `rtR1` (`34`) ++ `rtR2` (`22`) ++ `rtR2b` (`19`) ++ `rtSh3Ext` (`24`) ++
`rtIoPrim` (`17`). -/
def rtC0IoFns : List Fn :=
  rtR0Dyn_fns ++ rtR1Mod.fns ++ rtR2Mod.fns ++ rtR2bMod.fns ++ rtSh3Ext_fns ++ rtIoPrim_fns

/-- Unified Wave-A3 pure-C0 runtime module (`123` functions, `19` POSIX host externs,
`exits = ["lcnf_panic"]`). -/
def rtC0IoMod : Module :=
  { fns := rtC0IoFns
    externs := rtC0IoHostExterns
    exits := ["lcnf_panic"] }

/-- Link lowered `LeanLCNF` program functions (`tfs`) against `rtC0IoMod`. -/
def linkLcnfWithRtC0Io (tfs : List Frontend.C0.TFlatFn) (withFloats : Bool := false) : Module :=
  { fns := rtC0IoFns ++ Frontend.C0.tflatFnsToFns tfs
    externs := if withFloats then rtC0IoHostExterns ++ rtC0FloatExterns else rtC0IoHostExterns
    exits := rtExitSyms }

/-- All `152` acyclic pure-C0 runtime functions of `rtC0SelfHostMod` (Wave B1 / `SH-4`):
`rtC0IoFns` (`123`) ++ `Runtime.SoftFloat.softFloatMod.fns` (`27`) ++ `rtSh4Ext_fns` (`2`). -/
def rtC0SelfHostFns : List Fn :=
  rtC0IoFns ++ Runtime.SoftFloat.softFloatMod.fns ++ rtSh4Ext_fns

/-- Complete Wave-B1 self-hosting pure-C0 runtime module (`152` pure-C0 functions covering `38/38`
`Lower.rtCalls`, `31/31` `Lower.sh3RtCalls`, and `2/2` `Lower.sh4RtCalls`; `19` POSIX host externs;
`0` C float wrappers; `exits = ["lcnf_panic"]`). -/
def rtC0SelfHostMod : Module :=
  { fns := rtC0SelfHostFns
    externs := rtC0IoHostExterns
    exits := ["lcnf_panic"] }

/-- Link lowered `LeanLCNF` program functions (`tfs`) against `rtC0SelfHostMod`. -/
def linkLcnfWithRtC0SelfHost (tfs : List Frontend.C0.TFlatFn) : Module :=
  { fns := rtC0SelfHostFns ++ Frontend.C0.tflatFnsToFns tfs
    externs := rtC0IoHostExterns
    exits := rtExitSyms }

end

public section

theorem rtR0Dyn_fns_wf : ∀ f ∈ rtR0Dyn_fns, f.Wf := by
  intro f hf
  simp only [rtR0Dyn_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r0d_retire_chunk_tail_wf
  · exact r0d_bump_or_grow_wf
  · exact lcnf_alloc_wf
  · exact lcnf_free_obj_wf
  · exact lcnf_dec_ref_cold_wf
  · exact lcnf_mark_persistent_wf
  · exact lcnf_clo_under_wf

theorem rtSh3Ext_fns_wf : ∀ f ∈ rtSh3Ext_fns, f.Wf := by
  intro f hf
  simp only [rtSh3Ext_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcnf_mix_hash_wf
  · exact sh3_read_le64_wf
  · exact sh3_murmur64a_wf
  · exact lcnf_string_hash_wf
  · exact lcnf_slice_hash_wf
  · exact lcnf_ba_hash_wf
  · exact lcnf_string_to_ba_wf
  · exact lcnf_ba_validate_utf8_wf
  · exact sh3_utf8_count_codepoints_wf
  · exact lcnf_string_of_ba_wf
  · exact sh3_mem_move_bytes_wf
  · exact sh3_unbox_clamped_wf
  · exact lcnf_ba_copy_slice_wf
  · exact lcnf_string_memcmp_wf
  · exact lcnf_string_utf8_set_wf
  · exact lcnf_string_utf8_prev_wf
  · exact lcnf_string_offset_of_pos_wf
  · exact lcnf_string_pos_of_wf
  · exact lcnf_string_pushn_wf
  · exact lcnf_string_is_prefix_of_wf
  · exact lcnf_int64_of_int_wf
  · exact lcnf_sint_to_int_wf
  · exact lcnf_int64_bin_wf
  · exact lcnf_panic_core_wf

theorem rtIoPrim_fns_wf : ∀ f ∈ rtIoPrim_fns, f.Wf := by
  intro f hf
  simp only [rtIoPrim_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact io_unbox_hid_wf
  · exact io_mk_ok_wf
  · exact io_mk_err_wrap_wf
  · exact io_mk_errno_err_wf
  · exact lcnf_io_handle_mk_wf
  · exact lcnf_io_handle_read_wf
  · exact lcnf_io_handle_write_wf
  · exact lcnf_io_handle_put_str_wf
  · exact lcnf_io_handle_flush_wf
  · exact lcnf_io_handle_get_line_wf
  · exact lcnf_io_handle_is_tty_wf
  · exact io_mk_sys_time_wf
  · exact lcnf_io_metadata_wf
  · exact lcnf_io_get_args_wf
  · exact lcnf_io_mono_ms_now_wf
  · exact lcnf_io_mono_nanos_now_wf
  · exact lcnf_io_exit_wf

theorem rtC0IoMod_fns_wf : ∀ f ∈ rtC0IoMod.fns, f.Wf := by
  intro f hf
  simp only [rtC0IoMod, rtC0IoFns, List.mem_append] at hf
  rcases hf with ((((h0 | h1) | h2) | h2b) | hsh3) | hio
  · exact rtR0Dyn_fns_wf f h0
  · exact rtR1_fns_wf f h1
  · exact rtR2_fns_wf f h2
  · exact rtR2b_fns_wf f h2b
  · exact rtSh3Ext_fns_wf f hsh3
  · exact rtIoPrim_fns_wf f hio

private theorem allFns_of_mem_io {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | _ :: _, h =>
    ⟨h _ List.mem_cons_self, allFns_of_mem_io (fun _ hm => h _ (List.mem_cons_of_mem _ hm))⟩

theorem rtC0IoMod_allFns_wf : AllFns Fn.Wf rtC0IoMod.fns :=
  allFns_of_mem_io rtC0IoMod_fns_wf

theorem rtC0IoFns_length : rtC0IoFns.length = 123 := by
  decide

theorem rtC0IoHostExterns_length : rtC0IoHostExterns.length = 19 := rfl

theorem rtC0IoMod_checkAcyclic : rtC0IoMod.checkAcyclic = true := by
  t_kernel_rfl

theorem rtC0IoMod_namesNodup : rtC0IoMod.namesNodup := by
  have h := rtC0IoMod_checkAcyclic
  simp only [Module.checkAcyclic, Bool.and_eq_true] at h
  exact Module.namesNodup_of_checkNamesNodup h.1

theorem rtC0IoMod_sysv_args_le_6 : ∀ f ∈ rtC0IoMod.fns, f.as.length ≤ 6 := by
  decide

/-- Every non-float `Lower.rtCalls` AND every SH-3 `Lower.sh3RtCalls` entry is implemented by
`rtC0IoMod.fns` with its exact `(name, as, rs)` signature. -/
theorem rtC0IoMod_rtCalls_sigs_match :
    (∀ entry ∈ rtCalls,
      entry.1 ∉ ["lcnf_float_bin", "lcnf_float_un", "lcnf_float_of_sci"] →
      entry ∈ rtC0IoMod.fns.map Fn.sig) ∧
    (∀ entry ∈ sh3RtCalls, entry ∈ rtC0IoMod.fns.map Fn.sig) := by
  constructor <;> decide

private theorem of_allFns_mem_io {P : Fn → Prop} :
    ∀ {fs : List Fn}, AllFns P fs → ∀ f ∈ fs, P f
  | [], _, _, hm => False.elim (List.not_mem_nil hm)
  | _ :: _, ⟨hd, tl⟩, _, hm => by
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact hd
    · exact of_allFns_mem_io tl _ hrest

theorem rtSh4Ext_fns_wf : ∀ f ∈ rtSh4Ext_fns, f.Wf := by
  intro f hf
  simp only [rtSh4Ext_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact lcnf_string_is_empty_wf
  · exact lcnf_string_uget_byte_wf

theorem rtC0SelfHostMod_fns_wf : ∀ f ∈ rtC0SelfHostMod.fns, f.Wf := by
  intro f hf
  simp only [rtC0SelfHostMod, rtC0SelfHostFns, List.mem_append] at hf
  rcases hf with (hio | hsf) | hsh4
  · exact rtC0IoMod_fns_wf f hio
  · exact of_allFns_mem_io Runtime.SoftFloat.softFloatMod_allFns_wf f hsf
  · exact rtSh4Ext_fns_wf f hsh4

theorem rtC0SelfHostMod_allFns_wf : AllFns Fn.Wf rtC0SelfHostMod.fns :=
  allFns_of_mem_io rtC0SelfHostMod_fns_wf

theorem rtC0SelfHostFns_length : rtC0SelfHostFns.length = 152 := by
  have hsf : Runtime.SoftFloat.softFloatMod.fns.length = 27 := rfl
  have hsh4 : rtSh4Ext_fns.length = 2 := rfl
  simp [rtC0SelfHostFns, rtC0IoFns_length, hsf, hsh4]

theorem rtC0SelfHostMod_checkAcyclic : rtC0SelfHostMod.checkAcyclic = true := by
  t_kernel_rfl

theorem rtC0SelfHostMod_namesNodup : rtC0SelfHostMod.namesNodup := by
  have h := rtC0SelfHostMod_checkAcyclic
  simp only [Module.checkAcyclic, Bool.and_eq_true] at h
  exact Module.namesNodup_of_checkNamesNodup h.1

theorem rtC0SelfHostMod_sysv_args_le_6 : ∀ f ∈ rtC0SelfHostMod.fns, f.as.length ≤ 6 := by
  intro f hf
  simp only [rtC0SelfHostMod, rtC0SelfHostFns, List.mem_append] at hf
  rcases hf with (hio | hsf) | hsh4
  · exact rtC0IoMod_sysv_args_le_6 f hio
  · revert f hsf; decide
  · revert f hsh4; decide

/-- Every `Lower.rtCalls` (`38/38`, including IEEE-754 SoftFloat!), every `Lower.sh3RtCalls`
(`31/31`), and every `Lower.sh4RtCalls` (`2/2`) entry is implemented by `rtC0SelfHostMod.fns`
with its exact `(name, as, rs)` signature. -/
theorem rtC0SelfHostMod_rtCalls_sigs_match :
    (∀ entry ∈ rtCalls, entry ∈ rtC0SelfHostMod.fns.map Fn.sig) ∧
    (∀ entry ∈ sh3RtCalls, entry ∈ rtC0SelfHostMod.fns.map Fn.sig) ∧
    (∀ entry ∈ sh4RtCalls, entry ∈ rtC0SelfHostMod.fns.map Fn.sig) := by
  have hsub1 : ∀ s ∈ rtC0IoMod.fns.map Fn.sig, s ∈ rtC0SelfHostMod.fns.map Fn.sig := by
    intro s hs
    simp only [rtC0SelfHostMod, rtC0SelfHostFns, List.map_append, List.mem_append]
    exact Or.inl (Or.inl hs)
  have hsub2 : ∀ s ∈ Runtime.SoftFloat.softFloatMod.fns.map Fn.sig,
      s ∈ rtC0SelfHostMod.fns.map Fn.sig := by
    intro s hs
    simp only [rtC0SelfHostMod, rtC0SelfHostFns, List.map_append, List.mem_append]
    exact Or.inl (Or.inr hs)
  have hsub3 : ∀ s ∈ rtSh4Ext_fns.map Fn.sig, s ∈ rtC0SelfHostMod.fns.map Fn.sig := by
    intro s hs
    simp only [rtC0SelfHostMod, rtC0SelfHostFns, List.map_append, List.mem_append]
    exact Or.inr hs
  have hfl : ∀ entry ∈ rtCalls,
      entry.1 ∈ ["lcnf_float_bin", "lcnf_float_un", "lcnf_float_of_sci"] →
      entry ∈ Runtime.SoftFloat.softFloatMod.fns.map Fn.sig := by
    decide
  have hsh4 : ∀ entry ∈ sh4RtCalls, entry ∈ rtSh4Ext_fns.map Fn.sig := by
    decide
  refine ⟨fun e he => ?_, fun e he => hsub1 e (rtC0IoMod_rtCalls_sigs_match.2 e he),
    fun e he => hsub3 e (hsh4 e he)⟩
  by_cases hmem : e.1 ∈ ["lcnf_float_bin", "lcnf_float_un", "lcnf_float_of_sci"]
  · exact hsub2 e (hfl e he hmem)
  · exact hsub1 e (rtC0IoMod_rtCalls_sigs_match.1 e he hmem)

end

end LeanQbe.T.LeanLCNF.Runtime.Io
