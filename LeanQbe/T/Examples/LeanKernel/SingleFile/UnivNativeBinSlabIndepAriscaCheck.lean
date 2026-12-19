/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuel
public import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack ARiSCA 4-Region Relocation Config & Complete 44-Function Certificate
(`SingleFile/UnivNativeBinSlabIndepAriscaCheck`)

Strictly arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`,
`0` `Arisca.Spec.*` / `Arisca.Proofs.*` imports):
- Single unified 4-region zero-slack 8B-aligned config `ariscaZSCfg`:
  - `R0`: `aig` bytes (`align8 = false`, pure scalar)
  - `R1`: `art` bytes (`align8 = false`, pure scalar)
  - `R2`: `ArCtx` header (`align8 = true`, `776` B = `97` 8-byte slots):
    - slot `0` (`w`): `.shiftedBase 3 776` (`base 3 - 776 = work_base`)
    - slot `1` (`wlen`): `.shiftedCap 3 776` (`= 776 + size 3`)
    - slot `2` (`top`): scalar with `fieldRange [776, 776 + qbe3MaxBytes]`
    - slot `8` (`art`): `.optPtr 1`
    - `40` arena-allocated pointers (`aig`, `olit`, `in_net..rpool`, `cur_rp`): `.optPtr 3`
    - `3` slice-offset rule pointers (`cur_rm`, `cur_rl`, `cur_rh`, slots `73, 74, 75`):
      `.optPtrOff 3` (all start at `0#64` on entry to `ar_check_main`!)
    - `fieldRanges` on `cx->tc` (`off = 668, [0, 1]`) and `cx->pc` (`off = 680, [0, 1]`)
  - `R3`: carved data arena at `work_base + 776` (`align8 = true`, pure scalar)
- Sharded `t_kernel_rfl` certificates covering `43 / 44` functions of `ariscaModule` below
  `arisca_check_bytes`, plus direct straight-line `zs_ar_aalloc_lockstep` for the 8-line
  zero-loop/zero-call bump allocator `ar_aalloc`, assembled into `zs_arisca_calleeSpec` and
  exporting `zs_arCheckMain_lockstep`.
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepAriscaCheck leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAriscaCheck

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuel

@[expose] public section

/-! ## 1. `ArCtx` 4-Region Zero-Slack Layout (`776` B = `97` 8-byte slots) -/

/-- All `40` `.optPtr 3` arena pointer slots in `ArCtx` (`off / 8`). -/
def zsArCtxOptPtrQs : List Nat :=
  [ 5, 7,
    11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    37, 38, 39, 40,
    43, 44, 45, 46, 47, 48, 49, 50, 51, 52,
    55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 76 ]

/-- The `3` slice-offset rule-cursor pointer slots (`cur_rm`, `cur_rl`, `cur_rh`). -/
def zsArCtxCurOffQs : List Nat := [ 73, 74, 75 ]

/-- Pointer-cell map for `ArCtx` (`776` B):
- slot `0` (`w`): `.shiftedBase 3 776`
- slot `1` (`wlen`): `.shiftedCap 3 776`
- slot `8` (`art`): `.optPtr 1`
- slots in `zsArCtxOptPtrQs`: `.optPtr 3`
- slots `73, 74, 75` (`cur_rm, cur_rl, cur_rh`): `.optPtrOff 3`. -/
def zsArCtxPtrCells : Trie ZSCellKind :=
  let t0 := ((Trie.empty
    |>.insert 0 (.shiftedBase 3 776))
    |>.insert 1 (.shiftedCap 3 776))
    |>.insert 8 (.optPtr 1)
  let t1 := zsArCtxOptPtrQs.foldl (fun t q => t.insert q (.optPtr 3)) t0
  zsArCtxCurOffQs.foldl (fun t q => t.insert q (.optPtrOff 3)) t1

/-- `ZSStructDesc` for Region `2` (`ArCtx`, `776` bytes, `3` scalar `fieldRanges`: `top`, `tc`,
`pc`). -/
def zsArCtxDesc : ZSStructDesc :=
  { size := 776
    ptrCells := zsArCtxPtrCells
    fieldRanges :=
      [ { off := 16, width := 8, lo := 776, hi := 776 + qbe3MaxBytes }
      , { off := 668, width := 4, lo := 0, hi := 1 }
      , { off := 680, width := 4, lo := 0, hi := 1 } ] }

/-- Zero-slack 8B-aligned 4-region ARiSCA relocation config (`aig`, `art`, `ArCtx`, `data`). -/
def ariscaZSCfg : ZSCfg :=
  { regions :=
      [ { align8 := false, struct? := none }
      , { align8 := false, struct? := none }
      , { align8 := true, struct? := some zsArCtxDesc }
      , { align8 := true, struct? := none } ] }

/-! ## 2. Signature Table & Block Hints for ALL `44` Functions Below `arisca_check_bytes` -/

abbrev zsArAigPtr : ZSRKind := .ptr 0 (.bnd 0)
abbrev zsArArtPtr : ZSRKind := .ptr 1 (.bnd 0)
abbrev zsArArtOff : ZSRKind := .optPtrOff 1
abbrev zsArCtxPtr : ZSRKind := .hdr 2 0 0 0
abbrev zsArDataOpt : ZSRKind := .optPtr 3
abbrev zsArDataOff : ZSRKind := .optPtrOff 3
abbrev zsArScal : ZSRKind := .scal .any

def zsArPureScal (nA nR : Nat) : ZSSig :=
  ⟨List.replicate nA zsArScal, List.replicate nR zsArScal⟩

def zsArCtxScal (nExtra nR : Nat) : ZSSig :=
  ⟨zsArCtxPtr :: List.replicate nExtra zsArScal, List.replicate nR zsArScal⟩

def ariscaZSTbl : ZSSigTable := [
  -- Header (10)
  ("ar_rd32", ⟨[zsArArtOff], [zsArScal]⟩),
  ("ar_next_word", zsArCtxScal 0 2),
  ("ar_aalloc", ⟨[zsArCtxPtr, zsArScal], [zsArDataOpt]⟩),
  ("u64_mul128", zsArPureScal 2 2),
  ("ar_cmul", zsArCtxScal 4 2),
  ("ar_cadd", zsArCtxScal 4 2),
  ("ar_csub", zsArCtxScal 4 2),
  ("ar_cneg", zsArCtxScal 2 2),
  ("ar_cfrom_small", zsArCtxScal 1 2),
  ("ar_cpow2", zsArCtxScal 1 2),
  -- Parse (5)
  ("ar_pnum", ⟨[.ptr 0 .unbnd, zsArScal, zsArScal], [zsArScal, zsArScal, zsArScal]⟩),
  ("ar_pch", ⟨[.ptr 0 .unbnd, zsArScal, zsArScal, zsArScal], [zsArScal, zsArScal]⟩),
  ("ar_pvarint", ⟨[.ptr 0 .unbnd, zsArScal, zsArScal], [zsArScal, zsArScal, zsArScal]⟩),
  ("ar_parse_aig", ⟨[zsArCtxPtr, zsArAigPtr, zsArScal], [zsArScal]⟩),
  ("ar_parse_art_header_and_tables", ⟨[zsArCtxPtr, zsArArtPtr, zsArScal], [zsArScal]⟩),
  -- Poly (16)
  ("ar_mcmp", ⟨[zsArDataOff, zsArDataOff], [zsArScal]⟩),
  ("ar_mhas_from", ⟨[zsArDataOff, zsArScal, zsArScal], [zsArScal]⟩),
  ("ar_sigbit", zsArPureScal 1 1),
  ("ar_msig", ⟨[zsArDataOff], [zsArScal]⟩),
  ("ar_mvanish", ⟨[zsArCtxPtr, zsArDataOff], [zsArScal]⟩),
  ("ar_munion", ⟨[zsArDataOff, zsArDataOff, zsArScal, zsArDataOff], [zsArScal]⟩),
  ("ar_compact", zsArCtxScal 0 0),
  ("ar_sort_combine", zsArCtxScal 0 1),
  ("ar_gallop", ⟨[zsArDataOff, zsArDataOff, zsArScal, zsArScal, zsArDataOff], [zsArScal]⟩),
  ("ar_merge_products", zsArCtxScal 1 0),
  ("ar_apply", zsArCtxScal 1 1),
  ("ar_add_q", zsArCtxScal 5 1),
  ("ar_build_sp0", zsArCtxScal 0 1),
  ("ar_load_rule", zsArCtxScal 1 1),
  ("ar_store_rule", zsArCtxScal 1 1),
  ("ar_build_R", zsArCtxScal 1 1),
  -- Driver (13, all except arisca_check_bytes)
  ("ar_ttsim", ⟨[zsArCtxPtr, zsArScal, .scal (.range 0 6 1), zsArScal], [zsArScal, zsArScal]⟩),
  ("ar_dzero", ⟨[zsArDataOff], []⟩),
  ("ar_dlit", ⟨[zsArDataOff, zsArScal, zsArScal], []⟩),
  ("ar_dmul", ⟨[zsArDataOff, zsArDataOff, zsArDataOff], []⟩),
  ("ar_daxpy", ⟨[zsArDataOff, zsArScal, zsArDataOff], []⟩),
  ("ar_dcanon", ⟨[zsArCtxPtr, zsArDataOff], [zsArScal]⟩),
  ("ar_install_rule", zsArCtxScal 2 1),
  ("ar_mask6", zsArPureScal 1 1),
  ("ar_do_gate", zsArCtxScal 0 1),
  ("ar_do_cone", zsArCtxScal 0 1),
  ("ar_setup_dynamic", zsArCtxScal 0 1),
  ("arisca_check_aig", ⟨[zsArCtxPtr, zsArArtPtr, zsArScal], [zsArScal]⟩),
  ("ar_check_main", ⟨[zsArCtxPtr, zsArAigPtr, zsArScal, zsArArtPtr, zsArScal], [zsArScal]⟩)
]

def zsArBlockHints (nm : Sym) : ZSBlockHints :=
  match nm with
  | "ar_merge_products" =>
      Trie.empty.insert 2 [zsArScal, zsArScal, zsArDataOff]
  | "ar_sort_combine" =>
      Trie.empty.insert 6 [zsArDataOpt, zsArDataOpt, zsArScal]
  | "ar_build_R" =>
      Trie.empty.insert 18 [zsArDataOpt, zsArDataOpt, zsArScal]
  | "ar_ttsim" =>
      ((Trie.empty
        |>.insert 1 [zsArScal, .scal (.range 0 6 1)])
        |>.insert 6 [.scal (.range 0 6 1), zsArScal, zsArScal, zsArScal, zsArScal])
        |>.insert 18 [zsArScal, zsArScal, .scal (.range 0 6 1)]
  | "ar_do_gate" =>
      ((((((((((Trie.empty
        |>.insert 0 [.scal (.range 1 2 1)])
        |>.insert 1 [.scal (.range 2 3 1)])
        |>.insert 2 [zsArScal, .scal (.range 0 2 1)])
        |>.insert 5 [zsArScal, .scal (.range 0 3 1)])
        |>.insert 6 [zsArScal, .scal (.range 0 6 1)])
        |>.insert 8 [zsArScal, .scal (.range 0 6 1)])
        |>.insert 10 [.scal (.range 0 6 1)])
        |>.insert 12 [zsArScal, .scal (.range 0 3 1)])
        |>.insert 15 [zsArScal, .scal (.range 0 2 1)])
        |>.insert 19 [zsArDataOff])
  | _ => .empty

def zsArHeaderOtherFns : List Fn := Header.fns.take 2 ++ Header.fns.drop 3
def zsArAallocFn : Fn :=
  ⟨"ar_aalloc", [i64, i64], [i64], Header.ar_aalloc_body⟩
def zsArDriverMainFns : List Fn := Driver.fns.take 13

end

/-! ## 3. Direct WP-Based Existential-Fuel Lock-Step for `ar_aalloc` (0 Loops, 0 Calls) -/

private theorem zs_arAalloc_totalSize_ge_r3 {ρ : Placement}
    (hV : ZSValidPlacement ariscaZSCfg ρ) : ρ.size 3 ≤ qbe3MaxBytes := by
  have htot := hV.totalSize
  unfold zsTotalSize at htot
  simp only [ariscaZSCfg, ZSCfg.numRegions, List.length_cons, List.length_nil,
    List.range, List.range.loop, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at htot
  omega

private theorem zs_arAalloc_loadInt_of_loadVal {m : Mem 64} {a v : BitVec 64}
    (hl : loadVal m i64 a = some v) : ∃ i : Int, m.loadInt a 8 = some i := by
  unfold loadVal at hl; dsimp only [Ty.bytes, Ty.size] at hl
  cases hli : m.loadInt a 8 with
  | none => rw [hli] at hl; cases hl
  | some i => exact ⟨i, rfl⟩

private theorem zs_arAalloc_shifted_add {b t : BitVec 64} (hge : 776 ≤ t.toNat) :
    (b - 776#64) + t = b + BitVec.ofNat 64 (t.toNat - 776) := by
  have h1 : t = 776#64 + BitVec.ofNat 64 (t.toNat - 776) := by
    apply BitVec.eq_of_toNat_eq
    have ht := t.isLt
    have h776 : (776#64 : BitVec 64).toNat = 776 := rfl
    rw [BitVec.toNat_add, h776, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : t.toNat - 776 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  conv => lhs; rw [h1]
  rw [← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem zs_arAalloc_wp_fail {Γ : Env} {cx nb top wlen : BitVec 64} {m : Mem 64}
    (htop : loadVal m i64 (cx + 16#64) = some top)
    (hwlen : loadVal m i64 (cx + 8#64) = some wlen)
    (hfail : (BitVec.ult wlen top ||
      BitVec.ult (wlen - top) (((8 : BitVec 64) - (top &&& 7)) &&& 7) ||
      BitVec.ult (wlen - (top + (((8 : BitVec 64) - (top &&& 7)) &&& 7))) nb) = true) :
    Func.wp Γ Header.ar_aalloc_body (cx, nb, ()) m
      (fun r m' => r = (0#64, ()) ∧ m' = m) (fun _ _ _ _ => False) := by
  simp only [Func.wp, Header.ar_aalloc_body, wp_let_add_eq, wp_let_sub_eq, wp_let_and_eq,
    wp_let_cmp_eq, wp_load, wp_store, wp_jnz, wp_ret, vals_nil, vals_cons,
    Arg.val_var, Arg.val_imm, liftCmp, lift2, cast_eq]
  simp only [CmpOp.evalBits]
  refine ⟨top, htop, wlen, hwlen, (fun _ => ⟨rfl, trivial⟩), fun hc1 =>
    ⟨wlen, hwlen, top, htop, top, htop, (fun _ => ⟨rfl, trivial⟩), fun hc2 =>
      ⟨top, htop, wlen, hwlen, (fun _ => ⟨rfl, trivial⟩), fun hc3 => by
        rw [hc1, hc2, hc3] at hfail; cases hfail⟩⟩⟩

private theorem zs_arAalloc_wp_ok {Γ : Env} {cx nb top wlen w : BitVec 64} {m : Mem 64}
    (htop : loadVal m i64 (cx + 16#64) = some top)
    (hwlen : loadVal m i64 (cx + 8#64) = some wlen)
    (hc1 : BitVec.ult wlen top = false)
    (hc2 : BitVec.ult (wlen - top) (((8 : BitVec 64) - (top &&& 7)) &&& 7) = false)
    (hc3 : BitVec.ult (wlen - (top + (((8 : BitVec 64) - (top &&& 7)) &&& 7))) nb = false)
    (hst : storeOk m i64 (cx + 16#64))
    (hw_st : loadVal (storeMem m i64 (cx + 16#64)
      (top + (((8 : BitVec 64) - (top &&& 7)) &&& 7) + nb)) i64 cx = some w) :
    Func.wp Γ Header.ar_aalloc_body (cx, nb, ()) m
      (fun r m' =>
        r = (w + (top + (((8 : BitVec 64) - (top &&& 7)) &&& 7)), ()) ∧
        m' = storeMem m i64 (cx + 16#64) (top + (((8 : BitVec 64) - (top &&& 7)) &&& 7) + nb))
      (fun _ _ _ _ => False) := by
  simp only [Func.wp, Header.ar_aalloc_body, wp_let_add_eq, wp_let_sub_eq, wp_let_and_eq,
    wp_let_cmp_eq, wp_load, wp_store, wp_jnz, wp_ret, vals_nil, vals_cons,
    Arg.val_var, Arg.val_imm, liftCmp, lift2, cast_eq]
  simp only [CmpOp.evalBits]
  refine ⟨top, htop, wlen, hwlen, (fun h => by rw [hc1] at h; cases h), fun _ =>
    ⟨wlen, hwlen, top, htop, top, htop, (fun h => by rw [hc2] at h; cases h), fun _ =>
      ⟨top, htop, wlen, hwlen, (fun h => by rw [hc3] at h; cases h), fun _ =>
        ⟨hst, w, hw_st, rfl, rfl⟩⟩⟩⟩

/-- Existential-fuel zero-slack lock-step proof for the 8-line bump allocator `ar_aalloc`. -/
private theorem zs_ar_aalloc_lockstep :
    ZSFnLockstepGoodAny ariscaZSCfg ariscaModule zsArAallocFn
      ⟨[zsArCtxPtr, zsArScal], [zsArDataOpt]⟩ := by
  intro ρ₁ ρ₂ hG fuel₁ args₁ args₂ m₁ m₂ r₁ m₁' hargs hm h1 _
  rcases args₁ with ⟨cx₁, nb₁, ⟨⟩⟩; rcases args₂ with ⟨cx₂, nb₂, ⟨⟩⟩
  rcases hargs with ⟨hcx, ⟨rfl, _⟩, _⟩
  have hcx_eq : cx₁ = ρ₁.base 2 ∧ cx₂ = ρ₂.base 2 := by
    rcases hcx with ⟨_, o, _, ho, _, _, rfl, rfl⟩
    have : o = 0 := by omega
    subst this; exact ⟨by simp, by simp⟩
  rcases hcx_eq with ⟨rfl, rfl⟩
  have hvp := hG.toValidPair
  have hsz2 : 776 ≤ ρ₁.size 2 := hvp.valid₁.structSize 2 (by decide) zsArCtxDesc rfl
  have hsz3_le : ρ₁.size 3 ≤ qbe3MaxBytes := zs_arAalloc_totalSize_ge_r3 hvp.valid₁
  have ha16 : ZSValRel ariscaZSCfg ρ₁ ρ₂ (.hdr 2 16 16 0) i64
      (ρ₁.base 2 + 16#64) (ρ₂.base 2 + 16#64) :=
    ⟨by decide, 16, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩
  have ha8 : ZSValRel ariscaZSCfg ρ₁ ρ₂ (.hdr 2 8 8 0) i64
      (ρ₁.base 2 + 8#64) (ρ₂.base 2 + 8#64) :=
    ⟨by decide, 8, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩
  have ha0 : ZSValRel ariscaZSCfg ρ₁ ρ₂ (.hdr 2 0 0 0) i64 (ρ₁.base 2) (ρ₂.base 2) :=
    ⟨by decide, 0, Nat.le_refl _, Nat.le_refl _, by simp, by omega, by simp, by simp⟩
  have hchk16 : zsCheckLoadAddrHdr ariscaZSCfg i64 (.hdr 2 16 16 0) =
      some (.scal (.range 776 (776 + qbe3MaxBytes) 1)) := by t_kernel_rfl
  have hchk8 : zsCheckLoadAddrHdr ariscaZSCfg i64 (.hdr 2 8 8 0) =
      some (.scal (.shiftedCap 3 776 776)) := by t_kernel_rfl
  have hchk0 : zsCheckLoadAddrHdr ariscaZSCfg i64 (.hdr 2 0 0 0) =
      some (.shiftedBase 3 776) := by t_kernel_rfl
  have hchk_st : zsCheckStoreAddrHdr ariscaZSCfg i64
      (.scal (.range 776 (776 + qbe3MaxBytes) 1)) (.hdr 2 16 16 0) = true := by t_kernel_rfl
  have hwf_aalloc : Header.ar_aalloc_body.Wf :=
    Header.fns_wf zsArAallocFn (List.mem_of_getElem? (i := 2) rfl)
  have hterm_empty : EnvTerminates ariscaModule (fun _ _ _ _ _ _ _ => False) :=
    fun _ _ _ _ _ _ _ h => False.elim h
  have hwp1 : Func.wp (runEnv ariscaModule) Header.ar_aalloc_body (ρ₁.base 2, nb₁, ()) m₁
      (fun r m' => r = r₁ ∧ m' = m₁') (fun _ _ _ _ => False) := by
    rw [← Func.renorm_eq_self hwf_aalloc]
    exact interpFlat_complete (M := ariscaModule) (fun _ _ _ _ _ _ _ h => h) fuel₁
      (fun r m' => r = r₁ ∧ m' = m₁') (fun _ _ _ _ => False) [] []
      (pushTup (as := [i64, i64]) (ρ₁.base 2, nb₁, ()) [])
      (reifyFunc Header.ar_aalloc_body) m₁ (.ok r₁ m₁')
      (by t_kernel_rfl) .nil h1 (by intro h; cases h) ⟨rfl, rfl⟩
  simp only [Func.wp, Header.ar_aalloc_body, wp_let_add_eq, wp_let_sub_eq, wp_let_and_eq,
    wp_let_cmp_eq, wp_load, wp_store, wp_jnz, wp_ret, vals_nil, vals_cons,
    Arg.val_var, Arg.val_imm, liftCmp, lift2, cast_eq] at hwp1
  simp only [CmpOp.evalBits] at hwp1
  obtain ⟨top, hl_top1, wlen, hl_wl1, hbr1_t, hbr1_f⟩ := hwp1
  obtain ⟨top2, hl_top2⟩ := zs_loadVal_hdr_isSome hvp hm hchk16 ha16 hl_top1
  have ⟨rfl, htop_ge, htop_le, _⟩ := zs_load_reloc_hdr_sound hvp hm hchk16 ha16 hl_top1 hl_top2
  obtain ⟨wlen2, hl_wl2⟩ := zs_loadVal_hdr_isSome hvp hm hchk8 ha8 hl_wl1
  have ⟨rfl, _, _, hwl_le⟩ := zs_load_reloc_hdr_sound hvp hm hchk8 ha8 hl_wl1 hl_wl2
  let rem0 := wlen - top
  let pad : BitVec 64 := ((8 : BitVec 64) - (top &&& 7)) &&& 7
  let t := top + pad
  have hrun2_of_wp : ∀ {r₂ m₂'},
      Func.wp (fun _ _ _ _ _ _ _ => False) Header.ar_aalloc_body (ρ₂.base 2, nb₁, ()) m₂
        (fun r m' => r = r₂ ∧ m' = m₂') (fun _ _ _ _ => False) →
      ∃ f₂, interpFn ariscaModule f₂ zsArAallocFn (ρ₂.base 2, nb₁, ()) m₂ = .ok r₂ m₂' := by
    intro r₂ m₂' hwp2
    have hren2 := Func.renorm_spec hwf_aalloc hwp2
    dsimp only [Func.wp, Func.renorm, denoteFunc] at hren2
    obtain ⟨f₂, res₂, hr₂, hne₂, hok₂⟩ := wp_terminates_flat hterm_empty
      (fun r m' => r = r₂ ∧ m' = m₂') (fun _ _ _ _ => False)
      (reifyFunc Header.ar_aalloc_body) (by t_kernel_rfl) [] []
      (pushTup (as := [i64, i64]) (ρ₂.base 2, nb₁, ()) []) m₂ .nil hren2
    cases res₂ with
    | outOfFuel => exact False.elim (hne₂ rfl)
    | ub => exact False.elim hok₂
    | exit _ _ _ => exact False.elim hok₂
    | ok r m' => rcases hok₂ with ⟨rfl, rfl⟩; exact ⟨f₂, hr₂⟩
  cases hc1 : BitVec.ult wlen top with
  | true =>
    rcases hbr1_t hc1 with ⟨rfl, rfl⟩
    obtain ⟨f₂, hr₂⟩ := hrun2_of_wp (zs_arAalloc_wp_fail hl_top2 hl_wl2 (by simp [hc1]))
    exact ⟨f₂, (0#64, ()), m₂, hr₂, ⟨⟨by decide, Or.inl ⟨rfl, rfl⟩⟩, trivial⟩, hm⟩
  | false =>
    obtain ⟨wlen', hl_wl1', top', hl_top1', top'', hl_top1'', hbr2_t, hbr2_f⟩ := hbr1_f hc1
    have h_wl' : wlen' = wlen := Option.some.inj (hl_wl1'.symm.trans hl_wl1); subst wlen'
    have h_t' : top' = top := Option.some.inj (hl_top1'.symm.trans hl_top1); subst top'
    have h_t'' : top'' = top := Option.some.inj (hl_top1''.symm.trans hl_top1); subst top''
    cases hc2 : BitVec.ult rem0 pad with
    | true =>
      rcases hbr2_t hc2 with ⟨rfl, rfl⟩
      obtain ⟨f₂, hr₂⟩ := hrun2_of_wp
        (zs_arAalloc_wp_fail hl_top2 hl_wl2 (by
          dsimp only [rem0, pad] at hc2; rw [hc1, hc2]; rfl))
      exact ⟨f₂, (0#64, ()), m₂, hr₂, ⟨⟨by decide, Or.inl ⟨rfl, rfl⟩⟩, trivial⟩, hm⟩
    | false =>
      obtain ⟨top''', hl_top1''', wlen'', hl_wl1'', hbr3_t, hbr3_f⟩ := hbr2_f hc2
      have h_t''' : top''' = top := Option.some.inj (hl_top1'''.symm.trans hl_top1); subst top'''
      have h_wl'' : wlen'' = wlen := Option.some.inj (hl_wl1''.symm.trans hl_wl1); subst wlen''
      cases hc3 : BitVec.ult (wlen - t) nb₁ with
      | true =>
        rcases hbr3_t hc3 with ⟨rfl, rfl⟩
        obtain ⟨f₂, hr₂⟩ := hrun2_of_wp
          (zs_arAalloc_wp_fail hl_top2 hl_wl2 (by
            dsimp only [rem0, pad] at hc2; dsimp only [t, pad] at hc3
            rw [hc1, hc2, hc3]; rfl))
        exact ⟨f₂, (0#64, ()), m₂, hr₂, ⟨⟨by decide, Or.inl ⟨rfl, rfl⟩⟩, trivial⟩, hm⟩
      | false =>
        obtain ⟨⟨i1, hi1⟩, w1, hl_w1_st, rfl, rfl⟩ := hbr3_f hc3
        obtain ⟨i2, hi2⟩ := zs_arAalloc_loadInt_of_loadVal hl_top2
        have htop_le_wl : top.toNat ≤ wlen.toNat := by
          simp only [BitVec.ult, decide_eq_false_iff_not] at hc1; omega
        have hpad_le_rem : pad.toNat ≤ (wlen - top).toNat := by
          dsimp only [rem0] at hc2
          simp only [BitVec.ult, decide_eq_false_iff_not] at hc2; omega
        have hrem_tn : (wlen - top).toNat = wlen.toNat - top.toNat :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr htop_le_wl)
        have ht_tn : t.toNat = top.toNat + pad.toNat := by
          dsimp only [t]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by have := wlen.isLt; omega)]
        have ht_le_wl : t.toNat ≤ wlen.toNat := by omega
        have hnb_le : nb₁.toNat ≤ wlen.toNat - t.toNat := by
          simp only [BitVec.ult, decide_eq_false_iff_not] at hc3
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr ht_le_wl)] at hc3; omega
        have htop'_tn : (t + nb₁).toNat = t.toNat + nb₁.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by have := wlen.isLt; omega)]
        have hm_st : ZSMemRel ariscaZSCfg ρ₁ ρ₂
            (storeMem m₁ i64 (ρ₁.base 2 + 16#64) (t + nb₁))
            (storeMem m₂ i64 (ρ₂.base 2 + 16#64) (t + nb₁)) :=
          zs_store_reloc_hdr_sound hvp hm hchk_st
            ⟨rfl, by dsimp only [ZSScalRel]; refine ⟨by omega, by omega, Nat.one_dvd _⟩⟩
            ha16 hi1 hi2
        obtain ⟨w2, hl_w2_st⟩ := zs_loadVal_hdr_isSome hvp hm_st hchk0 ha0 hl_w1_st
        obtain ⟨_, _, _, rfl, rfl⟩ := zs_load_reloc_hdr_sound hvp hm_st hchk0 ha0 hl_w1_st hl_w2_st
        obtain ⟨f₂, hr₂⟩ := hrun2_of_wp
          (zs_arAalloc_wp_ok hl_top2 hl_wl2 hc1 hc2 hc3 ⟨i2, hi2⟩ hl_w2_st)
        refine ⟨f₂, ((ρ₂.base 3 - 776#64) + t, ()),
          storeMem m₂ i64 (ρ₂.base 2 + 16#64) (t + nb₁), hr₂, ?_, hm_st⟩
        refine ⟨⟨by decide, Or.inr ⟨t.toNat - 776, by omega, ?_, ?_⟩⟩, trivial⟩
        · exact zs_arAalloc_shifted_add (show 776 ≤ t.toNat by omega)
        · exact zs_arAalloc_shifted_add (show 776 ≤ t.toNat by omega)

/-! ## 4. Sharded `t_kernel_rfl` Certificates & Complete `44`-Fn `ZSCalleeSpec` -/

private theorem zs_ar_header_other_checked :
    zsFnsRelocChecked ariscaZSCfg ariscaZSTbl zsArBlockHints zsArHeaderOtherFns = true := by
  t_kernel_rfl

private theorem zs_ar_parse_checked :
    zsFnsRelocChecked ariscaZSCfg ariscaZSTbl zsArBlockHints Parse.fns = true := by
  t_kernel_rfl

private theorem zs_ar_poly_checked :
    zsFnsRelocChecked ariscaZSCfg ariscaZSTbl zsArBlockHints Poly.fns = true := by
  t_kernel_rfl

private theorem zs_ar_driver_checked :
    zsFnsRelocChecked ariscaZSCfg ariscaZSTbl zsArBlockHints zsArDriverMainFns = true := by
  t_kernel_rfl

private theorem zs_ar_entry_not_in_tbl :
    (zsSigTableLookup ariscaZSTbl (Driver.fns[13]).name).isEmpty = true := by
  t_kernel_rfl

public section

theorem zs_arisca_calleeSpec :
    ZSCalleeSpecAny ariscaZSCfg (zsSigTableLookup ariscaZSTbl) ariscaModule := by
  intro f as bs body sig hlook hsig
  obtain ⟨fn, hmem, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlook
  change fn ∈ Header.fns ++ Parse.fns ++ Poly.fns ++ Driver.fns at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((h | h) | h) | h
  · have hsp : Header.fns = Header.fns.take 2 ++ zsArAallocFn :: Header.fns.drop 3 := by rfl
    rw [hsp, List.mem_append, List.mem_cons] at h
    rcases h with h2 | rfl | h3
    · have hall := List.all_eq_true.mp zs_ar_header_other_checked fn (List.mem_append_left _ h2)
      exact Or.inl ⟨zsArBlockHints fn.name, List.all_eq_true.mp hall sig hsig⟩
    · have hsig_eq : sig = ⟨[zsArCtxPtr, zsArScal], [zsArDataOpt]⟩ := by
        change sig ∈ [⟨[zsArCtxPtr, zsArScal], [zsArDataOpt]⟩] at hsig
        simpa using hsig
      subst hsig_eq
      exact Or.inr zs_ar_aalloc_lockstep
    · have hall := List.all_eq_true.mp zs_ar_header_other_checked fn (List.mem_append_right _ h3)
      exact Or.inl ⟨zsArBlockHints fn.name, List.all_eq_true.mp hall sig hsig⟩
  · have hall := List.all_eq_true.mp zs_ar_parse_checked fn h
    exact Or.inl ⟨zsArBlockHints fn.name, List.all_eq_true.mp hall sig hsig⟩
  · have hall := List.all_eq_true.mp zs_ar_poly_checked fn h
    exact Or.inl ⟨zsArBlockHints fn.name, List.all_eq_true.mp hall sig hsig⟩
  · have hsp : Driver.fns = zsArDriverMainFns ++ [Driver.fns[13]] := by rfl
    rw [hsp] at h
    rcases List.mem_append.mp h with h13 | h14
    · have hall := List.all_eq_true.mp zs_ar_driver_checked fn h13
      exact Or.inl ⟨zsArBlockHints fn.name, List.all_eq_true.mp hall sig hsig⟩
    · simp only [List.mem_singleton] at h14; subst h14
      have hempty := zs_ar_entry_not_in_tbl
      cases hl : zsSigTableLookup ariscaZSTbl (Driver.fns[13]).name with
      | nil => rw [hl] at hsig; cases hsig
      | cons _ _ => rw [hl] at hempty; cases hempty

theorem zs_arCheckMain_lockstep :
    ZSFnLockstepGoodAny ariscaZSCfg ariscaModule
      ⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool], Driver.ar_check_main_body⟩
      ⟨[zsArCtxPtr, zsArAigPtr, zsArScal, zsArArtPtr, zsArScal], [zsArScal]⟩ := by
  have hfn : (⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool],
      Driver.ar_check_main_body⟩ : Fn) ∈ zsArDriverMainFns :=
    List.mem_of_getElem? (i := 12) rfl
  have hall := List.all_eq_true.mp zs_ar_driver_checked _ hfn
  dsimp only [zsFnRelocCheckTbl] at hall
  have hchk := List.all_eq_true.mp hall
    ⟨[zsArCtxPtr, zsArAigPtr, zsArScal, zsArArtPtr, zsArScal], [zsArScal]⟩ (by decide)
  exact zsFnRelocCheck_anyFuel zs_arisca_calleeSpec hchk

end

#assert_std3 zsArCtxOptPtrQs
#assert_std3 zsArCtxCurOffQs
#assert_std3 zsArCtxPtrCells
#assert_std3 zsArCtxDesc
#assert_std3 ariscaZSCfg
#assert_std3 zsArAigPtr
#assert_std3 zsArArtPtr
#assert_std3 zsArArtOff
#assert_std3 zsArCtxPtr
#assert_std3 zsArDataOpt
#assert_std3 zsArDataOff
#assert_std3 zsArScal
#assert_std3 zsArPureScal
#assert_std3 zsArCtxScal
#assert_std3 ariscaZSTbl
#assert_std3 zsArBlockHints
#assert_std3 zsArHeaderOtherFns
#assert_std3 zsArAallocFn
#assert_std3 zsArDriverMainFns
#assert_std3 zs_arisca_calleeSpec
#assert_std3 zs_arCheckMain_lockstep

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAriscaCheck
