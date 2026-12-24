/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoGlue
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 SingleFile `.rodata` Parametric `wpNoBadStore` Engine (`SingleFile/UnivV2DecMvRoAbs`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`) parametric abstract-interpretation discharge of `wpNoBadStore` for all `13`
cursor-reading Mode-V decoder helper functions (`lk_sf_cur_{u8,u32,u64}`,
`lk_sf_dec_{hints,idx_list,expr_one,pin_one,string,nat_limbs_expr,names,levels,exprs,
mode_v_spec}`) plus O(1) `List.Sublist` witness helpers for `lkSfRtLiveMod.fns`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoAbs

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open SingleFile.Decode SingleFile.Kernel SingleFile.FullWpCanon SingleFile.FullWpEmbed
open SingleFile.FullWpDecode
open SingleFile.UnivV2DecMvRoGlue

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2DecMvRoAbs leaked arch imports: {arch.toList}"

/-! ## 1. O(1) `List.Sublist` Builder & `wpNoBadStore` Helpers -/

/-- Whitelist of live Mode-V decoder runtime function names in `lkSfRtLiveMod.fns`. -/
@[expose] public def drTopLiveNames : List String :=
  [ "c0_mheap_malloc", "c0_mheap_free", "lk_inc", "lk_dec", "lk_alloc_string"
  , "lk_nat_from_u64", "lk_alloc_mpz_limbs", "lk_list_nil", "lk_list_cons"
  , "lk_name_anon", "lk_name_mk_str", "lk_name_mk_num"
  , "lk_level_zero", "lk_level_mk_succ", "lk_level_mk_max_raw", "lk_level_mk_imax_raw"
  , "lk_level_mk_param", "lk_lit_mk_nat", "lk_lit_mk_str"
  , "lk_expr_mk_bvar", "lk_expr_mk_sort", "lk_expr_mk_const", "lk_expr_mk_app"
  , "lk_expr_mk_lam", "lk_expr_mk_forall", "lk_expr_mk_let", "lk_expr_mk_lit"
  , "lk_expr_mk_mdata", "lk_expr_mk_proj"
  , "lk_rh_opaque", "lk_rh_abbrev", "lk_rh_mk_regular", "lk_cval_mk", "lk_ax_val_mk"
  , "lk_defn_val_mk", "lk_thm_val_mk", "lk_ctor_decl_mk", "lk_indtype_mk"
  , "lk_decl_mk_ax", "lk_decl_mk_defn", "lk_decl_mk_thm", "lk_decl_quot", "lk_decl_mk_induct"
  , "lk_quot_val_mk", "lk_induct_val_mk", "lk_induct_val_finish", "lk_ctor_val_mk"
  , "lk_ctor_val_set_unsafe", "lk_cinfo_mk_defn", "lk_cinfo_mk_thm", "lk_cinfo_mk_quot"
  , "lk_cinfo_mk_induct", "lk_cinfo_mk_ctor"
  , "lk_sf_cur_u8", "lk_sf_cur_u32", "lk_sf_cur_u64", "lk_sf_free_obj_array"
  , "lk_sf_alloc_zero_u64s", "lk_sf_dec_string", "lk_sf_dec_idx_list", "lk_sf_dec_names"
  , "lk_sf_dec_levels", "lk_sf_dec_nat_limbs_expr", "lk_sf_dec_expr_one", "lk_sf_dec_exprs"
  , "lk_sf_dec_hints", "lk_sf_dec_pin_one", "lk_sf_free_mode_v_spec", "lk_sf_opt_table_get"
  , "lk_sf_dec_mode_v_spec", "lk_sf_decode_mode_v_blob" ]

private theorem dr_topLive_all : (drTopLiveNames.all sfIsLiveName) = true := by t_kernel_rfl

/-- Lift a `List.Sublist` witness from `lkSfRtCoreEnv_fns` into `lkSfRtLiveMod.fns`. -/
public theorem dr_sublist_rtLive_of_rtCore {xs : List Fn}
    (hSub : List.Sublist xs lkSfRtCoreEnv_fns)
    (hLive : (xs.all fun g => drTopLiveNames.contains g.name) = true) :
    List.Sublist xs lkSfRtLiveMod.fns := by
  have h1 := sublist_rtLive_filter_split hSub
  have hEq : xs.filter (fun g => sfIsLiveName g.name) = xs :=
    List.filter_eq_self.mpr fun g hg =>
      List.all_eq_true.mp dr_topLive_all g.name
        (List.contains_iff_mem.mp (List.all_eq_true.mp hLive g hg))
  rwa [hEq] at h1

private theorem dr_pre_other {roMem : Mem 64} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {m : Mem 64}
    (h1 : f ≠ "lk_sf_cur_u8") (h2 : f ≠ "lk_sf_cur_u32") (h3 : f ≠ "lk_sf_cur_u64")
    (h4 : f ≠ "lk_sf_dec_string") (h5 : f ≠ "lk_sf_dec_nat_limbs_expr") (h6 : f ≠ "lk_sf_dec_hints")
    (h7 : f ≠ "lk_sf_dec_idx_list") (h8 : f ≠ "lk_sf_dec_names") (h9 : f ≠ "lk_sf_dec_levels")
    (h10 : f ≠ "lk_sf_dec_expr_one") (h11 : f ≠ "lk_sf_dec_exprs") (h12 : f ≠ "lk_sf_dec_pin_one")
    (h13 : f ≠ "lk_sf_dec_mode_v_spec") (h14 : f ≠ "lk_alloc_mpz_limbs")
    (h15 : f ≠ "lk_sf_opt_table_get") (h16 : f ≠ "lk_sf_free_mode_v_spec") :
    drCallPreGuard roMem f as xs m :=
  ⟨fun h => (h.elim h1 (fun h' => h'.elim h2 h3)).elim,
   fun h => (h.elim h4 (fun h' => h'.elim h5 h6)).elim,
   fun h => (h7 h).elim, fun h => (h8 h).elim, fun h => (h9 h).elim,
   fun h => (h10 h).elim, fun h => (h11 h).elim, fun h => (h12 h).elim,
   fun h => (h13 h).elim, fun h => (h14 h).elim, fun h => (h15 h).elim, fun h => (h16 h).elim⟩

private theorem dr_pre_cur_u8 {roMem : Mem 64} {c : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32) : drCallPreGuard roMem "lk_sf_cur_u8" [i64] (c, ()) m := by
  refine ⟨fun _ h => by cases h; exact hc,
    fun h => (by rcases h with h | h | h <;> cases h),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide)⟩

private theorem dr_pre_cur_u32 {roMem : Mem 64} {c : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32) : drCallPreGuard roMem "lk_sf_cur_u32" [i64] (c, ()) m := by
  refine ⟨fun _ h => by cases h; exact hc,
    fun h => (by rcases h with h | h | h <;> cases h),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide)⟩

private theorem dr_pre_cur_u64 {roMem : Mem 64} {c : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32) : drCallPreGuard roMem "lk_sf_cur_u64" [i64] (c, ()) m := by
  refine ⟨fun _ h => by cases h; exact hc,
    fun h => (by rcases h with h | h | h <;> cases h),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide)⟩

private theorem dr_pre_dec_string {roMem : Mem 64} {rt c : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32) :
    drCallPreGuard roMem "lk_sf_dec_string" [i64, i64] (rt, c, ()) m := by
  refine ⟨fun h => (by rcases h with h | h | h <;> cases h),
    fun _ h => by cases h; exact hc,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide)⟩

private theorem dr_pre_dec_nat_limbs {roMem : Mem 64} {rt c : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32) :
    drCallPreGuard roMem "lk_sf_dec_nat_limbs_expr" [i64, i64] (rt, c, ()) m := by
  refine ⟨fun h => (by rcases h with h | h | h <;> cases h),
    fun _ h => by cases h; exact hc,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide)⟩

private theorem dr_pre_dec_hints {roMem : Mem 64} {rt c : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32) :
    drCallPreGuard roMem "lk_sf_dec_hints" [i64, i64] (rt, c, ()) m := by
  refine ⟨fun h => (by rcases h with h | h | h <;> cases h),
    fun _ h => by cases h; exact hc,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide)⟩

private theorem dr_pre_dec_idx_list {roMem : Mem 64} {rt c tbl len : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32) :
    drCallPreGuard roMem "lk_sf_dec_idx_list" [i64, i64, i64, i64] (rt, c, tbl, len, ()) m := by
  refine ⟨fun h => (by rcases h with h | h | h <;> cases h),
    fun h => (by rcases h with h | h | h <;> cases h),
    fun _ h => by cases h; exact hc,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

private theorem dr_pre_dec_expr_one {roMem : Mem 64} {rt c tbl curI : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32) :
    drCallPreGuard roMem "lk_sf_dec_expr_one" [i64, i64, i64, i64] (rt, c, tbl, curI, ()) m := by
  refine ⟨fun h => (by rcases h with h | h | h <;> cases h),
    fun h => (by rcases h with h | h | h <;> cases h),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ h => by cases h; exact hc,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

private theorem dr_pre_dec_pin_one {roMem : Mem 64} {rt c tbl out : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32) (ho : drNotInRo roMem out 32) :
    drCallPreGuard roMem "lk_sf_dec_pin_one" [i64, i64, i64, i64] (rt, c, tbl, out, ()) m := by
  refine ⟨fun h => (by rcases h with h | h | h <;> cases h),
    fun h => (by rcases h with h | h | h <;> cases h),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ h => by cases h; exact ⟨hc, ho⟩,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide)⟩

private theorem dr_pre_mpz_limbs {roMem : Mem 64} {rt src nl : BitVec 64} {m : Mem 64}
    (hsrc : drNotInRo roMem src (nl.toNat * 8)) :
    drCallPreGuard roMem "lk_alloc_mpz_limbs" [i64, i64, i64] (rt, src, nl, ()) m := by
  refine ⟨fun h => (by rcases h with h | h | h <;> cases h),
    fun h => (by rcases h with h | h | h <;> cases h),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide),
    fun _ h => by cases h; exact hsrc,
    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

private theorem dr_pre_opt_table_get {roMem : Mem 64} {tbl len errOut : BitVec 64} {idx : BitVec 32}
    {m : Mem 64} (ht : drNotInRo roMem tbl (len.toNat * 8)) (he : drNotInRo roMem errOut 4) :
    drCallPreGuard roMem "lk_sf_opt_table_get" [i64, i64, i32, i64]
      (tbl, len, idx, errOut, ()) m := by
  refine ⟨fun h => (by rcases h with h | h | h <;> cases h),
    fun h => (by rcases h with h | h | h <;> cases h),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ h => by cases h; exact ⟨ht, he⟩,
    fun h => absurd h (by decide)⟩

private theorem dr_pre_free_mode_v {roMem : Mem 64} {rt mv : BitVec 64} {m : Mem 64}
    (hmv : drNotInRo roMem mv 72) :
    drCallPreGuard roMem "lk_sf_free_mode_v_spec" [i64, i64] (rt, mv, ()) m := by
  refine ⟨fun h => (by rcases h with h | h | h <;> cases h),
    fun h => (by rcases h with h | h | h <;> cases h),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ h => by cases h; exact hmv⟩

private theorem dr_store_off {roMem : Mem 64} {a : BitVec 64} {off len : Nat} {t : Ty}
    (h : drNotInRo roMem a len) (hle : off + t.bytes ≤ len) :
    ∀ i < t.bytes, (a + BitVec.ofNat 64 off) + BitVec.ofNat 64 i ∉ roMem :=
  dr_notInRo_shift h hle

private theorem dr_store_byte_add {roMem : Mem 64} {a idx : BitVec 64} {len : Nat}
    (h : drNotInRo roMem a len) (hlt : idx.toNat < len) :
    ∀ i < i8.bytes, (a + idx) + BitVec.ofNat 64 i ∉ roMem := by
  intro i hi
  change i < 1 at hi
  have hi0 : i = 0 := by omega
  subst hi0
  have hEq : (a + idx) + BitVec.ofNat 64 0 = a + BitVec.ofNat 64 idx.toNat := by
    bv_omega
  rw [hEq]; exact h idx.toNat hlt

private theorem dr_ro_sub_storeMem {roMem m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (hro : ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b)
    (hnot : ∀ i < t.bytes, a + BitVec.ofNat 64 i ∉ roMem) :
    ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → (storeMem m t a v)[k]? = some b := by
  intro k b hkb
  have hkRo : k ∈ roMem := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hkb]; rfl)
  dsimp only [storeMem]
  rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  have hnotAt : ∀ z : Int, k ∉ (Int.toBytes t.bytes z).At a := by
    intro z hmem; rw [mem_At_iff] at hmem; rcases hmem with ⟨i, hi, rfl⟩
    rw [Int.toBytes_length] at hi; exact hnot i hi hkRo
  rw [ExtHashMap.getElem?_eq_none (hnotAt _), Option.none_or]
  exact hro k b hkb

private theorem dr_loadVal_of_ro_sub {roMem m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (hro : ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b)
    (hl : loadVal roMem t a = some v) : loadVal m t a = some v :=
  loadVal_mono_submap hro hl

/-! ## 2. Parametric Abstract-Interpretation `wpNoBadStore` Checker (`DrAbs`) -/

private theorem dr_nb_let {roMem : Mem 64} {ts rs : List Ty} {op : Op Val ts}
    {k : Tup Val ts → Expr Val Cont rs} {m : Mem 64}
    (h : op.wp fun r => wpNoBadStore roMem (k r) m) :
    wpNoBadStore roMem (.let_ op k) m := h

private theorem dr_nb_load {roMem : Mem 64} {t : Ty} {rs : List Ty} {a : Arg Val i64}
    {k : Val t → Expr Val Cont rs} {m : Mem 64}
    (h : ∀ v, loadVal m t a.val = some v → wpNoBadStore roMem (k v) m) :
    wpNoBadStore roMem (.load t a k) m := h

private theorem dr_nb_jnz {roMem : Mem 64} {rs : List Ty} {c : Arg Val .bool}
    {t e : Expr Val Cont rs} {m : Mem 64}
    (ht : c.val = true → wpNoBadStore roMem t m)
    (he : c.val = false → wpNoBadStore roMem e m) :
    wpNoBadStore roMem (.jnz c t e) m := ⟨ht, he⟩

private theorem dr_nb_store {roMem : Mem 64} {t : Ty} {rs : List Ty} {v : Arg Val t}
    {a : Arg Val i64} {k : Expr Val Cont rs} {m : Mem 64}
    (hnot : ∀ i < t.bytes, a.val + BitVec.ofNat 64 i ∉ roMem)
    (hk : wpNoBadStore roMem k (storeMem m t a.val v.val)) :
    wpNoBadStore roMem (.store v a k) m := ⟨hnot, hk⟩

private theorem dr_alloc_malloc_of_guard {roMem : Mem 64} {rt sz raw : BitVec 64}
    (h : drCallAllocGuard roMem "c0_mheap_malloc" [i64, i64] [i64] (rt, sz, ()) (raw, ())) :
    raw = 0#64 ∨ drNotInRo roMem raw sz.toNat := h.1 rfl rfl rfl

private theorem dr_alloc_str_of_guard {roMem : Mem 64} {rt sz cap u8l s : BitVec 64}
    (h : drCallAllocGuard roMem "lk_alloc_string" [i64, i64, i64, i64] [i64]
      (rt, sz, cap, u8l, ()) (s, ())) :
    s = 0#64 ∨ drNotInRo roMem (s + 32#64) sz.toNat := h.2.1 rfl rfl rfl

private theorem dr_lt_of_ult_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  unfold BitVec.ult at h; exact of_decide_eq_true h

private theorem dr_le_of_ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  unfold BitVec.ult at h; have := of_decide_eq_false h; omega

private theorem dr_add1_toNat {slen : BitVec 64} (hle : slen.toNat ≤ 65536) :
    (slen + 1#64).toNat = slen.toNat + 1 := by bv_omega

private theorem dr_pre_other_b {roMem : Mem 64} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {m : Mem 64}
    (hb : (!["lk_sf_cur_u8", "lk_sf_cur_u32", "lk_sf_cur_u64", "lk_sf_dec_string",
            "lk_sf_dec_nat_limbs_expr", "lk_sf_dec_hints", "lk_sf_dec_idx_list",
            "lk_sf_dec_names", "lk_sf_dec_levels", "lk_sf_dec_expr_one", "lk_sf_dec_exprs",
            "lk_sf_dec_pin_one", "lk_sf_dec_mode_v_spec", "lk_alloc_mpz_limbs",
            "lk_sf_opt_table_get", "lk_sf_free_mode_v_spec"].contains f) = true) :
    drCallPreGuard roMem f as xs m := by
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true',
    Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hb
  rcases hb with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  exact dr_pre_other h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16

private inductive DrAbsVal : Type
  | top
  | var (vid : Nat)
  | ptr (id : Nat) (off : Nat)
  | arrPtr (aid : Nat)
  | arrLen (aid : Nat)
  | arrElem (aid : Nat) (iVid : Nat) (off : Nat)
  | mulStride (iVid : Nat) (stride : Nat)
  | addOne (vid : Nat)
  | strAlloc (sVid : Nat) (lVid : Nat)
  | strBuf (sVid : Nat) (lVid : Nat)
  | strByte (sVid : Nat) (lVid : Nat) (iVid : Nat)
  | mallocArr (pVid : Nat) (lVid : Nat) (stride : Nat)
  | mallocArrElem (pVid : Nat) (lVid : Nat) (stride : Nat) (iVid : Nat) (off : Nat)
  | bUltArr (iVid : Nat) (aid : Nat)
  | bUltVar (iVid : Nat) (lVid : Nat)
  | bUltConst (c : Nat) (vid : Nat)
  | bUleConst (vid : Nat) (c : Nat)
  | bEqZero (vid : Nat)
  | bNeZero (vid : Nat)
  deriving DecidableEq

private inductive DrAbsFact : Type
  | nz (vid : Nat)
  | ltArr (iVid : Nat) (aid : Nat)
  | ltVar (iVid : Nat) (lVid : Nat)
  | leConst (vid : Nat) (c : Nat)
  deriving DecidableEq

private def drAbsValLt (n : Nat) : DrAbsVal → Prop
  | .top | .ptr _ _ | .arrPtr _ | .arrLen _ => True
  | .var v | .mulStride v _ | .addOne v | .bUltArr v _ | .bUltConst _ v
  | .bUleConst v _ | .bEqZero v | .bNeZero v => v < n
  | .arrElem _ v _ => v < n
  | .strAlloc s l | .strBuf s l | .mallocArr s l _ | .bUltVar s l => s < n ∧ l < n
  | .strByte s l i | .mallocArrElem s l _ i _ => s < n ∧ l < n ∧ i < n

private theorem drAbsValLt_mono {n m : Nat} (hle : n ≤ m) :
    ∀ {av : DrAbsVal}, drAbsValLt n av → drAbsValLt m av
  | .top, _ | .ptr _ _, _ | .arrPtr _, _ | .arrLen _, _ => trivial
  | .var _, h | .mulStride _ _, h | .addOne _, h | .bUltArr _ _, h
  | .bUltConst _ _, h | .bUleConst _ _, h | .bEqZero _, h | .bNeZero _, h
  | .arrElem _ _ _, h => Nat.lt_of_lt_of_le h hle
  | .strAlloc _ _, ⟨h1, h2⟩ | .strBuf _ _, ⟨h1, h2⟩
  | .mallocArr _ _ _, ⟨h1, h2⟩ | .bUltVar _ _, ⟨h1, h2⟩ =>
      ⟨Nat.lt_of_lt_of_le h1 hle, Nat.lt_of_lt_of_le h2 hle⟩
  | .strByte _ _ _, ⟨h1, h2, h3⟩ | .mallocArrElem _ _ _ _ _, ⟨h1, h2, h3⟩ =>
      ⟨Nat.lt_of_lt_of_le h1 hle, Nat.lt_of_lt_of_le h2 hle, Nat.lt_of_lt_of_le h3 hle⟩

private def drAbsFactLt (n : Nat) : DrAbsFact → Prop
  | .nz v | .ltArr v _ | .leConst v _ => v < n
  | .ltVar a b => a < n ∧ b < n

private theorem drAbsFactLt_mono {n m : Nat} (hle : n ≤ m) :
    ∀ {f : DrAbsFact}, drAbsFactLt n f → drAbsFactLt m f
  | .nz _, h | .ltArr _ _, h | .leConst _ _, h => Nat.lt_of_lt_of_le h hle
  | .ltVar _ _, ⟨h1, h2⟩ => ⟨Nat.lt_of_lt_of_le h1 hle, Nat.lt_of_lt_of_le h2 hle⟩

private def drAbsValSem64 (roMem : Mem 64) (bases : List (BitVec 64 × Nat))
    (arrs : List (BitVec 64 × BitVec 64 × Nat)) (env : Nat → BitVec 64)
    (av : DrAbsVal) (v : BitVec 64) : Prop :=
  match av with
  | .top => True
  | .var vid => v = env vid
  | .ptr id off =>
      match bases[id]? with
      | some (b, _) => v = b + BitVec.ofNat 64 off
      | none => False
  | .arrPtr aid =>
      match arrs[aid]? with
      | some (p, _, _) => v = p
      | none => False
  | .arrLen aid =>
      match arrs[aid]? with
      | some (_, l, _) => v = l
      | none => False
  | .arrElem aid iVid off =>
      match arrs[aid]? with
      | some (p, _, st) => v = p + env iVid * BitVec.ofNat 64 st + BitVec.ofNat 64 off
      | none => False
  | .mulStride iVid st => v = env iVid * BitVec.ofNat 64 st
  | .addOne vid => v = env vid + 1#64
  | .strAlloc sVid lVid =>
      v = env sVid ∧ (v = 0#64 ∨ drNotInRo roMem (v + 32#64) ((env lVid).toNat + 1))
  | .strBuf sVid lVid =>
      v = env sVid + 32#64 ∧
      (env sVid = 0#64 ∨ drNotInRo roMem (env sVid + 32#64) ((env lVid).toNat + 1))
  | .strByte sVid lVid iVid =>
      v = (env sVid + 32#64) + env iVid ∧
      (env sVid = 0#64 ∨ drNotInRo roMem (env sVid + 32#64) ((env lVid).toNat + 1))
  | .mallocArr pVid lVid st =>
      v = env pVid ∧ (v = 0#64 ∨ drNotInRo roMem v ((env lVid).toNat * st))
  | .mallocArrElem pVid lVid st iVid off =>
      v = env pVid + env iVid * BitVec.ofNat 64 st + BitVec.ofNat 64 off ∧
      (env pVid = 0#64 ∨ drNotInRo roMem (env pVid) ((env lVid).toNat * st))
  | _ => False

private def drAbsValSemBool (arrs : List (BitVec 64 × BitVec 64 × Nat)) (env : Nat → BitVec 64)
    (av : DrAbsVal) (b : Bool) : Prop :=
  match av with
  | .top => True
  | .bUltArr iVid aid =>
      match arrs[aid]? with
      | some (_, l, _) => b = (env iVid).ult l
      | none => False
  | .bUltVar iVid lVid => b = (env iVid).ult (env lVid)
  | .bUltConst c vid => b = (BitVec.ofNat 64 c).ult (env vid)
  | .bUleConst vid c => b = (env vid).ule (BitVec.ofNat 64 c)
  | .bEqZero vid => b = decide (env vid = 0#64)
  | .bNeZero vid => b = !decide (env vid = 0#64)
  | _ => False

private def drAbsValSem (roMem : Mem 64) (bases : List (BitVec 64 × Nat))
    (arrs : List (BitVec 64 × BitVec 64 × Nat)) (env : Nat → BitVec 64) :
    {t : Ty} → DrAbsVal → Val t → Prop
  | .bits k, av, v =>
      if h : k = 64 then drAbsValSem64 roMem bases arrs env av (h ▸ v)
      else av = .top
  | .bool, av, b => drAbsValSemBool arrs env av b
  | .float _, av, _ => av = .top
  | .pair _ _, av, _ => av = .top

private def drAbsFactSem (arrs : List (BitVec 64 × BitVec 64 × Nat)) (env : Nat → BitVec 64) :
    DrAbsFact → Prop
  | .nz vid => env vid ≠ 0#64
  | .ltArr iVid aid =>
      match arrs[aid]? with
      | some (_, l, _) => (env iVid).toNat < l.toNat
      | none => False
  | .ltVar iVid lVid => (env iVid).toNat < (env lVid).toNat
  | .leConst vid c => (env vid).toNat ≤ c

private def drEnvUpd (env : Nat → BitVec 64) (n : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun k => if k = n then v else env k

private theorem drAbsValSem64_upd {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {env : Nat → BitVec 64} {n : Nat} {w : BitVec 64}
    {av : DrAbsVal} {v : BitVec 64}
    (hlt : drAbsValLt n av) (hsem : drAbsValSem64 roMem bases arrs env av v) :
    drAbsValSem64 roMem bases arrs (drEnvUpd env n w) av v := by
  cases av <;> dsimp only [drAbsValSem64, drAbsValLt, drEnvUpd] at hlt hsem ⊢ <;>
    try exact hsem
  · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
  · rename_i aid iVid off
    cases hbd : arrs[aid]? with
    | none => rw [hbd] at hsem; exact hsem
    | some p => rw [hbd] at hsem; rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
  · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
  · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
  · rw [ite_eq_right (Nat.ne_of_lt hlt.1), ite_eq_right (Nat.ne_of_lt hlt.2)]; exact hsem
  · rw [ite_eq_right (Nat.ne_of_lt hlt.1), ite_eq_right (Nat.ne_of_lt hlt.2)]; exact hsem
  · rw [ite_eq_right (Nat.ne_of_lt hlt.1), ite_eq_right (Nat.ne_of_lt hlt.2.1),
        ite_eq_right (Nat.ne_of_lt hlt.2.2)]; exact hsem
  · rw [ite_eq_right (Nat.ne_of_lt hlt.1), ite_eq_right (Nat.ne_of_lt hlt.2)]; exact hsem
  · rw [ite_eq_right (Nat.ne_of_lt hlt.1), ite_eq_right (Nat.ne_of_lt hlt.2.1),
        ite_eq_right (Nat.ne_of_lt hlt.2.2)]; exact hsem

private theorem drAbsValSemBool_upd {arrs : List (BitVec 64 × BitVec 64 × Nat)}
    {env : Nat → BitVec 64} {n : Nat} {w : BitVec 64} {av : DrAbsVal} {b : Bool}
    (hlt : drAbsValLt n av) (hsem : drAbsValSemBool arrs env av b) :
    drAbsValSemBool arrs (drEnvUpd env n w) av b := by
  cases av <;> dsimp only [drAbsValSemBool, drAbsValLt, drEnvUpd] at hlt hsem ⊢ <;>
    try exact hsem
  · rename_i iVid aid
    cases hbd : arrs[aid]? with
    | none => rw [hbd] at hsem; exact hsem
    | some p => rw [hbd] at hsem; rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
  · rw [ite_eq_right (Nat.ne_of_lt hlt.1), ite_eq_right (Nat.ne_of_lt hlt.2)]; exact hsem
  · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
  · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
  · simp only [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
  · simp only [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem

private theorem drAbsValSem_upd {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {env : Nat → BitVec 64} {n : Nat} {w : BitVec 64}
    {t : Ty} {av : DrAbsVal} {v : Val t}
    (hlt : drAbsValLt n av) (hsem : drAbsValSem roMem bases arrs env av v) :
    drAbsValSem roMem bases arrs (drEnvUpd env n w) av v := by
  cases t with
  | bool => exact drAbsValSemBool_upd hlt hsem
  | bits k =>
    dsimp only [drAbsValSem] at hsem ⊢
    by_cases hk : k = 64
    · rw [dite_eq_left hk] at hsem ⊢; exact drAbsValSem64_upd hlt hsem
    · rw [dite_eq_right hk] at hsem ⊢; exact hsem
  | float _ => exact hsem
  | pair _ _ => exact hsem

private theorem drAbsValSem_top {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {env : Nat → BitVec 64}
    {t : Ty} (v : Val t) : drAbsValSem roMem bases arrs env .top v := by
  cases t with
  | bool => trivial
  | bits k =>
    dsimp only [drAbsValSem]; by_cases hk : k = 64
    · rw [dite_eq_left hk]; trivial
    · rw [dite_eq_right hk]
  | float _ => rfl
  | pair _ _ => rfl

private theorem drAbsFactSem_upd {arrs : List (BitVec 64 × BitVec 64 × Nat)}
    {env : Nat → BitVec 64} {n : Nat} {w : BitVec 64} {f : DrAbsFact}
    (hlt : drAbsFactLt n f) (hsem : drAbsFactSem arrs env f) :
    drAbsFactSem arrs (drEnvUpd env n w) f := by
  cases f <;> dsimp only [drAbsFactSem, drAbsFactLt, drEnvUpd] at hlt hsem ⊢
  · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
  · rename_i iVid aid
    cases hbd : arrs[aid]? with
    | none => rw [hbd] at hsem; exact hsem
    | some p => rw [hbd] at hsem; rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
  · rw [ite_eq_right (Nat.ne_of_lt hlt.1), ite_eq_right (Nat.ne_of_lt hlt.2)]; exact hsem
  · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem

private def drOpIsTotal {sig rs : List Ty} : OpCode sig rs → Bool
  | .udiv _ | .sdiv _ | .urem _ | .srem _
  | .fadd _ | .fsub _ | .fmul _ | .fdiv _ | .ffma _ | .fsqrt _
  | .fptoui _ _ | .fptosi _ _ | .fcvt _ _ | .vfcvt _ _ => false
  | _ => true

private theorem dr_opCode_wp_of_total {sig rs : List Ty} (code : OpCode sig rs)
    (htot : drOpIsTotal code = true) (xs : Tup Val sig) (post : Tup Val rs → Prop)
    (h : ∀ r, post r) : code.wp xs post := by
  cases code <;> try (subst_vars)
  all_goals dsimp only [drOpIsTotal, OpCode.wp] at htot ⊢
  all_goals first | exact Bool.noConfusion htot | exact h _

private def drFreshTup (n : Nat) : (ts : List Ty) → Nat × Tup (fun _ => DrAbsVal) ts
  | [] => (n, ())
  | t :: ts =>
    match t with
    | .bits k =>
      if k = 64 then
        let (n', rest) := drFreshTup (n + 1) ts
        (n', (.var n, rest))
      else
        let (n', rest) := drFreshTup n ts
        (n', (.top, rest))
    | _ =>
      let (n', rest) := drFreshTup n ts
      (n', (.top, rest))

private def drFreshEnv (env : Nat → BitVec 64) (n : Nat) :
    {ts : List Ty} → Tup Val ts → Nat → BitVec 64
  | [], () => env
  | .bits k :: _, (v, rest) =>
    if h : k = 64 then drFreshEnv (drEnvUpd env n (h ▸ v)) (n + 1) rest
    else drFreshEnv env n rest
  | .bool :: _, (_, rest) => drFreshEnv env n rest
  | .float _ :: _, (_, rest) => drFreshEnv env n rest
  | .pair _ _ :: _, (_, rest) => drFreshEnv env n rest

private def drAbsEvalAdd (arrStrides : List Nat) (a b : Arg (fun _ => DrAbsVal) (.bits 64)) :
    Option DrAbsVal :=
  let evalPair (x y : Arg (fun _ => DrAbsVal) (.bits 64)) : Option DrAbsVal :=
    match x, y with
    | .var (.ptr id off), .imm c =>
        if off + c.toNat < 2 ^ 64 then some (.ptr id (off + c.toNat)) else none
    | .var (.strAlloc sVid lVid), .imm c =>
        if c = 32#64 then some (.strBuf sVid lVid) else none
    | .var (.strBuf sVid lVid), .var (.var iVid) => some (.strByte sVid lVid iVid)
    | .var (.arrPtr aid), .var (.mulStride iVid st) =>
        match arrStrides[aid]? with
        | some st' => if st == st' then some (.arrElem aid iVid 0) else none
        | none => none
    | .var (.arrElem aid iVid off), .imm c =>
        if off + c.toNat < 2 ^ 64 then some (.arrElem aid iVid (off + c.toNat)) else none
    | .var (.mallocArr pVid lVid st), .var (.mulStride iVid st') =>
        if st == st' then some (.mallocArrElem pVid lVid st iVid 0) else none
    | .var (.mallocArrElem pVid lVid st iVid off), .imm c =>
        if off + c.toNat < 2 ^ 64 then some (.mallocArrElem pVid lVid st iVid (off + c.toNat))
        else none
    | .var (.var vid), .imm c =>
        if c = 1#64 then some (.addOne vid) else none
    | _, _ => none
  match evalPair a b with
  | some r => some r
  | none => evalPair b a

private def drVidOf (x : Arg (fun _ => DrAbsVal) (.bits 64)) : Option Nat :=
  match x with
  | .var (.strAlloc v _) | .var (.mallocArr v _ _) | .var (.var v) => some v
  | _ => none

private def drAbsEvalCmp (o : CmpOp) (a b : Arg (fun _ => DrAbsVal) (.bits 64)) : DrAbsVal :=
  match o, a, b with
  | .ult, .var (.var iVid), .var (.arrLen aid) => .bUltArr iVid aid
  | .ult, .var (.var iVid), .var (.var lVid) => .bUltVar iVid lVid
  | .ult, .imm c, .var (.var vid) => .bUltConst c.toNat vid
  | .ugt, .var (.var vid), .imm c => .bUltConst c.toNat vid
  | .ule, .var (.var vid), .imm c => .bUleConst vid c.toNat
  | .eq, x, .imm c =>
    if c = 0#64 then match drVidOf x with | some v => .bEqZero v | none => .top else .top
  | .eq, .imm c, x =>
    if c = 0#64 then match drVidOf x with | some v => .bEqZero v | none => .top else .top
  | .ne, x, .imm c =>
    if c = 0#64 then match drVidOf x with | some v => .bNeZero v | none => .top else .top
  | .ne, .imm c, x =>
    if c = 0#64 then match drVidOf x with | some v => .bNeZero v | none => .top else .top
  | _, _, _ => .top

private def drAbsEvalCode (arrStrides : List Nat) {sig rs : List Ty}
    (code : OpCode sig rs) (args : Tup (Arg (fun _ => DrAbsVal)) sig) (n : Nat) :
    Nat × Tup (fun _ => DrAbsVal) rs :=
  match code, args with
  | .copy (.bits k), (a, ()) =>
    if h : k = 64 then
      match h ▸ a with
      | .var v => (n, (v, ()))
      | .imm _ => drFreshTup n [.bits k]
    else drFreshTup n [.bits k]
  | .add (.bits k), (a, b, ()) =>
    if h : k = 64 then
      match drAbsEvalAdd arrStrides (h ▸ a) (h ▸ b) with
      | some v => (n, (v, ()))
      | none => (n + 1, (.var n, ()))
    else drFreshTup n [.bits k]
  | .mul (.bits k), (a, b, ()) =>
    if h : k = 64 then
      match h ▸ a, h ▸ b with
      | .var (.var iVid), .imm c =>
        if c = 8#64 then (n, (.mulStride iVid 8, ()))
        else if c = 32#64 then (n, (.mulStride iVid 32, ()))
        else (n + 1, (.var n, ()))
      | .imm c, .var (.var iVid) =>
        if c = 8#64 then (n, (.mulStride iVid 8, ()))
        else if c = 32#64 then (n, (.mulStride iVid 32, ()))
        else (n + 1, (.var n, ()))
      | _, _ => (n + 1, (.var n, ()))
    else drFreshTup n [.bits k]
  | .shl (.bits k), (a, b, ()) =>
    if h : k = 64 then
      match h ▸ a, h ▸ b with
      | .var (.var iVid), .imm c =>
        if c = 3#64 then (n, (.mulStride iVid 8, ()))
        else if c = 5#64 then (n, (.mulStride iVid 32, ()))
        else (n + 1, (.var n, ()))
      | _, _ => (n + 1, (.var n, ()))
    else drFreshTup n [.bits k]
  | .cmp o (.bits k) mTy _, (a, b, ()) =>
    if h : k = 64 then
      (n, (drAbsEvalCmp o (h ▸ a) (h ▸ b), ()))
    else drFreshTup n [mTy]
  | _, _ => drFreshTup n rs

private def drCheckStore (baseLens arrStrides : List Nat) (facts : List DrAbsFact)
    (t : Ty) (a : Arg (fun _ => DrAbsVal) i64) : Bool :=
  match a with
  | .var (.ptr id off) =>
    match baseLens[id]? with
    | some len => decide (off + t.bytes ≤ len)
    | none => false
  | .var (.arrElem aid iVid off) =>
    match arrStrides[aid]? with
    | some st => facts.contains (.ltArr iVid aid) && decide (off + t.bytes ≤ st)
    | none => false
  | .var (.strByte sVid lVid iVid) =>
    decide (t = i8) && facts.contains (.nz sVid) &&
      (decide (iVid = lVid) || facts.contains (.ltVar iVid lVid))
  | .var (.mallocArrElem pVid lVid st iVid off) =>
    facts.contains (.nz pVid) && facts.contains (.ltVar iVid lVid) &&
      decide (off + t.bytes ≤ st)
  | _ => false

private def drCheckPtr (baseLens : List Nat) (a : Arg (fun _ => DrAbsVal) i64)
    (need : Nat) : Bool :=
  match a with
  | .var (.ptr id off) =>
    match baseLens[id]? with
    | some len => decide (off + need ≤ len)
    | none => false
  | _ => false

private def drGuardedFns : List Sym :=
  ["lk_sf_cur_u8", "lk_sf_cur_u32", "lk_sf_cur_u64", "lk_sf_dec_string",
   "lk_sf_dec_nat_limbs_expr", "lk_sf_dec_hints", "lk_sf_dec_idx_list",
   "lk_sf_dec_names", "lk_sf_dec_levels", "lk_sf_dec_expr_one", "lk_sf_dec_exprs",
   "lk_sf_dec_pin_one", "lk_sf_dec_mode_v_spec", "lk_alloc_mpz_limbs",
   "lk_sf_opt_table_get", "lk_sf_free_mode_v_spec"]

private def drCheckCallPre (baseLens arrStrides : List Nat) (facts : List DrAbsFact)
    (f : Sym) {as : List Ty} (args : Tup (Arg (fun _ => DrAbsVal)) as) : Bool :=
  if f == "lk_sf_cur_u8" || f == "lk_sf_cur_u32" || f == "lk_sf_cur_u64" then
    match as, args with | [.bits 64], (c, ()) => drCheckPtr baseLens c 32 | _, _ => false
  else if f == "lk_sf_dec_string" || f == "lk_sf_dec_nat_limbs_expr" || f == "lk_sf_dec_hints" then
    match as, args with
    | [.bits 64, .bits 64], (_, c, ()) => drCheckPtr baseLens c 32
    | _, _ => false
  else if f == "lk_sf_dec_idx_list" || f == "lk_sf_dec_expr_one" then
    match as, args with
    | [.bits 64, .bits 64, .bits 64, .bits 64], (_, c, _, _, ()) => drCheckPtr baseLens c 32
    | _, _ => false
  else if f = "lk_sf_dec_pin_one" then
    match as, args with
    | [.bits 64, .bits 64, .bits 64, .bits 64], (_, c, _, out, ()) =>
      drCheckPtr baseLens c 32 &&
        (drCheckPtr baseLens out 32 ||
         match out with
         | .var (.mallocArrElem pVid lVid 32 iVid 0) =>
             facts.contains (.nz pVid) && facts.contains (.ltVar iVid lVid)
         | _ => false)
    | _, _ => false
  else if f = "lk_alloc_mpz_limbs" then
    match as, args with
    | [.bits 64, .bits 64, .bits 64],
        (_, .var (.mallocArr pVid lVid 8), .var (.var lVid'), ()) =>
      facts.contains (.nz pVid) && decide (lVid = lVid')
    | _, _ => false
  else if f = "lk_sf_opt_table_get" then
    match as, args with
    | [.bits 64, .bits 64, .bits 32, .bits 64],
        (.var (.arrPtr aid), .var (.arrLen aid'), _, errOut, ()) =>
      decide (aid = aid') && decide (arrStrides[aid]? = some 8) && drCheckPtr baseLens errOut 4
    | _, _ => false
  else if f = "lk_sf_free_mode_v_spec" then
    match as, args with
    | [.bits 64, .bits 64], (_, mv, ()) => drCheckPtr baseLens mv 72
    | _, _ => false
  else !drGuardedFns.contains f

private def drCallRes (facts : List DrAbsFact) (f : Sym) {as bs : List Ty}
    (args : Tup (Arg (fun _ => DrAbsVal)) as) (n : Nat) : Nat × Tup (fun _ => DrAbsVal) bs :=
  if f = "c0_mheap_malloc" then
    match as, bs, args with
    | [.bits 64, .bits 64], [.bits 64], (_, .var (.mulStride lVid 8), ()) =>
      if facts.contains (.leConst lVid 4096) then (n + 1, (.mallocArr n lVid 8, ()))
      else (n + 1, (.var n, ()))
    | [.bits 64, .bits 64], [.bits 64], (_, .var (.mulStride lVid 32), ()) =>
      if facts.contains (.leConst lVid 256) then (n + 1, (.mallocArr n lVid 32, ()))
      else (n + 1, (.var n, ()))
    | _, bs, _ => drFreshTup n bs
  else if f = "lk_alloc_string" then
    match as, bs, args with
    | [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64],
        (_, .var (.addOne lVid), _, _, ()) =>
      if facts.contains (.leConst lVid 65536) then (n + 1, (.strAlloc n lVid, ()))
      else (n + 1, (.var n, ()))
    | _, bs, _ => drFreshTup n bs
  else drFreshTup n bs

private def drBranchFacts (c : Arg (fun _ => DrAbsVal) .bool) :
    List DrAbsFact × List DrAbsFact :=
  match c with
  | .var (.bUltArr iVid aid) => ([.ltArr iVid aid], [])
  | .var (.bUltVar iVid lVid) => ([.ltVar iVid lVid], [])
  | .var (.bUltConst k vid) => ([], [.leConst vid k])
  | .var (.bUleConst vid k) => ([.leConst vid k], [])
  | .var (.bEqZero vid) => ([], [.nz vid])
  | .var (.bNeZero vid) => ([.nz vid], [])
  | _ => ([], [])

private def drLookupRoLoad (roLoads : List (Nat × Nat × DrAbsVal)) (id off : Nat) :
    Option DrAbsVal :=
  match roLoads.find? (fun e => e.1 == id && e.2.1 == off) with
  | some e => some e.2.2
  | none => none

private def drUnitJs : (sig : List (List Ty)) → Tup (fun _ => Unit) sig
  | [] => ()
  | _ :: sig => ((), drUnitJs sig)

private def drCheckBlocksAux {rs : List Ty}
    (checkE : Nat → Expr (fun _ => DrAbsVal) (fun _ => Unit) rs → Bool) (n : Nat) :
    {sig : List (List Ty)} → Blocks (fun _ => DrAbsVal) (fun _ => Unit) rs sig → Bool
  | [], .nil => true
  | ts :: _, .cons b bs =>
    let (n', xs) := drFreshTup n ts
    checkE n' (b xs) && drCheckBlocksAux checkE n bs

private def drCheckAbs (baseLens arrStrides : List Nat)
    (roLoads : List (Nat × Nat × DrAbsVal)) :
    Nat → List DrAbsFact → Nat → {rs : List Ty} →
      Expr (fun _ => DrAbsVal) (fun _ => Unit) rs → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, facts, n, _, e =>
    match e with
    | .let_ op k =>
      if !drOpIsTotal op.code then false
      else
        let (n', res) := drAbsEvalCode arrStrides op.code op.args n
        drCheckAbs baseLens arrStrides roLoads fuel facts n' (k res)
    | .roAddr _ _ => true
    | .fnAddr _ _ => true
    | .load t a k =>
      match t with
      | .bits width =>
        if width = 64 then
          match a with
          | .var (.ptr id off) =>
            match drLookupRoLoad roLoads id off with
            | some av => drCheckAbs baseLens arrStrides roLoads fuel facts n (k av)
            | none => drCheckAbs baseLens arrStrides roLoads fuel facts (n + 1) (k (.var n))
          | _ => drCheckAbs baseLens arrStrides roLoads fuel facts (n + 1) (k (.var n))
        else drCheckAbs baseLens arrStrides roLoads fuel facts n (k .top)
      | _ => drCheckAbs baseLens arrStrides roLoads fuel facts n (k .top)
    | .store (t := t) _ a k =>
      drCheckStore baseLens arrStrides facts t a &&
        drCheckAbs baseLens arrStrides roLoads fuel facts n k
    | .call f args k _ =>
      drCheckCallPre baseLens arrStrides facts f args &&
        let (n', res) := drCallRes facts f args n
        drCheckAbs baseLens arrStrides roLoads fuel facts n' (k res)
    | .callTable _ _ _ _ => false
    | .callInd _ _ _ => true
    | .stackalloc _ _ _ _ => false
    | .jnz c t e =>
      let (ft, fe) := drBranchFacts c
      drCheckAbs baseLens arrStrides roLoads fuel (ft ++ facts) n t &&
        drCheckAbs baseLens arrStrides roLoads fuel (fe ++ facts) n e
    | .jump _ _ => true
    | .ret _ => true
    | .exit _ _ => true
    | .hlt => true
    | .group bodies k =>
      drCheckBlocksAux (fun n' e' => drCheckAbs baseLens arrStrides roLoads fuel facts n' e') n
        (bodies (drUnitJs _)) &&
        drCheckAbs baseLens arrStrides roLoads fuel facts n (k (drUnitJs _))

private def drRoSubJs (roMem : Mem 64) : (sig : List (List Ty)) → Tup Cont sig
  | [] => ()
  | _ :: sig =>
      (fun _ m => ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b,
       drRoSubJs roMem sig)

private def drCtxSem (roMem : Mem 64) (bases : List (BitVec 64 × Nat))
    (arrs : List (BitVec 64 × BitVec 64 × Nat)) (env : Nat → BitVec 64) (n : Nat)
    (G : Ctx (fun _ => DrAbsVal) Val) : Prop :=
  ∀ p ∈ G, drAbsValLt n p.2.1 ∧ drAbsValSem roMem bases arrs env p.2.1 p.2.2

private def drFactsSem (arrs : List (BitVec 64 × BitVec 64 × Nat)) (env : Nat → BitVec 64)
    (n : Nat) (facts : List DrAbsFact) : Prop :=
  ∀ f ∈ facts, drAbsFactLt n f ∧ drAbsFactSem arrs env f

private def drDSubSem (roMem : Mem 64) (D : Ctx (fun _ => Unit) Cont) : Prop :=
  ∀ p ∈ D, p.2.2 = fun _ m => ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b

private def drRoLoadsSem (roMem : Mem 64) (bases : List (BitVec 64 × Nat))
    (arrs : List (BitVec 64 × BitVec 64 × Nat)) (env : Nat → BitVec 64) (n : Nat)
    (roLoads : List (Nat × Nat × DrAbsVal)) : Prop :=
  ∀ e ∈ roLoads, drAbsValLt n e.2.2 ∧
    match bases[e.1]? with
    | some (b, _) =>
      ∃ v : BitVec 64, loadVal roMem i64 (b + BitVec.ofNat 64 e.2.1) = some v ∧
        drAbsValSem64 roMem bases arrs env e.2.2 v
    | none => False

private theorem drCtxSem_upd {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {env : Nat → BitVec 64} {n : Nat} {w : BitVec 64}
    {G : Ctx (fun _ => DrAbsVal) Val} (hG : drCtxSem roMem bases arrs env n G) :
    drCtxSem roMem bases arrs (drEnvUpd env n w) (n + 1) G :=
  fun p hp =>
    let ⟨h1, h2⟩ := hG p hp
    ⟨drAbsValLt_mono (Nat.le_succ n) h1, drAbsValSem_upd h1 h2⟩

private theorem drFactsSem_upd {arrs : List (BitVec 64 × BitVec 64 × Nat)}
    {env : Nat → BitVec 64} {n : Nat} {w : BitVec 64} {facts : List DrAbsFact}
    (hF : drFactsSem arrs env n facts) :
    drFactsSem arrs (drEnvUpd env n w) (n + 1) facts :=
  fun f hf =>
    let ⟨h1, h2⟩ := hF f hf
    ⟨drAbsFactLt_mono (Nat.le_succ n) h1, drAbsFactSem_upd h1 h2⟩

private theorem drRoLoadsSem_upd {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {env : Nat → BitVec 64} {n : Nat} {w : BitVec 64}
    {roLoads : List (Nat × Nat × DrAbsVal)} (hR : drRoLoadsSem roMem bases arrs env n roLoads) :
    drRoLoadsSem roMem bases arrs (drEnvUpd env n w) (n + 1) roLoads := by
  intro e he
  rcases hR e he with ⟨hlt, hm⟩
  refine ⟨drAbsValLt_mono (Nat.le_succ n) hlt, ?_⟩
  cases hb : bases[e.1]? with
  | none => rw [hb] at hm; exact hm
  | some p =>
    rw [hb] at hm; rcases hm with ⟨v, hlv, hsv⟩
    exact ⟨v, hlv, drAbsValSem64_upd hlt hsv⟩

private theorem drCtxSem_cons_var {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {env : Nat → BitVec 64} {n : Nat} {v : BitVec 64}
    {G : Ctx (fun _ => DrAbsVal) Val} (hG : drCtxSem roMem bases arrs env n G) :
    drCtxSem roMem bases arrs (drEnvUpd env n v) (n + 1) (⟨i64, .var n, v⟩ :: G) := by
  intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
  · exact ⟨Nat.lt_succ_self n, by dsimp only [drAbsValSem, drAbsValSem64, drEnvUpd]; simp⟩
  · exact drCtxSem_upd hG p hp'

private theorem drCtxSem_cons_any {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {env : Nat → BitVec 64} {n : Nat}
    {t : Ty} {av : DrAbsVal} {v : Val t} {G : Ctx (fun _ => DrAbsVal) Val}
    (hG : drCtxSem roMem bases arrs env n G) (hlt : drAbsValLt n av)
    (hsem : drAbsValSem roMem bases arrs env av v) :
    drCtxSem roMem bases arrs env n (⟨t, av, v⟩ :: G) := by
  intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
  · exact ⟨hlt, hsem⟩
  · exact hG p hp'

private theorem drFreshTup_sem {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {roLoads : List (Nat × Nat × DrAbsVal)}
    {facts : List DrAbsFact} :
    ∀ {ts : List Ty} {n : Nat} {env : Nat → BitVec 64} {G : Ctx (fun _ => DrAbsVal) Val}
      (xs : Tup Val ts),
      drCtxSem roMem bases arrs env n G → drFactsSem arrs env n facts →
      drRoLoadsSem roMem bases arrs env n roLoads →
      let (n', absXs) := drFreshTup n ts
      let env' := drFreshEnv env n xs
      drCtxSem roMem bases arrs env' n' (Tup.zip absXs xs ++ G) ∧
      drFactsSem arrs env' n' facts ∧
      drRoLoadsSem roMem bases arrs env' n' roLoads
  | [], n, env, G, (), hG, hF, hR => ⟨hG, hF, hR⟩
  | t :: ts, n, env, G, (v, rest), hG, hF, hR => by
    have hPerm : ∀ {env' : Nat → BitVec 64} {n' : Nat} {av : DrAbsVal}
        {absRest : Tup (fun _ => DrAbsVal) ts},
        drCtxSem roMem bases arrs env' n' (Tup.zip absRest rest ++ ⟨t, av, v⟩ :: G) →
        drCtxSem roMem bases arrs env' n' ((⟨t, av, v⟩ :: Tup.zip absRest rest) ++ G) := by
      intro env' n' av absRest h p hp
      rcases List.mem_append.mp hp with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h1'
        · exact h _ (List.mem_append_right _ List.mem_cons_self)
        · exact h _ (List.mem_append_left _ h1')
      · exact h _ (List.mem_append_right _ (List.mem_cons_of_mem _ h2))
    cases t with
    | bits k =>
      dsimp only [drFreshTup, drFreshEnv]
      by_cases hk : k = 64
      · subst hk; rw [ite_eq_left rfl, dite_eq_left rfl]
        have hIH := drFreshTup_sem (roMem := roMem) (bases := bases) (arrs := arrs)
          (roLoads := roLoads) (facts := facts) rest
          (drCtxSem_cons_var (v := v) hG) (drFactsSem_upd (w := v) hF)
          (drRoLoadsSem_upd (w := v) hR)
        exact ⟨hPerm hIH.1, hIH.2.1, hIH.2.2⟩
      · rw [ite_eq_right hk, dite_eq_right hk]
        have hIH := drFreshTup_sem (roMem := roMem) (bases := bases) (arrs := arrs)
          (roLoads := roLoads) (facts := facts) rest
          (drCtxSem_cons_any (av := .top) hG trivial (drAbsValSem_top v)) hF hR
        exact ⟨hPerm hIH.1, hIH.2.1, hIH.2.2⟩
    | bool | float _ | pair _ _ =>
      have hIH := drFreshTup_sem (roMem := roMem) (bases := bases) (arrs := arrs)
        (roLoads := roLoads) (facts := facts) rest
        (drCtxSem_cons_any (av := .top) hG trivial (drAbsValSem_top v)) hF hR
      exact ⟨hPerm hIH.1, hIH.2.1, hIH.2.2⟩

private theorem drDSubSem_zip {roMem : Mem 64} {D : Ctx (fun _ => Unit) Cont}
    (hD : drDSubSem roMem D) :
    ∀ sig, drDSubSem roMem (Tup.zip (drUnitJs sig) (drRoSubJs roMem sig) ++ D)
  | [] => hD
  | _ :: sig => fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · rfl
    · exact drDSubSem_zip hD sig p hp'

private theorem dr_arg_var_sem64 {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {env : Nat → BitVec 64} {n : Nat}
    {G : Ctx (fun _ => DrAbsVal) Val} (hG : drCtxSem roMem bases arrs env n G)
    {av : DrAbsVal} {a2 : Arg Val i64} (hrel : ArgRel G i64 (.var av) a2) :
    drAbsValLt n av ∧ drAbsValSem64 roMem bases arrs env av a2.val := by
  cases hrel with | var hmem =>
    have ⟨h1, h2⟩ := hG _ hmem
    dsimp only [drAbsValSem] at h2; rw [dite_eq_left rfl] at h2
    exact ⟨h1, h2⟩

private theorem dr_arg_var_semBool {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {env : Nat → BitVec 64} {n : Nat}
    {G : Ctx (fun _ => DrAbsVal) Val} (hG : drCtxSem roMem bases arrs env n G)
    {av : DrAbsVal} {a2 : Arg Val .bool} (hrel : ArgRel G .bool (.var av) a2) :
    drAbsValLt n av ∧ drAbsValSemBool arrs env av a2.val := by
  cases hrel with | var hmem => exact hG _ hmem

private theorem dr_arg_imm_eq {G : Ctx (fun _ => DrAbsVal) Val} {t : Ty} {c : Val t}
    {a2 : Arg Val t} (hrel : ArgRel G t (.imm c) a2) : a2.val = c := by
  cases hrel; rfl

private theorem dr_absEvalAdd_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {env : Nat → BitVec 64} {n : Nat}
    {G : Ctx (fun _ => DrAbsVal) Val} (hG : drCtxSem roMem bases arrs env n G)
    {a1 b1 : Arg (fun _ => DrAbsVal) i64} {a2 b2 : Arg Val i64}
    (ha : ArgRel G i64 a1 a2) (hb : ArgRel G i64 b1 b2) {av : DrAbsVal}
    (hEv : drAbsEvalAdd (arrs.map (fun e => e.2.2)) a1 b1 = some av) :
    drAbsValLt n av ∧ drAbsValSem64 roMem bases arrs env av (a2.val + b2.val) := by
  have hPair : ∀ {x1 y1 : Arg (fun _ => DrAbsVal) i64} {x2 y2 : Arg Val i64},
      ArgRel G i64 x1 x2 → ArgRel G i64 y1 y2 →
      (match x1, y1 with
       | .var (.ptr id off), .imm c =>
           if off + c.toNat < 2 ^ 64 then some (.ptr id (off + c.toNat)) else none
       | .var (.strAlloc sVid lVid), .imm c =>
           if c = 32#64 then some (.strBuf sVid lVid) else none
       | .var (.strBuf sVid lVid), .var (.var iVid) => some (.strByte sVid lVid iVid)
       | .var (.arrPtr aid), .var (.mulStride iVid st) =>
           match (arrs.map (fun e => e.2.2))[aid]? with
           | some st' => if st == st' then some (.arrElem aid iVid 0) else none
           | none => none
       | .var (.arrElem aid iVid off), .imm c =>
           if off + c.toNat < 2 ^ 64 then some (.arrElem aid iVid (off + c.toNat)) else none
       | .var (.mallocArr pVid lVid st), .var (.mulStride iVid st') =>
           if st == st' then some (.mallocArrElem pVid lVid st iVid 0) else none
       | .var (.mallocArrElem pVid lVid st iVid off), .imm c =>
           if off + c.toNat < 2 ^ 64 then some (.mallocArrElem pVid lVid st iVid (off + c.toNat))
           else none
       | .var (.var vid), .imm c =>
           if c = 1#64 then some (.addOne vid) else none
       | _, _ => none) = some av →
      drAbsValLt n av ∧ drAbsValSem64 roMem bases arrs env av (x2.val + y2.val) := by
    intro x1 y1 x2 y2 hx hy hp
    cases x1 with
    | imm _ => cases hp
    | var vx =>
      cases y1 with
      | imm c =>
        have hye := dr_arg_imm_eq hy; rw [hye]
        cases vx <;> dsimp only at hp <;> try cases hp
        · rename_i vid; have ⟨hxl, hxs⟩ := dr_arg_var_sem64 hG hx
          split at hp <;> try cases hp
          rename_i hc1; subst hc1; dsimp only [drAbsValSem64] at hxs ⊢
          exact ⟨hxl, by rw [hxs]⟩
        · rename_i id off; have ⟨_, hxs⟩ := dr_arg_var_sem64 hG hx
          split at hp <;> try cases hp
          refine ⟨trivial, ?_⟩; dsimp only [drAbsValSem64] at hxs ⊢
          cases hbd : bases[id]? with
          | none => rw [hbd] at hxs; exact hxs
          | some p =>
            rw [hbd] at hxs; rw [hxs]
            have : BitVec.ofNat 64 (off + c.toNat) = BitVec.ofNat 64 off + c := by bv_omega
            rw [this, BitVec.add_assoc]
        · rename_i aid iVid off; have ⟨hxl, hxs⟩ := dr_arg_var_sem64 hG hx
          split at hp <;> try cases hp
          refine ⟨hxl, ?_⟩; dsimp only [drAbsValSem64] at hxs ⊢
          cases hbd : arrs[aid]? with
          | none => rw [hbd] at hxs; exact hxs
          | some p =>
            rw [hbd] at hxs; rw [hxs]
            have : BitVec.ofNat 64 (off + c.toNat) = BitVec.ofNat 64 off + c := by bv_omega
            rw [this, BitVec.add_assoc]
        · rename_i sVid lVid; have ⟨hxl, hxs⟩ := dr_arg_var_sem64 hG hx
          split at hp <;> try cases hp
          rename_i hc32; subst hc32; dsimp only [drAbsValSem64] at hxs ⊢
          exact ⟨hxl, by rw [hxs.1], hxs.1 ▸ hxs.2⟩
        · rename_i pVid lVid st iVid off; have ⟨hxl, hxs⟩ := dr_arg_var_sem64 hG hx
          split at hp <;> try cases hp
          refine ⟨hxl, ?_⟩; dsimp only [drAbsValSem64] at hxs ⊢
          rcases hxs with ⟨hx1, hx2⟩
          have : BitVec.ofNat 64 (off + c.toNat) = BitVec.ofNat 64 off + c := by bv_omega
          exact ⟨by rw [hx1, this, BitVec.add_assoc], hx2⟩
      | var vy =>
        cases vx <;> cases vy <;> dsimp only at hp <;> try cases hp
        · rename_i aid iVid st
          have ⟨_, hxs⟩ := dr_arg_var_sem64 hG hx
          have ⟨hyl, hys⟩ := dr_arg_var_sem64 hG hy
          rw [List.getElem?_map] at hp
          cases hbd : arrs[aid]? with
          | none => rw [hbd] at hp; cases hp
          | some p =>
            rw [hbd] at hp; dsimp only [Option.map] at hp
            split at hp <;> try cases hp
            rename_i hst; have hste : st = p.2.2 := eq_of_beq hst; subst hste
            dsimp only [drAbsValSem64] at hxs hys ⊢; rw [hbd] at hxs ⊢
            refine ⟨hyl, ?_⟩; rw [hxs, hys]
            change p.1 + env iVid * BitVec.ofNat 64 p.2.2 =
              p.1 + env iVid * BitVec.ofNat 64 p.2.2 + 0#64
            rw [BitVec.add_zero]
        · rename_i sVid lVid iVid
          have ⟨hxl, hxs⟩ := dr_arg_var_sem64 hG hx
          have ⟨hyl, hys⟩ := dr_arg_var_sem64 hG hy
          dsimp only [drAbsValSem64] at hxs hys ⊢
          exact ⟨⟨hxl.1, hxl.2, hyl⟩, by rw [hxs.1, hys], hxs.2⟩
        · rename_i pVid lVid st iVid st'
          have ⟨hxl, hxs⟩ := dr_arg_var_sem64 hG hx
          have ⟨hyl, hys⟩ := dr_arg_var_sem64 hG hy
          split at hp <;> try cases hp
          rename_i hst; have hste : st = st' := eq_of_beq hst; subst hste
          dsimp only [drAbsValSem64] at hxs hys ⊢
          refine ⟨⟨hxl.1, hxl.2, hyl⟩, ?_, hxs.1 ▸ hxs.2⟩
          rw [hxs.1, hys]
          change env pVid + env iVid * BitVec.ofNat 64 st =
            env pVid + env iVid * BitVec.ofNat 64 st + 0#64
          rw [BitVec.add_zero]
  dsimp only [drAbsEvalAdd] at hEv
  split at hEv
  · cases hEv; exact hPair ha hb ‹_›
  · rw [BitVec.add_comm]; exact hPair hb ha hEv

private theorem dr_absEvalCmp_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {env : Nat → BitVec 64} {n : Nat}
    {G : Ctx (fun _ => DrAbsVal) Val} (hG : drCtxSem roMem bases arrs env n G)
    (o : CmpOp) {a1 b1 : Arg (fun _ => DrAbsVal) i64} {a2 b2 : Arg Val i64}
    (ha : ArgRel G i64 a1 a2) (hb : ArgRel G i64 b1 b2) :
    drAbsValLt n (drAbsEvalCmp o a1 b1) ∧
    drAbsValSemBool arrs env (drAbsEvalCmp o a1 b1) (o.evalBits a2.val b2.val) := by
  have hVid : ∀ {x1 : Arg (fun _ => DrAbsVal) i64} {x2 : Arg Val i64} {v : Nat},
      ArgRel G i64 x1 x2 → drVidOf x1 = some v → v < n ∧ x2.val = env v := by
    intro x1 x2 v hx hv
    cases x1 with
    | imm _ => cases hv
    | var vx =>
      have ⟨h1, h2⟩ := dr_arg_var_sem64 hG hx
      cases vx <;> dsimp only [drVidOf, drAbsValSem64] at hv h2 <;> try cases hv
      · exact ⟨h1, h2⟩
      · exact ⟨h1.1, h2.1⟩
      · exact ⟨h1.1, h2.1⟩
  dsimp only [drAbsEvalCmp]
  split
  · rename_i iVid aid
    have ⟨h1, h2⟩ := dr_arg_var_sem64 hG ha; have ⟨_, h4⟩ := dr_arg_var_sem64 hG hb
    refine ⟨h1, ?_⟩
    dsimp only [drAbsValSem64, drAbsValSemBool, CmpOp.evalBits] at h2 h4 ⊢
    cases hbd : arrs[aid]? with
    | none => rw [hbd] at h4; exact h4
    | some q => rw [hbd] at h4; rw [h2, h4]
  · have ⟨h1, h2⟩ := dr_arg_var_sem64 hG ha; have ⟨h3, h4⟩ := dr_arg_var_sem64 hG hb
    exact ⟨⟨h1, h3⟩, by dsimp only [drAbsValSem64, drAbsValSemBool, CmpOp.evalBits] at h2 h4 ⊢
                        rw [h2, h4]⟩
  · have hci := dr_arg_imm_eq ha; have ⟨h3, h4⟩ := dr_arg_var_sem64 hG hb
    refine ⟨h3, ?_⟩
    dsimp only [drAbsValSem64, drAbsValSemBool, CmpOp.evalBits] at h4 ⊢
    rw [hci, h4, BitVec.ofNat_toNat]; simp [BitVec.setWidth_eq]
  · have ⟨h1, h2⟩ := dr_arg_var_sem64 hG ha; have hci := dr_arg_imm_eq hb
    refine ⟨h1, ?_⟩
    dsimp only [drAbsValSem64, drAbsValSemBool, CmpOp.evalBits] at h2 ⊢
    rw [h2, hci]; simp [BitVec.ult, BitVec.ofNat_toNat]
  · have ⟨h1, h2⟩ := dr_arg_var_sem64 hG ha; have hci := dr_arg_imm_eq hb
    refine ⟨h1, ?_⟩
    dsimp only [drAbsValSem64, drAbsValSemBool, CmpOp.evalBits] at h2 ⊢
    rw [h2, hci, BitVec.ofNat_toNat]; simp [BitVec.setWidth_eq]
  · split
    · rename_i hc0; subst hc0
      cases hv : drVidOf a1 with
      | none => exact ⟨trivial, trivial⟩
      | some v =>
        have ⟨hvl, hve⟩ := hVid ha hv; have hci := dr_arg_imm_eq hb
        exact ⟨hvl, by dsimp only [drAbsValSemBool, CmpOp.evalBits]; rw [hve, hci]⟩
    · exact ⟨trivial, trivial⟩
  · split
    · rename_i hc0; subst hc0
      cases hv : drVidOf b1 with
      | none => exact ⟨trivial, trivial⟩
      | some v =>
        have hci := dr_arg_imm_eq ha; have ⟨hvl, hve⟩ := hVid hb hv
        exact ⟨hvl, by dsimp only [drAbsValSemBool, CmpOp.evalBits]; rw [hve, hci]
                       by_cases h0 : env v = 0#64
                       · simp [h0]
                       · simp [h0, Ne.symm h0]⟩
    · exact ⟨trivial, trivial⟩
  · split
    · rename_i hc0; subst hc0
      cases hv : drVidOf a1 with
      | none => exact ⟨trivial, trivial⟩
      | some v =>
        have ⟨hvl, hve⟩ := hVid ha hv; have hci := dr_arg_imm_eq hb
        exact ⟨hvl, by dsimp only [drAbsValSemBool, CmpOp.evalBits]; rw [hve, hci]
                       by_cases h0 : env v = 0#64 <;> simp [h0]⟩
    · exact ⟨trivial, trivial⟩
  · split
    · rename_i hc0; subst hc0
      cases hv : drVidOf b1 with
      | none => exact ⟨trivial, trivial⟩
      | some v =>
        have hci := dr_arg_imm_eq ha; have ⟨hvl, hve⟩ := hVid hb hv
        exact ⟨hvl, by dsimp only [drAbsValSemBool, CmpOp.evalBits]; rw [hve, hci]
                       by_cases h0 : env v = 0#64
                       · simp [h0]
                       · simp [h0, Ne.symm h0]⟩
    · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, trivial⟩

private theorem dr_absEvalOp_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {roLoads : List (Nat × Nat × DrAbsVal)}
    {facts : List DrAbsFact} {env : Nat → BitVec 64} {n : Nat}
    {G : Ctx (fun _ => DrAbsVal) Val} {rs : List Ty}
    {op1 : Op (fun _ => DrAbsVal) rs} {op2 : Op Val rs}
    (hop : OpRel G op1 op2) (htot : drOpIsTotal op1.code = true)
    (hG : drCtxSem roMem bases arrs env n G) (hF : drFactsSem arrs env n facts)
    (hR : drRoLoadsSem roMem bases arrs env n roLoads) :
    let (n', res1) := drAbsEvalCode (arrs.map (fun e => e.2.2)) op1.code op1.args n
    op2.wp fun res2 =>
      ∃ env', drCtxSem roMem bases arrs env' n' (Tup.zip res1 res2 ++ G) ∧
        drFactsSem arrs env' n' facts ∧ drRoLoadsSem roMem bases arrs env' n' roLoads := by
  cases hop with
  | mk code hargs =>
    rename_i sig args1 args2
    dsimp only at htot ⊢
    have hFresh : drAbsEvalCode (arrs.map (fun e => e.2.2)) code args1 n = drFreshTup n _ →
        Op.wp ⟨code, args2⟩ fun res2 =>
          ∃ env', drCtxSem roMem bases arrs env'
              (drAbsEvalCode (arrs.map (fun e => e.2.2)) code args1 n).1
              (Tup.zip (drAbsEvalCode (arrs.map (fun e => e.2.2)) code args1 n).2 res2 ++ G) ∧
            drFactsSem arrs env'
              (drAbsEvalCode (arrs.map (fun e => e.2.2)) code args1 n).1 facts ∧
            drRoLoadsSem roMem bases arrs env'
              (drAbsEvalCode (arrs.map (fun e => e.2.2)) code args1 n).1 roLoads := by
      intro hEq; rw [hEq]
      exact dr_opCode_wp_of_total code htot _ _ fun res2 =>
        ⟨drFreshEnv env n res2, drFreshTup_sem res2 hG hF hR⟩
    have hStep1 : ∀ (av : DrAbsVal) (v : BitVec 64),
        drAbsValLt n av → drAbsValSem64 roMem bases arrs env av v →
        ∃ env', drCtxSem roMem bases arrs env' n (⟨i64, av, v⟩ :: G) ∧
          drFactsSem arrs env' n facts ∧ drRoLoadsSem roMem bases arrs env' n roLoads :=
      fun av v h1 h2 =>
        ⟨env,
         drCtxSem_cons_any hG h1 (by dsimp only [drAbsValSem]; rw [dite_eq_left rfl]; exact h2),
         hF, hR⟩
    have hStepFresh1 : ∀ (v : BitVec 64),
        ∃ env', drCtxSem roMem bases arrs env' (n + 1) (⟨i64, .var n, v⟩ :: G) ∧
          drFactsSem arrs env' (n + 1) facts ∧ drRoLoadsSem roMem bases arrs env' (n + 1) roLoads :=
      fun v => ⟨drEnvUpd env n v, drCtxSem_cons_var hG, drFactsSem_upd hF, drRoLoadsSem_upd hR⟩
    cases code with
    | copy t =>
      cases t with
      | bits k =>
        by_cases hk : k = 64
        · subst hk; rcases args1 with ⟨a1, ⟨⟩⟩; rcases args2 with ⟨a2, ⟨⟩⟩
          cases hargs with | cons ha _ =>
          cases a1 with
          | imm _ => exact hFresh (by dsimp only [drAbsEvalCode]; rw [dite_eq_left rfl])
          | var v =>
            dsimp only [drAbsEvalCode, Op.wp, OpCode.wp, vals]; rw [dite_eq_left rfl]
            have ⟨h1, h2⟩ := dr_arg_var_sem64 hG ha; exact hStep1 v _ h1 h2
        · exact hFresh (by dsimp only [drAbsEvalCode]; rw [dite_eq_right hk])
      | bool | float _ | pair _ _ => exact hFresh rfl
    | add t =>
      cases t with
      | bits k =>
        by_cases hk : k = 64
        · subst hk; rcases args1 with ⟨a1, b1, ⟨⟩⟩; rcases args2 with ⟨a2, b2, ⟨⟩⟩
          cases hargs with | cons ha hr => cases hr with | cons hb _ =>
          dsimp only [drAbsEvalCode, Op.wp, OpCode.wp, vals, lift2]; rw [dite_eq_left rfl]
          cases hEv : drAbsEvalAdd (arrs.map (fun e => e.2.2)) a1 b1 with
          | none => exact hStepFresh1 _
          | some av =>
            have ⟨h1, h2⟩ := dr_absEvalAdd_sound hG ha hb hEv; exact hStep1 av _ h1 h2
        · exact hFresh (by dsimp only [drAbsEvalCode]; rw [dite_eq_right hk])
      | bool | float _ | pair _ _ => exact hFresh rfl
    | mul t =>
      cases t with
      | bits k =>
        by_cases hk : k = 64
        · subst hk; rcases args1 with ⟨a1, b1, ⟨⟩⟩; rcases args2 with ⟨a2, b2, ⟨⟩⟩
          cases hargs with | cons ha hr => cases hr with | cons hb _ =>
          dsimp only [drAbsEvalCode, Op.wp, OpCode.wp, vals, lift2]; rw [dite_eq_left rfl]
          cases a1 with
          | var va =>
            cases va with
            | var iVid =>
              cases b1 with
              | imm c =>
                dsimp only
                have ⟨h1, h2⟩ := dr_arg_var_sem64 hG ha; have hci := dr_arg_imm_eq hb
                by_cases h8 : c = 8#64
                · subst h8; rw [ite_eq_left rfl]
                  exact hStep1 _ _ h1 (by dsimp only [drAbsValSem64] at h2 ⊢; rw [h2, hci])
                · rw [ite_eq_right h8]
                  by_cases h32 : c = 32#64
                  · subst h32; rw [ite_eq_left rfl]
                    exact hStep1 _ _ h1 (by dsimp only [drAbsValSem64] at h2 ⊢; rw [h2, hci])
                  · rw [ite_eq_right h32]; exact hStepFresh1 _
              | var _ => exact hStepFresh1 _
            | _ => exact hStepFresh1 _
          | imm c =>
            cases b1 with
            | var vb =>
              cases vb with
              | var iVid =>
                dsimp only
                have hci := dr_arg_imm_eq ha; have ⟨h1, h2⟩ := dr_arg_var_sem64 hG hb
                by_cases h8 : c = 8#64
                · subst h8; rw [ite_eq_left rfl]
                  exact hStep1 _ _ h1
                    (by dsimp only [drAbsValSem64] at h2 ⊢; rw [h2, hci, BitVec.mul_comm])
                · rw [ite_eq_right h8]
                  by_cases h32 : c = 32#64
                  · subst h32; rw [ite_eq_left rfl]
                    exact hStep1 _ _ h1
                      (by dsimp only [drAbsValSem64] at h2 ⊢; rw [h2, hci, BitVec.mul_comm])
                  · rw [ite_eq_right h32]; exact hStepFresh1 _
              | _ => exact hStepFresh1 _
            | imm _ => exact hStepFresh1 _
        · exact hFresh (by dsimp only [drAbsEvalCode]; rw [dite_eq_right hk])
      | bool | float _ | pair _ _ => exact hFresh rfl
    | shl t =>
      cases t with
      | bits k =>
        by_cases hk : k = 64
        · subst hk; rcases args1 with ⟨a1, b1, ⟨⟩⟩; rcases args2 with ⟨a2, b2, ⟨⟩⟩
          cases hargs with | cons ha hr => cases hr with | cons hb _ =>
          dsimp only [drAbsEvalCode, Op.wp, OpCode.wp, vals, lift2]; rw [dite_eq_left rfl]
          cases a1 with
          | var va =>
            cases va with
            | var iVid =>
              cases b1 with
              | imm c =>
                dsimp only
                have ⟨h1, h2⟩ := dr_arg_var_sem64 hG ha; have hci := dr_arg_imm_eq hb
                by_cases h3 : c = 3#64
                · subst h3; rw [ite_eq_left rfl]
                  refine hStep1 _ _ h1 ?_
                  dsimp only [drAbsValSem64] at h2 ⊢; rw [h2, hci]
                  change env _ <<< 3 = env _ * 8#64; bv_omega
                · rw [ite_eq_right h3]
                  by_cases h5 : c = 5#64
                  · subst h5; rw [ite_eq_left rfl]
                    refine hStep1 _ _ h1 ?_
                    dsimp only [drAbsValSem64] at h2 ⊢; rw [h2, hci]
                    change env _ <<< 5 = env _ * 32#64; bv_omega
                  · rw [ite_eq_right h5]; exact hStepFresh1 _
              | var _ => exact hStepFresh1 _
            | _ => exact hStepFresh1 _
          | imm _ => exact hStepFresh1 _
        · exact hFresh (by dsimp only [drAbsEvalCode]; rw [dite_eq_right hk])
      | bool | float _ | pair _ _ => exact hFresh rfl
    | cmp o t mTy hmEq =>
      subst hmEq
      cases t with
      | bits k =>
        by_cases hk : k = 64
        · subst hk; rcases args1 with ⟨a1, b1, ⟨⟩⟩; rcases args2 with ⟨a2, b2, ⟨⟩⟩
          cases hargs with | cons ha hr => cases hr with | cons hb _ =>
          dsimp only [drAbsEvalCode, Op.wp, OpCode.wp, vals, liftCmp]; rw [dite_eq_left rfl]
          have ⟨h1, h2⟩ := dr_absEvalCmp_sound hG o ha hb
          exact ⟨env, drCtxSem_cons_any hG h1 h2, hF, hR⟩
        · exact hFresh (by dsimp only [drAbsEvalCode]; rw [dite_eq_right hk])
      | bool | float _ | pair _ _ => exact hFresh rfl
    | _ => exact hFresh rfl

private theorem dr_checkStore_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {env : Nat → BitVec 64} {n : Nat}
    {G : Ctx (fun _ => DrAbsVal) Val} {facts : List DrAbsFact}
    (hB : ∀ b ∈ bases, drNotInRo roMem b.1 b.2)
    (hA : ∀ a ∈ arrs, drNotInRo roMem a.1 (a.2.1.toNat * a.2.2))
    (hG : drCtxSem roMem bases arrs env n G)
    (hF : drFactsSem arrs env n facts)
    {t : Ty} {a1 : Arg (fun _ => DrAbsVal) i64} {a2 : Arg Val i64}
    (ha : ArgRel G i64 a1 a2)
    (hOk : drCheckStore (bases.map Prod.snd) (arrs.map (fun e => e.2.2)) facts t a1 = true) :
    ∀ i < t.bytes, a2.val + BitVec.ofNat 64 i ∉ roMem := by
  cases a1 with
  | imm _ => simp [drCheckStore] at hOk
  | var av =>
    cases av <;> simp only [drCheckStore] at hOk <;> try exact Bool.noConfusion hOk
    case ptr id off =>
      have hsem := (dr_arg_var_sem64 hG ha).2
      rw [List.getElem?_map] at hOk
      cases hbd : bases[id]? with
      | none => rw [hbd] at hOk; cases hOk
      | some p =>
        rw [hbd] at hOk; dsimp only [Option.map] at hOk
        have hle : off + t.bytes ≤ p.2 := of_decide_eq_true hOk
        dsimp only [drAbsValSem64] at hsem; rw [hbd] at hsem; rw [hsem]
        exact dr_store_off (hB p (List.mem_of_getElem? hbd)) hle
    case arrElem aid iVid off =>
      have hsem := (dr_arg_var_sem64 hG ha).2
      rw [List.getElem?_map] at hOk
      cases hbd : arrs[aid]? with
      | none => rw [hbd] at hOk; cases hOk
      | some p =>
        rw [hbd] at hOk; simp only [Option.map, Bool.and_eq_true] at hOk
        have hlt := (hF _ (List.contains_iff_mem.mp hOk.1)).2
        dsimp only [drAbsFactSem] at hlt; rw [hbd] at hlt
        have hle : off + t.bytes ≤ p.2.2 := of_decide_eq_true hOk.2
        dsimp only [drAbsValSem64] at hsem; rw [hbd] at hsem; rw [hsem]
        intro i hi
        have hNot := hA p (List.mem_of_getElem? hbd)
        have hEq : p.1 + env iVid * BitVec.ofNat 64 p.2.2 + BitVec.ofNat 64 off +
            BitVec.ofNat 64 i = p.1 + BitVec.ofNat 64 ((env iVid).toNat * p.2.2 + off + i) := by
          have hm : env iVid * BitVec.ofNat 64 p.2.2 =
              BitVec.ofNat 64 ((env iVid).toNat * p.2.2) := by
            apply BitVec.eq_of_toNat_eq; simp
          rw [hm, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
              Nat.add_assoc]
        rw [hEq]
        have hmul : ((env iVid).toNat + 1) * p.2.2 ≤ p.2.1.toNat * p.2.2 :=
          Nat.mul_le_mul_right p.2.2 hlt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        exact hNot _ (by omega)
    case strByte sVid lVid iVid =>
      have hsem := (dr_arg_var_sem64 hG ha).2
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hOk
      have ht8 : t = i8 := of_decide_eq_true hOk.1.1; subst ht8
      have hnz := (hF _ (List.contains_iff_mem.mp hOk.1.2)).2
      dsimp only [drAbsFactSem] at hnz
      dsimp only [drAbsValSem64] at hsem
      have hNot := hsem.2.resolve_left hnz
      have hlt : (env iVid).toNat < (env lVid).toNat + 1 := by
        rcases hOk.2 with heq | hltM
        · have he : iVid = lVid := of_decide_eq_true heq; subst he; omega
        · have hlt' := (hF _ (List.contains_iff_mem.mp hltM)).2
          dsimp only [drAbsFactSem] at hlt'; omega
      rw [hsem.1]; exact dr_store_byte_add hNot hlt
    case mallocArrElem pVid lVid st iVid off =>
      have hsem := (dr_arg_var_sem64 hG ha).2
      simp only [Bool.and_eq_true] at hOk
      have hnz := (hF _ (List.contains_iff_mem.mp hOk.1.1)).2
      have hlt := (hF _ (List.contains_iff_mem.mp hOk.1.2)).2
      dsimp only [drAbsFactSem] at hnz hlt
      have hle : off + t.bytes ≤ st := of_decide_eq_true hOk.2
      dsimp only [drAbsValSem64] at hsem
      have hNot := hsem.2.resolve_left hnz
      rw [hsem.1]; intro i hi
      have hEq : env pVid + env iVid * BitVec.ofNat 64 st + BitVec.ofNat 64 off +
          BitVec.ofNat 64 i = env pVid + BitVec.ofNat 64 ((env iVid).toNat * st + off + i) := by
        have hm : env iVid * BitVec.ofNat 64 st = BitVec.ofNat 64 ((env iVid).toNat * st) := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [hm, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
            Nat.add_assoc]
      rw [hEq]
      have hmul : ((env iVid).toNat + 1) * st ≤ (env lVid).toNat * st :=
        Nat.mul_le_mul_right st hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact hNot _ (by omega)

private theorem dr_checkPtr_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {env : Nat → BitVec 64} {n : Nat}
    {G : Ctx (fun _ => DrAbsVal) Val}
    (hB : ∀ b ∈ bases, drNotInRo roMem b.1 b.2)
    (hG : drCtxSem roMem bases arrs env n G)
    {a1 : Arg (fun _ => DrAbsVal) i64} {a2 : Arg Val i64} {need : Nat}
    (ha : ArgRel G i64 a1 a2) (hOk : drCheckPtr (bases.map Prod.snd) a1 need = true) :
    drNotInRo roMem a2.val need := by
  cases a1 with
  | imm _ => simp [drCheckPtr] at hOk
  | var av =>
    cases av <;> simp only [drCheckPtr] at hOk <;> try exact Bool.noConfusion hOk
    case ptr id off =>
      have hsem := (dr_arg_var_sem64 hG ha).2
      rw [List.getElem?_map] at hOk
      cases hbd : bases[id]? with
      | none => rw [hbd] at hOk; cases hOk
      | some p =>
        rw [hbd] at hOk; dsimp only [Option.map] at hOk
        have hle : off + need ≤ p.2 := of_decide_eq_true hOk
        dsimp only [drAbsValSem64] at hsem; rw [hbd] at hsem; rw [hsem]
        exact dr_notInRo_shift (hB p (List.mem_of_getElem? hbd)) hle

private theorem dr_checkCallPre_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {env : Nat → BitVec 64} {n : Nat}
    {G : Ctx (fun _ => DrAbsVal) Val} {facts : List DrAbsFact}
    (hB : ∀ b ∈ bases, drNotInRo roMem b.1 b.2)
    (hA : ∀ a ∈ arrs, drNotInRo roMem a.1 (a.2.1.toNat * a.2.2))
    (hG : drCtxSem roMem bases arrs env n G)
    (hF : drFactsSem arrs env n facts)
    {f : Sym} {as : List Ty} {args1 : Tup (Arg (fun _ => DrAbsVal)) as}
    {args2 : Tup (Arg Val) as} (hargs : TRel (ArgRel G) args1 args2)
    (hOk : drCheckCallPre (bases.map Prod.snd) (arrs.map (fun e => e.2.2)) facts f args1 = true)
    (m : Mem 64) :
    drCallPreGuard roMem f as (vals args2) m := by
  unfold drCheckCallPre at hOk
  by_cases h1 : (f == "lk_sf_cur_u8" || f == "lk_sf_cur_u32" || f == "lk_sf_cur_u64") = true
  · rw [ite_eq_left h1] at hOk
    split at hOk
    · rcases args2 with ⟨_, ⟨⟩⟩; cases hargs with | cons hc _ =>
      have hPtr := dr_checkPtr_sound hB hG hc hOk
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with (rfl | rfl) | rfl
      · exact dr_pre_cur_u8 hPtr
      · exact dr_pre_cur_u32 hPtr
      · exact dr_pre_cur_u64 hPtr
    · exact Bool.noConfusion hOk
  · rw [ite_eq_right h1] at hOk
    by_cases h2 : (f == "lk_sf_dec_string" || f == "lk_sf_dec_nat_limbs_expr" ||
        f == "lk_sf_dec_hints") = true
    · rw [ite_eq_left h2] at hOk
      split at hOk
      · rcases args2 with ⟨_, _, ⟨⟩⟩; cases hargs with | cons _ hr => cases hr with | cons hc _ =>
        have hPtr := dr_checkPtr_sound hB hG hc hOk
        simp only [Bool.or_eq_true, beq_iff_eq] at h2
        rcases h2 with (rfl | rfl) | rfl
        · exact dr_pre_dec_string hPtr
        · exact dr_pre_dec_nat_limbs hPtr
        · exact dr_pre_dec_hints hPtr
      · exact Bool.noConfusion hOk
    · rw [ite_eq_right h2] at hOk
      by_cases h3 : (f == "lk_sf_dec_idx_list" || f == "lk_sf_dec_expr_one") = true
      · rw [ite_eq_left h3] at hOk
        split at hOk
        · rcases args2 with ⟨_, _, _, _, ⟨⟩⟩
          cases hargs with | cons _ hr => cases hr with | cons hc _ =>
          have hPtr := dr_checkPtr_sound hB hG hc hOk
          simp only [Bool.or_eq_true, beq_iff_eq] at h3
          rcases h3 with rfl | rfl
          · exact dr_pre_dec_idx_list hPtr
          · exact dr_pre_dec_expr_one hPtr
        · exact Bool.noConfusion hOk
      · rw [ite_eq_right h3] at hOk
        by_cases h4 : f = "lk_sf_dec_pin_one"
        · subst h4; rw [ite_eq_left rfl] at hOk
          split at hOk
          · rcases args2 with ⟨_, _, _, _, ⟨⟩⟩
            cases hargs with | cons _ ha1 => cases ha1 with | cons hc ha2 =>
              cases ha2 with | cons _ ha3 => cases ha3 with | cons ho _ =>
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hOk
            refine dr_pre_dec_pin_one (dr_checkPtr_sound hB hG hc hOk.1) ?_
            rcases hOk.2 with hPtr | hArr
            · exact dr_checkPtr_sound hB hG ho hPtr
            · split at hArr
              · rename_i pVid lVid iVid
                simp only [Bool.and_eq_true] at hArr
                have hsem := (dr_arg_var_sem64 hG ho).2
                have hnz := (hF _ (List.contains_iff_mem.mp hArr.1)).2
                have hlt := (hF _ (List.contains_iff_mem.mp hArr.2)).2
                dsimp only [drAbsFactSem] at hnz hlt
                dsimp only [drAbsValSem64] at hsem
                have hNot := hsem.2.resolve_left hnz
                rw [hsem.1]; intro i hi
                have hEq : env pVid + env iVid * BitVec.ofNat 64 32 + BitVec.ofNat 64 0 +
                    BitVec.ofNat 64 i = env pVid + BitVec.ofNat 64 ((env iVid).toNat * 32 + i) := by
                  have hm : env iVid * BitVec.ofNat 64 32 =
                      BitVec.ofNat 64 ((env iVid).toNat * 32) := by
                    apply BitVec.eq_of_toNat_eq; simp
                  rw [hm, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
                      ← BitVec.ofNat_add, Nat.zero_add]
                rw [hEq]
                have hmul : ((env iVid).toNat + 1) * 32 ≤ (env lVid).toNat * 32 :=
                  Nat.mul_le_mul_right 32 hlt
                rw [Nat.add_mul, Nat.one_mul] at hmul
                exact hNot _ (by omega)
              · exact Bool.noConfusion hArr
          · exact Bool.noConfusion hOk
        · rw [ite_eq_right h4] at hOk
          by_cases h5 : f = "lk_alloc_mpz_limbs"
          · subst h5; rw [ite_eq_left rfl] at hOk
            split at hOk
            · rename_i pVid lVid lVid'
              rcases args2 with ⟨_, _, _, ⟨⟩⟩
              cases hargs with | cons _ ha1 => cases ha1 with | cons hs ha2 =>
                cases ha2 with | cons hl _ =>
              simp only [Bool.and_eq_true] at hOk
              have hnz := (hF _ (List.contains_iff_mem.mp hOk.1)).2
              dsimp only [drAbsFactSem] at hnz
              have heq : lVid = lVid' := of_decide_eq_true hOk.2; subst heq
              have hss := (dr_arg_var_sem64 hG hs).2; have hls := (dr_arg_var_sem64 hG hl).2
              dsimp only [drAbsValSem64] at hss hls
              have hNot := hss.2.resolve_left (hss.1 ▸ hnz)
              dsimp only [vals]; rw [hls]; exact dr_pre_mpz_limbs hNot
            · exact Bool.noConfusion hOk
          · rw [ite_eq_right h5] at hOk
            by_cases h6 : f = "lk_sf_opt_table_get"
            · subst h6; rw [ite_eq_left rfl] at hOk
              split at hOk
              · rename_i aid aid' _ _
                rcases args2 with ⟨_, _, _, _, ⟨⟩⟩
                cases hargs with | cons hp ha1 => cases ha1 with | cons hl ha2 =>
                  cases ha2 with | cons _ ha3 => cases ha3 with | cons he _ =>
                simp only [Bool.and_eq_true] at hOk
                have heq : aid = aid' := of_decide_eq_true hOk.1.1; subst heq
                have hst8 := of_decide_eq_true hOk.1.2
                rw [List.getElem?_map] at hst8
                cases hbd : arrs[aid]? with
                | none => rw [hbd] at hst8; cases hst8
                | some p =>
                  rw [hbd] at hst8; dsimp only [Option.map] at hst8
                  have hp8 : p.2.2 = 8 := Option.some.inj hst8
                  have hps := (dr_arg_var_sem64 hG hp).2; have hls := (dr_arg_var_sem64 hG hl).2
                  dsimp only [drAbsValSem64] at hps hls; rw [hbd] at hps hls
                  have hNot := hA p (List.mem_of_getElem? hbd); rw [hp8] at hNot
                  exact dr_pre_opt_table_get (hps ▸ hls ▸ hNot)
                    (dr_checkPtr_sound hB hG he hOk.2)
              · exact Bool.noConfusion hOk
            · rw [ite_eq_right h6] at hOk
              by_cases h7 : f = "lk_sf_free_mode_v_spec"
              · subst h7; rw [ite_eq_left rfl] at hOk
                split at hOk
                · rcases args2 with ⟨_, _, ⟨⟩⟩
                  cases hargs with | cons _ hr => cases hr with | cons hm _ =>
                    exact dr_pre_free_mode_v (dr_checkPtr_sound hB hG hm hOk)
                · exact Bool.noConfusion hOk
              · rw [ite_eq_right h7] at hOk
                exact dr_pre_other_b hOk

private theorem dr_callRes_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {roLoads : List (Nat × Nat × DrAbsVal)}
    {facts : List DrAbsFact} {env : Nat → BitVec 64} {n : Nat}
    {G : Ctx (fun _ => DrAbsVal) Val} {f : Sym} {as bs : List Ty}
    {args1 : Tup (Arg (fun _ => DrAbsVal)) as} {args2 : Tup (Arg Val) as}
    (hargs : TRel (ArgRel G) args1 args2)
    (hG : drCtxSem roMem bases arrs env n G) (hF : drFactsSem arrs env n facts)
    (hR : drRoLoadsSem roMem bases arrs env n roLoads)
    (r : Tup Val bs) (hga : drCallAllocGuard roMem f as bs (vals args2) r) :
    let (n', res1) := drCallRes facts f args1 n
    ∃ env', drCtxSem roMem bases arrs env' n' (Tup.zip res1 r ++ G) ∧
      drFactsSem arrs env' n' facts ∧ drRoLoadsSem roMem bases arrs env' n' roLoads := by
  dsimp only [drCallRes]
  by_cases hm : f = "c0_mheap_malloc"
  · subst hm; rw [ite_eq_left rfl]
    split
    · rename_i lVid
      rcases args2 with ⟨_, _, ⟨⟩⟩; rcases r with ⟨raw, ⟨⟩⟩
      cases hargs with | cons _ hr => cases hr with | cons hsz _ =>
      by_cases hleC : facts.contains (.leConst lVid 4096) = true
      · rw [ite_eq_left hleC]
        have hle := (hF _ (List.contains_iff_mem.mp hleC)).2; dsimp only [drAbsFactSem] at hle
        have ⟨hvl, hszS⟩ := dr_arg_var_sem64 hG hsz; dsimp only [drAbsValSem64] at hszS
        have hRaw := dr_alloc_malloc_of_guard hga
        have hSzNat : (env lVid * BitVec.ofNat 64 8).toNat = (env lVid).toNat * 8 := by
          have h1 : (BitVec.ofNat 64 8).toNat = 8 := rfl
          rw [BitVec.toNat_mul, h1, Nat.mod_eq_of_lt (by omega)]
        rw [hszS, hSzNat] at hRaw
        refine ⟨drEnvUpd env n raw, ?_, drFactsSem_upd hF, drRoLoadsSem_upd hR⟩
        exact drCtxSem_cons_any (drCtxSem_upd hG)
          ⟨Nat.lt_succ_self n, Nat.lt_trans hvl (Nat.lt_succ_self n)⟩
          (by dsimp only [drAbsValSem, drAbsValSem64, drEnvUpd]
              rw [dite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Nat.ne_of_lt hvl)]
              exact ⟨rfl, hRaw⟩)
      · rw [ite_eq_right hleC]
        exact ⟨drEnvUpd env n raw, drCtxSem_cons_var hG, drFactsSem_upd hF, drRoLoadsSem_upd hR⟩
    · rename_i lVid
      rcases args2 with ⟨_, _, ⟨⟩⟩; rcases r with ⟨raw, ⟨⟩⟩
      cases hargs with | cons _ hr => cases hr with | cons hsz _ =>
      by_cases hleC : facts.contains (.leConst lVid 256) = true
      · rw [ite_eq_left hleC]
        have hle := (hF _ (List.contains_iff_mem.mp hleC)).2; dsimp only [drAbsFactSem] at hle
        have ⟨hvl, hszS⟩ := dr_arg_var_sem64 hG hsz; dsimp only [drAbsValSem64] at hszS
        have hRaw := dr_alloc_malloc_of_guard hga
        have hSzNat : (env lVid * BitVec.ofNat 64 32).toNat = (env lVid).toNat * 32 := by
          have h1 : (BitVec.ofNat 64 32).toNat = 32 := rfl
          rw [BitVec.toNat_mul, h1, Nat.mod_eq_of_lt (by omega)]
        rw [hszS, hSzNat] at hRaw
        refine ⟨drEnvUpd env n raw, ?_, drFactsSem_upd hF, drRoLoadsSem_upd hR⟩
        exact drCtxSem_cons_any (drCtxSem_upd hG)
          ⟨Nat.lt_succ_self n, Nat.lt_trans hvl (Nat.lt_succ_self n)⟩
          (by dsimp only [drAbsValSem, drAbsValSem64, drEnvUpd]
              rw [dite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Nat.ne_of_lt hvl)]
              exact ⟨rfl, hRaw⟩)
      · rw [ite_eq_right hleC]
        exact ⟨drEnvUpd env n raw, drCtxSem_cons_var hG, drFactsSem_upd hF, drRoLoadsSem_upd hR⟩
    · exact ⟨drFreshEnv env n r, drFreshTup_sem r hG hF hR⟩
  · rw [ite_eq_right hm]
    by_cases hs : f = "lk_alloc_string"
    · subst hs; rw [ite_eq_left rfl]
      split
      · rename_i lVid _ _
        rcases args2 with ⟨_, _, _, _, ⟨⟩⟩; rcases r with ⟨s, ⟨⟩⟩
        cases hargs with | cons _ hr => cases hr with | cons hsz _ =>
        by_cases hleC : facts.contains (.leConst lVid 65536) = true
        · rw [ite_eq_left hleC]
          have hle := (hF _ (List.contains_iff_mem.mp hleC)).2; dsimp only [drAbsFactSem] at hle
          have ⟨hvl, hszS⟩ := dr_arg_var_sem64 hG hsz; dsimp only [drAbsValSem64] at hszS
          have hS := dr_alloc_str_of_guard hga; rw [hszS, dr_add1_toNat hle] at hS
          refine ⟨drEnvUpd env n s, ?_, drFactsSem_upd hF, drRoLoadsSem_upd hR⟩
          exact drCtxSem_cons_any (drCtxSem_upd hG)
            ⟨Nat.lt_succ_self n, Nat.lt_trans hvl (Nat.lt_succ_self n)⟩
            (by dsimp only [drAbsValSem, drAbsValSem64, drEnvUpd]
                rw [dite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Nat.ne_of_lt hvl)]
                exact ⟨rfl, hS⟩)
        · rw [ite_eq_right hleC]
          exact ⟨drEnvUpd env n s, drCtxSem_cons_var hG, drFactsSem_upd hF, drRoLoadsSem_upd hR⟩
      · exact ⟨drFreshEnv env n r, drFreshTup_sem r hG hF hR⟩
    · rw [ite_eq_right hs]
      exact ⟨drFreshEnv env n r, drFreshTup_sem r hG hF hR⟩

private theorem dr_branchFacts_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {env : Nat → BitVec 64} {n : Nat}
    {G : Ctx (fun _ => DrAbsVal) Val} {facts : List DrAbsFact}
    {c1 : Arg (fun _ => DrAbsVal) .bool} {c2 : Arg Val .bool}
    (hc : ArgRel G .bool c1 c2) (hG : drCtxSem roMem bases arrs env n G)
    (hF : drFactsSem arrs env n facts) :
    (c2.val = true → drFactsSem arrs env n ((drBranchFacts c1).1 ++ facts)) ∧
    (c2.val = false → drFactsSem arrs env n ((drBranchFacts c1).2 ++ facts)) := by
  constructor
  · intro hct f hf; rcases List.mem_append.mp hf with h1 | h2
    · cases c1 with
      | imm _ => simp [drBranchFacts] at h1
      | var av =>
        cases av <;> simp only [drBranchFacts, List.mem_cons, List.not_mem_nil, or_false] at h1
        case bUltArr iVid aid =>
          have ⟨hvl, hvs⟩ := dr_arg_var_semBool hG hc
          subst h1; refine ⟨hvl, ?_⟩; dsimp only [drAbsValSemBool, drAbsFactSem] at hvs ⊢
          cases hbd : arrs[aid]? with
          | none => rw [hbd] at hvs; exact hvs
          | some p => rw [hbd] at hvs; exact dr_lt_of_ult_true (hvs.symm.trans hct)
        case bUltVar iVid lVid =>
          have ⟨hvl, hvs⟩ := dr_arg_var_semBool hG hc
          subst h1; exact ⟨hvl, dr_lt_of_ult_true (hvs.symm.trans hct)⟩
        case bUleConst vid k =>
          have ⟨hvl, hvs⟩ := dr_arg_var_semBool hG hc
          subst h1; dsimp only [drAbsValSemBool, drAbsFactSem] at hvs ⊢
          have h1 := hvs.symm.trans hct; unfold BitVec.ule at h1
          exact ⟨hvl, Nat.le_trans (of_decide_eq_true h1) (Nat.mod_le _ _)⟩
        case bNeZero vid =>
          have ⟨hvl, hvs⟩ := dr_arg_var_semBool hG hc
          subst h1; dsimp only [drAbsValSemBool, drAbsFactSem] at hvs ⊢
          have h1 := hvs.symm.trans hct; simp only [Bool.not_eq_true'] at h1
          exact ⟨hvl, of_decide_eq_false h1⟩
    · exact hF f h2
  · intro hcf f hf; rcases List.mem_append.mp hf with h1 | h2
    · cases c1 with
      | imm _ => simp [drBranchFacts] at h1
      | var av =>
        cases av <;> simp only [drBranchFacts, List.mem_cons, List.not_mem_nil, or_false] at h1
        case bUltConst k vid =>
          have ⟨hvl, hvs⟩ := dr_arg_var_semBool hG hc
          subst h1; dsimp only [drAbsValSemBool, drAbsFactSem] at hvs ⊢
          exact ⟨hvl, Nat.le_trans (dr_le_of_ult_false (hvs.symm.trans hcf)) (Nat.mod_le _ _)⟩
        case bEqZero vid =>
          have ⟨hvl, hvs⟩ := dr_arg_var_semBool hG hc
          subst h1; dsimp only [drAbsValSemBool, drAbsFactSem] at hvs ⊢
          exact ⟨hvl, of_decide_eq_false (hvs.symm.trans hcf)⟩
    · exact hF f h2

private theorem dr_checkBlocksAux_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {roLoads : List (Nat × Nat × DrAbsVal)}
    {rs : List Ty} {facts : List DrAbsFact}
    {checkE : Nat → Expr (fun _ => DrAbsVal) (fun _ => Unit) rs → Bool}
    (hE : ∀ {G : Ctx (fun _ => DrAbsVal) Val} {D : Ctx (fun _ => Unit) Cont}
      {e1 : Expr (fun _ => DrAbsVal) (fun _ => Unit) rs} {e2 : Expr Val Cont rs}
      {env : Nat → BitVec 64} {n : Nat} {m : Mem 64},
      Wf G D e1 e2 → drCtxSem roMem bases arrs env n G → drFactsSem arrs env n facts →
      drRoLoadsSem roMem bases arrs env n roLoads → drDSubSem roMem D →
      (∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b) →
      checkE n e1 = true → wpNoBadStore roMem e2 m) :
    ∀ {G : Ctx (fun _ => DrAbsVal) Val} {D : Ctx (fun _ => Unit) Cont}
      {sig : List (List Ty)}
      {bs1 : Blocks (fun _ => DrAbsVal) (fun _ => Unit) rs sig}
      {bs2 : Blocks Val Cont rs sig} {env : Nat → BitVec 64} {n : Nat},
      WfB G D bs1 bs2 → drCtxSem roMem bases arrs env n G → drFactsSem arrs env n facts →
      drRoLoadsSem roMem bases arrs env n roLoads → drDSubSem roMem D →
      drCheckBlocksAux checkE n bs1 = true → HoareNoBadStore roMem bs2 (drRoSubJs roMem sig)
  | _, _, [], .nil, .nil, _, _, .nil, _, _, _, _, _ => trivial
  | _, _, _ :: _, .cons _ _, .cons _ _, _, n, .cons hb hbs, hG, hF, hR, hD, hOk => by
    unfold drCheckBlocksAux at hOk; simp only [Bool.and_eq_true] at hOk
    refine ⟨fun xs m hro => ?_, dr_checkBlocksAux_sound hE hbs hG hF hR hD hOk.2⟩
    have hS := drFreshTup_sem xs hG hF hR
    exact hE (hb (drFreshTup n _).2 xs) hS.1 hS.2.1 hS.2.2 hD hro hOk.1

private theorem dr_checkAbs_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {arrs : List (BitVec 64 × BitVec 64 × Nat)} {roLoads : List (Nat × Nat × DrAbsVal)}
    {rs : List Ty}
    (hB : ∀ b ∈ bases, drNotInRo roMem b.1 b.2)
    (hA : ∀ a ∈ arrs, drNotInRo roMem a.1 (a.2.1.toNat * a.2.2)) :
    ∀ (fuel : Nat) {G : Ctx (fun _ => DrAbsVal) Val} {D : Ctx (fun _ => Unit) Cont}
      {e1 : Expr (fun _ => DrAbsVal) (fun _ => Unit) rs} {e2 : Expr Val Cont rs}
      {env : Nat → BitVec 64} {n : Nat} {facts : List DrAbsFact} {m : Mem 64},
      Wf G D e1 e2 →
      drCtxSem roMem bases arrs env n G → drFactsSem arrs env n facts →
      drRoLoadsSem roMem bases arrs env n roLoads → drDSubSem roMem D →
      (∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b) →
      drCheckAbs (bases.map Prod.snd) (arrs.map (fun e => e.2.2)) roLoads fuel facts n e1 = true →
      wpNoBadStore roMem e2 m
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hOk => Bool.noConfusion hOk
  | fuel + 1, G, D, _, _, env, n, facts, m,
      .let_ hop hk, hG, hF, hR, hD, hro, hOk => by
    dsimp only [drCheckAbs] at hOk
    cases htot : drOpIsTotal _ with
    | false => rw [htot] at hOk; simp at hOk
    | true =>
      rw [htot] at hOk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
      have hOp := dr_absEvalOp_sound hop htot hG hF hR
      exact Op.wp_mono (fun res2 ⟨env', hG', hF', hR'⟩ =>
        dr_checkAbs_sound hB hA fuel (hk _ res2) hG' hF' hR' hD hro hOk) hOp
  | fuel + 1, _, _, _, _, _, _, _, _, .roAddr _ _, _, _, _, _, _, _ => trivial
  | fuel + 1, _, _, _, _, _, _, _, _, .fnAddr _ _, _, _, _, _, _, _ => trivial
  | fuel + 1, G, D, .load _ a1 k1, _, env, n, facts, m,
      .load t ha hk, hG, hF, hR, hD, hro, hOk => by
    dsimp only [drCheckAbs] at hOk; apply dr_nb_load; intro v hv
    cases t with
    | bits k =>
      dsimp only at hOk
      by_cases hk64 : k = 64
      · subst hk64; rw [ite_eq_left rfl] at hOk
        cases a1 with
        | imm _ =>
          exact dr_checkAbs_sound hB hA fuel (hk (.var n) v) (drCtxSem_cons_var hG)
            (drFactsSem_upd hF) (drRoLoadsSem_upd hR) hD hro hOk
        | var av =>
          cases av with
          | ptr id off =>
            dsimp only at hOk
            cases hLk : drLookupRoLoad roLoads id off with
            | none =>
              rw [hLk] at hOk
              exact dr_checkAbs_sound hB hA fuel (hk (.var n) v) (drCtxSem_cons_var hG)
                (drFactsSem_upd hF) (drRoLoadsSem_upd hR) hD hro hOk
            | some av' =>
              rw [hLk] at hOk; dsimp only [drLookupRoLoad] at hLk
              cases hFn : roLoads.find? (fun e => e.1 == id && e.2.1 == off) with
              | none => rw [hFn] at hLk; cases hLk
              | some e =>
                rw [hFn] at hLk; have hEqAv : e.2.2 = av' := Option.some.inj hLk; subst hEqAv
                have hPred := List.find?_some hFn
                simp only [Bool.and_eq_true, beq_iff_eq] at hPred
                rcases hPred with ⟨h1, h2⟩; subst h1; subst h2
                rcases hR e (List.mem_of_find?_eq_some hFn) with ⟨hltE, hBd⟩
                have hpa := (dr_arg_var_sem64 hG ha).2; dsimp only [drAbsValSem64] at hpa
                cases hget : bases[e.1]? with
                | none => rw [hget] at hBd; exact False.elim hBd
                | some b =>
                  rw [hget] at hBd hpa; rcases hBd with ⟨v0, hlv0, hsv0⟩
                  have hlvM := dr_loadVal_of_ro_sub hro hlv0
                  rw [hpa] at hv
                  have hvEq : v = v0 := Option.some.inj (hv.symm.trans hlvM); subst hvEq
                  exact dr_checkAbs_sound hB hA fuel (hk e.2.2 v)
                    (drCtxSem_cons_any hG hltE
                      (by dsimp only [drAbsValSem]; rw [dite_eq_left rfl]; exact hsv0))
                    hF hR hD hro hOk
          | _ =>
            exact dr_checkAbs_sound hB hA fuel (hk (.var n) v) (drCtxSem_cons_var hG)
              (drFactsSem_upd hF) (drRoLoadsSem_upd hR) hD hro hOk
      · rw [ite_eq_right hk64] at hOk
        exact dr_checkAbs_sound hB hA fuel (hk .top v)
          (drCtxSem_cons_any hG trivial (drAbsValSem_top v))
          hF hR hD hro hOk
    | bool | float _ | pair _ _ =>
      exact dr_checkAbs_sound hB hA fuel (hk .top v)
        (drCtxSem_cons_any hG trivial (drAbsValSem_top v))
        hF hR hD hro hOk
  | fuel + 1, G, D, _, _, env, n, facts, m, .store _ ha hk, hG, hF, hR, hD, hro, hOk => by
    dsimp only [drCheckAbs] at hOk; simp only [Bool.and_eq_true] at hOk
    have hnot := dr_checkStore_sound hB hA hG hF ha hOk.1
    exact dr_nb_store hnot
      (dr_checkAbs_sound hB hA fuel hk hG hF hR hD (dr_ro_sub_storeMem hro hnot) hOk.2)
  | fuel + 1, G, D, _, _, env, n, facts, m,
      .call f hargs hk, hG, hF, hR, hD, hro, hOk => by
    dsimp only [drCheckAbs] at hOk; simp only [Bool.and_eq_true] at hOk
    refine ⟨dr_checkCallPre_sound hB hA hG hF hargs hOk.1 m, fun r m' hro' hga => ?_⟩
    obtain ⟨env', hG', hF', hR'⟩ := dr_callRes_sound hargs hG hF hR r hga
    exact dr_checkAbs_sound hB hA fuel (hk _ r) hG' hF' hR' hD hro' hOk.2
  | fuel + 1, _, _, _, _, _, _, _, _, .callTable _ _ _ _, _, _, _, _, _, hOk => Bool.noConfusion hOk
  | fuel + 1, _, _, _, _, _, _, _, _, .callInd _ _ _, _, _, _, _, _, _ => trivial
  | fuel + 1, _, _, _, _, _, _, _, _, .stackalloc _ _ _ _, _, _, _, _, _, hOk =>
    Bool.noConfusion hOk
  | fuel + 1, G, D, _, _, env, n, facts, m,
      .jnz hc ht he, hG, hF, hR, hD, hro, hOk => by
    dsimp only [drCheckAbs] at hOk; simp only [Bool.and_eq_true] at hOk
    have ⟨hBt, hBe⟩ := dr_branchFacts_sound hc hG hF
    exact dr_nb_jnz (fun hct => dr_checkAbs_sound hB hA fuel ht hG (hBt hct) hR hD hro hOk.1)
      (fun hcf => dr_checkAbs_sound hB hA fuel he hG (hBe hcf) hR hD hro hOk.2)
  | fuel + 1, _, D, _, _, _, _, _, m, .jump hj _, _, _, _, hD, hro, _ => by
    have hEq := hD _ hj; dsimp only at hEq; unfold wpNoBadStore; rw [hEq]; exact hro
  | fuel + 1, _, _, _, _, _, _, _, _, .ret _, _, _, _, _, _, _ => trivial
  | fuel + 1, _, _, _, _, _, _, _, _, .exit _ _, _, _, _, _, _, _ => trivial
  | fuel + 1, _, _, _, _, _, _, _, _, .hlt, _, _, _, _, _, _ => trivial
  | fuel + 1, G, D, _, _, env, n, facts, m,
      .group (sig := sig) hbs hk, hG, hF, hR, hD, hro, hOk => by
    dsimp only [drCheckAbs] at hOk; simp only [Bool.and_eq_true] at hOk
    have hD' := drDSubSem_zip hD sig
    exact ⟨drRoSubJs roMem sig,
      dr_checkBlocksAux_sound
        (fun hwf hG0 hF0 hR0 hD0 hro0 hOk0 =>
          dr_checkAbs_sound hB hA fuel hwf hG0 hF0 hR0 hD0 hro0 hOk0)
        (hbs (drUnitJs sig) (drRoSubJs roMem sig)) hG hF hR hD' hOk.1,
      dr_checkAbs_sound hB hA fuel (hk (drUnitJs sig) (drRoSubJs roMem sig)) hG hF hR hD' hro hOk.2⟩



private theorem dr_wpNoBadStore_of_checkAbs {as rs : List Ty} {f : Func as rs} (hwf : f.Wf)
    (roMem : Mem 64) (bases : List (BitVec 64 × Nat))
    (arrs : List (BitVec 64 × BitVec 64 × Nat))
    (roLoads : List (Nat × Nat × DrAbsVal)) (env : Nat → BitVec 64) (n : Nat)
    (absXs : Tup (fun _ => DrAbsVal) as) (xs : Tup Val as) (m : Mem 64)
    (hB : ∀ b ∈ bases, drNotInRo roMem b.1 b.2)
    (hA : ∀ a ∈ arrs, drNotInRo roMem a.1 (a.2.1.toNat * a.2.2))
    (hG : drCtxSem roMem bases arrs env n (Tup.zip absXs xs))
    (hR : drRoLoadsSem roMem bases arrs env n roLoads)
    (hro : ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b)
    (hOk : drCheckAbs (bases.map Prod.snd) (arrs.map (fun e => e.2.2)) roLoads 1024 [] n
      (f (fun _ => DrAbsVal) (fun _ => Unit) absXs) = true) :
    wpNoBadStore roMem (f Val Cont xs) m :=
  dr_checkAbs_sound hB hA 1024 (hwf (fun _ => DrAbsVal) Val (fun _ => Unit) Cont absXs xs)
    hG (fun _ h => absurd h List.not_mem_nil) hR (fun _ h => absurd h List.not_mem_nil) hro hOk

/-! ## 3. All `13` Decoder `wpNoBadStore` Proofs (Instant `t_kernel_rfl`!) -/

/-- No-bad-store proof for `lk_sf_cur_u8` avoiding `roMem`. -/
public theorem dr_nb_cur_u8 {roMem : Mem 64} {c : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32)
    (hro : ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b) :
    wpNoBadStore roMem (lk_sf_cur_u8.body Val Cont (c, ())) m :=
  dr_wpNoBadStore_of_checkAbs lk_sf_cur_u8_wf roMem [(c, 32)] [] [] (fun _ => 0#64) 0
    (.ptr 0 0, ()) (c, ()) m
    (by intro b hb; rcases List.mem_singleton.mp hb; exact hc)
    (fun _ h => nomatch h)
    (by intro p hp; rcases List.mem_singleton.mp hp
        exact ⟨trivial, by simp [drAbsValSem, drAbsValSem64]⟩)
    (fun _ h => nomatch h) hro (by t_kernel_rfl)

/-- No-bad-store proof for `lk_sf_cur_u32` avoiding `roMem`. -/
public theorem dr_nb_cur_u32 {roMem : Mem 64} {c : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32)
    (hro : ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b) :
    wpNoBadStore roMem (lk_sf_cur_u32.body Val Cont (c, ())) m :=
  dr_wpNoBadStore_of_checkAbs lk_sf_cur_u32_wf roMem [(c, 32)] [] [] (fun _ => 0#64) 0
    (.ptr 0 0, ()) (c, ()) m
    (by intro b hb; rcases List.mem_singleton.mp hb; exact hc)
    (fun _ h => nomatch h)
    (by intro p hp; rcases List.mem_singleton.mp hp
        exact ⟨trivial, by simp [drAbsValSem, drAbsValSem64]⟩)
    (fun _ h => nomatch h) hro (by t_kernel_rfl)

/-- No-bad-store proof for `lk_sf_cur_u64` avoiding `roMem`. -/
public theorem dr_nb_cur_u64 {roMem : Mem 64} {c : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32)
    (hro : ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b) :
    wpNoBadStore roMem (lk_sf_cur_u64.body Val Cont (c, ())) m :=
  dr_wpNoBadStore_of_checkAbs lk_sf_cur_u64_wf roMem [(c, 32)] [] [] (fun _ => 0#64) 0
    (.ptr 0 0, ()) (c, ()) m
    (by intro b hb; rcases List.mem_singleton.mp hb; exact hc)
    (fun _ h => nomatch h)
    (by intro p hp; rcases List.mem_singleton.mp hp
        exact ⟨trivial, by simp [drAbsValSem, drAbsValSem64]⟩)
    (fun _ h => nomatch h) hro (by t_kernel_rfl)

/-- No-bad-store proof for `lk_sf_dec_hints` avoiding `roMem`. -/
public theorem dr_nb_dec_hints {roMem : Mem 64} {rt c : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32)
    (hro : ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b) :
    wpNoBadStore roMem (lk_sf_dec_hints.body Val Cont (rt, c, ())) m :=
  dr_wpNoBadStore_of_checkAbs lk_sf_dec_hints_wf roMem [(c, 32)] [] [] (fun _ => 0#64) 0
    (.top, .ptr 0 0, ()) (rt, c, ()) m
    (by intro b hb; rcases List.mem_singleton.mp hb; exact hc)
    (fun _ h => nomatch h)
    (by intro p hp; simp only [Tup.zip, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨trivial, drAbsValSem_top _⟩
        · exact ⟨trivial, by simp [drAbsValSem, drAbsValSem64]⟩)
    (fun _ h => nomatch h) hro (by t_kernel_rfl)

/-- No-bad-store proof for `lk_sf_dec_idx_list` avoiding `roMem`. -/
public theorem dr_nb_dec_idx_list {roMem : Mem 64} {rt c tbl len : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32)
    (hro : ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b) :
    wpNoBadStore roMem (lk_sf_dec_idx_list.body Val Cont (rt, c, tbl, len, ())) m :=
  dr_wpNoBadStore_of_checkAbs lk_sf_dec_idx_list_wf roMem [(c, 32)] [] [] (fun _ => 0#64) 0
    (.top, .ptr 0 0, .top, .top, ()) (rt, c, tbl, len, ()) m
    (by intro b hb; rcases List.mem_singleton.mp hb; exact hc)
    (fun _ h => nomatch h)
    (by intro p hp; simp only [Tup.zip, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;>
          (first | exact ⟨trivial, drAbsValSem_top _⟩ |
            exact ⟨trivial, by simp [drAbsValSem, drAbsValSem64]⟩))
    (fun _ h => nomatch h) hro (by t_kernel_rfl)

/-- No-bad-store proof for `lk_sf_dec_expr_one` avoiding `roMem`. -/
public theorem dr_nb_dec_expr_one {roMem : Mem 64} {rt c tbl curI : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32)
    (hro : ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b) :
    wpNoBadStore roMem (lk_sf_dec_expr_one.body Val Cont (rt, c, tbl, curI, ())) m :=
  dr_wpNoBadStore_of_checkAbs lk_sf_dec_expr_one_wf roMem [(c, 32)] [] [] (fun _ => 0#64) 0
    (.top, .ptr 0 0, .top, .top, ()) (rt, c, tbl, curI, ()) m
    (by intro b hb; rcases List.mem_singleton.mp hb; exact hc)
    (fun _ h => nomatch h)
    (by intro p hp; simp only [Tup.zip, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;>
          (first | exact ⟨trivial, drAbsValSem_top _⟩ |
            exact ⟨trivial, by simp [drAbsValSem, drAbsValSem64]⟩))
    (fun _ h => nomatch h) hro (by t_kernel_rfl)

/-- No-bad-store proof for `lk_sf_dec_pin_one` avoiding `roMem`. -/
public theorem dr_nb_dec_pin_one {roMem : Mem 64} {rt c tbl out : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32) (ho : drNotInRo roMem out 32)
    (hro : ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b) :
    wpNoBadStore roMem (lk_sf_dec_pin_one.body Val Cont (rt, c, tbl, out, ())) m :=
  dr_wpNoBadStore_of_checkAbs lk_sf_dec_pin_one_wf roMem [(c, 32), (out, 32)] [] []
    (fun _ => 0#64) 0 (.top, .ptr 0 0, .top, .ptr 1 0, ()) (rt, c, tbl, out, ()) m
    (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl; exact hc; exact ho)
    (fun _ h => nomatch h)
    (by intro p hp; simp only [Tup.zip, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;>
          (first | exact ⟨trivial, drAbsValSem_top _⟩ |
            exact ⟨trivial, by simp [drAbsValSem, drAbsValSem64]⟩))
    (fun _ h => nomatch h) hro (by t_kernel_rfl)

/-- No-bad-store proof for `lk_sf_dec_string` avoiding `roMem`. -/
public theorem dr_nb_dec_string {roMem : Mem 64} {rt c : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32)
    (hro : ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b) :
    wpNoBadStore roMem (lk_sf_dec_string.body Val Cont (rt, c, ())) m :=
  dr_wpNoBadStore_of_checkAbs lk_sf_dec_string_wf roMem [(c, 32)] [] [] (fun _ => 0#64) 0
    (.top, .ptr 0 0, ()) (rt, c, ()) m
    (by intro b hb; rcases List.mem_singleton.mp hb; exact hc)
    (fun _ h => nomatch h)
    (by intro p hp; simp only [Tup.zip, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨trivial, drAbsValSem_top _⟩
        · exact ⟨trivial, by simp [drAbsValSem, drAbsValSem64]⟩)
    (fun _ h => nomatch h) hro (by t_kernel_rfl)

/-- No-bad-store proof for `lk_sf_dec_nat_limbs_expr` avoiding `roMem`. -/
public theorem dr_nb_dec_nat_limbs_expr {roMem : Mem 64} {rt c : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32)
    (hro : ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b) :
    wpNoBadStore roMem (lk_sf_dec_nat_limbs_expr.body Val Cont (rt, c, ())) m :=
  dr_wpNoBadStore_of_checkAbs lk_sf_dec_nat_limbs_expr_wf roMem [(c, 32)] [] [] (fun _ => 0#64) 0
    (.top, .ptr 0 0, ()) (rt, c, ()) m
    (by intro b hb; rcases List.mem_singleton.mp hb; exact hc)
    (fun _ h => nomatch h)
    (by intro p hp; simp only [Tup.zip, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨trivial, drAbsValSem_top _⟩
        · exact ⟨trivial, by simp [drAbsValSem, drAbsValSem64]⟩)
    (fun _ h => nomatch h) hro (by t_kernel_rfl)

/-- No-bad-store proof for `lk_sf_dec_names` avoiding `roMem`. -/
public theorem dr_nb_dec_names {roMem : Mem 64} {rt c names numNames : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32) (hn : drNotInRo roMem names (numNames.toNat * 8))
    (hro : ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b) :
    wpNoBadStore roMem (lk_sf_dec_names.body Val Cont (rt, c, names, numNames, ())) m :=
  dr_wpNoBadStore_of_checkAbs lk_sf_dec_names_wf roMem [(c, 32)] [(names, numNames, 8)] []
    (fun _ => 0#64) 0 (.top, .ptr 0 0, .arrPtr 0, .arrLen 0, ()) (rt, c, names, numNames, ()) m
    (by intro b hb; rcases List.mem_singleton.mp hb; exact hc)
    (by intro a ha; rcases List.mem_singleton.mp ha; exact hn)
    (by intro p hp; simp only [Tup.zip, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;>
          (first | exact ⟨trivial, drAbsValSem_top _⟩ |
            exact ⟨trivial, by simp [drAbsValSem, drAbsValSem64]⟩))
    (fun _ h => nomatch h) hro (by t_kernel_rfl)

/-- No-bad-store proof for `lk_sf_dec_levels` avoiding `roMem`. -/
public theorem dr_nb_dec_levels {roMem : Mem 64} {rt c tbl lp nl : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32) (htbl : drNotInRo roMem tbl 0)
    (hlv : drNotInRo roMem lp (nl.toNat * 8))
    (hLvL : loadVal roMem i64 (tbl + 16#64) = some lp)
    (hNlL : loadVal roMem i64 (tbl + 24#64) = some nl)
    (hro : ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b) :
    wpNoBadStore roMem (lk_sf_dec_levels.body Val Cont (rt, c, tbl, ())) m :=
  dr_wpNoBadStore_of_checkAbs lk_sf_dec_levels_wf roMem [(c, 32), (tbl, 0)] [(lp, nl, 8)]
    [(1, 16, .arrPtr 0), (1, 24, .arrLen 0)] (fun _ => 0#64) 0
    (.top, .ptr 0 0, .ptr 1 0, ()) (rt, c, tbl, ()) m
    (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl; exact hc; exact htbl)
    (by intro a ha; rcases List.mem_singleton.mp ha; exact hlv)
    (by intro p hp; simp only [Tup.zip, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;>
          (first | exact ⟨trivial, drAbsValSem_top _⟩ |
            exact ⟨trivial, by simp [drAbsValSem, drAbsValSem64]⟩))
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨trivial, lp, hLvL, rfl⟩
        · exact ⟨trivial, nl, hNlL, rfl⟩) hro (by t_kernel_rfl)

/-- No-bad-store proof for `lk_sf_dec_exprs` avoiding `roMem`. -/
public theorem dr_nb_dec_exprs {roMem : Mem 64} {rt c tbl ep ne : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32) (htbl : drNotInRo roMem tbl 0)
    (hex : drNotInRo roMem ep (ne.toNat * 8))
    (hEpL : loadVal roMem i64 (tbl + 32#64) = some ep)
    (hNeL : loadVal roMem i64 (tbl + 40#64) = some ne)
    (hro : ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b) :
    wpNoBadStore roMem (lk_sf_dec_exprs.body Val Cont (rt, c, tbl, ())) m :=
  dr_wpNoBadStore_of_checkAbs lk_sf_dec_exprs_wf roMem [(c, 32), (tbl, 0)] [(ep, ne, 8)]
    [(1, 32, .arrPtr 0), (1, 40, .arrLen 0)] (fun _ => 0#64) 0
    (.top, .ptr 0 0, .ptr 1 0, ()) (rt, c, tbl, ()) m
    (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl; exact hc; exact htbl)
    (by intro a ha; rcases List.mem_singleton.mp ha; exact hex)
    (by intro p hp; simp only [Tup.zip, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;>
          (first | exact ⟨trivial, drAbsValSem_top _⟩ |
            exact ⟨trivial, by simp [drAbsValSem, drAbsValSem64]⟩))
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨trivial, ep, hEpL, rfl⟩
        · exact ⟨trivial, ne, hNeL, rfl⟩) hro (by t_kernel_rfl)

/-- No-bad-store proof for `lk_sf_dec_mode_v_spec` avoiding `roMem`. -/
public theorem dr_nb_dec_mode_v_spec {roMem : Mem 64}
    {rt c tbl mv numPins np nn ep ne : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32) (htbl : drNotInRo roMem tbl 0) (hmv : drNotInRo roMem mv 72)
    (hnm : drNotInRo roMem np (nn.toNat * 8)) (hex : drNotInRo roMem ep (ne.toNat * 8))
    (hNpL : loadVal roMem i64 tbl = some np)
    (hNnL : loadVal roMem i64 (tbl + 8#64) = some nn)
    (hEpL : loadVal roMem i64 (tbl + 32#64) = some ep)
    (hNeL : loadVal roMem i64 (tbl + 40#64) = some ne)
    (hro : ∀ (k : BitVec 64) (b : UInt8), roMem[k]? = some b → m[k]? = some b) :
    wpNoBadStore roMem (lk_sf_dec_mode_v_spec.body Val Cont (rt, c, tbl, mv, numPins, ())) m :=
  dr_wpNoBadStore_of_checkAbs lk_sf_dec_mode_v_spec_wf roMem [(c, 32), (tbl, 0), (mv, 72)]
    [(np, nn, 8), (ep, ne, 8)]
    [(1, 0, .arrPtr 0), (1, 8, .arrLen 0), (1, 32, .arrPtr 1), (1, 40, .arrLen 1)]
    (fun _ => numPins) 1 (.top, .ptr 0 0, .ptr 1 0, .ptr 2 0, .var 0, ())
    (rt, c, tbl, mv, numPins, ()) m
    (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl; exact hc; exact htbl; exact hmv)
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl; exact hnm; exact hex)
    (by intro p hp; simp only [Tup.zip, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;>
          (first | exact ⟨trivial, drAbsValSem_top _⟩ |
            exact ⟨trivial, by simp [drAbsValSem, drAbsValSem64]⟩ |
            exact ⟨Nat.zero_lt_one, by simp [drAbsValSem, drAbsValSem64]⟩))
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact ⟨trivial, np, by simpa using hNpL, rfl⟩
        · exact ⟨trivial, nn, hNnL, rfl⟩
        · exact ⟨trivial, ep, hEpL, rfl⟩
        · exact ⟨trivial, ne, hNeL, rfl⟩) hro (by t_kernel_rfl)


#assert_std3 drTopLiveNames
#assert_std3 dr_sublist_rtLive_of_rtCore
#assert_std3 dr_nb_cur_u8
#assert_std3 dr_nb_cur_u32
#assert_std3 dr_nb_cur_u64
#assert_std3 dr_nb_dec_hints
#assert_std3 dr_nb_dec_idx_list
#assert_std3 dr_nb_dec_expr_one
#assert_std3 dr_nb_dec_pin_one
#assert_std3 dr_nb_dec_string
#assert_std3 dr_nb_dec_nat_limbs_expr
#assert_std3 dr_nb_dec_names
#assert_std3 dr_nb_dec_levels
#assert_std3 dr_nb_dec_exprs
#assert_std3 dr_nb_dec_mode_v_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoAbs
