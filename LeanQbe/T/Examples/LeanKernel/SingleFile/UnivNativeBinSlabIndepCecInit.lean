/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCheck
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecPlan
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecNoUb
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
public import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# CEC v2 Init-Phase Lock-Step & `cec_check_bytes` Forward Stepping
(`SingleFile/UnivNativeBinSlabIndepCecInit`)

Strictly arch-free (`0` X64 / Amd64 / Arm64 / AArch64 imports, `<= std3`, `#assert_std3`,
`0` `sorry`, `0` `maxHeartbeats`):
1. **Init-Phase Lock-Step (`zs_cecParseProblem_lockstep`):** 8-entry `zsCecInitOnlySigs` +
   `t_kernel_rfl` check + semantic `cec_next_u32` callee on `zsCecInitCfg wh` (`4` regions).
2. **Zero-Slack `cec_check_bytes` Forward Stepping (`zs_cecCheckBytes_lt240`,
   `zs_cecCheckBytes_badHints`, `zs_cecCheckBytes_of_chain`):** straight-line decomposition of
   `cec_check_bytes` + `cec_init_ctx` on `cecLinkedMod`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepCecInit leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecInit

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Src.Header
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCheckBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecPlan

/-! ## 1. Init-Phase `ZSFnLockstepGoodAny` for `cec_parse_problem` -/

@[expose] public def zsCecFnParseProb : Fn :=
  ⟨"cec_parse_problem", [i64], [.bool], cec_parse_problem_body⟩

@[expose] public def zsCecFnInitKitten : Fn :=
  ⟨"cec_init_kitten", [i64], [.bool], cec_init_kitten_body⟩

@[expose] public def zsCecFnRunCtx : Fn :=
  ⟨"cec_run_ctx", [i64], [i64], cec_run_ctx_body⟩

private def fnRd32 : Fn := ⟨"cec_rd32", [i64], [i32], cec_rd32_body⟩
private def fnRd32At : Fn := ⟨"cec_rd32_at", [i64, i64], [.bool, i32], cec_rd32_at_body⟩
private def fnNextU32 : Fn := ⟨"cec_next_u32", [i64], [.bool, i32], cec_next_u32_body⟩
private def fnInitCtx : Fn :=
  ⟨"cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64], cec_init_ctx_body⟩

@[expose] public def zsCecInitOnlySigs : ZSSigTable :=
  let sc := ZSRKind.scal .any
  let p0 := ZSRKind.ptr 0 (.bnd 0)
  let cx := ZSRKind.hdr 2 0 0 0
  [ ("cec_rd32", ⟨[.ptr 0 .unbnd], [sc]⟩)
  , ("cec_rd32_at", ⟨[p0, p0], [sc, sc]⟩)
  , ("cec_next_u32", ⟨[cx], [sc, sc]⟩)
  , ("cec_compute_layout", ⟨[cx], [sc]⟩)
  , ("cec_init_tables", ⟨[cx], []⟩)
  , ("cec_parse_gates", ⟨[cx], [sc]⟩)
  , ("cec_parse_outs", ⟨[cx], [sc]⟩)
  , ("cec_parse_problem", ⟨[cx], [sc]⟩) ]

@[expose] public def zsCecInitLayer0Sigs : ZSSigTable :=
  let sc := ZSRKind.scal .any
  let p0 := ZSRKind.ptr 0 (.bnd 0)
  [ ("cec_rd32", ⟨[.ptr 0 .unbnd], [sc]⟩)
  , ("cec_rd32_at", ⟨[p0, p0], [sc, sc]⟩) ]

private theorem zs_cecInit_onlySigs_checked (wh : Bool) :
    zsFnsRelocChecked (zsCecInitCfg wh) zsCecInitOnlySigs zsCecHints zsCecInitCheckedFns = true :=
      by
  cases wh <;> t_kernel_rfl

private theorem zs_cecInit_layer0_checked (wh : Bool) :
    zsFnsRelocChecked (zsCecInitCfg wh) zsCecInitLayer0Sigs zsCecHints [fnRd32, fnRd32At] = true :=
      by
  cases wh <;> t_kernel_rfl

private theorem zs_init_runEnv_elim {M : Module} {nm : Sym} {as bs : List Ty} {body : Func as bs}
    (hlook : lookupFn M nm as bs = some body)
    {xs : Tup Val as} {m : Mem 64} {P : Post bs} {X : XPost}
    (h : runEnv M nm as bs xs m P X)
    (hX : ∀ s as' vs m', X s as' vs m' → False) :
    ∃ f r m', interpFn M f ⟨nm, as, bs, body⟩ xs m = .ok r m' ∧ P r m' := by
  rcases h with ⟨body', f, res, hlk, hrun, hne, hok⟩
  rw [hlook] at hlk; cases hlk
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim (hX _ _ _ _ hok)
  | ok r m' => exact ⟨f, r, m', hrun, hok⟩

private theorem zs_init_mem_hdr0 : fnRd32 ∈ cec_hdr_fns := List.mem_cons_self
private theorem zs_init_mem_hdr1 : fnRd32At ∈ cec_hdr_fns :=
  List.mem_cons_of_mem _ List.mem_cons_self
private theorem zs_init_mem_hdr2 : fnNextU32 ∈ cec_hdr_fns :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
private theorem zs_init_mem_drv4 : zsCecFnParseProb ∈ cec_driver_fns :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))
private theorem zs_init_mem_drv9 : fnInitCtx ∈ cec_driver_fns :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))))))))
private theorem zs_init_mem_drv10 : zsCecFnRunCtx ∈ cec_driver_fns :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
private theorem zs_init_mem_cone3 : zsCecFnInitKitten ∈ cec_cone_fns :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem zs_init_lookup_rd32 :
    lookupFn cecLinkedMod "cec_rd32" [i64] [i32] = some cec_rd32_body :=
  zs_cecLinked_lookupFn_eq (List.mem_append_right _ (zs_mem_cecCore_hdr zs_init_mem_hdr0)) rfl

private theorem zs_init_lookup_rd32At :
    lookupFn cecLinkedMod "cec_rd32_at" [i64, i64] [.bool, i32] = some cec_rd32_at_body :=
  zs_cecLinked_lookupFn_eq (List.mem_append_right _ (zs_mem_cecCore_hdr zs_init_mem_hdr1)) rfl

private theorem zs_init_lookup_parseProb :
    lookupFn cecLinkedMod "cec_parse_problem" [i64] [.bool] = some cec_parse_problem_body :=
  zs_cecLinked_lookupFn_eq (List.mem_append_right _ (zs_mem_cecCore_drv zs_init_mem_drv4)) rfl

private theorem zs_init_lookup_initKitten :
    lookupFn cecLinkedMod "cec_init_kitten" [i64] [.bool] = some cec_init_kitten_body :=
  zs_cecLinked_lookupFn_eq (List.mem_append_right _ (zs_mem_cecCore_cone zs_init_mem_cone3)) rfl

private theorem zs_init_lookup_initCtx :
    lookupFn cecLinkedMod "cec_init_ctx" [i64, i64, i64, i64, i64, i64] [i64] =
      some cec_init_ctx_body :=
  zs_cecLinked_lookupFn_eq (List.mem_append_right _ (zs_mem_cecCore_drv zs_init_mem_drv9)) rfl

private theorem zs_init_lookup_runCtx :
    lookupFn cecLinkedMod "cec_run_ctx" [i64] [i64] = some cec_run_ctx_body :=
  zs_cecLinked_lookupFn_eq (List.mem_append_right _ (zs_mem_cecCore_drv zs_init_mem_drv10)) rfl

private theorem zs_init_name_in_cecLinked_eq {fn : Fn} (hmem : fn ∈ cecLinkedMod.fns)
    {nm : Sym} (hnm : fn.name = nm) {fn0 : Fn} (hmem0 : fn0 ∈ cecLinkedMod.fns)
    (hnm0 : fn0.name = nm) : fn = fn0 := by
  have hnd : (cecLinkedMod.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp zs_cecLinked_namesNodup).1
  have haux : ∀ (l : List Fn), (l.map Fn.name).Nodup →
      ∀ a ∈ l, ∀ b ∈ l, a.name = b.name → a = b := by
    intro l; induction l with
    | nil => intro _ _ ha; cases ha
    | cons x xs ih =>
      intro hnd' a ha b hb heq
      rw [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact False.elim (hnd'.1 (heq ▸ List.mem_map_of_mem hb'))
      · exact False.elim (hnd'.1 (heq.symm ▸ List.mem_map_of_mem ha'))
      · exact ih hnd'.2 a ha' b hb' heq
  exact haux cecLinkedMod.fns hnd fn hmem fn0 hmem0 (hnm.trans hnm0.symm)

private theorem zs_cecInit_layer0_calleeSpec (wh : Bool) :
    ZSCalleeSpecAny (zsCecInitCfg wh) (zsSigTableLookup zsCecInitLayer0Sigs) cecLinkedMod := by
  intro f as bs body sig hlook hsig
  obtain ⟨fn, hmem, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlook
  have hne : (zsSigTableLookup zsCecInitLayer0Sigs fn.name).isEmpty = false := by
    cases hl : zsSigTableLookup zsCecInitLayer0Sigs fn.name with
    | nil => rw [hl] at hsig; cases hsig
    | cons _ _ => rfl
  have hor : fn.name = "cec_rd32" ∨ fn.name = "cec_rd32_at" := by
    unfold zsSigTableLookup zsCecInitLayer0Sigs at hne
    by_cases h1 : "cec_rd32" = fn.name
    · exact Or.inl h1.symm
    · by_cases h2 : "cec_rd32_at" = fn.name
      · exact Or.inr h2.symm
      · exfalso; simp [h1, h2] at hne
  have hmem0 : fn ∈ [fnRd32, fnRd32At] := by
    rcases hor with h1 | h2
    · have := zs_init_name_in_cecLinked_eq hmem h1
        (List.mem_append_right _ (zs_mem_cecCore_hdr zs_init_mem_hdr0)) rfl
      subst this; exact List.mem_cons_self
    · have := zs_init_name_in_cecLinked_eq hmem h2
        (List.mem_append_right _ (zs_mem_cecCore_hdr zs_init_mem_hdr1)) rfl
      subst this; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hchk := List.all_eq_true.mp
    (List.all_eq_true.mp (zs_cecInit_layer0_checked wh) fn hmem0) sig hsig
  dsimp only [zsFnRelocCheck, zsFuncRelocCheck] at hchk
  exact Or.inl ⟨zsCecHints fn.name, hchk⟩

private theorem zs_cecInit_rd32At_lockstep (wh : Bool) :
    ZSFnLockstepGoodAny (zsCecInitCfg wh) cecLinkedMod fnRd32At
      ⟨[.ptr 0 (.bnd 0), .ptr 0 (.bnd 0)], [zsCecScal, zsCecScal]⟩ := by
  have hsig : (⟨[.ptr 0 (.bnd 0), .ptr 0 (.bnd 0)], [zsCecScal, zsCecScal]⟩ : ZSSig) ∈
      zsSigTableLookup zsCecInitLayer0Sigs fnRd32At.name := by decide
  exact zsFnRelocCheck_anyFuel (zs_cecInit_layer0_calleeSpec wh)
    (List.all_eq_true.mp (List.all_eq_true.mp (zs_cecInit_layer0_checked wh) fnRd32At
      (List.mem_cons_of_mem _ List.mem_cons_self)) _ hsig)

private theorem zs_init_rd32At_true_le {fuel : Nat} {pos endp : BitVec 64} {m m' : Mem 64}
    {v : BitVec 32}
    (h : interpFn cecLinkedMod fuel fnRd32At (pos, endp, ()) m = .ok (true, v, ()) m') :
    pos.toNat ≤ endp.toNat ∧ 4 ≤ endp.toNat - pos.toNat := by
  have hwf : fnRd32At.body.Wf := LeanQbe.T.Examples.Cec.Src.Header.fns_wf fnRd32At zs_init_mem_hdr1
  have hwp := zs_interpFn_to_wp_runEnv hwf (by t_kernel_rfl) h
  simp only [Func.wp, fnRd32At, cec_rd32_at_body, wp_let_cmp_eq, wp_let_sub_eq, wp_jnz, wp_ret,
    vals_nil, vals_cons, Arg.val_var, Arg.val_imm, liftCmp, lift2, cast_eq, CmpOp.evalBits] at hwp
  have hle : pos.toNat ≤ endp.toNat := by
    by_cases hc : endp.toNat < pos.toNat
    · exfalso
      have ht : endp.ult pos = true := by simp only [BitVec.ult, decide_eq_true_eq]; exact hc
      rcases hwp.1 ht with ⟨heq, _⟩; cases heq
    · omega
  have hge4 : 4 ≤ endp.toNat - pos.toNat := by
    have hf : endp.ult pos = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; omega
    by_cases hc : (endp - pos).toNat < 4
    · exfalso
      have ht : (endp - pos).ult 4#64 = true := by
        simp only [BitVec.ult, decide_eq_true_eq, show (4#64 : BitVec 64).toNat = 4 from rfl]
        exact hc
      rcases (hwp.2 hf).1 ht with ⟨heq, _⟩; cases heq
    · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)] at hc; omega
  exact ⟨hle, hge4⟩

private theorem zs_init_rd32At_mem_eq {fuel : Nat} {pos endp : BitVec 64} {m m' : Mem 64}
    {v : BitVec 32}
    (h : interpFn cecLinkedMod fuel fnRd32At (pos, endp, ()) m = .ok (true, v, ()) m') :
    m' = m := by
  have hrd_le := zs_init_rd32At_true_le h
  have hwf : fnRd32At.body.Wf := LeanQbe.T.Examples.Cec.Src.Header.fns_wf fnRd32At zs_init_mem_hdr1
  have hwp := zs_interpFn_to_wp_runEnv hwf (by t_kernel_rfl) h
  simp only [Func.wp, fnRd32At, cec_rd32_at_body, wp_let_cmp_eq, wp_let_sub_eq, wp_jnz, wp_ret,
    vals_nil, vals_cons, Arg.val_var, Arg.val_imm, liftCmp, lift2, cast_eq, CmpOp.evalBits] at hwp
  have h1 : endp.ult pos = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; omega
  have h2 : (endp - pos).ult 4#64 = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, show (4#64 : BitVec 64).toNat = 4 from rfl]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hrd_le.1)]; omega
  obtain ⟨P_rd, X_rd, hcall_rd, hP_rd, hX_rd⟩ := (hwp.2 h1).2 h2
  obtain ⟨f_rd, r_rd, m_rd, hrun_rd, hPrd⟩ := zs_init_runEnv_elim zs_init_lookup_rd32 hcall_rd hX_rd
  have hcont_rd := hP_rd r_rd m_rd hPrd
  have hwf0 : fnRd32.body.Wf := LeanQbe.T.Examples.Cec.Src.Header.fns_wf fnRd32 zs_init_mem_hdr0
  have hwp0 := zs_interpFn_to_wp_runEnv hwf0 (by t_kernel_rfl) hrun_rd
  dsimp only [Func.wp, fnRd32, cec_rd32_body, wp_let, Op.wp, OpCode.wp, wp_load, wp_ret,
    vals, Arg.val] at hwp0
  rcases hwp0 with ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  exact hcont_rd.2.symm

private theorem zs_init_loadInt_of_loadVal {m : Mem 64} {a v : BitVec 64}
    (h : loadVal m i64 a = some v) : ∃ i : Int, m.loadInt a 8 = some i := by
  unfold loadVal at h; dsimp only [Ty.bytes, Ty.size] at h
  cases hi : m.loadInt a 8 with
  | none => rw [hi] at h; cases h
  | some i => exact ⟨i, rfl⟩

private theorem zs_init_cx_eq_base2 {wh : Bool} {ρ₁ ρ₂ : Placement} {cx₁ cx₂ : BitVec 64}
    (h : ZSValRel (zsCecInitCfg wh) ρ₁ ρ₂ zsCecCxPtr i64 cx₁ cx₂) :
    cx₁ = ρ₁.base 2 ∧ cx₂ = ρ₂.base 2 := by
  rcases h with ⟨_, o, hlo, hhi, _, _, h1, h2⟩
  have ho : o = 0 := by omega
  subst ho
  exact ⟨by simpa using h1, by simpa using h2⟩

private theorem zs_cecInit_nextU32_lockstep (wh : Bool) :
    ZSFnLockstepGoodAny (zsCecInitCfg wh) cecLinkedMod fnNextU32
      ⟨[zsCecCxPtr], [zsCecScal, zsCecScal]⟩ := by
  intro ρ₁ ρ₂ hg fuel₁ ⟨cx₁, ⟨⟩⟩ ⟨cx₂, ⟨⟩⟩ m₁ m₂ ⟨ok₁, v₁, ⟨⟩⟩ m₁' ⟨hcx, _⟩ hm h1 hne2
  obtain ⟨rfl, rfl⟩ := zs_init_cx_eq_base2 hcx
  have hvp := hg.toValidPair
  have hwf : fnNextU32.body.Wf :=
    LeanQbe.T.Examples.Cec.Src.Header.fns_wf fnNextU32 zs_init_mem_hdr2
  have hwp1 := zs_interpFn_to_wp_runEnv hwf (by t_kernel_rfl) h1
  simp only [Func.wp, fnNextU32, cec_next_u32_body, wp_let_add_eq, wp_load, Arg.val_var,
    Arg.val_imm, lift2] at hwp1
  obtain ⟨pos₁, hlp1, end₁, hle1, P_c, X_c, hcall1, hP_c, hX_c⟩ := hwp1
  have hchk24 : zsCheckLoadAddrHdr (zsCecInitCfg wh) i64 (.hdr 2 24 24 0) =
      some (.ptr 0 (.bnd 0)) := by cases wh <;> t_kernel_rfl
  have hchk32 : zsCheckLoadAddrHdr (zsCecInitCfg wh) i64 (.hdr 2 32 32 0) =
      some (.ptr 0 (.bnd 0)) := by cases wh <;> t_kernel_rfl
  have hchk_st24 : zsCheckStoreAddrHdr (zsCecInitCfg wh) i64 (.ptr 0 (.bnd 0))
      (.hdr 2 24 24 0) = true := by cases wh <;> t_kernel_rfl
  have h2lt : 2 < (zsCecInitCfg wh).numRegions := by cases wh <;> decide
  have hsz2 : 240 ≤ ρ₁.size 2 := hvp.valid₁.structSize 2 h2lt (zsCecInitCtxDesc wh) rfl
  have ha24 : ZSValRel (zsCecInitCfg wh) ρ₁ ρ₂ (.hdr 2 24 24 0) i64
      (ρ₁.base 2 + 24#64) (ρ₂.base 2 + 24#64) :=
    ⟨h2lt, 24, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩
  have ha32 : ZSValRel (zsCecInitCfg wh) ρ₁ ρ₂ (.hdr 2 32 32 0) i64
      (ρ₁.base 2 + 32#64) (ρ₂.base 2 + 32#64) :=
    ⟨h2lt, 32, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩
  obtain ⟨pos₂, hlp2⟩ := zs_loadVal_hdr_isSome hvp hm hchk24 ha24 hlp1
  have hpos_rel := zs_load_reloc_hdr_sound hvp hm hchk24 ha24 hlp1 hlp2
  obtain ⟨end₂, hle2⟩ := zs_loadVal_hdr_isSome hvp hm hchk32 ha32 hle1
  have hend_rel := zs_load_reloc_hdr_sound hvp hm hchk32 ha32 hle1 hle2
  obtain ⟨fc1, ⟨ok_c, v_c, ⟨⟩⟩, m_c1, hrun_c1, hPc1⟩ :=
    zs_init_runEnv_elim zs_init_lookup_rd32At hcall1 hX_c
  dsimp only [vals, Arg.val] at hrun_c1
  have hcont1 := hP_c (ok_c, v_c, ()) m_c1 hPc1
  simp only [wp_jnz, wp_ret, wp_let_add_eq, wp_load, wp_store, vals_nil, vals_cons,
    Arg.val_var, Arg.val_imm, lift2] at hcont1
  have hwp2 : Func.wp (zsMayUbEnv cecLinkedMod) fnNextU32.body (ρ₂.base 2, ()) m₂
      (fun r₂ m₂' =>
        ZSTupValRel (zsCecInitCfg wh) ρ₁ ρ₂ [zsCecScal, zsCecScal] [.bool, i32] (ok₁, v₁, ()) r₂ ∧
        ZSMemRel (zsCecInitCfg wh) ρ₁ ρ₂ m₁' m₂') (fun _ _ _ _ => False) := by
    simp only [Func.wp, fnNextU32, cec_next_u32_body, wp_let_add_eq, wp_load, Arg.val_var,
      Arg.val_imm, lift2]
    refine ⟨pos₂, hlp2, end₂, hle2,
      fun r_c2 m_c2 => r_c2 = (ok_c, v_c, ()) ∧ ZSMemRel (zsCecInitCfg wh) ρ₁ ρ₂ m_c1 m_c2,
      fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => h⟩
    · refine ⟨fnRd32At.body, zs_init_lookup_rd32At, fun hne_sub => ?_⟩
      dsimp only [vals, Arg.val] at hne_sub ⊢
      obtain ⟨fc2, ⟨ok_c2, v_c2, ⟨⟩⟩, m_c2, hr2, ⟨⟨rfl, _⟩, ⟨rfl, _⟩, _⟩, hm_c⟩ :=
        zs_cecInit_rd32At_lockstep wh ρ₁ ρ₂ hg fc1 (pos₁, end₁, ()) (pos₂, end₂, ())
          m₁ m₂ (ok_c, v_c, ()) m_c1 ⟨hpos_rel, hend_rel, trivial⟩ hm hrun_c1 hne_sub
      exact ⟨fc2, (ok_c, v_c, ()), m_c2, hr2, rfl, hm_c⟩
    · rintro ⟨ok_c', v_c', ⟨⟩⟩ m_c2 ⟨heq_c, hm_c⟩; cases heq_c
      simp only [wp_jnz, wp_ret, wp_let_add_eq, wp_load, wp_store, vals_nil, vals_cons,
        Arg.val_var, Arg.val_imm, lift2]
      cases ok_c with
      | false =>
        rcases hcont1.2 rfl with ⟨heq_r, rfl⟩; cases heq_r
        exact ⟨fun h => (by cases h), fun _ => ⟨⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩, trivial⟩, hm_c⟩⟩
      | true =>
        obtain ⟨pos₁', hlp1', ⟨i1, hi1⟩, heq_r, rfl⟩ := hcont1.1 rfl; cases heq_r
        obtain ⟨pos₂', hlp2'⟩ := zs_loadVal_hdr_isSome hvp hm_c hchk24 ha24 hlp1'
        have hpos'_rel := zs_load_reloc_hdr_sound hvp hm_c hchk24 ha24 hlp1' hlp2'
        obtain ⟨i2, hi2⟩ := zs_init_loadInt_of_loadVal hlp2'
        have hrd_le := zs_init_rd32At_true_le hrun_c1
        have hmc1_eq : m_c1 = m₁ := zs_init_rd32At_mem_eq hrun_c1
        subst hmc1_eq
        have hpeq : pos₁' = pos₁ := Option.some.inj (hlp1'.symm.trans hlp1)
        subst hpeq
        have hpeq2 : pos₂' = pos₂ := by
          obtain ⟨_, o1, _, _, hp1, hp2⟩ := hpos_rel
          obtain ⟨_, o1', _, _, hp1', hp2'⟩ := hpos'_rel
          have ho := hvp.valid₁.add_ofNat_inj (by cases wh <;> decide)
            (by omega) (by omega) (hp1.symm.trans hp1')
          subst ho; exact hp2'.trans hp2.symm
        subst hpeq2
        rcases hpos_rel with ⟨hr0, op, _, hop_le, rfl, rfl⟩
        rcases hend_rel with ⟨_, oe, _, hoe_le, rfl, rfl⟩
        have hp_tn : (ρ₁.base 0 + BitVec.ofNat 64 op).toNat = (ρ₁.base 0).toNat + op :=
          hvp.valid₁.add_ofNat_toNat hr0 hop_le
        have he_tn : (ρ₁.base 0 + BitVec.ofNat 64 oe).toNat = (ρ₁.base 0).toNat + oe :=
          hvp.valid₁.add_ofNat_toNat hr0 hoe_le
        rw [hp_tn, he_tn] at hrd_le
        have hv_rel : ZSValRel (zsCecInitCfg wh) ρ₁ ρ₂ (.ptr 0 (.bnd 0)) i64
            (ρ₁.base 0 + BitVec.ofNat 64 op + 4#64) (ρ₂.base 0 + BitVec.ofNat 64 op + 4#64) :=
          ⟨hr0, op + 4, Nat.zero_le _, by omega,
            by rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
              ← BitVec.ofNat_add],
            by rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
              ← BitVec.ofNat_add]⟩
        have hm' := zs_store_reloc_hdr_sound hvp hm_c hchk_st24 hv_rel ha24 hi1 hi2
        exact ⟨fun _ => ⟨_, hlp2', ⟨i2, hi2⟩,
          ⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩, trivial⟩, hm'⟩, fun h => (by cases h)⟩
  exact zs_wp_mayUb_to_interpFn hwf (by t_kernel_rfl) hwp2 hne2

private theorem zs_cecInit_only_known {fn : Fn} (hmem : fn ∈ cecLinkedMod.fns)
    (hne : (zsSigTableLookup zsCecInitOnlySigs fn.name).isEmpty = false) :
    fn ∈ zsCecInitCheckedFns ∨ fn = fnNextU32 := by
  have hor : fn.name ∈ ["cec_rd32", "cec_rd32_at", "cec_next_u32", "cec_compute_layout",
      "cec_init_tables", "cec_parse_gates", "cec_parse_outs", "cec_parse_problem"] := by
    unfold zsSigTableLookup zsCecInitOnlySigs at hne
    by_cases h1 : "cec_rd32" = fn.name; · simp [← h1]
    by_cases h2 : "cec_rd32_at" = fn.name; · simp [← h2]
    by_cases h3 : "cec_next_u32" = fn.name; · simp [← h3]
    by_cases h4 : "cec_compute_layout" = fn.name; · simp [← h4]
    by_cases h5 : "cec_init_tables" = fn.name; · simp [← h5]
    by_cases h6 : "cec_parse_gates" = fn.name; · simp [← h6]
    by_cases h7 : "cec_parse_outs" = fn.name; · simp [← h7]
    by_cases h8 : "cec_parse_problem" = fn.name; · simp [← h8]
    exfalso; simp [h1, h2, h3, h4, h5, h6, h7, h8] at hne
  by_cases hnu : fn.name = "cec_next_u32"
  · exact Or.inr (zs_init_name_in_cecLinked_eq hmem hnu
      (List.mem_append_right _ (zs_mem_cecCore_hdr zs_init_mem_hdr2)) rfl)
  · left
    have hcore : fn ∈ cecCoreFns := by
      have hnd : (((cecKbCoreModOf kissatModule).fns ++ cecCoreFns).map Fn.name).Nodup :=
        (List.nodup_append.mp zs_cecLinked_namesNodup).1
      rcases List.mem_append.mp hmem with hkb | hc
      · exfalso
        have hin : fn.name ∈ cecCoreFns.map Fn.name := by
          have hall : ∀ s ∈ ["cec_rd32", "cec_rd32_at", "cec_next_u32", "cec_compute_layout",
              "cec_init_tables", "cec_parse_gates", "cec_parse_outs", "cec_parse_problem"],
              s ∈ cecCoreFns.map Fn.name := by decide
          exact hall fn.name hor
        rw [List.map_append, List.nodup_append] at hnd
        exact hnd.2.2 fn.name (List.mem_map_of_mem hkb) fn.name hin rfl
      · exact hc
    unfold zsCecInitCheckedFns; rw [List.mem_filter]
    refine ⟨hcore, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hor
    rcases hor with h | h | h | h | h | h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · exact False.elim (hnu h)
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide

private theorem zs_cecInit_calleeSpec (wh : Bool) :
    ZSCalleeSpecAny (zsCecInitCfg wh) (zsSigTableLookup zsCecInitOnlySigs) cecLinkedMod := by
  intro f as bs body sig hlook hsig
  obtain ⟨fn, hmem, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlook
  have hne : (zsSigTableLookup zsCecInitOnlySigs fn.name).isEmpty = false := by
    cases hl : zsSigTableLookup zsCecInitOnlySigs fn.name with
    | nil => rw [hl] at hsig; cases hsig
    | cons _ _ => rfl
  rcases zs_cecInit_only_known hmem hne with hchkMem | rfl
  · have hchk := List.all_eq_true.mp
      (List.all_eq_true.mp (zs_cecInit_onlySigs_checked wh) fn hchkMem) sig hsig
    dsimp only [zsFnRelocCheck, zsFuncRelocCheck] at hchk
    exact Or.inl ⟨zsCecHints fn.name, hchk⟩
  · have hse : sig = ⟨[zsCecCxPtr], [zsCecScal, zsCecScal]⟩ := by
      change sig ∈ [⟨[zsCecCxPtr], [zsCecScal, zsCecScal]⟩] at hsig; simpa using hsig
    subst hse; exact Or.inr (zs_cecInit_nextU32_lockstep wh)

/-- Existential-fuel lock-step theorem for `cec_parse_problem` on `zsCecInitCfg wh`! -/
public theorem zs_cecParseProblem_lockstep (wh : Bool) :
    ZSFnLockstepGoodAny (zsCecInitCfg wh) cecLinkedMod zsCecFnParseProb
      ⟨[zsCecCxPtr], [zsCecScal]⟩ := by
  have hmem : zsCecFnParseProb ∈ zsCecInitCheckedFns := by
    unfold zsCecInitCheckedFns; rw [List.mem_filter]
    exact ⟨zs_mem_cecCore_drv zs_init_mem_drv4, by decide⟩
  have hsig : (⟨[zsCecCxPtr], [zsCecScal]⟩ : ZSSig) ∈
      zsSigTableLookup zsCecInitOnlySigs zsCecFnParseProb.name := by decide
  exact zsFnRelocCheck_anyFuel (zs_cecInit_calleeSpec wh)
    (List.all_eq_true.mp (List.all_eq_true.mp (zs_cecInit_onlySigs_checked wh) _ hmem) _ hsig)

/-! ## 2. Zero-Slack `cec_check_bytes` / `cec_init_ctx` Forward Stepping -/

private theorem zs_cecCheckBytes_of_wp {args : Tup Val [i64, i64, i64, i64, i64, i64]}
    {m : Mem 64} {rc : BitVec 64}
    (hwp : Func.wp (Env.ofModule cecLinkedMod (cecLinkedEnv.orRun cecLinkedMod))
      cec_check_bytes_body args m (fun rv _ => rv = (rc, ())) (fun _ _ _ _ => False)) :
    ∃ f m', interpFn cecLinkedMod f cecCheckBytesFn args m = .ok (rc, ()) m' := by
  haveI : ModuleNoStackAlloc cecLinkedMod := ModuleNoStackAlloc.of_opsDet zs_cecLinkedMod_opsDet
  have hmem := cecCheckBytesFn_mem_linked kissatModule
  obtain ⟨f, _, m', hr, rfl⟩ :=
    interpFn_terminates_of_wp (cecLinked_uninl_moduleOk.orRun zs_cecLinkedMod_opsDet) rfl hmem hwp
  exact ⟨f, m', hr⟩

private theorem zs_cecInitCtx_of_wp {args : Tup Val [i64, i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q : Post [i64]}
    (hwp : Func.wp (Env.ofModule cecLinkedMod (cecLinkedEnv.orRun cecLinkedMod))
      cec_init_ctx_body args m Q (fun _ _ _ _ => False)) :
    ∃ f r m', interpFn cecLinkedMod f fnInitCtx args m = .ok r m' ∧ Q r m' := by
  haveI : ModuleNoStackAlloc cecLinkedMod := ModuleNoStackAlloc.of_opsDet zs_cecLinkedMod_opsDet
  have hmem : fnInitCtx ∈ cecLinkedMod.fns :=
    List.mem_append_right _ (zs_mem_cecCore_drv zs_init_mem_drv9)
  exact interpFn_terminates_of_wp (cecLinked_uninl_moduleOk.orRun zs_cecLinkedMod_opsDet) rfl hmem
    hwp

/-- Initial `CecCtxState` produced by `cec_init_ctx` over an arbitrary pre-existing `240`-byte
prefix `s0` before `cec_parse_problem`. -/
@[expose] public def zsCecInitStateOf (s0 : CecCtxState) (probPtr hintsPtr workPtr : BitVec 64)
    (probLen hintsLen workCap : Nat) (nOps : BitVec 32) : CecCtxState :=
  { s0 with
    work_base := workPtr
    work_end := workPtr + BitVec.ofNat 64 workCap
    prob_ptr := probPtr
    pos_ptr := probPtr
    prob_end := probPtr + BitVec.ofNat 64 probLen
    hints_ptr := if hintsLen == 0 then 0#64 else hintsPtr
    hints_pos := if hintsLen == 0 then 0#64 else hintsPtr + 8#64
    hints_end := if hintsLen == 0 then 0#64 else hintsPtr + BitVec.ofNat 64 hintsLen
    vm_ctx := 0#64
    wasm_fuel := 0#64
    sat_fuel := 100000000#64
    n_ops := if hintsLen == 0 then 0#32 else nOps
    kitten_ok := 0#32
    kitten_max_v := 0#32 }

/-- Every `240`-byte list is the byte encoding of some `CecCtxState`. -/
public theorem zs_exists_cecCtxState_of_bytes {bs : List UInt8} (hlen : bs.length = 240) :
    ∃ s0 : CecCtxState, (toCecCtx s0).toBytes = bs := by
  have hm : (bytesMem 0#64 bs ⋆ emp) (bs.At 0#64) := by
    rw [sep_emp, bytesMem_eq_bytes 0#64 bs (by omega)]; rfl
  obtain ⟨s0, hs0⟩ := bytesMem_to_cecCtxMem_frame hlen hm
  rw [sep_emp, cecCtxMem_eq_bytes] at hs0
  have h1 : (Eq ((toCecCtx s0).toBytes.At 0#64) ⋆ emp) (bs.At 0#64) := by rw [sep_emp]; exact hs0
  have h2 : (Eq (bs.At 0#64) ⋆ emp) (bs.At 0#64) := by rw [sep_emp]
  have hl1 := loadBytes_sep_At (by rw [toCecCtx_toBytes_len]; decide) h1
  have hl2 := loadBytes_sep_At (by omega) h2
  rw [toCecCtx_toBytes_len, show cecCtxBytesNat = 240 from rfl] at hl1; rw [hlen] at hl2
  rw [hl1, Option.some.injEq] at hl2
  exact ⟨s0, hl2⟩

/-- Initial zero-initialized `CecCtxState` produced by `cec_init_ctx` before `cec_parse_problem`. -/
@[expose] public def zsCecInitState (probPtr hintsPtr workPtr : BitVec 64)
    (probLen hintsLen workCap : Nat) (nOps : BitVec 32) : CecCtxState where
  work_base := workPtr
  work_end := workPtr + BitVec.ofNat 64 workCap
  prob_ptr := probPtr
  pos_ptr := probPtr
  prob_end := probPtr + BitVec.ofNat 64 probLen
  hints_ptr := if hintsLen == 0 then 0#64 else hintsPtr
  hints_pos := if hintsLen == 0 then 0#64 else hintsPtr + 8#64
  hints_end := if hintsLen == 0 then 0#64 else hintsPtr + BitVec.ofNat 64 hintsLen
  orig_aig := 0#64; new_aig := 0#64; subst := 0#64; ht := 0#64; out_pairs := 0#64
  node_to_local := 0#64; local_to_node := 0#64; cone_buf := 0#64; lits_buf := 0#64
  dimacs_buf := 0#64; sub_work := 0#64; kissat_hdr := 0#64
  vm_ctx := 0#64; wasm_fuel := 0#64; sat_fuel := 100000000#64
  n_pi := 0#32; n_gates := 0#32; orig_len := 0#32; n_out := 0#32
  n_ops := if hintsLen == 0 then 0#32 else nOps
  cur := 0#32; new_len := 0#32; new_cap := 0#32; ht_cap := 0#32; dimacs_cap := 0#32
  kitten_ok := 0#32; kitten_max_v := 0#32; out_ok := 0#32; cex_found := 0#32

private def zsCecZeroState : CecCtxState where
  work_base := 0#64; work_end := 0#64; prob_ptr := 0#64; pos_ptr := 0#64; prob_end := 0#64
  hints_ptr := 0#64; hints_pos := 0#64; hints_end := 0#64; orig_aig := 0#64; new_aig := 0#64
  subst := 0#64; ht := 0#64; out_pairs := 0#64; node_to_local := 0#64; local_to_node := 0#64
  cone_buf := 0#64; lits_buf := 0#64; dimacs_buf := 0#64; sub_work := 0#64; kissat_hdr := 0#64
  vm_ctx := 0#64; wasm_fuel := 0#64; sat_fuel := 0#64; n_pi := 0#32; n_gates := 0#32
  orig_len := 0#32; n_out := 0#32; n_ops := 0#32; cur := 0#32; new_len := 0#32; new_cap := 0#32
  ht_cap := 0#32; dimacs_cap := 0#32; kitten_ok := 0#32; kitten_max_v := 0#32
  out_ok := 0#32; cex_found := 0#32

private theorem zs_zeroState_toBytes : (toCecCtx zsCecZeroState).toBytes = List.replicate 240 0 :=
    by
  t_kernel_rfl

private theorem zs_cecCheckBytes_of_init0 {p0 p1 p2 : BitVec 64} {probLen hintsLen workCap : Nat}
    {m m1 : Mem 64} {f_i : Nat}
    (hi : interpFn cecLinkedMod f_i fnInitCtx
      (p2, BitVec.ofNat 64 workCap, p0, BitVec.ofNat 64 probLen, p1, BitVec.ofNat 64 hintsLen, ())
      m = .ok (0#64, ()) m1) :
    ∃ f m', interpFn cecLinkedMod f cecCheckBytesFn
      (p0, BitVec.ofNat 64 probLen, p1, BitVec.ofNat 64 hintsLen, p2, BitVec.ofNat 64 workCap, ())
      m = .ok (0#64, ()) m' := by
  refine zs_cecCheckBytes_of_wp ?_
  have hsig : ("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]) ∈ cecLinkedMod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_append_right _ (zs_mem_cecCore_drv zs_init_mem_drv9)))
  simp only [Func.wp, cec_check_bytes_body]
  refine ⟨fun rv _ => rv = (0#64, ()), fun _ _ _ _ => False,
    ⟨hsig, Or.inr ⟨cec_init_ctx_body, f_i, .ok (0#64, ()) m1, zs_init_lookup_initCtx, hi,
      (fun h => by cases h), rfl⟩⟩, ?_, fun _ _ _ _ h => h⟩
  rintro _ _ rfl
  dsimp only [wp_let, Op.wp, OpCode.wp, wp_jnz, wp_ret, vals, Arg.val, liftCmp, CmpOp.evalBits]
  exact ⟨fun _ => rfl, fun h => by simp at h⟩

/-- Early reject when `workCap < 240`. -/
public theorem zs_cecCheckBytes_lt240 {p0 p1 p2 : BitVec 64} {probLen hintsLen workCap : Nat}
    {m : Mem 64} (hlt : workCap < 240) :
    ∃ f m', interpFn cecLinkedMod f cecCheckBytesFn
      (p0, BitVec.ofNat 64 probLen, p1, BitVec.ofNat 64 hintsLen, p2, BitVec.ofNat 64 workCap, ())
      m = .ok (0#64, ()) m' := by
  obtain ⟨f_i, _, m1, hi, rfl⟩ := zs_cecInitCtx_of_wp
    (args := (p2, BitVec.ofNat 64 workCap, p0, BitVec.ofNat 64 probLen, p1,
      BitVec.ofNat 64 hintsLen, ()))
    (m := m) (Q := fun rv _ => rv = (0#64, ())) (by
      have hult : (BitVec.ofNat 64 workCap).ult 240 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : workCap < 2 ^ 64),
          show (240 : BitVec 64).toNat = 240 from rfl, decide_eq_true_eq]; exact hlt
      dsimp only [Func.wp, cec_init_ctx_body, wp_let, Op.wp, OpCode.wp, wp_jnz, wp_ret,
        vals, Arg.val, liftCmp, CmpOp.evalBits]
      exact ⟨fun _ => rfl, fun _ => ⟨fun _ => rfl, fun _ => ⟨fun _ => rfl, fun h => by
        rw [hult] at h; cases h⟩⟩⟩)
  exact zs_cecCheckBytes_of_init0 hi

private theorem zs_orRun_of_linked {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : zsCecLinkedOfMod f as bs xs m Q X) :
    Env.ofModule cecLinkedMod (cecLinkedEnv.orRun cecLinkedMod) f as bs xs m Q X :=
  ⟨h.1, Or.inl h.2⟩

private theorem zs_cecInitCtx_header_step_arb {p0 p1 p2 : BitVec 64}
    {probBs hintsBs workBs : List UInt8} {s0 : CecCtxState} {m : Mem 64} {Q : Post [i64]}
    (hfit : probBs.length + hintsBs.length + workBs.length ≤ qbe3MaxBytes)
    (h240 : 240 ≤ workBs.length)
    (hp0 : p0 ≠ 0#64) (hp1 : p1 ≠ 0#64) (hp2 : p2 ≠ 0#64) (hal2 : p2.toNat % 8 = 0)
    (hnw0 : p0.toNat + probBs.length < 2 ^ 64) (hnw1 : p1.toNat + hintsBs.length < 2 ^ 64)
    (hnw2 : p2.toNat + workBs.length < 2 ^ 64)
    (hs0 : (toCecCtx s0).toBytes = workBs.take 240)
    (hm : (bytes p0 probBs ⋆ bytes p1 hintsBs ⋆ bytes p2 workBs) m)
    (hBad : 0 < hintsBs.length →
      (hintsBs.length < 4 ∨ (rd32At hintsBs 0).toBitVec ≠ 843597123#32 ∨ hintsBs.length < 8) →
      ∀ mF, Q (0#64, ()) mF)
    (hCont :
      let nOps := if hintsBs.length = 0 then 0#32 else (rd32At hintsBs 4).toBitVec
      let sJ := zsCecInitStateOf s0 p0 p1 p2 probBs.length hintsBs.length workBs.length nOps
      (hintsBs.length = 0 ∨ (8 ≤ hintsBs.length ∧ (rd32At hintsBs 0).toBitVec = 843597123#32)) →
      ∀ mJ, (cecCtxMem p2 sJ ⋆ bytesMem (p2 + 240#64) (workBs.drop 240) ⋆
          bytesMem p0 probBs ⋆ bytesMem p1 hintsBs) mJ →
        wp (Env.ofModule cecLinkedMod (cecLinkedEnv.orRun cecLinkedMod)) Q (fun _ _ _ _ => False)
          (Expr.call (as := [i64]) (bs := [.bool]) "cec_parse_problem" (Arg.var p2, ())
            fun p => Expr.jnz (Arg.var p.fst)
              (Expr.call (as := [i64]) (bs := [.bool]) "cec_init_kitten" (Arg.var p2, ())
                fun _ => Expr.ret (Arg.var p2, ()))
              (Expr.ret (Arg.imm (t := i64) 0#64, ()))) mJ) :
    Func.wp (Env.ofModule cecLinkedMod (cecLinkedEnv.orRun cecLinkedMod)) cec_init_ctx_body
      (p2, BitVec.ofNat 64 workBs.length, p0, BitVec.ofNat 64 probBs.length, p1,
        BitVec.ofNat 64 hintsBs.length, ())
      m Q (fun _ _ _ _ => False) := by
  let tailBs := workBs.drop 240
  have hqbe : qbe3MaxBytes = 2 ^ 36 := rfl
  have hrep : workBs = workBs.take 240 ++ tailBs := (List.take_append_drop 240 workBs).symm
  have htake_len : (workBs.take 240).length = 240 := by rw [List.length_take]; omega
  have hm_s0 : (Eq ((toCecCtx s0).At p2) ⋆
      (bytesMem (p2 + 240#64) tailBs ⋆ bytesMem p0 probBs ⋆ bytesMem p1 hintsBs)) m := by
    rw [hrep] at hm
    have hsp := bytesMem_append p2 (workBs.take 240) tailBs
    rw [htake_len,
      bytesMem_eq_bytes p2 (workBs.take 240 ++ tailBs) (by rw [← hrep]; omega),
      bytesMem_eq_bytes p2 (workBs.take 240) (by omega), ← hs0] at hsp
    rw [← hs0, hsp, show bytes p2 (toCecCtx s0).toBytes = Eq ((toCecCtx s0).At p2) from rfl] at hm
    rw [bytesMem_eq_bytes p0 probBs (by omega), bytesMem_eq_bytes p1 hintsBs (by omega)]
    fperm hm
  clear hm
  have hcap_ge : ¬ (BitVec.ofNat 64 workBs.length).toNat < 240 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hal_and : p2 &&& 7#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; exact hal2
  have hnov_w : ¬ (p2 + BitVec.ofNat 64 workBs.length).toNat < p2.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hnov_p : ¬ (p0 + BitVec.ofNat 64 probBs.length).toNat < p0.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hnov_h : ¬ (p1 + BitVec.ofNat 64 hintsBs.length).toNat < p1.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  let s1 : CecCtxState := { s0 with
    work_base := p2, work_end := p2 + BitVec.ofNat 64 workBs.length,
    prob_ptr := p0, pos_ptr := p0, prob_end := p0 + BitVec.ofNat 64 probBs.length,
    vm_ctx := 0#64, wasm_fuel := 0#64, sat_fuel := 100000000#64,
    kitten_ok := 0#32, kitten_max_v := 0#32 }
  generalize hRtail : (bytesMem (p2 + 240#64) tailBs ⋆ bytesMem p0 probBs ⋆ bytesMem p1 hintsBs) =
      Rtail at hm_s0
  sym =>
    fsteps_nogrp
    ftactic =>
            rename_i m1 hm1
            simp only [toCecCtx_set_work_base, toCecCtx_set_work_end, toCecCtx_set_prob_ptr,
              toCecCtx_set_pos_ptr, toCecCtx_set_prob_end, toCecCtx_set_vm_ctx,
              toCecCtx_set_wasm_fuel, toCecCtx_set_sat_fuel, toCecCtx_set_kitten_ok,
              toCecCtx_set_kitten_max_v] at hm1
            let nOps := if hintsBs.length = 0 then 0#32 else (rd32At hintsBs 4).toBitVec
            let sJ := zsCecInitStateOf s0 p0 p1 p2 probBs.length hintsBs.length workBs.length nOps
            let P : Mem 64 → Prop := fun mJ =>
              (hintsBs.length = 0 ∨
                (8 ≤ hintsBs.length ∧ (rd32At hintsBs 0).toBitVec = 843597123#32)) ∧
              (cecCtxMem p2 sJ ⋆ bytesMem (p2 + 240#64) tailBs ⋆
                bytesMem p0 probBs ⋆ bytesMem p1 hintsBs) mJ
            apply wp_join0 P
            · intro _ mJ ⟨hok, hmJ⟩
              dsimp only [Blocks.get]; exact hCont hok mJ hmJ
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hbz : hintsBs.length = 0 := by
                      have h0 : BitVec.ofNat 64 hintsBs.length = 0#64 := by assumption
                      have := congrArg BitVec.toNat h0
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
                    sym =>
                      fsteps
                      ftactic =>
                        rename_i hm2s
                        simp only [toCecCtx_set_hints_ptr, toCecCtx_set_hints_pos,
                          toCecCtx_set_hints_end, toCecCtx_set_n_ops] at hm2s
                        have hseq : { s1 with
                            hints_ptr := 0#64, hints_pos := 0#64,
                            hints_end := 0#64, n_ops := 0#32 } = sJ := by
                          dsimp only [sJ, s1, zsCecInitStateOf]; simp [hbz]
                        refine ⟨Or.inl hbz, ?_⟩
                        rw [hseq, show (toCecCtx sJ).toBytes.At p2 = (toCecCtx sJ).At p2 from rfl,
                          ← cecCtxMem_eq_At, ← hRtail] at hm2s
                        fperm hm2s
                · ftactic =>
                        have hbpos : 0 < hintsBs.length := by
                          have hne : BitVec.ofNat 64 hintsBs.length ≠ 0#64 := by assumption
                          by_cases h : hintsBs.length = 0
                          · exfalso; exact hne (by simp [h])
                          · omega
                        rename_i m2s hm2s
                        simp only [toCecCtx_set_hints_ptr, toCecCtx_set_hints_pos,
                          toCecCtx_set_hints_end] at hm2s
                        let s2 : CecCtxState := { s1 with
                          hints_ptr := p1, hints_pos := p1,
                          hints_end := p1 + BitVec.ofNat 64 hintsBs.length }
                        have hm2 : (cecCtxMem p2 s2 ⋆ bytesMem p1 hintsBs ⋆
                            (bytesMem (p2 + 240#64) tailBs ⋆ bytesMem p0 probBs)) m2s := by
                          change (Eq ((toCecCtx s2).At p2) ⋆ Rtail) m2s at hm2s
                          rw [← cecCtxMem_eq_At, ← hRtail] at hm2s
                          fperm hm2s
                        have hhend : (p1 + BitVec.ofNat 64 hintsBs.length).toNat =
                            p1.toNat + hintsBs.length := by
                          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                            Nat.mod_eq_of_lt (by omega)]
                        apply wp_call_of_spec
                        apply zs_orRun_of_linked
                        apply zs_has_hintU32
                        refine ⟨s2, hintsBs, bytesMem (p2 + 240#64) tailBs ⋆ bytesMem p0 probBs,
                          Nat.le_refl _, hhend, hm2, ?_⟩
                        by_cases h4 : 4 ≤ hintsBs.length
                        · have hrem4 : s2.hints_pos.toNat ≤ s2.hints_end.toNat ∧
                              4 ≤ s2.hints_end.toNat - s2.hints_pos.toNat := by
                            dsimp only [s2]; rw [hhend]; omega
                          simp only [hrem4]
                          intro m3 hm3
                          have hmag_off : s2.hints_pos.toNat - s2.hints_ptr.toNat = 0 := by
                            dsimp only [s2]; omega
                          rw [hmag_off]
                          rw [wp_jnz]; refine ⟨fun _ => ?_, fun h => (by cases h)⟩
                          rw [wp_let]
                          dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits,
                            Ty.hasFloat, Bool.false_eq_true, ite_false]
                          rw [wp_jnz]
                          refine ⟨fun hne => ?_, fun heq_m => ?_⟩
                          · rw [wp_ret]
                            have hne_m : (rd32At hintsBs 0).toBitVec ≠ 843597123#32 :=
                              of_decide_eq_true hne
                            exact hBad hbpos (Or.inr (Or.inl hne_m)) m3
                          · have hmag_eq : (rd32At hintsBs 0).toBitVec = 843597123#32 := by
                              by_cases h : (rd32At hintsBs 0).toBitVec = 843597123#32
                              · exact h
                              · exfalso; simp [h] at heq_m
                            let s3 : CecCtxState := { s2 with hints_pos := p1 + 4#64 }
                            have hp4 : (p1 + 4#64).toNat = p1.toNat + 4 := by
                              rw [BitVec.toNat_add,
                                show (4#64 : BitVec 64).toNat = 4 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            apply wp_call_of_spec
                            apply zs_orRun_of_linked
                            apply zs_has_hintU32
                            refine ⟨s3, hintsBs, bytesMem (p2 + 240#64) tailBs ⋆ bytesMem p0 probBs,
                              by dsimp only [s3, s2]; omega, hhend, hm3, ?_⟩
                            by_cases h8 : 8 ≤ hintsBs.length
                            · have hrem8 : s3.hints_pos.toNat ≤ s3.hints_end.toNat ∧
                                  4 ≤ s3.hints_end.toNat - s3.hints_pos.toNat := by
                                dsimp only [s3, s2]; rw [hp4, hhend]; omega
                              simp only [hrem8]
                              intro m4 hm4
                              have hoff4 : s3.hints_pos.toNat - s3.hints_ptr.toNat = 4 := by
                                dsimp only [s3, s2]; rw [hp4]; omega
                              rw [hoff4]
                              let s4 : CecCtxState :=
                                { s3 with hints_pos := p1 + 4#64 + 4#64 }
                              rw [cecCtxMem_eq_At] at hm4
                              sym =>
                                fsteps
                                ftactic =>
                                  rename_i hm4s
                                  rw [toCecCtx_set_n_ops] at hm4s
                                  have hseq :
                                      ({ s4 with n_ops := (rd32At hintsBs 4).toBitVec } :
                                        CecCtxState) = sJ := by
                                    dsimp only [s4, s3, s2, s1, sJ, nOps, zsCecInitStateOf]
                                    have hnz : (hintsBs.length == 0) = false :=
                                      beq_false_of_ne (by omega)
                                    have hne0 : ¬ hintsBs.length = 0 := by omega
                                    simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte]
                                    congr 1; rw [BitVec.add_assoc]; rfl
                                  refine ⟨Or.inr ⟨h8, hmag_eq⟩, ?_⟩
                                  rw [hseq] at hm4s
                                  dsimp only [Arg.val, s3, s2] at hm4s
                                  rw [show (toCecCtx sJ).toBytes.At p2 =
                                      (toCecCtx sJ).At p2 from rfl, ← cecCtxMem_eq_At] at hm4s
                                  fperm hm4s
                            · have hrem8 : ¬ (s3.hints_pos.toNat ≤ s3.hints_end.toNat ∧
                                  4 ≤ s3.hints_end.toNat - s3.hints_pos.toNat) := by
                                dsimp only [s3, s2]; rw [hp4, hhend]; omega
                              simp only [hrem8, ↓reduceIte]
                              rw [wp_jnz]
                              exact ⟨fun h => (by cases h),
                                fun _ => by
                                  rw [wp_ret]
                                  exact hBad hbpos (Or.inr (Or.inr (by omega))) m3⟩
                        · have hrem4 : ¬ (s2.hints_pos.toNat ≤ s2.hints_end.toNat ∧
                              4 ≤ s2.hints_end.toNat - s2.hints_pos.toNat) := by
                            dsimp only [s2]; rw [hhend]; omega
                          simp only [hrem4, ↓reduceIte]
                          rw [wp_jnz]
                          exact ⟨fun h => (by cases h),
                            fun _ => by rw [wp_ret]; exact hBad hbpos (Or.inl (by omega)) m2s⟩

/-- Early reject for malformed non-empty hints on arbitrary byte buffers. -/
public theorem zs_cecCheckBytes_badHints_arb {p0 p1 p2 : BitVec 64}
    {probBs hintsBs workBs : List UInt8} {m : Mem 64}
    (hfit : probBs.length + hintsBs.length + workBs.length ≤ qbe3MaxBytes)
    (h240 : 240 ≤ workBs.length)
    (hp0 : p0 ≠ 0#64) (hp1 : p1 ≠ 0#64) (hp2 : p2 ≠ 0#64) (hal2 : p2.toNat % 8 = 0)
    (hnw0 : p0.toNat + probBs.length < 2 ^ 64) (hnw1 : p1.toNat + hintsBs.length < 2 ^ 64)
    (hnw2 : p2.toNat + workBs.length < 2 ^ 64)
    (hm : (bytes p0 probBs ⋆ bytes p1 hintsBs ⋆ bytes p2 workBs) m)
    (hpos : 0 < hintsBs.length)
    (hbad : hintsBs.length < 4 ∨ (rd32At hintsBs 0).toBitVec ≠ 843597123#32 ∨ hintsBs.length < 8) :
    ∃ f m', interpFn cecLinkedMod f cecCheckBytesFn
      (p0, BitVec.ofNat 64 probBs.length, p1, BitVec.ofNat 64 hintsBs.length,
        p2, BitVec.ofNat 64 workBs.length, ())
      m = .ok (0#64, ()) m' := by
  obtain ⟨s0, hs0⟩ := zs_exists_cecCtxState_of_bytes (bs := workBs.take 240)
    (by rw [List.length_take]; omega)
  have hwp := zs_cecInitCtx_header_step_arb (Q := fun rv _ => rv = (0#64, ()))
    hfit h240 hp0 hp1 hp2 hal2 hnw0 hnw1 hnw2 hs0 hm
    (fun _ _ _ => rfl)
    (fun hok _ _ => by
      exfalso; rcases hok with hz | ⟨h8, hmag⟩
      · omega
      · rcases hbad with h4 | hne | hlt8
        · omega
        · exact hne hmag
        · omega)
  obtain ⟨f_i, _, m1, hi, rfl⟩ := zs_cecInitCtx_of_wp hwp
  exact zs_cecCheckBytes_of_init0 hi

/-- Early reject for malformed non-empty hints (`< 4`, bad magic `CEH2`, or `< 8`). -/
public theorem zs_cecCheckBytes_badHints {p0 p1 p2 : BitVec 64} {b0 b1 : ByteArray}
    {workCap : Nat} {m : Mem 64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) (h240 : 240 ≤ workCap)
    (hp0 : p0 ≠ 0#64) (hp1 : p1 ≠ 0#64) (hp2 : p2 ≠ 0#64) (hal2 : p2.toNat % 8 = 0)
    (hnw0 : p0.toNat + b0.size < 2 ^ 64) (hnw1 : p1.toNat + b1.size < 2 ^ 64)
    (hnw2 : p2.toNat + workCap < 2 ^ 64)
    (hm : (bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
      bytes p2 (zeroByteArray workCap).data.toList) m)
    (hpos : 0 < b1.size)
    (hbad : b1.size < 4 ∨ (rd32At b1.data.toList 0).toBitVec ≠ 843597123#32 ∨ b1.size < 8) :
    ∃ f m', interpFn cecLinkedMod f cecCheckBytesFn
      (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size, p2, BitVec.ofNat 64 workCap, ())
      m = .ok (0#64, ()) m' := by
  have hl0 : b0.data.toList.length = b0.size := Array.length_toList
  have hl1 : b1.data.toList.length = b1.size := Array.length_toList
  have hl2 : (zeroByteArray workCap).data.toList.length = workCap := by
    rw [zeroByteArray_data_toList, List.length_replicate]
  simpa only [hl0, hl1, hl2] using zs_cecCheckBytes_badHints_arb
    (by omega) (by omega) hp0 hp1 hp2 hal2 (by omega) (by omega) (by omega) hm
    (by omega) (by simpa only [hl1] using hbad)

/-- Forward chain execution of `cec_check_bytes` on arbitrary byte buffers (`240 ≤ workBs.length`)
with arbitrary pre-existing `240`-byte prefix `s0`. -/
public theorem zs_cecCheckBytes_of_chain_arb {p0 p1 p2 : BitVec 64}
    {probBs hintsBs workBs : List UInt8} {s0 : CecCtxState} {m : Mem 64}
    (hfit : probBs.length + hintsBs.length + workBs.length ≤ qbe3MaxBytes)
    (h240 : 240 ≤ workBs.length)
    (hp0 : p0 ≠ 0#64) (hp1 : p1 ≠ 0#64) (hp2 : p2 ≠ 0#64) (hal2 : p2.toNat % 8 = 0)
    (hnw0 : p0.toNat + probBs.length < 2 ^ 64) (hnw1 : p1.toNat + hintsBs.length < 2 ^ 64)
    (hnw2 : p2.toNat + workBs.length < 2 ^ 64)
    (hs0 : (toCecCtx s0).toBytes = workBs.take 240)
    (hm : (bytes p0 probBs ⋆ bytes p1 hintsBs ⋆ bytes p2 workBs) m)
    (hhintsOk : hintsBs.length = 0 ∨
      (8 ≤ hintsBs.length ∧ (rd32At hintsBs 0).toBitVec = 843597123#32))
    {rc : BitVec 64}
    (hchain :
      let nOps := if hintsBs.length = 0 then 0#32 else (rd32At hintsBs 4).toBitVec
      let sJ := zsCecInitStateOf s0 p0 p1 p2 probBs.length hintsBs.length workBs.length nOps
      ∀ mJ, (cecCtxMem p2 sJ ⋆ bytesMem (p2 + 240#64) (workBs.drop 240) ⋆
          bytesMem p0 probBs ⋆ bytesMem p1 hintsBs) mJ →
        (∃ fp mP, interpFn cecLinkedMod fp zsCecFnParseProb (p2, ()) mJ = .ok (false, ()) mP ∧
          rc = 0#64) ∨
        (∃ fp fk fr okK mP mK mR,
          interpFn cecLinkedMod fp zsCecFnParseProb (p2, ()) mJ = .ok (true, ()) mP ∧
          interpFn cecLinkedMod fk zsCecFnInitKitten (p2, ()) mP = .ok (okK, ()) mK ∧
          interpFn cecLinkedMod fr zsCecFnRunCtx (p2, ()) mK = .ok (rc, ()) mR)) :
    ∃ f m', interpFn cecLinkedMod f cecCheckBytesFn
      (p0, BitVec.ofNat 64 probBs.length, p1, BitVec.ofNat 64 hintsBs.length,
        p2, BitVec.ofNat 64 workBs.length, ())
      m = .ok (rc, ()) m' := by
  have hsig_p : ("cec_parse_problem", [i64], [.bool]) ∈ cecLinkedMod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_append_right _ (zs_mem_cecCore_drv zs_init_mem_drv4)))
  have hsig_k : ("cec_init_kitten", [i64], [.bool]) ∈ cecLinkedMod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_append_right _ (zs_mem_cecCore_cone zs_init_mem_cone3)))
  have hsig_i : ("cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]) ∈ cecLinkedMod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_append_right _ (zs_mem_cecCore_drv zs_init_mem_drv9)))
  have hsig_r : ("cec_run_ctx", [i64], [i64]) ∈ cecLinkedMod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_append_right _ (zs_mem_cecCore_drv zs_init_mem_drv10)))
  let Q_i : Post [i64] := fun (addr, ()) m1 =>
    (addr = 0#64 ∧ rc = 0#64) ∨
    (addr = p2 ∧ ∃ fr mR, interpFn cecLinkedMod fr zsCecFnRunCtx (p2, ()) m1 = .ok (rc, ()) mR)
  have hwp_i := zs_cecInitCtx_header_step_arb (Q := Q_i)
    hfit h240 hp0 hp1 hp2 hal2 hnw0 hnw1 hnw2 hs0 hm
    (fun hpos hbad _ => by
      exfalso; rcases hhintsOk with hz | ⟨h8, hmag⟩
      · omega
      · rcases hbad with h4 | hne | hlt8
        · omega
        · exact hne hmag
        · omega)
    (fun _ mJ hmJ => by
      rcases hchain mJ hmJ with ⟨fp, mP, hrp, hrc0⟩ | ⟨fp, fk, fr, okK, mP, mK, mR, hrp, hrk, hrr⟩
      · apply wp_call_of_spec
        refine ⟨hsig_p, Or.inr ⟨cec_parse_problem_body, fp, .ok (false, ()) mP,
          zs_init_lookup_parseProb, hrp, (fun h => by cases h), ?_⟩⟩
        dsimp only [InterpOk, Prod.fst]
        rw [wp_jnz]
        exact ⟨fun h => (by cases h), fun _ => by rw [wp_ret]; exact Or.inl ⟨rfl, hrc0⟩⟩
      · apply wp_call_of_spec
        refine ⟨hsig_p, Or.inr ⟨cec_parse_problem_body, fp, .ok (true, ()) mP,
          zs_init_lookup_parseProb, hrp, (fun h => by cases h), ?_⟩⟩
        dsimp only [InterpOk, Prod.fst]
        rw [wp_jnz]; refine ⟨fun _ => ?_, fun h => (by cases h)⟩
        apply wp_call_of_spec
        refine ⟨hsig_k, Or.inr ⟨cec_init_kitten_body, fk, .ok (okK, ()) mK,
          zs_init_lookup_initKitten, hrk, (fun h => by cases h), ?_⟩⟩
        dsimp only [InterpOk]
        rw [wp_ret]; exact Or.inr ⟨rfl, fr, mR, hrr⟩)
  obtain ⟨f_i, ⟨addr, ⟨⟩⟩, m1, hri, hQi⟩ := zs_cecInitCtx_of_wp hwp_i
  rcases hQi with ⟨rfl, rfl⟩ | ⟨haddr, fr, mR, hrr⟩
  · exact zs_cecCheckBytes_of_init0 hri
  · rw [haddr] at hri
    refine zs_cecCheckBytes_of_wp ?_
    simp only [Func.wp, cec_check_bytes_body]
    refine ⟨fun rv mv => rv = (p2, ()) ∧ mv = m1, fun _ _ _ _ => False,
      ⟨hsig_i, Or.inr ⟨cec_init_ctx_body, f_i, .ok (p2, ()) m1, zs_init_lookup_initCtx, hri,
        (fun h => by cases h), ⟨rfl, rfl⟩⟩⟩, ?_, fun _ _ _ _ h => h⟩
    rintro _ _ ⟨rfl, rfl⟩
    dsimp only [wp_let, Op.wp, OpCode.wp, wp_jnz, wp_ret, vals, Arg.val, liftCmp, CmpOp.evalBits]
    have hnz : decide (p2 = 0#64) = false := by simp only [decide_eq_false_iff_not]; exact hp2
    refine ⟨fun h => (by cases (hnz.symm.trans h)), fun _ => ?_⟩
    refine ⟨fun rv _ => rv = (rc, ()), fun _ _ _ _ => False,
      ⟨hsig_r, Or.inr ⟨cec_run_ctx_body, fr, .ok (rc, ()) mR, zs_init_lookup_runCtx, hrr,
        (fun h => by cases h), rfl⟩⟩, fun _ _ h => h, fun _ _ _ _ h => h⟩

/-- Forward chain execution of `cec_check_bytes` when `240 ≤ workCap` and hints are valid:
connects `cec_parse_problem`, `cec_init_kitten`, and `cec_run_ctx` directly to `cecCheckBytesFn`. -/
public theorem zs_cecCheckBytes_of_chain {p0 p1 p2 : BitVec 64} {b0 b1 : ByteArray}
    {workCap : Nat} {m : Mem 64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) (h240 : 240 ≤ workCap)
    (hp0 : p0 ≠ 0#64) (hp1 : p1 ≠ 0#64) (hp2 : p2 ≠ 0#64) (hal2 : p2.toNat % 8 = 0)
    (hnw0 : p0.toNat + b0.size < 2 ^ 64) (hnw1 : p1.toNat + b1.size < 2 ^ 64)
    (hnw2 : p2.toNat + workCap < 2 ^ 64)
    (hm : (bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
      bytes p2 (zeroByteArray workCap).data.toList) m)
    (hhintsOk : b1.size = 0 ∨ (8 ≤ b1.size ∧ (rd32At b1.data.toList 0).toBitVec = 843597123#32))
    {rc : BitVec 64}
    (hchain :
      let nOps := if b1.size = 0 then 0#32 else (rd32At b1.data.toList 4).toBitVec
      let sJ := zsCecInitState p0 p1 p2 b0.size b1.size workCap nOps
      ∀ mJ, (cecCtxMem p2 sJ ⋆ bytesMem (p2 + 240#64) (List.replicate (workCap - 240) 0) ⋆
          bytesMem p0 b0.data.toList ⋆ bytesMem p1 b1.data.toList) mJ →
        (∃ fp mP, interpFn cecLinkedMod fp zsCecFnParseProb (p2, ()) mJ = .ok (false, ()) mP ∧
          rc = 0#64) ∨
        (∃ fp fk fr okK mP mK mR,
          interpFn cecLinkedMod fp zsCecFnParseProb (p2, ()) mJ = .ok (true, ()) mP ∧
          interpFn cecLinkedMod fk zsCecFnInitKitten (p2, ()) mP = .ok (okK, ()) mK ∧
          interpFn cecLinkedMod fr zsCecFnRunCtx (p2, ()) mK = .ok (rc, ()) mR)) :
    ∃ f m', interpFn cecLinkedMod f cecCheckBytesFn
      (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size, p2, BitVec.ofNat 64 workCap, ())
      m = .ok (rc, ()) m' := by
  have hl0 : b0.data.toList.length = b0.size := Array.length_toList
  have hl1 : b1.data.toList.length = b1.size := Array.length_toList
  have hl2 : (zeroByteArray workCap).data.toList.length = workCap := by
    rw [zeroByteArray_data_toList, List.length_replicate]
  have htake : (zeroByteArray workCap).data.toList.take 240 = List.replicate 240 0 := by
    rw [zeroByteArray_data_toList, List.take_replicate, Nat.min_eq_left h240]
  have hdrop : (zeroByteArray workCap).data.toList.drop 240 = List.replicate (workCap - 240) 0 := by
    rw [zeroByteArray_data_toList, List.drop_replicate]
  simpa only [hl0, hl1, hl2] using zs_cecCheckBytes_of_chain_arb (s0 := zsCecZeroState)
    (by omega) (by omega) hp0 hp1 hp2 hal2 (by omega) (by omega) (by omega)
    (zs_zeroState_toBytes.trans htake.symm) hm (by simpa only [hl1] using hhintsOk)
    (fun mJ hmJ => by
      rw [hl0, hl1, hl2, hdrop] at hmJ
      exact hchain mJ hmJ)

#assert_std3 zsCecInitStateOf
#assert_std3 zs_exists_cecCtxState_of_bytes
#assert_std3 zs_cecCheckBytes_badHints_arb
#assert_std3 zs_cecCheckBytes_of_chain_arb

#assert_std3 zsCecFnParseProb
#assert_std3 zsCecFnInitKitten
#assert_std3 zsCecFnRunCtx
#assert_std3 zsCecInitOnlySigs
#assert_std3 zsCecInitLayer0Sigs
#assert_std3 zs_cecParseProblem_lockstep
#assert_std3 zsCecInitState
#assert_std3 zs_cecCheckBytes_lt240
#assert_std3 zs_cecCheckBytes_badHints
#assert_std3 zs_cecCheckBytes_of_chain

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecInit
