/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCheckBase
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Complete 5-Region CEC Run-Phase Lock-Step Certificate
(`SingleFile/UnivNativeBinSlabIndepCecCheck`)

Strictly arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`):
- Proves existential-fuel invariant-carrying lock-step (`ZSMemRel ∧ ZSCecOuterInv`) for all `5`
  zero-loop semantic callees in `cecLinkedMod`:
  1. `cec_next_u32` (`zs_cecNextU32_lockstep`)
  2. `cec_hint_u32` (`zs_cecHintU32_lockstep`)
  3. `cec_check_cex_pi` (`zs_cecCheckCexPi_lockstep`)
  4. `cec_init_kitten` (`zs_cecInitKitten_from_preKitten`, `zs_cecInitKitten_lockstep`)
  5. `cec_cone_refute_kissat` (`zs_cecConeRefuteKissat_lockstep`)
- Assembles `zs_cec_outer_calleeSpec` across all `48` checked functions (`27` CEC core + `7`
  Bitblast + `14` Kitten) + the `5` semantic callees, exporting `zs_cecRunCtx_lockstep`!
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
    throwError "UnivNativeBinSlabIndepCecCheck leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCheck

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuelInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissatPh
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecOuterCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCheckBase

/-! ## 1. Common `cecLinkedMod` Lookup & Helper Lemmas -/

private def fnRd32At : Fn :=
  ⟨"cec_rd32_at", [i64, i64], [.bool, i32], LeanQbe.T.Examples.Cec.Src.Header.cec_rd32_at_body⟩
private def fnNextU32 : Fn :=
  ⟨"cec_next_u32", [i64], [.bool, i32], LeanQbe.T.Examples.Cec.Src.Header.cec_next_u32_body⟩
private def fnHintU32 : Fn :=
  ⟨"cec_hint_u32", [i64], [.bool, i32], LeanQbe.T.Examples.Cec.Src.Header.cec_hint_u32_body⟩
private def fnEvalOrigCex : Fn :=
  ⟨"cec_eval_orig_cex", [i64, i32, i64], [.bool],
    LeanQbe.T.Examples.Cec.Src.Driver.cec_eval_orig_cex_body⟩
private def fnCheckCexPi : Fn :=
  ⟨"cec_check_cex_pi", [i64, i32], [.bool],
    LeanQbe.T.Examples.Cec.Src.Driver.cec_check_cex_pi_body⟩
private def fnInitKitten : Fn :=
  ⟨"cec_init_kitten", [i64], [.bool],
    LeanQbe.T.Examples.Cec.Src.ConeSat.cec_init_kitten_body⟩
private def fnConeDimacsBytes : Fn :=
  ⟨"cec_cone_dimacs_bytes", [i64, i32, i32, i32, i32], [i64],
    LeanQbe.T.Examples.Cec.Src.ConeSat.cec_cone_dimacs_bytes_body⟩
private def fnWriteConeDimacs : Fn :=
  ⟨"cec_write_cone_dimacs", [i64, i32, i32, i32, i32], [i64],
    LeanQbe.T.Examples.Cec.Src.ConeSat.cec_write_cone_dimacs_body⟩
private def fnConeRefuteKissat : Fn :=
  ⟨"cec_cone_refute_kissat", [i64, i32, i32, i32, i32], [.bool],
    LeanQbe.T.Examples.Cec.Src.ConeSat.cec_cone_refute_kissat_body⟩
private def fnKittenMaxVars : Fn :=
  ⟨"kitten_max_vars", [i64], [i64], Kitten.kitten_max_vars_body⟩
private def fnInitWs : Fn :=
  ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
    Internal.kissat_init_workspace_body⟩
private def fnSolveBytesLit : Fn :=
  ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
    Search.kissat_solve_bytes_body⟩

private theorem zs_runEnv_elim {M : Module} {nm : Sym} {as bs : List Ty} {body : Func as bs}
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

public theorem zs_cecLinked_namesNodup : cecLinkedMod.namesNodup := by
  have h1 : (kissatModule.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp LeanQbe.T.Examples.Kissat.Proofs.Full.full_moduleOk.nodup).1
  have h2 : (bbCoreModule.fns.map Fn.name).Nodup := by decide
  have h3 : (cecCoreFns.map Fn.name).Nodup := (List.nodup_append.mp cecCoreModule_namesNodup).1
  have hd12 : ∀ s ∈ kissatModule.fns.map Fn.name, s ∉ bbCoreModule.fns.map Fn.name := by
    have hall : ((kissatModule.fns.map Fn.name).all fun s => !(s ∈ bbCoreModule.fns.map Fn.name)) =
        true := by t_kernel_rfl
    intro s hs hb
    have := List.all_eq_true.mp hall s hs
    simp [hb] at this
  have hd123 : ∀ s ∈ (kissatModule.fns ++ bbCoreModule.fns).map Fn.name,
      s ∉ cecCoreFns.map Fn.name := by
    have hall : (((kissatModule.fns ++ bbCoreModule.fns).map Fn.name).all fun s =>
        !(s ∈ cecCoreFns.map Fn.name)) = true := by t_kernel_rfl
    intro s hs hc
    have := List.all_eq_true.mp hall s hs
    simp [hc] at this
  unfold Module.namesNodup Module.names
  change (((kissatModule.fns ++ bbCoreModule.fns) ++ cecCoreFns).map Fn.name ++ []).Nodup
  rw [List.append_nil, List.map_append, List.nodup_append]
  refine ⟨?_, h3, fun a ha b hb heq => hd123 a ha (heq ▸ hb)⟩
  rw [List.map_append, List.nodup_append]
  exact ⟨h1, h2, fun a ha b hb heq => hd12 a ha (heq ▸ hb)⟩

private theorem zs_cecLinked_lookupFn {fn : Fn} {nm : Sym} {as bs : List Ty} {body : Func as bs}
    (hmem : fn ∈ cecLinkedMod.fns) (heq : fn = ⟨nm, as, bs, body⟩) :
    lookupFn cecLinkedMod nm as bs = some body := by
  subst heq; exact lookupFn_of_mem zs_cecLinked_namesNodup hmem

private theorem zs_mem_hdr0 :
    (⟨"cec_rd32", [i64], [i32], LeanQbe.T.Examples.Cec.Src.Header.cec_rd32_body⟩ : Fn) ∈
      LeanQbe.T.Examples.Cec.Src.Header.cec_hdr_fns :=
  List.mem_cons_self
private theorem zs_mem_hdr1 : fnRd32At ∈ LeanQbe.T.Examples.Cec.Src.Header.cec_hdr_fns :=
  List.mem_cons_of_mem _ List.mem_cons_self
private theorem zs_mem_hdr2 : fnNextU32 ∈ LeanQbe.T.Examples.Cec.Src.Header.cec_hdr_fns :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
private theorem zs_mem_hdr3 : fnHintU32 ∈ LeanQbe.T.Examples.Cec.Src.Header.cec_hdr_fns :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
private theorem zs_mem_cone3 : fnInitKitten ∈ LeanQbe.T.Examples.Cec.Src.ConeSat.cec_cone_fns :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
private theorem zs_mem_cone6 : fnConeDimacsBytes ∈
    LeanQbe.T.Examples.Cec.Src.ConeSat.cec_cone_fns :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
private theorem zs_mem_cone7 : fnWriteConeDimacs ∈
    LeanQbe.T.Examples.Cec.Src.ConeSat.cec_cone_fns :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))))
private theorem zs_mem_cone8 : fnConeRefuteKissat ∈
    LeanQbe.T.Examples.Cec.Src.ConeSat.cec_cone_fns :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
private theorem zs_mem_drv5 : fnEvalOrigCex ∈ LeanQbe.T.Examples.Cec.Src.Driver.cec_driver_fns :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
private theorem zs_mem_drv6 : fnCheckCexPi ∈ LeanQbe.T.Examples.Cec.Src.Driver.cec_driver_fns :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))

private theorem zs_mem_cecLinked_of_cecCore {fn : Fn} (h : fn ∈ cecCoreFns) :
    fn ∈ cecLinkedMod.fns := by
  change fn ∈ (kissatModule.fns ++ bbCoreModule.fns) ++ cecCoreFns
  exact List.mem_append_right _ h

private theorem zs_mem_cecCore_of_hdr {fn : Fn}
    (h : fn ∈ LeanQbe.T.Examples.Cec.Src.Header.cec_hdr_fns) : fn ∈ cecCoreFns := by
  unfold cecCoreFns
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

private theorem zs_mem_cecCore_of_cone {fn : Fn}
    (h : fn ∈ LeanQbe.T.Examples.Cec.Src.ConeSat.cec_cone_fns) : fn ∈ cecCoreFns := by
  unfold cecCoreFns
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

private theorem zs_mem_cecCore_of_drv {fn : Fn}
    (h : fn ∈ LeanQbe.T.Examples.Cec.Src.Driver.cec_driver_fns) : fn ∈ cecCoreFns := by
  unfold cecCoreFns
  exact List.mem_append_right _ h

private theorem zs_lookup_rd32 : lookupFn cecLinkedMod "cec_rd32" [i64] [i32] =
    some LeanQbe.T.Examples.Cec.Src.Header.cec_rd32_body :=
  zs_cecLinked_lookupFn (zs_mem_cecLinked_of_cecCore (zs_mem_cecCore_of_hdr zs_mem_hdr0)) rfl

private theorem zs_lookup_rd32At : lookupFn cecLinkedMod "cec_rd32_at" [i64, i64] [.bool, i32] =
    some fnRd32At.body :=
  zs_cecLinked_lookupFn (zs_mem_cecLinked_of_cecCore (zs_mem_cecCore_of_hdr zs_mem_hdr1)) rfl

private theorem zs_lookup_hintU32 : lookupFn cecLinkedMod "cec_hint_u32" [i64] [.bool, i32] =
    some fnHintU32.body :=
  zs_cecLinked_lookupFn (zs_mem_cecLinked_of_cecCore (zs_mem_cecCore_of_hdr zs_mem_hdr3)) rfl

private theorem zs_lookup_initKitten : lookupFn cecLinkedMod "cec_init_kitten" [i64] [.bool] =
    some fnInitKitten.body :=
  zs_cecLinked_lookupFn (zs_mem_cecLinked_of_cecCore (zs_mem_cecCore_of_cone zs_mem_cone3)) rfl

private theorem zs_lookup_coneDimacsBytes :
    lookupFn cecLinkedMod "cec_cone_dimacs_bytes" [i64, i32, i32, i32, i32] [i64] =
      some fnConeDimacsBytes.body :=
  zs_cecLinked_lookupFn (zs_mem_cecLinked_of_cecCore (zs_mem_cecCore_of_cone zs_mem_cone6)) rfl

private theorem zs_lookup_writeConeDimacs :
    lookupFn cecLinkedMod "cec_write_cone_dimacs" [i64, i32, i32, i32, i32] [i64] =
      some fnWriteConeDimacs.body :=
  zs_cecLinked_lookupFn (zs_mem_cecLinked_of_cecCore (zs_mem_cecCore_of_cone zs_mem_cone7)) rfl

private theorem zs_lookup_evalOrigCex :
    lookupFn cecLinkedMod "cec_eval_orig_cex" [i64, i32, i64] [.bool] =
      some fnEvalOrigCex.body :=
  zs_cecLinked_lookupFn (zs_mem_cecLinked_of_cecCore (zs_mem_cecCore_of_drv zs_mem_drv5)) rfl

private theorem zs_kitten_mem_kissat {fn : Fn} (h : fn ∈ Kitten.fns) : fn ∈ kissatModule.fns := by
  change fn ∈ kissatFns; unfold kissatFns; simp [h]

private theorem zs_lookup_kittenMaxVars :
    lookupFn cecLinkedMod "kitten_max_vars" [i64] [i64] = some fnKittenMaxVars.body :=
  zs_cecLinked_lookupFn (List.mem_append_left _ (List.mem_append_left _
    (zs_kitten_mem_kissat List.mem_cons_self))) rfl

private theorem zs_lookup_initWs :
    lookupFn cecLinkedMod "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64] =
      some fnInitWs.body :=
  zs_cecLinked_lookupFn (List.mem_append_left _ (List.mem_append_left _
    zs_fnInitWsLit_mem)) rfl

private theorem zs_lookup_solveBytes :
    lookupFn cecLinkedMod "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] =
      some fnSolveBytesLit.body :=
  zs_cecLinked_lookupFn (List.mem_append_left _ (List.mem_append_left _
    zsFnSolveBytes_mem)) rfl

private theorem zs_loadInt_of_loadVal {m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : loadVal m t a = some v) : ∃ i, m.loadInt a t.bytes = some i := by
  unfold loadVal at h
  cases hl : m.loadInt a t.bytes with
  | none => rw [hl] at h; cases h
  | some i => exact ⟨i, rfl⟩

private theorem zs_loadInt_of_mapped {m : Mem 64} {a : BitVec 64} {n : Nat}
    (h : ∀ j < n, (m.get? (a + BitVec.ofNat 64 j)).isSome = true) :
    ∃ i, m.loadInt a n = some i := by
  rw [mem_loadInt_def]
  have haux : ∀ (l : List Nat), (∀ k ∈ l, (m.get? (a + BitVec.ofNat 64 k)).isSome = true) →
      ∃ bs, (l.map fun k => m.get? (a + BitVec.ofNat 64 k)).mapM id = some bs := by
    intro l; induction l with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons k ks ih =>
      intro hk
      have hk0 := hk k List.mem_cons_self
      cases hg : m.get? (a + BitVec.ofNat 64 k) with
      | none => rw [hg] at hk0; cases hk0
      | some b =>
        obtain ⟨bs, hbs⟩ := ih (fun x hx => hk x (List.mem_cons_of_mem _ hx))
        exact ⟨b :: bs, by rw [List.map_cons, List.mapM_cons, hg, hbs]; rfl⟩
  obtain ⟨bs, hbs⟩ := haux (List.range n) (fun k hk => h k (List.mem_range.mp hk))
  rw [mem_loadBytes_def, hbs]; exact ⟨_, rfl⟩

private theorem zs_cecRd32At_true_le {fuel : Nat} {pos endPtr : BitVec 64} {m m' : Mem 64}
    {v : BitVec 32}
    (h : interpFn cecLinkedMod fuel fnRd32At (pos, endPtr, ()) m = .ok (true, v, ()) m') :
    pos.toNat ≤ endPtr.toNat ∧ 4 ≤ endPtr.toNat - pos.toNat := by
  have hwf : fnRd32At.body.Wf := LeanQbe.T.Examples.Cec.Src.Header.fns_wf fnRd32At zs_mem_hdr1
  have hwp := zs_interpFn_to_wp_runEnv hwf (by t_kernel_rfl) h
  simp only [Func.wp, fnRd32At, LeanQbe.T.Examples.Cec.Src.Header.cec_rd32_at_body,
    wp_let_cmp_eq, wp_let_sub_eq, wp_jnz, wp_ret, vals_nil, vals_cons,
    Arg.val_var, Arg.val_imm, liftCmp, lift2, cast_eq, CmpOp.evalBits] at hwp
  cases hgt : endPtr.ult pos with
  | true =>
    have hf := hwp.1 hgt
    cases hf.1
  | false =>
    have hle : pos.toNat ≤ endPtr.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hgt; omega
    have hsub := hwp.2 hgt
    cases hlt4 : (endPtr - pos).ult 4#64 with
    | true =>
      have hf := hsub.1 hlt4
      cases hf.1
    | false =>
      simp only [BitVec.ult, decide_eq_false_iff_not] at hlt4
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)] at hlt4
      exact ⟨hle, by change ¬ endPtr.toNat - pos.toNat < 4 at hlt4; omega⟩

private theorem zs_cecRd32At_zero_false (m : Mem 64) :
    ∃ f, interpFn cecLinkedMod f fnRd32At (0#64, 0#64, ()) m = .ok (false, 0#32, ()) m := by
  have hwf : fnRd32At.body.Wf := LeanQbe.T.Examples.Cec.Src.Header.fns_wf fnRd32At zs_mem_hdr1
  have hwp : Func.wp (fun _ _ _ _ _ _ _ => False) fnRd32At.body (0#64, 0#64, ()) m
      (fun r mv => r = (false, 0#32, ()) ∧ mv = m) (fun _ _ _ _ => False) := by
    simp only [Func.wp, fnRd32At, LeanQbe.T.Examples.Cec.Src.Header.cec_rd32_at_body,
      wp_let_cmp_eq, wp_let_sub_eq, wp_jnz, wp_ret, vals_nil, vals_cons,
      Arg.val_var, Arg.val_imm, liftCmp, lift2, cast_eq, CmpOp.evalBits]
    have h0 : (0#64 : BitVec 64).ult 0#64 = false := rfl
    have h4 : ((0#64 : BitVec 64) - 0#64).ult 4 = true := rfl
    rw [h0, h4]
    exact ⟨fun h => (by cases h), fun _ => ⟨fun _ => ⟨rfl, trivial⟩, fun h => (by cases h)⟩⟩
  have hren := Func.renorm_spec hwf hwp
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
  obtain ⟨f, res, hrun, hne, hok⟩ := wp_terminates_flat
    (M := cecLinkedMod) (fun _ _ _ _ _ _ _ h => False.elim h)
    (fun r mv => r = (false, 0#32, ()) ∧ mv = m) (fun _ _ _ _ => False)
    (reifyFunc fnRd32At.body) (by t_kernel_rfl) [] []
    (pushTup (as := [i64, i64]) (0#64, 0#64, ()) []) m .nil hren
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim hok
  | ok r mv => rcases hok with ⟨rfl, rfl⟩; exact ⟨f, hrun⟩

private theorem zs_cecOuter_r2_slot_store {mode : ZSCecMode} {wh : Bool} {dimOff dimCap : Nat}
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair (zsCecOuterCfg mode wh) ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ m₁ m₂)
    (hinv : ZSCecOuterInv mode wh dimOff dimCap ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {off : Nat} {vk : ZSRKind} {v₁ v₂ : Val t} {i₁ i₂ : Int}
    (hchk : zsCheckStoreAddrHdr (zsCecOuterCfg mode wh) t vk (.hdr 2 off off 0) = true)
    (hdisj_prot : ∀ j < t.bytes,
      ¬ ((8 ≤ off + j ∧ off + j < 16) ∨ (136 ≤ off + j ∧ off + j < 152) ∨
         (220 ≤ off + j ∧ off + j < 224)))
    (hoff_le : off + t.bytes ≤ 240)
    (hv : ZSValRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ vk t v₁ v₂)
    (hi₁ : m₁.loadInt (ρ₁.base 2 + BitVec.ofNat 64 off) t.bytes = some i₁)
    (hi₂ : m₂.loadInt (ρ₂.base 2 + BitVec.ofNat 64 off) t.bytes = some i₂) :
    ZSMemRel (zsCecOuterCfg mode wh) ρ₁ ρ₂
      (storeMem m₁ t (ρ₁.base 2 + BitVec.ofNat 64 off) v₁)
      (storeMem m₂ t (ρ₂.base 2 + BitVec.ofNat 64 off) v₂) ∧
    ZSCecOuterInv mode wh dimOff dimCap ρ₁ ρ₂
      (storeMem m₁ t (ρ₁.base 2 + BitVec.ofNat 64 off) v₁)
      (storeMem m₂ t (ρ₂.base 2 + BitVec.ofNat 64 off) v₂) := by
  have h2_lt : 2 < (zsCecOuterCfg mode wh).numRegions := by cases mode <;> cases wh <;> decide
  have hsz2 : 240 ≤ ρ₁.size 2 :=
    hvp.valid₁.structSize 2 h2_lt (zsCecOuterCtxDesc mode wh) (by cases mode <;> rfl)
  have hsz2_2 : 240 ≤ ρ₂.size 2 := (hvp.sameSize 2 h2_lt) ▸ hsz2
  have ha : ZSValRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ (.hdr 2 off off 0) i64
      (ρ₁.base 2 + BitVec.ofNat 64 off) (ρ₂.base 2 + BitVec.ofNat 64 off) :=
    ⟨h2_lt, off, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩
  refine ⟨zs_store_reloc_hdr_sound hvp hm hchk hv ha hi₁ hi₂,
    zs_cecOuter_inv_of_r2_eq hinv
      (fun p hp => zs_storeMem_isSome_mono (hinv.fullMapped₁ p hp)) ?_⟩
  intro o ho hprot
  constructor
  · apply zs_storeMem_get?_ne; intro j hj heq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
    have hidx := hvp.valid₁.add_ofNat_inj h2_lt (by omega) (by omega) heq
    exact hdisj_prot j hj (by rw [hidx]; exact hprot)
  · apply zs_storeMem_get?_ne; intro j hj heq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
    have hidx := hvp.valid₂.add_ofNat_inj h2_lt (by omega) (by omega) heq
    exact hdisj_prot j hj (by rw [hidx]; exact hprot)

private theorem zs_cx_eq_base2 {mode : ZSCecMode} {wh : Bool} {ρ₁ ρ₂ : Placement}
    {cx₁ cx₂ : BitVec 64}
    (h : ZSValRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ zsCecCxPtr i64 cx₁ cx₂) :
    cx₁ = ρ₁.base 2 ∧ cx₂ = ρ₂.base 2 := by
  rcases h with ⟨_, o, h1, h2, _, _, rfl, rfl⟩
  have ho : o = 0 := by omega
  subst ho; exact ⟨BitVec.add_zero _, BitVec.add_zero _⟩

private theorem zs_r2_hdr_rel {mode : ZSCecMode} {wh : Bool} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair (zsCecOuterCfg mode wh) ρ₁ ρ₂) {off : Nat} (hoff : off ≤ 240) :
    ZSValRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ (.hdr 2 off off 0) i64
      (ρ₁.base 2 + BitVec.ofNat 64 off) (ρ₂.base 2 + BitVec.ofNat 64 off) := by
  have h2_lt : 2 < (zsCecOuterCfg mode wh).numRegions := by cases mode <;> cases wh <;> decide
  have hsz2 : 240 ≤ ρ₁.size 2 :=
    hvp.valid₁.structSize 2 h2_lt (zsCecOuterCtxDesc mode wh) (by cases mode <;> rfl)
  exact ⟨h2_lt, off, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩

/-! ## 2. Semantic Callees 1 & 2: `cec_next_u32` and `cec_hint_u32` -/

private theorem zs_cecNextU32_lockstep (mode : ZSCecMode) (wh : Bool) (dimOff dimCap : Nat) :
    ZSFnLockstepGoodAnyInv (zsCecOuterCfg mode wh) cecLinkedMod fnNextU32
      ⟨[zsCecCxPtr], [zsCecScal, zsCecScal]⟩ (ZSCecOuterInv mode wh dimOff dimCap) := by
  intro ρ₁ ρ₂ hg fuel₁ ⟨cx₁, ⟨⟩⟩ ⟨cx₂, ⟨⟩⟩ m₁ m₂ ⟨ok₁, v₁, ⟨⟩⟩ m₁'
    ⟨hcx, _⟩ hm hinv h1 hne2
  obtain ⟨rfl, rfl⟩ := zs_cx_eq_base2 hcx
  have hvp := hg.toValidPair
  have hwf : fnNextU32.body.Wf := LeanQbe.T.Examples.Cec.Src.Header.fns_wf fnNextU32 zs_mem_hdr2
  have hwp1 := zs_interpFn_to_wp_runEnv hwf (by t_kernel_rfl) h1
  simp only [Func.wp, fnNextU32, LeanQbe.T.Examples.Cec.Src.Header.cec_next_u32_body,
    wp_let_add_eq, wp_load, Arg.val_var, Arg.val_imm, lift2] at hwp1
  obtain ⟨pos₁, hlp1, end₁, hle1, P_c, X_c, hcall1, hP_c, hX_c⟩ := hwp1
  have hchk24 : zsCheckLoadAddrHdr (zsCecOuterCfg mode wh) i64 (.hdr 2 24 24 0) =
      some (.ptr 0 (.bnd 0)) := by cases mode <;> cases wh <;> t_kernel_rfl
  have hchk32 : zsCheckLoadAddrHdr (zsCecOuterCfg mode wh) i64 (.hdr 2 32 32 0) =
      some (.ptr 0 (.bnd 0)) := by cases mode <;> cases wh <;> t_kernel_rfl
  have hchk_st24 : zsCheckStoreAddrHdr (zsCecOuterCfg mode wh) i64 (.ptr 0 (.bnd 0))
      (.hdr 2 24 24 0) = true := by cases mode <;> cases wh <;> t_kernel_rfl
  have ha24 := zs_r2_hdr_rel hvp (off := 24) (by decide)
  have ha32 := zs_r2_hdr_rel hvp (off := 32) (by decide)
  obtain ⟨pos₂, hlp2⟩ := zs_loadVal_hdr_isSome hvp hm hchk24 ha24 hlp1
  have hpos_rel := zs_load_reloc_hdr_sound hvp hm hchk24 ha24 hlp1 hlp2
  obtain ⟨end₂, hle2⟩ := zs_loadVal_hdr_isSome hvp hm hchk32 ha32 hle1
  have hend_rel := zs_load_reloc_hdr_sound hvp hm hchk32 ha32 hle1 hle2
  obtain ⟨fc1, ⟨ok_c, v_c, ⟨⟩⟩, m_c1, hrun_c1, hPc1⟩ := zs_runEnv_elim zs_lookup_rd32At hcall1 hX_c
  dsimp only [vals, Arg.val] at hrun_c1
  have hcont1 := hP_c (ok_c, v_c, ()) m_c1 hPc1
  simp only [wp_jnz, wp_ret, wp_let_add_eq, wp_load, wp_store, vals_nil, vals_cons,
    Arg.val_var, Arg.val_imm, lift2] at hcont1
  have hwp2 : Func.wp (zsMayUbEnv cecLinkedMod) fnNextU32.body (ρ₂.base 2, ()) m₂
      (fun r₂ m₂' =>
        ZSTupValRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ [zsCecScal, zsCecScal] [.bool, i32]
          (ok₁, v₁, ()) r₂ ∧
        ZSMemRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ m₁' m₂' ∧
        ZSCecOuterInv mode wh dimOff dimCap ρ₁ ρ₂ m₁' m₂') (fun _ _ _ _ => False) := by
    simp only [Func.wp, fnNextU32, LeanQbe.T.Examples.Cec.Src.Header.cec_next_u32_body,
      wp_let_add_eq, wp_load, Arg.val_var, Arg.val_imm, lift2]
    refine ⟨pos₂, hlp2, end₂, hle2,
      fun r_c2 m_c2 => r_c2 = (ok_c, v_c, ()) ∧
        ZSMemRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ m_c1 m_c2 ∧
        ZSCecOuterInv mode wh dimOff dimCap ρ₁ ρ₂ m_c1 m_c2,
      fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => h⟩
    · refine ⟨fnRd32At.body, zs_lookup_rd32At, fun hne_sub => ?_⟩
      dsimp only [vals, Arg.val] at hne_sub ⊢
      obtain ⟨fc2, ⟨ok_c2, v_c2, ⟨⟩⟩, m_c2, hr2, ⟨⟨rfl, _⟩, ⟨rfl, _⟩, _⟩, hm_c, hinv_c⟩ :=
        zs_cecRd32At_lockstep_r0 mode wh dimOff dimCap ρ₁ ρ₂ hg fc1 (pos₁, end₁, ()) (pos₂, end₂,
          ())
          m₁ m₂ (ok_c, v_c, ()) m_c1 ⟨hpos_rel, hend_rel, trivial⟩ hm hinv hrun_c1 hne_sub
      exact ⟨fc2, (ok_c, v_c, ()), m_c2, hr2, rfl, hm_c, hinv_c⟩
    · rintro ⟨ok_c', v_c', ⟨⟩⟩ m_c2 ⟨heq_c, hm_c, hinv_c⟩
      cases heq_c
      simp only [wp_jnz, wp_ret, wp_let_add_eq, wp_load, wp_store, vals_nil, vals_cons,
        Arg.val_var, Arg.val_imm, lift2]
      cases ok_c with
      | false =>
        rcases hcont1.2 rfl with ⟨heq_r, rfl⟩
        cases heq_r
        exact ⟨fun h => (by cases h), fun _ => ⟨⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩, trivial⟩, hm_c,
          hinv_c⟩⟩
      | true =>
        obtain ⟨pos₁', hlp1', ⟨i1, hi1⟩, heq_r, rfl⟩ := hcont1.1 rfl
        cases heq_r
        obtain ⟨pos₂', hlp2'⟩ := zs_loadVal_hdr_isSome hvp hm_c hchk24 ha24 hlp1'
        have hpos'_rel := zs_load_reloc_hdr_sound hvp hm_c hchk24 ha24 hlp1' hlp2'
        obtain ⟨i2, hi2⟩ := zs_loadInt_of_loadVal hlp2'
        -- From `cec_rd32_at` returning `true`, `pos₁ ≤ end₁` and `4 ≤ end₁ - pos₁`.
        -- Also `pos₁'` was loaded from `cx + 24`, same as `pos₁` since `cec_rd32_at` is read-only!
        -- Actually even cleaner: we get `pos₁'`'s offset bound directly from `hpos'_rel` if `pos₁'
        -- = pos₁`!
        have hrd_le := zs_cecRd32At_true_le hrun_c1
        -- `cec_rd32_at` only reads `R0` (zero stores!), so `m_c1 = m₁`!
        have hmc1_eq : m_c1 = m₁ := by
          have hwf_at : fnRd32At.body.Wf :=
              LeanQbe.T.Examples.Cec.Src.Header.fns_wf fnRd32At zs_mem_hdr1
          have hwp_at := zs_interpFn_to_wp_runEnv hwf_at (by t_kernel_rfl) hrun_c1
          simp only [Func.wp, fnRd32At, LeanQbe.T.Examples.Cec.Src.Header.cec_rd32_at_body,
            wp_let_cmp_eq, wp_let_sub_eq, wp_jnz, wp_ret, vals_nil, vals_cons,
            Arg.val_var, Arg.val_imm, liftCmp, lift2, cast_eq, CmpOp.evalBits] at hwp_at
          have h1 : end₁.ult pos₁ = false := by
            simp only [BitVec.ult, decide_eq_false_iff_not]; omega
          have h2 : (end₁ - pos₁).ult 4#64 = false := by
            simp only [BitVec.ult, decide_eq_false_iff_not,
              show (4#64 : BitVec 64).toNat = 4 from rfl]
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hrd_le.1)]; omega
          obtain ⟨P_rd, X_rd, hcall_rd, hP_rd, hX_rd⟩ := (hwp_at.2 h1).2 h2
          obtain ⟨f_rd, r_rd, m_rd, hrun_rd, hPrd⟩ := zs_runEnv_elim zs_lookup_rd32 hcall_rd hX_rd
          have hcont_rd := hP_rd r_rd m_rd hPrd
          have hwf0 : LeanQbe.T.Examples.Cec.Src.Header.cec_rd32_body.Wf :=
            LeanQbe.T.Examples.Cec.Src.Header.fns_wf _ zs_mem_hdr0
          have hwp0 := zs_interpFn_to_wp_runEnv (fn := ⟨"cec_rd32", [i64], [i32],
            LeanQbe.T.Examples.Cec.Src.Header.cec_rd32_body⟩) hwf0 (by t_kernel_rfl) hrun_rd
          dsimp only [Func.wp, LeanQbe.T.Examples.Cec.Src.Header.cec_rd32_body,
            wp_let, Op.wp, OpCode.wp, wp_load, wp_ret, vals, Arg.val] at hwp0
          rcases hwp0 with ⟨_, _, _, _, _, _, _, _, _, rfl⟩
          exact hcont_rd.2.symm
        subst hmc1_eq
        have hpeq : pos₁' = pos₁ := Option.some.inj (hlp1'.symm.trans hlp1)
        subst hpeq
        have hpeq2 : pos₂' = pos₂ := by
          obtain ⟨_, o1, _, _, hp1, hp2⟩ := hpos_rel
          obtain ⟨_, o1', _, _, hp1', hp2'⟩ := hpos'_rel
          have ho := hvp.valid₁.add_ofNat_inj (by cases mode <;> cases wh <;> decide)
            (by omega) (by omega) (hp1.symm.trans hp1')
          subst ho; exact hp2'.trans hp2.symm
        subst hpeq2
        rcases hpos_rel with ⟨hr0, op, _, hop_le, rfl, rfl⟩
        rcases hend_rel with ⟨_, oe, _, hoe_le, rfl, rfl⟩
        have hfit0 := hvp.valid₁.fits 0 hr0
        have hp_tn : (ρ₁.base 0 + BitVec.ofNat 64 op).toNat = (ρ₁.base 0).toNat + op :=
          hvp.valid₁.add_ofNat_toNat hr0 hop_le
        have he_tn : (ρ₁.base 0 + BitVec.ofNat 64 oe).toNat = (ρ₁.base 0).toNat + oe :=
          hvp.valid₁.add_ofNat_toNat hr0 hoe_le
        rw [hp_tn, he_tn] at hrd_le
        have hv_rel : ZSValRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ (.ptr 0 (.bnd 0)) i64
            (ρ₁.base 0 + BitVec.ofNat 64 op + 4#64) (ρ₂.base 0 + BitVec.ofNat 64 op + 4#64) :=
          ⟨hr0, op + 4, Nat.zero_le _, by omega,
            by rw [BitVec.add_assoc, show BitVec.ofNat 64 op + 4#64 = BitVec.ofNat 64 (op + 4) by
              rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]],
            by rw [BitVec.add_assoc, show BitVec.ofNat 64 op + 4#64 = BitVec.ofNat 64 (op + 4) by
              rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]]⟩
        obtain ⟨hm', hinv'⟩ := zs_cecOuter_r2_slot_store hvp hm_c hinv_c hchk_st24
          (fun j hj => by change j < 8 at hj; omega) (by decide) hv_rel hi1 hi2
        exact ⟨fun _ => ⟨_, hlp2', ⟨i2, hi2⟩,
          ⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩, trivial⟩, hm', hinv'⟩, fun h => (by cases h)⟩
  obtain ⟨f₂, r₂, m₂', hr₂, hret, hm', hinv'⟩ :=
    zs_wp_mayUb_to_interpFn hwf (by t_kernel_rfl) hwp2 hne2
  exact ⟨f₂, r₂, m₂', hr₂, hret, hm', hinv'⟩

private theorem zs_cecHintU32_lockstep (mode : ZSCecMode) (wh : Bool) (dimOff dimCap : Nat) :
    ZSFnLockstepGoodAnyInv (zsCecOuterCfg mode wh) cecLinkedMod fnHintU32
      ⟨[zsCecCxPtr], [zsCecScal, zsCecScal]⟩ (ZSCecOuterInv mode wh dimOff dimCap) := by
  intro ρ₁ ρ₂ hg fuel₁ ⟨cx₁, ⟨⟩⟩ ⟨cx₂, ⟨⟩⟩ m₁ m₂ ⟨ok₁, v₁, ⟨⟩⟩ m₁'
    ⟨hcx, _⟩ hm hinv h1 hne2
  obtain ⟨rfl, rfl⟩ := zs_cx_eq_base2 hcx
  have hvp := hg.toValidPair
  have hwf : fnHintU32.body.Wf := LeanQbe.T.Examples.Cec.Src.Header.fns_wf fnHintU32 zs_mem_hdr3
  have hwp1 := zs_interpFn_to_wp_runEnv hwf (by t_kernel_rfl) h1
  simp only [Func.wp, fnHintU32, LeanQbe.T.Examples.Cec.Src.Header.cec_hint_u32_body,
    wp_let_add_eq, wp_load, Arg.val_var, Arg.val_imm, lift2] at hwp1
  obtain ⟨pos₁, hlp1, end₁, hle1, P_c, X_c, hcall1, hP_c, hX_c⟩ := hwp1
  cases wh with
  | false =>
    have hchk48 : zsCheckLoadAddrHdr (zsCecOuterCfg mode false) i64 (.hdr 2 48 48 0) =
        some (.scal (.range 0 0 1)) := by cases mode <;> t_kernel_rfl
    have hchk56 : zsCheckLoadAddrHdr (zsCecOuterCfg mode false) i64 (.hdr 2 56 56 0) =
        some (.scal (.range 0 0 1)) := by cases mode <;> t_kernel_rfl
    have ha48 := zs_r2_hdr_rel hvp (off := 48) (by decide)
    have ha56 := zs_r2_hdr_rel hvp (off := 56) (by decide)
    obtain ⟨pos₂, hlp2⟩ := zs_loadVal_hdr_isSome hvp hm hchk48 ha48 hlp1
    obtain ⟨rfl, _, hp0, _⟩ := zs_load_reloc_hdr_sound hvp hm hchk48 ha48 hlp1 hlp2
    obtain ⟨end₂, hle2⟩ := zs_loadVal_hdr_isSome hvp hm hchk56 ha56 hle1
    obtain ⟨rfl, _, he0, _⟩ := zs_load_reloc_hdr_sound hvp hm hchk56 ha56 hle1 hle2
    have hpz : pos₁ = 0#64 := BitVec.eq_of_toNat_eq (by change pos₁.toNat = 0; omega)
    have hez : end₁ = 0#64 := BitVec.eq_of_toNat_eq (by change end₁.toNat = 0; omega)
    subst hpz; subst hez
    obtain ⟨fc1, r_c1, m_c1, hrun_c1, hPc1⟩ := zs_runEnv_elim zs_lookup_rd32At hcall1 hX_c
    dsimp only [vals, Arg.val] at hrun_c1
    obtain ⟨f0, hr0⟩ := zs_cecRd32At_zero_false m₁
    obtain ⟨hrc_eq, hmc_eq⟩ := interpFn_ok_eq hrun_c1 hr0
    rw [hrc_eq, hmc_eq] at hPc1
    have hcont0 := hP_c (false, 0#32, ()) m₁ hPc1
    simp only [wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm] at hcont0
    rcases hcont0.2 trivial with ⟨heq_r, rfl⟩
    cases heq_r
    have hwp2 : Func.wp (zsMayUbEnv cecLinkedMod) fnHintU32.body (ρ₂.base 2, ()) m₂
        (fun r₂ m₂' => r₂ = (false, 0#32, ()) ∧ m₂' = m₂) (fun _ _ _ _ => False) := by
      simp only [Func.wp, fnHintU32, LeanQbe.T.Examples.Cec.Src.Header.cec_hint_u32_body,
        wp_let_add_eq, wp_load, Arg.val_var, Arg.val_imm, lift2]
      refine ⟨0#64, hlp2, 0#64, hle2,
        fun r_c2 m_c2 => r_c2 = (false, 0#32, ()) ∧ m_c2 = m₂,
        fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => h⟩
      · refine ⟨fnRd32At.body, zs_lookup_rd32At, fun _ => ?_⟩
        obtain ⟨f0', hr0'⟩ := zs_cecRd32At_zero_false m₂
        exact ⟨f0', (false, 0#32, ()), m₂, hr0', rfl, rfl⟩
      · rintro _ _ ⟨rfl, rfl⟩
        simp only [wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm]
        exact ⟨fun h => (by cases h), fun _ => ⟨rfl, trivial⟩⟩
    obtain ⟨f₂, r₂, m₂', hr₂, rfl, hmeq2⟩ :=
      zs_wp_mayUb_to_interpFn hwf (by t_kernel_rfl) hwp2 hne2
    rw [hmeq2] at hr₂
    exact ⟨f₂, (false, 0#32, ()), m₂, hr₂, ⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩, trivial⟩, hm, hinv⟩
  | true =>
    have hchk48 : zsCheckLoadAddrHdr (zsCecOuterCfg mode true) i64 (.hdr 2 48 48 0) =
        some (.ptr 1 (.bnd 0)) := by cases mode <;> t_kernel_rfl
    have hchk56 : zsCheckLoadAddrHdr (zsCecOuterCfg mode true) i64 (.hdr 2 56 56 0) =
        some (.ptr 1 (.bnd 0)) := by cases mode <;> t_kernel_rfl
    have hchk_st48 : zsCheckStoreAddrHdr (zsCecOuterCfg mode true) i64 (.ptr 1 (.bnd 0))
        (.hdr 2 48 48 0) = true := by cases mode <;> t_kernel_rfl
    have ha48 := zs_r2_hdr_rel hvp (off := 48) (by decide)
    have ha56 := zs_r2_hdr_rel hvp (off := 56) (by decide)
    obtain ⟨pos₂, hlp2⟩ := zs_loadVal_hdr_isSome hvp hm hchk48 ha48 hlp1
    have hpos_rel := zs_load_reloc_hdr_sound hvp hm hchk48 ha48 hlp1 hlp2
    obtain ⟨end₂, hle2⟩ := zs_loadVal_hdr_isSome hvp hm hchk56 ha56 hle1
    have hend_rel := zs_load_reloc_hdr_sound hvp hm hchk56 ha56 hle1 hle2
    obtain ⟨fc1, ⟨ok_c, v_c, ⟨⟩⟩, m_c1, hrun_c1, hPc1⟩ :=
        zs_runEnv_elim zs_lookup_rd32At hcall1 hX_c
    dsimp only [vals, Arg.val] at hrun_c1
    have hcont1 := hP_c (ok_c, v_c, ()) m_c1 hPc1
    simp only [wp_jnz, wp_ret, wp_let_add_eq, wp_load, wp_store, vals_nil, vals_cons,
      Arg.val_var, Arg.val_imm, lift2] at hcont1
    have hwp2 : Func.wp (zsMayUbEnv cecLinkedMod) fnHintU32.body (ρ₂.base 2, ()) m₂
        (fun r₂ m₂' =>
          ZSTupValRel (zsCecOuterCfg mode true) ρ₁ ρ₂ [zsCecScal, zsCecScal] [.bool, i32]
            (ok₁, v₁, ()) r₂ ∧
          ZSMemRel (zsCecOuterCfg mode true) ρ₁ ρ₂ m₁' m₂' ∧
          ZSCecOuterInv mode true dimOff dimCap ρ₁ ρ₂ m₁' m₂') (fun _ _ _ _ => False) := by
      simp only [Func.wp, fnHintU32, LeanQbe.T.Examples.Cec.Src.Header.cec_hint_u32_body,
        wp_let_add_eq, wp_load, Arg.val_var, Arg.val_imm, lift2]
      refine ⟨pos₂, hlp2, end₂, hle2,
        fun r_c2 m_c2 => r_c2 = (ok_c, v_c, ()) ∧
          ZSMemRel (zsCecOuterCfg mode true) ρ₁ ρ₂ m_c1 m_c2 ∧
          ZSCecOuterInv mode true dimOff dimCap ρ₁ ρ₂ m_c1 m_c2,
        fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => h⟩
      · refine ⟨fnRd32At.body, zs_lookup_rd32At, fun hne_sub => ?_⟩
        dsimp only [vals, Arg.val] at hne_sub ⊢
        obtain ⟨fc2, ⟨ok_c2, v_c2, ⟨⟩⟩, m_c2, hr2, ⟨⟨rfl, _⟩, ⟨rfl, _⟩, _⟩, hm_c, hinv_c⟩ :=
          zs_cecRd32At_lockstep_r1 mode dimOff dimCap ρ₁ ρ₂ hg fc1 (pos₁, end₁, ()) (pos₂, end₂, ())
            m₁ m₂ (ok_c, v_c, ()) m_c1 ⟨hpos_rel, hend_rel, trivial⟩ hm hinv hrun_c1 hne_sub
        exact ⟨fc2, (ok_c, v_c, ()), m_c2, hr2, rfl, hm_c, hinv_c⟩
      · rintro ⟨ok_c', v_c', ⟨⟩⟩ m_c2 ⟨heq_c, hm_c, hinv_c⟩
        cases heq_c
        simp only [wp_jnz, wp_ret, wp_let_add_eq, wp_load, wp_store, vals_nil, vals_cons,
          Arg.val_var, Arg.val_imm, lift2]
        cases ok_c with
        | false =>
          rcases hcont1.2 rfl with ⟨heq_r, rfl⟩
          cases heq_r
          exact ⟨fun h => (by cases h), fun _ => ⟨⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩, trivial⟩, hm_c,
            hinv_c⟩⟩
        | true =>
          obtain ⟨pos₁', hlp1', ⟨i1, hi1⟩, heq_r, rfl⟩ := hcont1.1 rfl
          cases heq_r
          obtain ⟨pos₂', hlp2'⟩ := zs_loadVal_hdr_isSome hvp hm_c hchk48 ha48 hlp1'
          have hpos'_rel := zs_load_reloc_hdr_sound hvp hm_c hchk48 ha48 hlp1' hlp2'
          obtain ⟨i2, hi2⟩ := zs_loadInt_of_loadVal hlp2'
          have hrd_le := zs_cecRd32At_true_le hrun_c1
          have hmc1_eq : m_c1 = m₁ := by
            have hwf_at : fnRd32At.body.Wf :=
                LeanQbe.T.Examples.Cec.Src.Header.fns_wf fnRd32At zs_mem_hdr1
            have hwp_at := zs_interpFn_to_wp_runEnv hwf_at (by t_kernel_rfl) hrun_c1
            simp only [Func.wp, fnRd32At, LeanQbe.T.Examples.Cec.Src.Header.cec_rd32_at_body,
              wp_let_cmp_eq, wp_let_sub_eq, wp_jnz, wp_ret, vals_nil, vals_cons,
              Arg.val_var, Arg.val_imm, liftCmp, lift2, cast_eq, CmpOp.evalBits] at hwp_at
            have h1 : end₁.ult pos₁ = false := by
              simp only [BitVec.ult, decide_eq_false_iff_not]; omega
            have h2 : (end₁ - pos₁).ult 4#64 = false := by
              simp only [BitVec.ult, decide_eq_false_iff_not,
                show (4#64 : BitVec 64).toNat = 4 from rfl]
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hrd_le.1)]; omega
            obtain ⟨P_rd, X_rd, hcall_rd, hP_rd, hX_rd⟩ := (hwp_at.2 h1).2 h2
            obtain ⟨f_rd, r_rd, m_rd, hrun_rd, hPrd⟩ := zs_runEnv_elim zs_lookup_rd32 hcall_rd hX_rd
            have hcont_rd := hP_rd r_rd m_rd hPrd
            have hwf0 : LeanQbe.T.Examples.Cec.Src.Header.cec_rd32_body.Wf :=
              LeanQbe.T.Examples.Cec.Src.Header.fns_wf _ zs_mem_hdr0
            have hwp0 := zs_interpFn_to_wp_runEnv (fn := ⟨"cec_rd32", [i64], [i32],
              LeanQbe.T.Examples.Cec.Src.Header.cec_rd32_body⟩) hwf0 (by t_kernel_rfl) hrun_rd
            dsimp only [Func.wp, LeanQbe.T.Examples.Cec.Src.Header.cec_rd32_body,
              wp_let, Op.wp, OpCode.wp, wp_load, wp_ret, vals, Arg.val] at hwp0
            rcases hwp0 with ⟨_, _, _, _, _, _, _, _, _, rfl⟩
            exact hcont_rd.2.symm
          subst hmc1_eq
          have hpeq : pos₁' = pos₁ := Option.some.inj (hlp1'.symm.trans hlp1)
          subst hpeq
          have hpeq2 : pos₂' = pos₂ := by
            obtain ⟨_, o1, _, _, hp1, hp2⟩ := hpos_rel
            obtain ⟨_, o1', _, _, hp1', hp2'⟩ := hpos'_rel
            have ho := hvp.valid₁.add_ofNat_inj (by cases mode <;> decide)
              (by omega) (by omega) (hp1.symm.trans hp1')
            subst ho; exact hp2'.trans hp2.symm
          subst hpeq2
          rcases hpos_rel with ⟨hr1, op, _, hop_le, rfl, rfl⟩
          rcases hend_rel with ⟨_, oe, _, hoe_le, rfl, rfl⟩
          have hp_tn : (ρ₁.base 1 + BitVec.ofNat 64 op).toNat = (ρ₁.base 1).toNat + op :=
            hvp.valid₁.add_ofNat_toNat hr1 hop_le
          have he_tn : (ρ₁.base 1 + BitVec.ofNat 64 oe).toNat = (ρ₁.base 1).toNat + oe :=
            hvp.valid₁.add_ofNat_toNat hr1 hoe_le
          rw [hp_tn, he_tn] at hrd_le
          have hv_rel : ZSValRel (zsCecOuterCfg mode true) ρ₁ ρ₂ (.ptr 1 (.bnd 0)) i64
              (ρ₁.base 1 + BitVec.ofNat 64 op + 4#64) (ρ₂.base 1 + BitVec.ofNat 64 op + 4#64) :=
            ⟨hr1, op + 4, Nat.zero_le _, by omega,
              by rw [BitVec.add_assoc, show BitVec.ofNat 64 op + 4#64 = BitVec.ofNat 64 (op + 4) by
                rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]],
              by rw [BitVec.add_assoc, show BitVec.ofNat 64 op + 4#64 = BitVec.ofNat 64 (op + 4) by
                rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]]⟩
          obtain ⟨hm', hinv'⟩ := zs_cecOuter_r2_slot_store hvp hm_c hinv_c hchk_st48
            (fun j hj => by change j < 8 at hj; omega) (by decide) hv_rel hi1 hi2
          exact ⟨fun _ => ⟨_, hlp2', ⟨i2, hi2⟩,
            ⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩, trivial⟩, hm', hinv'⟩, fun h => (by cases h)⟩
    obtain ⟨f₂, r₂, m₂', hr₂, hret, hm', hinv'⟩ :=
      zs_wp_mayUb_to_interpFn hwf (by t_kernel_rfl) hwp2 hne2
    exact ⟨f₂, r₂, m₂', hr₂, hret, hm', hinv'⟩

/-! ## 3. Semantic Callee 3: `cec_check_cex_pi` -/

private theorem zs_cecHintU32_false_of_noHints {mode : ZSCecMode} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair (zsCecOuterCfg mode false) ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel (zsCecOuterCfg mode false) ρ₁ ρ₂ m₁ m₂)
    {f : Nat} {ok : Bool} {v : BitVec 32} {m₁' : Mem 64}
    (h : interpFn cecLinkedMod f fnHintU32 (ρ₁.base 2, ()) m₁ = .ok (ok, v, ()) m₁') :
    ok = false := by
  have hwf : fnHintU32.body.Wf := LeanQbe.T.Examples.Cec.Src.Header.fns_wf fnHintU32 zs_mem_hdr3
  have hwp := zs_interpFn_to_wp_runEnv hwf (by t_kernel_rfl) h
  simp only [Func.wp, fnHintU32, LeanQbe.T.Examples.Cec.Src.Header.cec_hint_u32_body,
    wp_let_add_eq, wp_load, Arg.val_var, Arg.val_imm, lift2] at hwp
  obtain ⟨pos₁, hlp1, end₁, hle1, P_c, X_c, hcall_c, hP_c, hX_c⟩ := hwp
  have hchk48 : zsCheckLoadAddrHdr (zsCecOuterCfg mode false) i64 (.hdr 2 48 48 0) =
      some (.scal (.range 0 0 1)) := by cases mode <;> t_kernel_rfl
  have hchk56 : zsCheckLoadAddrHdr (zsCecOuterCfg mode false) i64 (.hdr 2 56 56 0) =
      some (.scal (.range 0 0 1)) := by cases mode <;> t_kernel_rfl
  have ha48 := zs_r2_hdr_rel hvp (off := 48) (by decide)
  have ha56 := zs_r2_hdr_rel hvp (off := 56) (by decide)
  obtain ⟨pos₂, hlp2⟩ := zs_loadVal_hdr_isSome hvp hm hchk48 ha48 hlp1
  obtain ⟨_, _, hp0, _⟩ := zs_load_reloc_hdr_sound hvp hm hchk48 ha48 hlp1 hlp2
  obtain ⟨end₂, hle2⟩ := zs_loadVal_hdr_isSome hvp hm hchk56 ha56 hle1
  obtain ⟨_, _, he0, _⟩ := zs_load_reloc_hdr_sound hvp hm hchk56 ha56 hle1 hle2
  have hpz : pos₁ = 0#64 := BitVec.eq_of_toNat_eq (by change pos₁.toNat = 0; omega)
  have hez : end₁ = 0#64 := BitVec.eq_of_toNat_eq (by change end₁.toNat = 0; omega)
  subst hpz; subst hez
  obtain ⟨fc1, r_c1, m_c1, hrc, hPc⟩ := zs_runEnv_elim zs_lookup_rd32At hcall_c hX_c
  dsimp only [vals, Arg.val] at hrc
  obtain ⟨f0, hr0⟩ := zs_cecRd32At_zero_false m₁
  obtain ⟨hrc_eq, hmc_eq⟩ := interpFn_ok_eq hrc hr0
  rw [hrc_eq, hmc_eq] at hPc
  have hcont0 := hP_c (false, 0#32, ()) m₁ hPc
  simp only [wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm] at hcont0
  rcases hcont0.2 trivial with ⟨heq, _⟩
  exact congrArg Prod.fst heq.symm

private theorem zs_cecCheckCexPi_lockstep (mode : ZSCecMode) (wh : Bool) (dimOff dimCap : Nat) :
    ZSFnLockstepGoodAnyInv (zsCecOuterCfg mode wh) cecLinkedMod fnCheckCexPi
      ⟨[zsCecCxPtr, zsCecScal], [zsCecScal]⟩ (ZSCecOuterInv mode wh dimOff dimCap) := by
  intro ρ₁ ρ₂ hg fuel₁ ⟨cx₁, opLen₁, ⟨⟩⟩ ⟨cx₂, opLen₂, ⟨⟩⟩ m₁ m₂ ⟨ok₁, ⟨⟩⟩ m₁'
    ⟨hcx, ⟨rfl, _⟩, _⟩ hm hinv h1 hne2
  obtain ⟨rfl, rfl⟩ := zs_cx_eq_base2 hcx
  have hvp := hg.toValidPair
  have hwf : fnCheckCexPi.body.Wf :=
      LeanQbe.T.Examples.Cec.Src.Driver.fns_wf fnCheckCexPi zs_mem_drv6
  have hwp1 := zs_interpFn_to_wp_runEnv hwf (by t_kernel_rfl) h1
  dsimp only [Func.wp, fnCheckCexPi, LeanQbe.T.Examples.Cec.Src.Driver.cec_check_cex_pi_body,
    wp_let, Op.wp, OpCode.wp, wp_jnz, wp_ret, vals, Arg.val,
    liftCmp, lift2, CmpOp.evalBits] at hwp1
  have hwp2 : Func.wp (zsMayUbEnv cecLinkedMod) fnCheckCexPi.body (ρ₂.base 2, opLen₁, ()) m₂
      (fun r₂ m₂' =>
        ZSTupValRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ [zsCecScal] [.bool] (ok₁, ()) r₂ ∧
        ZSMemRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ m₁' m₂' ∧
        ZSCecOuterInv mode wh dimOff dimCap ρ₁ ρ₂ m₁' m₂') (fun _ _ _ _ => False) := by
    dsimp only [Func.wp, fnCheckCexPi, LeanQbe.T.Examples.Cec.Src.Driver.cec_check_cex_pi_body,
      wp_let, Op.wp, OpCode.wp, wp_jnz, wp_ret, vals, Arg.val,
      liftCmp, lift2, CmpOp.evalBits]
    cases hc1 : opLen₁.ult 4 with
    | true =>
      rcases hwp1.1 hc1 with ⟨heq, rfl⟩; cases heq
      exact ⟨fun _ => ⟨⟨⟨rfl, trivial⟩, trivial⟩, hm, hinv⟩, fun h => (by cases h)⟩
    | false =>
      refine ⟨fun h => (by cases h), fun _ => ?_⟩
      have hwp1b := hwp1.2 hc1
      refine ⟨fun hc2 => ?_, fun hc2 => ?_⟩
      · rcases hwp1b.1 hc2 with ⟨heq, rfl⟩; cases heq
        exact ⟨⟨⟨rfl, trivial⟩, trivial⟩, hm, hinv⟩
      · obtain ⟨P_h, X_h, hcall_h, hP_h, hX_h⟩ := hwp1b.2 hc2
        obtain ⟨fh1, ⟨ok_h, nw, ⟨⟩⟩, mh1, hrun_h1, hPh1⟩ :=
            zs_runEnv_elim zs_lookup_hintU32 hcall_h hX_h
        dsimp only [vals, Arg.val] at hrun_h1
        have hcont_h := hP_h (ok_h, nw, ()) mh1 hPh1
        dsimp only [wp_jnz, wp_ret, wp_let, Op.wp, OpCode.wp, wp_load, wp_store, vals, Arg.val,
          liftCmp, lift2, CmpOp.evalBits] at hcont_h
        refine ⟨fun r_h2 mh2 => r_h2 = (ok_h, nw, ()) ∧
            ZSMemRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ mh1 mh2 ∧
            ZSCecOuterInv mode wh dimOff dimCap ρ₁ ρ₂ mh1 mh2,
          fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => h⟩
        · refine ⟨fnHintU32.body, zs_lookup_hintU32, fun hne_sub => ?_⟩
          dsimp only [vals, Arg.val] at hne_sub ⊢
          obtain ⟨fh2, ⟨ok_h2, nw2, ⟨⟩⟩, mh2, hr_h2, ⟨⟨rfl, _⟩, ⟨rfl, _⟩, _⟩, hmh, hinvh⟩ :=
            zs_cecHintU32_lockstep mode wh dimOff dimCap ρ₁ ρ₂ hg fh1 (ρ₁.base 2, ()) (ρ₂.base 2,
              ())
              m₁ m₂ (ok_h, nw, ()) mh1 ⟨hcx, trivial⟩ hm hinv hrun_h1 hne_sub
          exact ⟨fh2, (ok_h, nw, ()), mh2, hr_h2, rfl, hmh, hinvh⟩
        · rintro ⟨ok_h', nw', ⟨⟩⟩ mh2 ⟨heq_h, hmh, hinvh⟩
          cases heq_h
          dsimp only [wp_jnz, wp_ret, wp_let, Op.wp, OpCode.wp, wp_load, wp_store, vals, Arg.val,
            liftCmp, lift2, CmpOp.evalBits]
          cases ok_h with
          | false =>
            rcases hcont_h.2 rfl with ⟨heq, rfl⟩; cases heq
            exact ⟨fun h => (by cases h), fun _ => ⟨⟨⟨rfl, trivial⟩, trivial⟩, hmh, hinvh⟩⟩
          | true =>
            cases wh with
            | false =>
              exact False.elim (by
                have := zs_cecHintU32_false_of_noHints hvp hm hrun_h1
                cases this)
            | true =>
              refine ⟨fun _ => ?_, fun h => (by cases h)⟩
              have hcont_h1 := hcont_h.1 rfl
              refine ⟨fun hc3 => ?_, fun hc3 => ?_⟩
              · rcases hcont_h1.1 hc3 with ⟨heq, rfl⟩; cases heq
                exact ⟨⟨⟨rfl, trivial⟩, trivial⟩, hmh, hinvh⟩
              · obtain ⟨hp1, hlp1, he1, hle1, hbr_gt⟩ := hcont_h1.2 hc3
                have hchk48 : zsCheckLoadAddrHdr (zsCecOuterCfg mode true) i64 (.hdr 2 48 48 0) =
                    some (.ptr 1 (.bnd 0)) := by cases mode <;> t_kernel_rfl
                have hchk56 : zsCheckLoadAddrHdr (zsCecOuterCfg mode true) i64 (.hdr 2 56 56 0) =
                    some (.ptr 1 (.bnd 0)) := by cases mode <;> t_kernel_rfl
                have hchk_st48 : zsCheckStoreAddrHdr (zsCecOuterCfg mode true) i64 (.ptr 1 (.bnd 0))
                    (.hdr 2 48 48 0) = true := by cases mode <;> t_kernel_rfl
                have hchk_st236 : zsCheckStoreAddrHdr (zsCecOuterCfg mode true) i32 (.scal .any)
                    (.hdr 2 236 236 0) = true := by cases mode <;> t_kernel_rfl
                have ha48 := zs_r2_hdr_rel hvp (off := 48) (by decide)
                have ha56 := zs_r2_hdr_rel hvp (off := 56) (by decide)
                obtain ⟨hp2, hlp2⟩ := zs_loadVal_hdr_isSome hvp hmh hchk48 ha48 hlp1
                have hpos_rel := zs_load_reloc_hdr_sound hvp hmh hchk48 ha48 hlp1 hlp2
                obtain ⟨he2, hle2⟩ := zs_loadVal_hdr_isSome hvp hmh hchk56 ha56 hle1
                have hend_rel := zs_load_reloc_hdr_sound hvp hmh hchk56 ha56 hle1 hle2
                rcases hpos_rel with ⟨hr1, op, _, hop_le, rfl, rfl⟩
                rcases hend_rel with ⟨_, oe, _, hoe_le, rfl, rfl⟩
                have hp1_tn := hvp.valid₁.add_ofNat_toNat hr1 hop_le
                have he1_tn := hvp.valid₁.add_ofNat_toNat hr1 hoe_le
                have hp2_tn := hvp.valid₂.add_ofNat_toNat hr1 ((hvp.sameSize 1 hr1) ▸ hop_le)
                have he2_tn := hvp.valid₂.add_ofNat_toNat hr1 ((hvp.sameSize 1 hr1) ▸ hoe_le)
                have hgt_eq : (ρ₂.base 1 + BitVec.ofNat 64 oe).ult (ρ₂.base 1 +
                    BitVec.ofNat 64 op) =
                    (ρ₁.base 1 + BitVec.ofNat 64 oe).ult (ρ₁.base 1 + BitVec.ofNat 64 op) := by
                  simp only [BitVec.ult, hp1_tn, he1_tn, hp2_tn, he2_tn]
                  exact decide_eq_decide.mpr (by omega)
                refine ⟨_, hlp2, _, hle2, ?_⟩
                rw [hgt_eq]
                cases hgt : (ρ₁.base 1 + BitVec.ofNat 64 oe).ult (ρ₁.base 1 +
                  BitVec.ofNat 64 op) with
                | true =>
                  rcases hbr_gt.1 hgt with ⟨heq, rfl⟩; cases heq
                  exact ⟨fun _ => ⟨⟨⟨rfl, trivial⟩, trivial⟩, hmh, hinvh⟩, fun h => (by cases h)⟩
                | false =>
                  refine ⟨fun h => (by cases h), fun _ => ?_⟩
                  have hop_le_oe : op ≤ oe := by
                    simp only [BitVec.ult, hp1_tn, he1_tn, decide_eq_false_iff_not] at hgt; omega
                  obtain ⟨he1', hle1', hp1', hlp1', hbr_lt⟩ := hbr_gt.2 hgt
                  have := Option.some.inj (hle1'.symm.trans hle1); subst he1'
                  have := Option.some.inj (hlp1'.symm.trans hlp1); subst hp1'
                  have hsub1 : (ρ₁.base 1 + BitVec.ofNat 64 oe) - (ρ₁.base 1 + BitVec.ofNat 64 op) =
                      BitVec.ofNat 64 (oe - op) := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hp1_tn, he1_tn]; omega)),
                      hp1_tn, he1_tn, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) (hvp.valid₁.fits 1 hr1))]
                    omega
                  have hsub2 : (ρ₂.base 1 + BitVec.ofNat 64 oe) - (ρ₂.base 1 + BitVec.ofNat 64 op) =
                      BitVec.ofNat 64 (oe - op) := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hp2_tn, he2_tn]; omega)),
                      hp2_tn, he2_tn, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) (hvp.valid₁.fits 1 hr1))]
                    omega
                  refine ⟨_, hle2, _, hlp2, ?_⟩
                  rw [hsub1] at hbr_lt; rw [hsub2]
                  let blen : BitVec 64 := nw.setWidth 64 * 4#64
                  cases hlt : (BitVec.ofNat 64 (oe - op)).ult blen with
                  | true =>
                    rcases hbr_lt.1 hlt with ⟨heq, rfl⟩; cases heq
                    exact ⟨fun _ => ⟨⟨⟨rfl, trivial⟩, trivial⟩, hmh, hinvh⟩, fun h => (by cases h)⟩
                  | false =>
                    refine ⟨fun h => (by cases h), fun _ => ?_⟩
                    obtain ⟨bp1, hlbp1, ⟨i1, hi1⟩, P_e, X_e, hcall_e, hP_e, hX_e⟩ :=
                      hbr_lt.2 hlt
                    obtain ⟨fe1, ⟨ok_e, ⟨⟩⟩, me1, hrun_e1, hPe1⟩ :=
                        zs_runEnv_elim zs_lookup_evalOrigCex hcall_e hX_e
                    dsimp only [vals, Arg.val] at hrun_e1
                    have := Option.some.inj (hlbp1.symm.trans hlp1); subst bp1
                    obtain ⟨i2, hi2⟩ := zs_loadInt_of_loadVal hlp2
                    have hblen_le : blen.toNat ≤ oe - op := by
                      have hlt64 : oe - op < 2 ^ 64 :=
                        Nat.lt_of_le_of_lt (by omega : oe - op ≤ (ρ₁.base 1).toNat + ρ₁.size 1)
                          (hvp.valid₁.fits 1 hr1)
                      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt hlt64] at hlt
                      omega
                    have hv_st48 : ZSValRel (zsCecOuterCfg mode true) ρ₁ ρ₂ (.ptr 1 (.bnd 0)) i64
                        (ρ₁.base 1 + BitVec.ofNat 64 op + blen)
                        (ρ₂.base 1 + BitVec.ofNat 64 op + blen) :=
                      ⟨hr1, op + blen.toNat, Nat.zero_le _, by omega,
                        by rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat,
                          BitVec.setWidth_eq],
                        by rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat,
                          BitVec.setWidth_eq]⟩
                    obtain ⟨hm_st, hinv_st⟩ := zs_cecOuter_r2_slot_store hvp hmh hinvh hchk_st48
                      (fun j hj => by change j < 8 at hj; omega) (by decide) hv_st48 hi1 hi2
                    have hcont_e := hP_e (ok_e, ()) me1 hPe1
                    dsimp only [wp_jnz, wp_ret, wp_let, Op.wp, OpCode.wp, wp_store, vals, Arg.val,
                      lift2] at hcont_e
                    refine ⟨_, hlp2, ⟨i2, hi2⟩,
                      fun r_e2 me2 => r_e2 = (ok_e, ()) ∧
                        ZSMemRel (zsCecOuterCfg mode true) ρ₁ ρ₂ me1 me2 ∧
                        ZSCecOuterInv mode true dimOff dimCap ρ₁ ρ₂ me1 me2,
                      fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => h⟩
                    · refine ⟨fnEvalOrigCex.body, zs_lookup_evalOrigCex, fun hne_sub => ?_⟩
                      dsimp only [vals, Arg.val] at hne_sub ⊢
                      have hbp_rel : ZSValRel (zsCecOuterCfg mode true) ρ₁ ρ₂ (.ptr 1 .unbnd) i64
                          (ρ₁.base 1 + BitVec.ofNat 64 op) (ρ₂.base 1 + BitVec.ofNat 64 op) :=
                        ⟨hr1, by unfold Placement.delta; bv_omega⟩
                      obtain ⟨fe2, ⟨ok_e2, ⟨⟩⟩, me2, hr_e2, ⟨⟨rfl, _⟩, _⟩, hme, hinve⟩ :=
                        zs_cecEvalOrigCex_lockstep mode true dimOff dimCap ρ₁ ρ₂ hg fe1
                          (ρ₁.base 2, nw, ρ₁.base 1 + BitVec.ofNat 64 op, ())
                          (ρ₂.base 2, nw, ρ₂.base 1 + BitVec.ofNat 64 op, ())
                          _ _ (ok_e, ()) me1 ⟨hcx, ⟨rfl, trivial⟩, hbp_rel, trivial⟩
                          hm_st hinv_st hrun_e1 hne_sub
                      exact ⟨fe2, (ok_e, ()), me2, hr_e2, rfl, hme, hinve⟩
                    · rintro ⟨ok_e', ⟨⟩⟩ me2 ⟨heq_e, hme, hinve⟩
                      cases heq_e
                      dsimp only [wp_jnz, wp_ret, wp_let, Op.wp, OpCode.wp, wp_store, vals, Arg.val,
                        lift2]
                      cases ok_e with
                      | false =>
                        rcases hcont_e.2 rfl with ⟨heq, rfl⟩; cases heq
                        exact ⟨fun h => (by cases h), fun _ => ⟨⟨⟨rfl, trivial⟩, trivial⟩, hme,
                          hinve⟩⟩
                      | true =>
                        obtain ⟨⟨j1, hj1⟩, heq, rfl⟩ := hcont_e.1 rfl; cases heq
                        have h2_lt : 2 < (zsCecOuterCfg mode true).numRegions := by
                          cases mode <;> decide
                        have hsz2 : 240 ≤ ρ₁.size 2 :=
                          hvp.valid₁.structSize 2 h2_lt (zsCecOuterCtxDesc mode true) (by cases mode
                            <;> rfl)
                        obtain ⟨j2, hj2⟩ := zs_loadInt_of_mapped (m := me2) (a :=
                            ρ₂.base 2 + 236#64) (n := 4)
                          fun j hj => by
                            rw [show (236#64 : BitVec 64) = BitVec.ofNat 64 236 from rfl,
                              BitVec.add_assoc, ← BitVec.ofNat_add]
                            exact (hme.mappedEq 2 h2_lt (236 + j) (by omega)).mp
                              (hinve.fullMapped₁ _ ⟨2, h2_lt, 236 + j, by omega, rfl⟩)
                        obtain ⟨hm_fin, hinv_fin⟩ :=
                            zs_cecOuter_r2_slot_store hvp hme hinve hchk_st236
                          (fun j hj => by change j < 4 at hj; omega) (by decide)
                          ⟨rfl, trivial⟩ hj1 hj2
                        exact ⟨fun _ => ⟨⟨j2, hj2⟩, ⟨⟨rfl, trivial⟩, trivial⟩, hm_fin, hinv_fin⟩,
                          fun h => by cases h⟩
  obtain ⟨f₂, r₂, m₂', hr₂, hret, hm', hinv'⟩ :=
    zs_wp_mayUb_to_interpFn hwf (by t_kernel_rfl) hwp2 hne2
  exact ⟨f₂, r₂, m₂', hr₂, hret, hm', hinv'⟩

/-! ## 4. Semantic Callee 4: `cec_init_kitten` -/

private theorem zs_store_dimacs_byte_preKitten {wh : Bool} {dimOff dimCap : Nat} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair (zsCecOuterCfg .withKitten wh) ρ₁ ρ₂)
    {k : Nat} (hdim : dimOff + 10 ≤ ρ₁.size 3) (hk : k < 10) (b : BitVec 8)
    {m₁ m₂ : Mem 64}
    (hm : ZSCecPreKittenRel wh (zsCecTo6 ρ₁) (zsCecTo6 ρ₂) m₁ m₂)
    (hinv : ZSCecOuterInv .withKitten wh dimOff dimCap ρ₁ ρ₂ m₁ m₂) :
    let p₁ := ρ₁.base 3 + BitVec.ofNat 64 dimOff + BitVec.ofNat 64 k
    let p₂ := ρ₂.base 3 + BitVec.ofNat 64 dimOff + BitVec.ofNat 64 k
    let m₁' := storeMem m₁ i8 p₁ b
    let m₂' := storeMem m₂ i8 p₂ b
    (∃ i₁, m₁.loadInt p₁ 1 = some i₁) ∧ (∃ i₂, m₂.loadInt p₂ 1 = some i₂) ∧
    m₁'.get? (ρ₁.base 3 + BitVec.ofNat 64 (dimOff + k)) = some (UInt8.ofBitVec b) ∧
    (∀ j < 10, j ≠ k →
      m₁'.get? (ρ₁.base 3 + BitVec.ofNat 64 (dimOff + j)) =
        m₁.get? (ρ₁.base 3 + BitVec.ofNat 64 (dimOff + j))) ∧
    (∀ o < 240,
      m₁'.get? (ρ₁.base 2 + BitVec.ofNat 64 o) = m₁.get? (ρ₁.base 2 + BitVec.ofNat 64 o) ∧
      m₂'.get? (ρ₂.base 2 + BitVec.ofNat 64 o) = m₂.get? (ρ₂.base 2 + BitVec.ofNat 64 o)) ∧
    ZSCecPreKittenRel wh (zsCecTo6 ρ₁) (zsCecTo6 ρ₂) m₁' m₂' ∧
    ZSCecOuterInv .withKitten wh dimOff dimCap ρ₁ ρ₂ m₁' m₂' := by
  intro p₁ p₂ m₁' m₂'
  have hnum5 : (zsCecOuterCfg .withKitten wh).numRegions = 5 := rfl
  have hnum6 : (zsCecRunCfg .withKitten wh).numRegions = 6 := rfl
  have h512 := hinv.subWork.1
  have hvp6 := zs_cecTo6_validPair (Or.inr rfl) hvp (by omega)
  have hp1_eq : p₁ = ρ₁.base 3 + BitVec.ofNat 64 (dimOff + k) := by
    dsimp only [p₁]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hp2_eq : p₂ = ρ₂.base 3 + BitVec.ofNat 64 (dimOff + k) := by
    dsimp only [p₂]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hi1 : ∃ i₁, m₁.loadInt p₁ 1 = some i₁ := zs_loadInt_of_mapped fun j hj => by
    have hj0 : j = 0 := by omega
    subst hj0; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hp1_eq]
    exact hinv.fullMapped₁ _ ⟨3, by rw [hnum5]; decide, dimOff + k, by omega, rfl⟩
  have hi2 : ∃ i₂, m₂.loadInt p₂ 1 = some i₂ := zs_loadInt_of_mapped fun j hj => by
    have hj0 : j = 0 := by omega
    subst hj0; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hp2_eq]
    exact (hm.mappedEq 3 (by decide) (dimOff + k) (by change dimOff + k < ρ₁.size 3; omega)).mp
      (hinv.fullMapped₁ _ ⟨3, by rw [hnum5]; decide, dimOff + k, by omega, rfl⟩)
  have hget_at : ∀ (m : Mem 64) (p q : BitVec 64),
      (storeMem m i8 p b).get? q = if q = p then some (UInt8.ofBitVec b) else m.get? q := by
    intro m p q
    unfold storeMem
    rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq,
      ExtHashMap.getElem?_union]
    have hbyte : Int.toBytes i8.bytes ((toBits i8 b).setWidth (8 * i8.bytes)).toInt =
        [UInt8.ofBitVec b] := by
      change Int.toBytes 1 (b.setWidth 8).toInt = [UInt8.ofBitVec b]
      rw [BitVec.setWidth_eq]
      unfold Int.toBytes
      apply congrArg (fun x => [x])
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (((b.toInt % 256).toNat) % 256) = b.toNat
      rw [BitVec.toInt_eq_toNat_cond]
      split
      · have := b.isLt; omega
      · have := b.isLt; omega
    rw [hbyte]
    by_cases hqp : q = p
    · subst hqp
      have h1 : ([UInt8.ofBitVec b].At q)[q]? = some (UInt8.ofBitVec b) := by
        rw [← ExtHashMap.get?_eq_getElem?]
        have := get?_At_idx [UInt8.ofBitVec b] q 0 (by decide) (by change 1 ≤ 2 ^ 64; decide)
        simpa [BitVec.add_zero] using this
      rw [h1, Option.some_or]; simp
    · have h1 : ([UInt8.ofBitVec b].At p)[q]? = none := by
        apply ExtHashMap.getElem?_eq_none; intro hmem
        obtain ⟨j, hj, hjp⟩ := (mem_At_iff _ _ _).mp hmem
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hjp
        exact hqp hjp
      rw [h1, Option.none_or, ← ExtHashMap.get?_eq_getElem?]; simp [hqp]
  have hdisj_r2 : ∀ (ρ : Placement) (hV : ZSValidPlacement (zsCecOuterCfg .withKitten wh) ρ)
      (hsz3 : dimOff + 10 ≤ ρ.size 3) (o : Nat), o < ρ.size 2 →
      ρ.base 2 + BitVec.ofNat 64 o ≠ ρ.base 3 + BitVec.ofNat 64 (dimOff + k) :=
        fun ρ hV hsz3 o ho heq =>
    hV.disjoint 2 (by rw [hnum5]; decide) 3 (by rw [hnum5]; decide) (by decide) _
      ⟨o, ho, rfl⟩ ⟨dimOff + k, by omega, heq⟩
  have hsz3_2 := hvp.sameSize 3 (by rw [hnum5]; decide)
  have hsz2 : 240 ≤ ρ₁.size 2 := hvp.valid₁.structSize 2 (by rw [hnum5]; decide) _ rfl
  have hsz2_2 : 240 ≤ ρ₂.size 2 := (hvp.sameSize 2 (by rw [hnum5]; decide)) ▸ hsz2
  have hr2_eq : ∀ o < 240,
      m₁'.get? (ρ₁.base 2 + BitVec.ofNat 64 o) = m₁.get? (ρ₁.base 2 + BitVec.ofNat 64 o) ∧
      m₂'.get? (ρ₂.base 2 + BitVec.ofNat 64 o) = m₂.get? (ρ₂.base 2 + BitVec.ofNat 64 o) := by
    intro o ho
    have hd1 := hdisj_r2 ρ₁ hvp.valid₁ hdim o (by omega)
    have hd2 := hdisj_r2 ρ₂ hvp.valid₂ (hsz3_2 ▸ hdim) o (by omega)
    rw [hget_at, hget_at, hp1_eq, hp2_eq]
    simp only [hd1, hd2, ↓reduceIte, and_self]
  refine ⟨hi1, hi2, ?_, ?_, hr2_eq, ?_, ?_⟩
  · rw [hget_at, hp1_eq]; simp
  · intro j hj hne
    have hneq : ρ₁.base 3 + BitVec.ofNat 64 (dimOff + j) ≠ ρ₁.base 3 + BitVec.ofNat 64 (dimOff +
        k) := by
      intro heq
      exact hne (by
        have := hvp.valid₁.add_ofNat_inj (by rw [hnum5]; decide) (by omega) (by omega) heq
        omega)
    rw [hget_at, hp1_eq]; simp [hneq]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq; rw [hget_at] at hq
      split at hq
      · next heq =>
        subst heq
        exact ⟨3, by rw [hnum6]; decide, dimOff + k,
          (by change dimOff + k < ρ₁.size 3; omega), hp1_eq⟩
      · exact hm.dom₁ q hq
    · intro q hq; rw [hget_at] at hq
      split at hq
      · next heq =>
        subst heq
        exact ⟨3, by rw [hnum6]; decide, dimOff + k,
          (by change dimOff + k < ρ₂.size 3; omega), hp2_eq⟩
      · exact hm.dom₂ q hq
    · intro r hr o ho
      rw [hget_at, hget_at]
      have hiff : (zsCecTo6 ρ₁).base r + BitVec.ofNat 64 o = p₁ ↔
          (zsCecTo6 ρ₂).base r + BitVec.ofNat 64 o = p₂ := by
        rw [hp1_eq, hp2_eq]
        constructor <;> intro heq
        · have hr3 : r = 3 := by
            by_cases hne : r = 3; · exact hne
            · exact False.elim (hvp6.valid₁.disjoint r (by rw [hnum6]; exact hr) 3 (by
                rw [hnum6]; decide) hne _
                ⟨o, ho, rfl⟩ ⟨dimOff + k, by change dimOff + k < ρ₁.size 3; omega, heq⟩)
          subst hr3
          have ho' : o < ρ₁.size 3 := ho
          have hidx :=
              hvp.valid₁.add_ofNat_inj (by rw [hnum5]; decide) (Nat.le_of_lt ho') (by omega) heq
          subst hidx; rfl
        · have hr3 : r = 3 := by
            by_cases hne : r = 3; · exact hne
            · exact False.elim (hvp6.valid₂.disjoint r (by rw [hnum6]; exact hr) 3 (by
                rw [hnum6]; decide) hne _
                ⟨o, (hvp6.sameSize r (by rw [hnum6]; exact hr)) ▸ ho, rfl⟩
                ⟨dimOff + k, by change dimOff + k < ρ₂.size 3; omega, heq⟩)
          subst hr3
          have ho' : o < ρ₂.size 3 := by change o < ρ₁.size 3 at ho; omega
          have hidx :=
              hvp.valid₂.add_ofNat_inj (by rw [hnum5]; decide) (Nat.le_of_lt ho') (by omega) heq
          subst hidx; rfl
      by_cases h1 : (zsCecTo6 ρ₁).base r + BitVec.ofNat 64 o = p₁
      · simp only [h1, hiff.mp h1, ↓reduceIte]
      · have h2 : ¬ ((zsCecTo6 ρ₂).base r + BitVec.ofNat 64 o = p₂) := fun h2 => h1 (hiff.mpr h2)
        simp only [h1, h2, ↓reduceIte]; exact hm.mappedEq r hr o ho
    · intro r hr o ho hsc
      rw [hget_at, hget_at]
      have hiff : (zsCecTo6 ρ₁).base r + BitVec.ofNat 64 o = p₁ ↔
          (zsCecTo6 ρ₂).base r + BitVec.ofNat 64 o = p₂ := by
        rw [hp1_eq, hp2_eq]
        constructor <;> intro heq
        · have hr3 : r = 3 := by
            by_cases hne : r = 3; · exact hne
            · exact False.elim (hvp6.valid₁.disjoint r (by rw [hnum6]; exact hr) 3 (by
                rw [hnum6]; decide) hne _
                ⟨o, ho, rfl⟩ ⟨dimOff + k, by change dimOff + k < ρ₁.size 3; omega, heq⟩)
          subst hr3
          have ho' : o < ρ₁.size 3 := ho
          have hidx :=
              hvp.valid₁.add_ofNat_inj (by rw [hnum5]; decide) (Nat.le_of_lt ho') (by omega) heq
          subst hidx; rfl
        · have hr3 : r = 3 := by
            by_cases hne : r = 3; · exact hne
            · exact False.elim (hvp6.valid₂.disjoint r (by rw [hnum6]; exact hr) 3 (by
                rw [hnum6]; decide) hne _
                ⟨o, (hvp6.sameSize r (by rw [hnum6]; exact hr)) ▸ ho, rfl⟩
                ⟨dimOff + k, by change dimOff + k < ρ₂.size 3; omega, heq⟩)
          subst hr3
          have ho' : o < ρ₂.size 3 := by change o < ρ₁.size 3 at ho; omega
          have hidx :=
              hvp.valid₂.add_ofNat_inj (by rw [hnum5]; decide) (Nat.le_of_lt ho') (by omega) heq
          subst hidx; rfl
      by_cases h1 : (zsCecTo6 ρ₁).base r + BitVec.ofNat 64 o = p₁
      · simp only [h1, hiff.mp h1, ↓reduceIte]
      · have h2 : ¬ ((zsCecTo6 ρ₂).base r + BitVec.ofNat 64 o = p₂) := fun h2 => h1 (hiff.mpr h2)
        simp only [h1, h2, ↓reduceIte]; exact hm.scalarBytes r hr o ho hsc
    · intro q hq v₁ v₂ hl1 hl2
      have hq30 : q < 30 := by
        by_cases h : q < 30; · exact h
        · exfalso; apply hq; unfold ZSStructDesc.slotKind zsCecRunCtxDesc
          simp [show ¬ 8 * q + 8 ≤ 240 by omega]
      have hl1' : loadVal m₁ i64 (ρ₁.base 2 + BitVec.ofNat 64 (8 * q)) = some v₁ := by
        rw [← hl1]; apply zs_loadVal_congr; intro j hj; rw [show i64.bytes = 8 from rfl] at hj
        change m₁.get? _ = m₁'.get? (ρ₁.base 2 + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 j)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hr2_eq (8 * q + j) (by omega)).1.symm
      have hl2' : loadVal m₂ i64 (ρ₂.base 2 + BitVec.ofNat 64 (8 * q)) = some v₂ := by
        rw [← hl2]; apply zs_loadVal_congr; intro j hj; rw [show i64.bytes = 8 from rfl] at hj
        change m₂.get? _ = m₂'.get? (ρ₂.base 2 + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 j)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hr2_eq (8 * q + j) (by omega)).2.symm
      exact hm.ctxPtrSlots q hq v₁ v₂ hl1' hl2'
    · intro fr hfr hle bs hbs
      have hbs' : m₁.loadBytes (ρ₁.base 2 + BitVec.ofNat 64 fr.off) fr.width = some bs := by
        rw [← hbs]; exact zs_loadBytes_congr fun j hj => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact (hr2_eq (fr.off + j) (by change fr.off + fr.width ≤ 240 at hle; omega)).1.symm
      exact hm.ctxFieldRanges₁ fr hfr hle bs hbs'
    · intro fr hfr hle bs hbs
      have hbs' : m₂.loadBytes (ρ₂.base 2 + BitVec.ofNat 64 fr.off) fr.width = some bs := by
        rw [← hbs]; exact zs_loadBytes_congr fun j hj => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact (hr2_eq (fr.off + j) (by change fr.off + fr.width ≤ 240 at hle; omega)).2.symm
      exact hm.ctxFieldRanges₂ fr hfr hle bs hbs'
  · exact zs_cecOuter_inv_of_r2_eq hinv
      (fun p hp => zs_storeMem_isSome_mono (hinv.fullMapped₁ p hp))
      (fun o ho _ => hr2_eq o ho)

private theorem zs_cecInitKitten_from_preKitten {wh : Bool} {dimOff dimCap : Nat} {ρ₁ ρ₂ :
    Placement}
    (hg : ZSGoodPair (zsCecOuterCfg .withKitten wh) ρ₁ ρ₂)
    {fuel₁ : Nat} {m₁ m₂ m₁' : Mem 64} {ok₁ : Bool}
    (hm : ZSCecPreKittenRel wh (zsCecTo6 ρ₁) (zsCecTo6 ρ₂) m₁ m₂)
    (hinv : ZSCecOuterInv .withKitten wh dimOff dimCap ρ₁ ρ₂ m₁ m₂)
    (h1 : interpFn cecLinkedMod fuel₁ fnInitKitten (ρ₁.base 2, ()) m₁ = .ok (ok₁, ()) m₁')
    (hne2 : ∀ f₂, interpFn cecLinkedMod f₂ fnInitKitten (ρ₂.base 2, ()) m₂ ≠ .ub) :
    ∃ fuel₂ m₂',
      interpFn cecLinkedMod fuel₂ fnInitKitten (ρ₂.base 2, ()) m₂ = .ok (ok₁, ()) m₂' ∧
      ZSMemRel (zsCecOuterCfg .withKitten wh) ρ₁ ρ₂ m₁' m₂' ∧
      ZSCecOuterInv .withKitten wh dimOff dimCap ρ₁ ρ₂ m₁' m₂' := by
  have hvp := hg.toValidPair
  have hnum5 : (zsCecOuterCfg .withKitten wh).numRegions = 5 := rfl
  obtain ⟨h512, he1, he2, hs1, hs2⟩ := hinv.subWork
  obtain ⟨h64, _, hdimCap, hdb1, hdb2, _, _⟩ := hinv.dimBuf
  have hdim10 : dimOff + 10 ≤ ρ₁.size 3 := by omega
  have h3456 : 3456 ≤ ρ₁.size 4 := by omega
  have hvp6 := zs_cecTo6_validPair (Or.inr rfl) hvp h3456
  have hwf : fnInitKitten.body.Wf :=
      LeanQbe.T.Examples.Cec.Src.ConeSat.fns_wf fnInitKitten zs_mem_cone3
  have hwp1 := zs_interpFn_to_wp_runEnv hwf (by t_kernel_rfl) h1
  dsimp only [Func.wp, fnInitKitten, LeanQbe.T.Examples.Cec.Src.ConeSat.cec_init_kitten_body,
    wp_let, Op.wp, OpCode.wp, wp_load, wp_store, wp_jnz, wp_ret, vals, Arg.val,
    liftCmp, lift2, CmpOp.evalBits] at hwp1
  obtain ⟨we1, hlwe1, sw1, hlsw1, hbr512⟩ := hwp1
  have := Option.some.inj (hlwe1.symm.trans he1); subst we1
  have := Option.some.inj (hlsw1.symm.trans hs1); subst sw1
  have hsub_eq : ∀ b : BitVec 64, (b + BitVec.ofNat 64 (ρ₁.size 4)) - b =
      BitVec.ofNat 64 (ρ₁.size 4) :=
    fun b => by bv_omega
  rw [hsub_eq] at hbr512
  have hlt512 : (BitVec.ofNat 64 (ρ₁.size 4)).ult 524288 = false := by
    have hfit4 := hvp.valid₁.fits 4 (by rw [hnum5]; decide)
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ρ₁.size 4 < 2 ^ 64),
      show (524288 : BitVec 64).toNat = 524288 from rfl, decide_eq_false_iff_not]; omega
  obtain ⟨db1, hldb1, _, _, _, _, _, _, _, _, _, _,
      db1_a, hldb1_a, db1_b, hldb1_b, sw1_b, hlsw1_b, P_iw, X_iw, hcall_iw1, hP_iw, hX_iw⟩ :=
    hbr512.2 hlt512
  have := Option.some.inj (hldb1.symm.trans hdb1); subst db1
  -- Step the 10 dimacs byte writes on both `m₁` and `m₂` via `zs_store_dimacs_byte_preKitten`.
  obtain ⟨_, hi2_0, hg0, hne0, hr2_0, hm0, hinv0⟩ :=
    zs_store_dimacs_byte_preKitten hvp hdim10 (k := 0) (by decide) 112#8 hm hinv
  obtain ⟨_, hi2_1, hg1, hne1, hr2_1, hm1, hinv1⟩ :=
    zs_store_dimacs_byte_preKitten hvp hdim10 (k := 1) (by decide) 32#8 hm0 hinv0
  obtain ⟨_, hi2_2, hg2, hne2', hr2_2, hm2, hinv2⟩ :=
    zs_store_dimacs_byte_preKitten hvp hdim10 (k := 2) (by decide) 99#8 hm1 hinv1
  obtain ⟨_, hi2_3, hg3, hne3, hr2_3, hm3, hinv3⟩ :=
    zs_store_dimacs_byte_preKitten hvp hdim10 (k := 3) (by decide) 110#8 hm2 hinv2
  obtain ⟨_, hi2_4, hg4, hne4, hr2_4, hm4, hinv4⟩ :=
    zs_store_dimacs_byte_preKitten hvp hdim10 (k := 4) (by decide) 102#8 hm3 hinv3
  obtain ⟨_, hi2_5, hg5, hne5, hr2_5, hm5, hinv5⟩ :=
    zs_store_dimacs_byte_preKitten hvp hdim10 (k := 5) (by decide) 32#8 hm4 hinv4
  obtain ⟨_, hi2_6, hg6, hne6, hr2_6, hm6, hinv6⟩ :=
    zs_store_dimacs_byte_preKitten hvp hdim10 (k := 6) (by decide) 49#8 hm5 hinv5
  obtain ⟨_, hi2_7, hg7, hne7, hr2_7, hm7, hinv7⟩ :=
    zs_store_dimacs_byte_preKitten hvp hdim10 (k := 7) (by decide) 32#8 hm6 hinv6
  obtain ⟨_, hi2_8, hg8, hne8, hr2_8, hm8, hinv8⟩ :=
    zs_store_dimacs_byte_preKitten hvp hdim10 (k := 8) (by decide) 48#8 hm7 hinv7
  obtain ⟨_, hi2_9, hg9, hne9, hr2_9, hm9, hinv9⟩ :=
    zs_store_dimacs_byte_preKitten hvp hdim10 (k := 9) (by decide) 10#8 hm8 hinv8
  let m₁_10 :=
      storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem
    (storeMem m₁ i8 (ρ₁.base 3 + BitVec.ofNat 64 dimOff + 0#64) 112#8)
    i8 (ρ₁.base 3 + BitVec.ofNat 64 dimOff + 1#64) 32#8)
    i8 (ρ₁.base 3 + BitVec.ofNat 64 dimOff + 2#64) 99#8)
    i8 (ρ₁.base 3 + BitVec.ofNat 64 dimOff + 3#64) 110#8)
    i8 (ρ₁.base 3 + BitVec.ofNat 64 dimOff + 4#64) 102#8)
    i8 (ρ₁.base 3 + BitVec.ofNat 64 dimOff + 5#64) 32#8)
    i8 (ρ₁.base 3 + BitVec.ofNat 64 dimOff + 6#64) 49#8)
    i8 (ρ₁.base 3 + BitVec.ofNat 64 dimOff + 7#64) 32#8)
    i8 (ρ₁.base 3 + BitVec.ofNat 64 dimOff + 8#64) 48#8)
    i8 (ρ₁.base 3 + BitVec.ofNat 64 dimOff + 9#64) 10#8
  let m₂_10 :=
      storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem
    (storeMem m₂ i8 (ρ₂.base 3 + BitVec.ofNat 64 dimOff + 0#64) 112#8)
    i8 (ρ₂.base 3 + BitVec.ofNat 64 dimOff + 1#64) 32#8)
    i8 (ρ₂.base 3 + BitVec.ofNat 64 dimOff + 2#64) 99#8)
    i8 (ρ₂.base 3 + BitVec.ofNat 64 dimOff + 3#64) 110#8)
    i8 (ρ₂.base 3 + BitVec.ofNat 64 dimOff + 4#64) 102#8)
    i8 (ρ₂.base 3 + BitVec.ofNat 64 dimOff + 5#64) 32#8)
    i8 (ρ₂.base 3 + BitVec.ofNat 64 dimOff + 6#64) 49#8)
    i8 (ρ₂.base 3 + BitVec.ofNat 64 dimOff + 7#64) 32#8)
    i8 (ρ₂.base 3 + BitVec.ofNat 64 dimOff + 8#64) 48#8)
    i8 (ρ₂.base 3 + BitVec.ofNat 64 dimOff + 9#64) 10#8
  have hr2_10 : ∀ o < 240,
      m₁_10.get? (ρ₁.base 2 + BitVec.ofNat 64 o) = m₁.get? (ρ₁.base 2 + BitVec.ofNat 64 o) ∧
      m₂_10.get? (ρ₂.base 2 + BitVec.ofNat 64 o) = m₂.get? (ρ₂.base 2 + BitVec.ofNat 64 o) := by
    intro o ho
    constructor
    · exact (hr2_9 o ho).1.trans <| (hr2_8 o ho).1.trans <| (hr2_7 o ho).1.trans <|
        (hr2_6 o ho).1.trans <| (hr2_5 o ho).1.trans <| (hr2_4 o ho).1.trans <|
        (hr2_3 o ho).1.trans <| (hr2_2 o ho).1.trans <| (hr2_1 o ho).1.trans (hr2_0 o ho).1
    · exact (hr2_9 o ho).2.trans <| (hr2_8 o ho).2.trans <| (hr2_7 o ho).2.trans <|
        (hr2_6 o ho).2.trans <| (hr2_5 o ho).2.trans <| (hr2_4 o ho).2.trans <|
        (hr2_3 o ho).2.trans <| (hr2_2 o ho).2.trans <| (hr2_1 o ho).2.trans (hr2_0 o ho).2
  have hlv10 : ∀ off, off + 8 ≤ 240 →
      loadVal m₁_10 i64 (ρ₁.base 2 + BitVec.ofNat 64 off) =
        loadVal m₁ i64 (ρ₁.base 2 + BitVec.ofNat 64 off) ∧
      loadVal m₂_10 i64 (ρ₂.base 2 + BitVec.ofNat 64 off) =
        loadVal m₂ i64 (ρ₂.base 2 + BitVec.ofNat 64 off) := fun off hle =>
    ⟨zs_loadVal_congr fun j hj => by
        rw [show i64.bytes = 8 from rfl] at hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact (hr2_10 (off + j) (by omega)).1,
     zs_loadVal_congr fun j hj => by
        rw [show i64.bytes = 8 from rfl] at hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact (hr2_10 (off + j) (by omega)).2⟩
  have hdb1_10 : loadVal m₁_10 i64 (ρ₁.base 2 + 136#64) =
      some (ρ₁.base 3 + BitVec.ofNat 64 dimOff) :=
    (hlv10 136 (by decide)).1.trans hdb1
  have hdb2_10 : loadVal m₂_10 i64 (ρ₂.base 2 + 136#64) =
      some (ρ₂.base 3 + BitVec.ofNat 64 dimOff) :=
    (hlv10 136 (by decide)).2.trans hdb2
  have hs1_10 : loadVal m₁_10 i64 (ρ₁.base 2 + 144#64) = some (ρ₁.base 4) :=
    (hlv10 144 (by decide)).1.trans hs1
  have hs2_10 : loadVal m₂_10 i64 (ρ₂.base 2 + 144#64) = some (ρ₂.base 4) :=
    (hlv10 144 (by decide)).2.trans hs2
  have hdim_bytes : ∀ i (hi : i < 10),
      m₁_10.get? (ρ₁.base 3 + BitVec.ofNat 64 (dimOff + i)) = some (zsCecKittenDimacs[i]'hi) := by
    intro i hi
    match i with
    | 0 => rw [hne9 0 hi (by decide), hne8 0 hi (by decide), hne7 0 hi (by decide),
               hne6 0 hi (by decide), hne5 0 hi (by decide), hne4 0 hi (by decide),
               hne3 0 hi (by decide), hne2' 0 hi (by decide), hne1 0 hi (by decide), hg0]; rfl
    | 1 => rw [hne9 1 hi (by decide), hne8 1 hi (by decide), hne7 1 hi (by decide),
               hne6 1 hi (by decide), hne5 1 hi (by decide), hne4 1 hi (by decide),
               hne3 1 hi (by decide), hne2' 1 hi (by decide), hg1]; rfl
    | 2 => rw [hne9 2 hi (by decide), hne8 2 hi (by decide), hne7 2 hi (by decide),
               hne6 2 hi (by decide), hne5 2 hi (by decide), hne4 2 hi (by decide),
               hne3 2 hi (by decide), hg2]; rfl
    | 3 => rw [hne9 3 hi (by decide), hne8 3 hi (by decide), hne7 3 hi (by decide),
               hne6 3 hi (by decide), hne5 3 hi (by decide), hne4 3 hi (by decide), hg3]; rfl
    | 4 => rw [hne9 4 hi (by decide), hne8 4 hi (by decide), hne7 4 hi (by decide),
               hne6 4 hi (by decide), hne5 4 hi (by decide), hg4]; rfl
    | 5 => rw [hne9 5 hi (by decide), hne8 5 hi (by decide), hne7 5 hi (by decide),
               hne6 5 hi (by decide), hg5]; rfl
    | 6 => rw [hne9 6 hi (by decide), hne8 6 hi (by decide), hne7 6 hi (by decide), hg6]; rfl
    | 7 => rw [hne9 7 hi (by decide), hne8 7 hi (by decide), hg7]; rfl
    | 8 => rw [hne9 8 hi (by decide), hg8]; rfl
    | 9 => rw [hg9]; rfl
    | _ + 10 => omega
  have hdb_eq_a : db1_a = ρ₁.base 3 + BitVec.ofNat 64 dimOff :=
      Option.some.inj (hldb1_a.symm.trans hdb1_10)
  have hdb_eq_b : db1_b = ρ₁.base 3 + BitVec.ofNat 64 dimOff :=
      Option.some.inj (hldb1_b.symm.trans hdb1_10)
  have hsw_eq_b : sw1_b = ρ₁.base 4 := Option.some.inj (hlsw1_b.symm.trans hs1_10)
  subst hdb_eq_a; subst hdb_eq_b; subst hsw_eq_b
  obtain ⟨fiw1, ⟨hdr1, ⟨⟩⟩, miw1, hrun_iw1, hPiw1⟩ :=
    zs_runEnv_elim zs_lookup_initWs hcall_iw1 hX_iw
  dsimp only [vals, Arg.val] at hrun_iw1
  have hsz4_sub : 3456 + (zsCecTo6 ρ₁).size 5 = ρ₁.size 4 := by
    change 3456 + (ρ₁.size 4 - 3456) = _; omega
  have hw4_map : ∀ o < 3456, (m₁_10.get? (ρ₁.base 4 + BitVec.ofNat 64 o)).isSome = true :=
    fun o ho => hinv9.fullMapped₁ _ ⟨4, by rw [hnum5]; decide, o, by omega, rfl⟩
  have hw5_map : ∀ o < (zsCecTo6 ρ₁).size 5,
      (m₁_10.get? ((zsCecTo6 ρ₁).base 5 + BitVec.ofNat 64 o)).isSome = true := fun o ho => by
    change (m₁_10.get? ((ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 o)).isSome = true
    rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hinv9.fullMapped₁ _ ⟨4, by rw [hnum5]; decide, 3456 +
      o, by change o < ρ₁.size 4 - 3456 at ho; omega, rfl⟩
  obtain ⟨fiw1', fiw2, miw1', miw2, hriw1, hriw2, hr2_iw, hzm6_iw⟩ :=
    zs_cec_kissat_init_ws_512k_reloc hvp6 rfl rfl rfl (by omega) hdim10 hm9 hdim_bytes hw4_map
      hw5_map
  rw [hsz4_sub] at hriw1 hriw2
  obtain ⟨hhdr_eq, hmiw_eq⟩ := interpFn_ok_eq hrun_iw1 hriw1
  have hhdr1_val : hdr1 = ρ₁.base 4 + 2304#64 := congrArg Prod.fst hhdr_eq
  subst hhdr1_val; subst hmiw_eq
  have hzm5_iw : ZSMemRel (zsCecOuterCfg .withKitten wh) ρ₁ ρ₂ miw1 miw2 :=
    zs_cecRun6_to_outer (Or.inr rfl) hvp h3456 hzm6_iw
  have hinv_iw : ZSCecOuterInv .withKitten wh dimOff dimCap ρ₁ ρ₂ miw1 miw2 :=
    zs_cecOuter_inv_of_r2_eq hinv9
      (fun p hp => zs_interpFlat_isSome_mono fiw1' hriw1 p (hinv9.fullMapped₁ p hp))
      (fun o ho _ => hr2_iw o (by
        change o < ρ₁.size 2
        have hsz2 : 240 ≤ ρ₁.size 2 := hvp.valid₁.structSize 2 (by rw [hnum5]; decide) _ rfl
        omega))
  have hcont_iw := hP_iw (ρ₁.base 4 + 2304#64, ()) miw1 hPiw1
  dsimp only [wp_let, Op.wp, OpCode.wp, wp_load, wp_store, wp_jnz, wp_ret, vals, Arg.val,
    liftCmp, lift2, CmpOp.evalBits] at hcont_iw
  have hhdr1_nz : decide (ρ₁.base 4 + 2304#64 = 0) = false := by
    have hpos4 := hvp.valid₁.base_pos (r := 4) (by rw [hnum5]; decide)
    have hfit4 := hvp.valid₁.fits 4 (by rw [hnum5]; decide)
    simp only [decide_eq_false_iff_not]; intro hz
    have := congrArg BitVec.toNat hz
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; simp at this; omega
  have hhdr2_nz : decide (ρ₂.base 4 + 2304#64 = 0) = false := by
    have hpos4 := hvp.valid₂.base_pos (r := 4) (by rw [hnum5]; decide)
    have hfit4 := hvp.valid₂.fits 4 (by rw [hnum5]; decide)
    have hsz4_2 := hvp.sameSize 4 (by rw [hnum5]; decide)
    simp only [decide_eq_false_iff_not]; intro hz
    have := congrArg BitVec.toNat hz
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; simp at this; omega
  obtain ⟨scr1, hlscr1, P_mv, X_mv, hcall_mv, hP_mv, hX_mv⟩ :=
    hcont_iw.2 hhdr1_nz
  obtain ⟨fmv1, ⟨mv1, ⟨⟩⟩, mmv1, hrun_mv1, hPmv1⟩ :=
      zs_runEnv_elim zs_lookup_kittenMaxVars hcall_mv hX_mv
  dsimp only [vals, Arg.val] at hrun_mv1
  have hcont_mv := hP_mv (mv1, ()) mmv1 hPmv1
  dsimp only [wp_let, Op.wp, OpCode.wp, wp_store, wp_jnz, wp_ret, vals, Arg.val,
    liftCmp, lift2, CmpOp.evalBits] at hcont_mv
  have hchk_scr : zsCheckLoadAddrHdr (zsCecOuterCfg .withKitten wh) i64 (.hdr 4 3232 3232 0) =
      some (.scal .any) := by cases wh <;> t_kernel_rfl
  have ha3232 : ZSValRel (zsCecOuterCfg .withKitten wh) ρ₁ ρ₂ (.hdr 4 3232 3232 0) i64
      (ρ₁.base 4 + 2304#64 + 928#64) (ρ₂.base 4 + 2304#64 + 928#64) :=
    ⟨by rw [hnum5]; decide, 3232, Nat.le_refl _, Nat.le_refl _, by simp, by omega,
      by rw [BitVec.add_assoc]; rfl, by rw [BitVec.add_assoc]; rfl⟩
  obtain ⟨scr2, hlscr2⟩ := zs_loadVal_hdr_isSome hvp hzm5_iw hchk_scr ha3232 hlscr1
  obtain ⟨rfl, _⟩ := zs_load_reloc_hdr_sound hvp hzm5_iw hchk_scr ha3232 hlscr1 hlscr2
  -- Build `Func.wp (zsMayUbEnv cecLinkedMod)` on `ρ₂`!
  have hwp2 : Func.wp (zsMayUbEnv cecLinkedMod) fnInitKitten.body (ρ₂.base 2, ()) m₂
      (fun r₂ m₂' => r₂ = (ok₁, ()) ∧
        ZSMemRel (zsCecOuterCfg .withKitten wh) ρ₁ ρ₂ m₁' m₂' ∧
        ZSCecOuterInv .withKitten wh dimOff dimCap ρ₁ ρ₂ m₁' m₂') (fun _ _ _ _ => False) := by
    dsimp only [Func.wp, fnInitKitten, LeanQbe.T.Examples.Cec.Src.ConeSat.cec_init_kitten_body,
      wp_let, Op.wp, OpCode.wp, wp_load, wp_store, wp_jnz, wp_ret, vals, Arg.val,
      liftCmp, lift2, CmpOp.evalBits]
    refine ⟨_, he2, _, hs2, ?_⟩
    rw [hsub_eq, hlt512]
    refine ⟨fun h => (by cases h), fun _ => ?_⟩
    refine ⟨_, hdb2, hi2_0, hi2_1, hi2_2, hi2_3, hi2_4, hi2_5, hi2_6, hi2_7, hi2_8, hi2_9,
      _, hdb2_10, _, hdb2_10, _, hs2_10,
      fun r_iw2 miw2_r => r_iw2 = (ρ₂.base 4 + 2304#64, ()) ∧ miw2_r = miw2,
      fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => h⟩
    · refine ⟨fnInitWs.body, zs_lookup_initWs, fun _ => ?_⟩
      dsimp only [vals, Arg.val]; exact ⟨fiw2, (ρ₂.base 4 + 2304#64, ()), miw2, hriw2, rfl, rfl⟩
    · rintro _ miw2_r ⟨rfl, hmeq_iw⟩
      rw [hmeq_iw]
      dsimp only [wp_let, Op.wp, OpCode.wp, wp_load, wp_store, wp_jnz, wp_ret, vals, Arg.val,
        liftCmp, lift2, CmpOp.evalBits]
      refine ⟨fun h => False.elim ((of_decide_eq_false hhdr2_nz) (of_decide_eq_true h)),
          fun _ => ⟨scr1, hlscr2,
        fun r_mv2 mmv2 => r_mv2 = (mv1, ()) ∧
          ZSMemRel (zsCecOuterCfg .withKitten wh) ρ₁ ρ₂ mmv1 mmv2 ∧
          ZSCecOuterInv .withKitten wh dimOff dimCap ρ₁ ρ₂ mmv1 mmv2,
        fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => h⟩⟩
      · refine ⟨fnKittenMaxVars.body, zs_lookup_kittenMaxVars, fun hne_mv => ?_⟩
        dsimp only [vals, Arg.val] at hne_mv ⊢
        obtain ⟨fmv2, ⟨mv2, ⟨⟩⟩, mmv2, hrmv2, ⟨⟨rfl, _⟩, _⟩, hmmv, hinvmv⟩ :=
          zs_kittenMaxVars_lockstep .withKitten wh dimOff dimCap ρ₁ ρ₂ hg fmv1 (scr1, ()) (scr1, ())
            miw1 miw2 (mv1, ()) mmv1 ⟨⟨rfl, trivial⟩, trivial⟩ hzm5_iw hinv_iw hrun_mv1 hne_mv
        exact ⟨fmv2, (mv1, ()), mmv2, hrmv2, rfl, hmmv, hinvmv⟩
      · rintro ⟨mv2, ⟨⟩⟩ mmv2 ⟨heq_mv, hmmv, hinvmv⟩
        cases heq_mv
        dsimp only [wp_let, Op.wp, OpCode.wp, wp_store, wp_jnz, wp_ret, vals, Arg.val,
          liftCmp, lift2, CmpOp.evalBits]
        have hchk_st224 : zsCheckStoreAddrHdr (zsCecOuterCfg .withKitten wh) i32 (.scal .any)
            (.hdr 2 224 224 0) = true := by cases wh <;> t_kernel_rfl
        have hchk_st228 : zsCheckStoreAddrHdr (zsCecOuterCfg .withKitten wh) i32 (.scal .any)
            (.hdr 2 228 228 0) = true := by cases wh <;> t_kernel_rfl
        have hchk_st152 : zsCheckStoreAddrHdr (zsCecOuterCfg .withKitten wh) i64 (.hdr 4 2304 2304
            0)
            (.hdr 2 152 152 0) = true := by cases wh <;> t_kernel_rfl
        have hsz2 : 240 ≤ ρ₁.size 2 :=
          hvp.valid₁.structSize 2 (by rw [hnum5]; decide) (zsCecOuterCtxDesc .withKitten wh) rfl
        have hmap2 : ∀ off w, off + w ≤ 240 →
            ∃ i, mmv2.loadInt (ρ₂.base 2 + BitVec.ofNat 64 off) w = some i := fun off w hle =>
          zs_loadInt_of_mapped fun j hj => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact (hmmv.mappedEq 2 (by rw [hnum5]; decide) (off + j) (by omega)).mp
              (hinvmv.fullMapped₁ _ ⟨2, by rw [hnum5]; decide, off + j, by omega, rfl⟩)
        refine ⟨fun hmvz => ?_, fun hmvz => ?_⟩
        · obtain ⟨⟨j1, hj1⟩, ⟨k1, hk1⟩, heq, rfl⟩ := hcont_mv.1 hmvz; cases heq
          obtain ⟨j2, hj2⟩ := hmap2 224 4 (by decide)
          obtain ⟨hm_a, hinv_a⟩ := zs_cecOuter_r2_slot_store hvp hmmv hinvmv hchk_st224
            (fun j hj => by change j < 4 at hj; omega) (by decide) ⟨rfl, trivial⟩ hj1 hj2
          obtain ⟨k2, hk2⟩ := zs_loadInt_of_mapped (m :=
              storeMem mmv2 i32 (ρ₂.base 2 + 224#64) 0#32)
            (a := ρ₂.base 2 + 228#64) (n := 4) fun j hj => by
              rw [show (228#64 : BitVec 64) = BitVec.ofNat 64 228 from rfl,
                BitVec.add_assoc, ← BitVec.ofNat_add]
              exact (hm_a.mappedEq 2 (by rw [hnum5]; decide) (228 + j) (by omega)).mp
                (hinv_a.fullMapped₁ _ ⟨2, by rw [hnum5]; decide, 228 + j, by omega, rfl⟩)
          obtain ⟨hm_b, hinv_b⟩ := zs_cecOuter_r2_slot_store hvp hm_a hinv_a hchk_st228
            (fun j hj => by change j < 4 at hj; omega) (by decide) ⟨rfl, trivial⟩ hk1 hk2
          exact ⟨⟨j2, hj2⟩, ⟨k2, hk2⟩, rfl, hm_b, hinv_b⟩
        · obtain ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩, ⟨c1, hc1⟩, heq, rfl⟩ := hcont_mv.2 hmvz; cases heq
          obtain ⟨a2, ha2⟩ := hmap2 152 8 (by decide)
          have hkh_rel : ZSValRel (zsCecOuterCfg .withKitten wh) ρ₁ ρ₂ (.hdr 4 2304 2304 0) i64
              (ρ₁.base 4 + 2304#64) (ρ₂.base 4 + 2304#64) :=
            ⟨by rw [hnum5]; decide, 2304, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩
          obtain ⟨hm_a, hinv_a⟩ := zs_cecOuter_r2_slot_store hvp hmmv hinvmv hchk_st152
            (fun j hj => by change j < 8 at hj; omega) (by decide) hkh_rel ha1 ha2
          obtain ⟨b2, hb2⟩ := zs_loadInt_of_mapped (m :=
              storeMem mmv2 i64 (ρ₂.base 2 + 152#64) (ρ₂.base 4 + 2304#64))
            (a := ρ₂.base 2 + 228#64) (n := 4) fun j hj => by
              rw [show (228#64 : BitVec 64) = BitVec.ofNat 64 228 from rfl,
                BitVec.add_assoc, ← BitVec.ofNat_add]
              exact (hm_a.mappedEq 2 (by rw [hnum5]; decide) (228 + j) (by omega)).mp
                (hinv_a.fullMapped₁ _ ⟨2, by rw [hnum5]; decide, 228 + j, by omega, rfl⟩)
          obtain ⟨hm_b, hinv_b⟩ := zs_cecOuter_r2_slot_store hvp hm_a hinv_a hchk_st228
            (fun j hj => by change j < 4 at hj; omega) (by decide) ⟨rfl, trivial⟩ hb1 hb2
          obtain ⟨c2, hc2⟩ := zs_loadInt_of_mapped (m :=
              storeMem (storeMem mmv2 i64 (ρ₂.base 2 + 152#64) (ρ₂.base 4 +
                2304#64)) i32 (ρ₂.base 2 + 228#64) (mv1.setWidth 32))
            (a := ρ₂.base 2 + 224#64) (n := 4) fun j hj => by
              rw [show (224#64 : BitVec 64) = BitVec.ofNat 64 224 from rfl,
                BitVec.add_assoc, ← BitVec.ofNat_add]
              exact (hm_b.mappedEq 2 (by rw [hnum5]; decide) (224 + j) (by omega)).mp
                (hinv_b.fullMapped₁ _ ⟨2, by rw [hnum5]; decide, 224 + j, by omega, rfl⟩)
          obtain ⟨hm_c, hinv_c⟩ := zs_cecOuter_r2_slot_store hvp hm_b hinv_b hchk_st224
            (fun j hj => by change j < 4 at hj; omega) (by decide) ⟨rfl, trivial⟩ hc1 hc2
          exact ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩, ⟨c2, hc2⟩, rfl, hm_c, hinv_c⟩
  obtain ⟨f₂, ⟨ok₂, ⟨⟩⟩, m₂', hr₂, heq, hm', hinv'⟩ :=
    zs_wp_mayUb_to_interpFn hwf (by t_kernel_rfl) hwp2 hne2
  cases heq
  exact ⟨f₂, m₂', hr₂, hm', hinv'⟩

private theorem zs_cecInitKitten_lockstep (mode : ZSCecMode) (wh : Bool) (dimOff dimCap : Nat) :
    ZSFnLockstepGoodAnyInv (zsCecOuterCfg mode wh) cecLinkedMod fnInitKitten
      ⟨[zsCecCxPtr], [zsCecScal]⟩ (ZSCecOuterInv mode wh dimOff dimCap) := by
  intro ρ₁ ρ₂ hg fuel₁ ⟨cx₁, ⟨⟩⟩ ⟨cx₂, ⟨⟩⟩ m₁ m₂ ⟨ok₁, ⟨⟩⟩ m₁'
    ⟨hcx, _⟩ hm hinv h1 hne2
  obtain ⟨rfl, rfl⟩ := zs_cx_eq_base2 hcx
  have hvp := hg.toValidPair
  by_cases hm_wk : mode = .withKitten
  · subst hm_wk
    obtain ⟨f₂, m₂', hr₂, hm', hinv'⟩ :=
      zs_cecInitKitten_from_preKitten hg (zs_cecOuter_to_preKitten hvp hm hinv).1 hinv h1 hne2
    exact ⟨f₂, (ok₁, ()), m₂', hr₂, ⟨⟨rfl, trivial⟩, trivial⟩, hm', hinv'⟩
  · have hwf : fnInitKitten.body.Wf :=
      LeanQbe.T.Examples.Cec.Src.ConeSat.fns_wf fnInitKitten zs_mem_cone3
    have hwp1 := zs_interpFn_to_wp_runEnv hwf (by t_kernel_rfl) h1
    dsimp only [Func.wp, fnInitKitten, LeanQbe.T.Examples.Cec.Src.ConeSat.cec_init_kitten_body,
      wp_let, Op.wp, OpCode.wp, wp_load, wp_store, wp_jnz, wp_ret, vals, Arg.val,
      liftCmp, lift2, CmpOp.evalBits] at hwp1
    obtain ⟨we1, hlwe1, sw1, hlsw1, hbr512⟩ := hwp1
    have hlt512 : ∃ we2 sw2,
        loadVal m₂ i64 (ρ₂.base 2 + 8#64) = some we2 ∧
        loadVal m₂ i64 (ρ₂.base 2 + 144#64) = some sw2 ∧
        (we1 - sw1).ult 524288 = true ∧ (we2 - sw2).ult 524288 = true := by
      cases mode with
      | withKitten => exact False.elim (hm_wk rfl)
      | noKissat =>
        obtain ⟨subOff, _, hle, hlt, he1, he2, hs1, hs2⟩ := hinv.subWork
        have := Option.some.inj (hlwe1.symm.trans he1); subst we1
        have := Option.some.inj (hlsw1.symm.trans hs1); subst sw1
        have hsub : ∀ b : BitVec 64,
            (b + BitVec.ofNat 64 (ρ₁.size 3)) - (b + BitVec.ofNat 64 subOff) =
              BitVec.ofNat 64 (ρ₁.size 3 - subOff) := fun b => by
          have : BitVec.ofNat 64 (ρ₁.size 3) - BitVec.ofNat 64 subOff =
              BitVec.ofNat 64 (ρ₁.size 3 - subOff) := by
            have hfit3 := hvp.valid₁.fits 3 (by cases wh <;> decide)
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)),
              BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
          rw [← this]; bv_omega
        have hu : (BitVec.ofNat 64 (ρ₁.size 3 - subOff)).ult 524288 = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ρ₁.size 3 -
            subOff < 2 ^ 64),
            show (524288 : BitVec 64).toNat = 524288 from rfl, decide_eq_true_eq]; omega
        exact ⟨_, _, he2, hs2, by rw [hsub]; exact hu, by rw [hsub]; exact hu⟩
      | kissatOnly =>
        obtain ⟨_, hlt, he1, he2, hs1, hs2⟩ := hinv.subWork
        have := Option.some.inj (hlwe1.symm.trans he1); subst we1
        have := Option.some.inj (hlsw1.symm.trans hs1); subst sw1
        have hsub : ∀ b : BitVec 64,
            (b + BitVec.ofNat 64 (ρ₁.size 4)) - b = BitVec.ofNat 64 (ρ₁.size 4) :=
              fun b => by bv_omega
        have hu : (BitVec.ofNat 64 (ρ₁.size 4)).ult 524288 = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : ρ₁.size 4 < 2 ^ 64),
            show (524288 : BitVec 64).toNat = 524288 from rfl, decide_eq_true_eq]; omega
        exact ⟨_, _, he2, hs2, by rw [hsub]; exact hu, by rw [hsub]; exact hu⟩
    obtain ⟨we2, sw2, hlwe2, hlsw2, hlt1, hlt2⟩ := hlt512
    obtain ⟨⟨j1, hj1⟩, ⟨k1, hk1⟩, heq, rfl⟩ := hbr512.1 hlt1; cases heq
    have h2_lt : 2 < (zsCecOuterCfg mode wh).numRegions := by cases mode <;> cases wh <;> decide
    have hsz2 : 240 ≤ ρ₁.size 2 :=
        hvp.valid₁.structSize 2 h2_lt (zsCecOuterCtxDesc mode wh) (by cases mode <;> rfl)
    have hchk_st224 : zsCheckStoreAddrHdr (zsCecOuterCfg mode wh) i32 (.scal (.range 0 0 0))
        (.hdr 2 224 224 0) = true := by cases mode <;> cases wh <;> t_kernel_rfl
    have hchk_st228 : zsCheckStoreAddrHdr (zsCecOuterCfg mode wh) i32 (.scal .any)
        (.hdr 2 228 228 0) = true := by cases mode <;> cases wh <;> t_kernel_rfl
    obtain ⟨j2, hj2⟩ := zs_loadInt_of_mapped (m := m₂) (a := ρ₂.base 2 + 224#64) (n :=
        4) fun j hj => by
      rw [show (224#64 : BitVec 64) =
        BitVec.ofNat 64 224 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (hm.mappedEq 2 h2_lt (224 + j) (by omega)).mp
        (hinv.fullMapped₁ _ ⟨2, h2_lt, 224 + j, by omega, rfl⟩)
    obtain ⟨hm_a, hinv_a⟩ := zs_cecOuter_r2_slot_store hvp hm hinv hchk_st224
      (fun j hj => by change j < 4 at hj; omega) (by decide)
      (v₁ := 0#32) (v₂ := 0#32)
      ⟨rfl, by dsimp only [ZSScalRel]; exact ⟨Nat.le_refl _, Nat.le_refl _, by decide⟩⟩ hj1 hj2
    obtain ⟨k2, hk2⟩ := zs_loadInt_of_mapped (m := storeMem m₂ i32 (ρ₂.base 2 + 224#64) 0#32)
      (a := ρ₂.base 2 + 228#64) (n := 4) fun j hj => by
        rw [show (228#64 : BitVec 64) =
          BitVec.ofNat 64 228 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact (hm_a.mappedEq 2 h2_lt (228 + j) (by omega)).mp
          (hinv_a.fullMapped₁ _ ⟨2, h2_lt, 228 + j, by omega, rfl⟩)
    obtain ⟨hm_b, hinv_b⟩ := zs_cecOuter_r2_slot_store hvp hm_a hinv_a hchk_st228
      (fun j hj => by change j < 4 at hj; omega) (by decide) ⟨rfl, trivial⟩ hk1 hk2
    have hwp2 : Func.wp (zsMayUbEnv cecLinkedMod) fnInitKitten.body (ρ₂.base 2, ()) m₂
        (fun r₂ m₂' => r₂ = (false, ()) ∧
          m₂' = storeMem (storeMem m₂ i32 (ρ₂.base 2 + 224#64) 0#32) i32 (ρ₂.base 2 + 228#64) 0#32)
        (fun _ _ _ _ => False) := by
      dsimp only [Func.wp, fnInitKitten, LeanQbe.T.Examples.Cec.Src.ConeSat.cec_init_kitten_body,
        wp_let, Op.wp, OpCode.wp, wp_load, wp_store, wp_jnz, wp_ret, vals, Arg.val,
        liftCmp, lift2, CmpOp.evalBits]
      refine ⟨we2, hlwe2, sw2, hlsw2, ?_⟩
      rw [hlt2]
      exact ⟨fun _ => ⟨⟨j2, hj2⟩, ⟨k2, hk2⟩, rfl, rfl⟩, fun h => (by cases h)⟩
    obtain ⟨f₂, _, _, hr₂, rfl, rfl⟩ := zs_wp_mayUb_to_interpFn hwf (by t_kernel_rfl) hwp2 hne2
    exact ⟨f₂, (false, ()), _, hr₂, ⟨⟨rfl, trivial⟩, trivial⟩, hm_b, hinv_b⟩

/-! ## 5. Semantic Callee 5: `cec_cone_refute_kissat` -/

private theorem zs_kissat_solve_bytes_lt3456_interp
    {cnfPtr workPtr fuel : BitVec 64} {cnfLen wlen : Nat} {m : Mem 64}
    (hal : workPtr.toNat % 8 = 0) (hwlt : wlen < 3456) :
    ∃ f, interpFn cecLinkedMod f fnSolveBytesLit
      (cnfPtr, BitVec.ofNat 64 cnfLen, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m =
        .ok (0#64, ()) m := by
  have hwf_s : Search.kissat_solve_bytes_seeded_body.Wf :=
    LeanQbe.T.Examples.Kissat.Proofs.Full.full_moduleOk.wf_mem zsFnSolveBytesSeeded_mem
  have hwf_b : Search.kissat_solve_bytes_body.Wf :=
    LeanQbe.T.Examples.Kissat.Proofs.Full.full_moduleOk.wf_mem zsFnSolveBytes_mem
  have hwp_s : Func.wp (fun _ _ _ _ _ _ _ => False) Search.kissat_solve_bytes_seeded_body
      (cnfPtr, BitVec.ofNat 64 cnfLen, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ()) m
      (fun r mv => r = (0#64, ()) ∧ mv = m) (fun _ _ _ _ => False) := by
    have hlt_bv : (BitVec.ofNat 64 wlen).ult 3456 = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wlen < 2 ^ 64),
        show (3456 : BitVec 64).toNat = 3456 from rfl, decide_eq_true_eq]; omega
    have hpad0 : ((8 - (workPtr &&& 7)) &&& 7) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have h7 : (workPtr &&& 7).toNat = 0 := by
        rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 7 from rfl,
          Nat.and_two_pow_sub_one_eq_mod workPtr.toNat 3]; exact hal
      have h7eq : workPtr &&& 7 = 0#64 := BitVec.eq_of_toNat_eq h7
      rw [h7eq]; decide
    dsimp only [Func.wp, Search.kissat_solve_bytes_seeded_body,
      wp_let, Op.wp, OpCode.wp, wp_jnz, wp_ret, vals, Arg.val,
      liftCmp, lift2, lift1, CmpOp.evalBits]
    refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ =>
      ⟨fun _ => ⟨rfl, rfl⟩, fun _ =>
      ⟨fun _ => ⟨rfl, rfl⟩, fun _ =>
      ⟨fun _ => ⟨rfl, rfl⟩, fun _ =>
      ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩⟩⟩⟩⟩
    rw [hpad0, BitVec.zero_add, hlt_bv]
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩
  have hren_s := Func.renorm_spec hwf_s hwp_s
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hren_s
  obtain ⟨fs, res_s, hrs, hne_s, hok_s⟩ := wp_terminates_flat
    (M := kissatModule) (fun _ _ _ _ _ _ _ h => False.elim h)
    (fun r mv => r = (0#64, ()) ∧ mv = m) (fun _ _ _ _ => False)
    (reifyFunc Search.kissat_solve_bytes_seeded_body) (by t_kernel_rfl) [] []
    (pushTup (as := [i64, i64, i64, i64, i64, i64])
      (cnfPtr, BitVec.ofNat 64 cnfLen, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64,
        ()) []) m .nil hren_s
  cases res_s with
  | outOfFuel => exact False.elim (hne_s rfl)
  | ub => exact False.elim hok_s
  | exit _ _ _ => exact False.elim hok_s
  | ok r mv =>
    rcases hok_s with ⟨rfl, hmv⟩; rw [hmv] at hrs
    have hwp_b : Func.wp (runEnv kissatModule) Search.kissat_solve_bytes_body
        (cnfPtr, BitVec.ofNat 64 cnfLen, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m
        (fun r mv => r = (0#64, ()) ∧ mv = m) (fun _ _ _ _ => False) := by
      dsimp only [Func.wp, Search.kissat_solve_bytes_body, wp, vals, Arg.val]
      exact ⟨fun r mv => r = (0#64, ()) ∧ mv = m, fun _ _ _ _ => False,
        zs_runEnv_of_interpFn zsFnSolveBytesSeeded_mem hrs, fun _ _ h => h, fun _ _ _ _ h => h⟩
    have hren_b := Func.renorm_spec hwf_b hwp_b
    dsimp only [Func.wp, Func.renorm, denoteFunc] at hren_b
    have hterm_k : EnvTerminates kissatModule (runEnv kissatModule) :=
      fun _ _ _ _ _ _ _ ⟨body, f, res, hlk, hr, hne, hP⟩ => ⟨body, hlk, f, res, hr, hne, hP⟩
    obtain ⟨fb, res_b, hrb, hne_b, hok_b⟩ := wp_terminates_flat hterm_k
      (fun r mv => r = (0#64, ()) ∧ mv = m) (fun _ _ _ _ => False)
      (reifyFunc Search.kissat_solve_bytes_body) (by t_kernel_rfl) [] []
      (pushTup (as := [i64, i64, i64, i64, i64])
        (cnfPtr, BitVec.ofNat 64 cnfLen, workPtr, BitVec.ofNat 64 wlen, fuel, ()) []) m .nil hren_b
    cases res_b with
    | outOfFuel => exact False.elim (hne_b rfl)
    | ub => exact False.elim hok_b
    | exit _ _ _ => exact False.elim hok_b
    | ok r mv =>
      rcases hok_b with ⟨rfl, hmv'⟩; rw [hmv'] at hrb
      exact ⟨fb, zs_kissat_to_cecLinkedMod hrb⟩

private theorem zs_cecConeRefuteKissat_lockstep (mode : ZSCecMode) (wh : Bool)
    (dimOff dimCap : Nat) :
    ZSFnLockstepGoodAnyInv (zsCecOuterCfg mode wh) cecLinkedMod fnConeRefuteKissat
      ⟨[zsCecCxPtr, zsCecScal, zsCecScal, zsCecScal, zsCecScal], [zsCecScal]⟩
      (ZSCecOuterInv mode wh dimOff dimCap) := by
  intro ρ₁ ρ₂ hg fuel₁ ⟨cx₁, lhs₁, rhs₁, nc₁, nv₁, ⟨⟩⟩ ⟨cx₂, lhs₂, rhs₂, nc₂, nv₂, ⟨⟩⟩
    m₁ m₂ ⟨ok₁, ⟨⟩⟩ m₁' ⟨hcx, ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, _⟩ hm hinv h1 hne2
  obtain ⟨rfl, rfl⟩ := zs_cx_eq_base2 hcx
  have hvp := hg.toValidPair
  have h2_lt : 2 < (zsCecOuterCfg mode wh).numRegions := by cases mode <;> cases wh <;> decide
  have hsz2 : 240 ≤ ρ₁.size 2 :=
    hvp.valid₁.structSize 2 h2_lt (zsCecOuterCtxDesc mode wh) (by cases mode <;> rfl)
  have hwf : fnConeRefuteKissat.body.Wf :=
    LeanQbe.T.Examples.Cec.Src.ConeSat.fns_wf fnConeRefuteKissat zs_mem_cone8
  have hwp1 := zs_interpFn_to_wp_runEnv hwf (by t_kernel_rfl) h1
  simp only [Func.wp, fnConeRefuteKissat,
    LeanQbe.T.Examples.Cec.Src.ConeSat.cec_cone_refute_kissat_body] at hwp1
  obtain ⟨P_db, X_db, hcall_db, hP_db, hX_db⟩ := hwp1
  obtain ⟨fdb1, ⟨need, ⟨⟩⟩, mdb1, hrun_db1, hPdb1⟩ :=
      zs_runEnv_elim zs_lookup_coneDimacsBytes hcall_db hX_db
  dsimp only [vals, Arg.val] at hrun_db1
  have hcont_db := hP_db (need, ()) mdb1 hPdb1
  dsimp only [wp_let, Op.wp, OpCode.wp, wp_load, wp_jnz, wp_ret, vals, Arg.val,
    liftCmp, lift2, CmpOp.evalBits] at hcont_db
  have hwp2 : Func.wp (zsMayUbEnv cecLinkedMod) fnConeRefuteKissat.body
      (ρ₂.base 2, lhs₁, rhs₁, nc₁, nv₁, ()) m₂
      (fun r₂ m₂' =>
        ZSTupValRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ [zsCecScal] [.bool] (ok₁, ()) r₂ ∧
        ZSMemRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ m₁' m₂' ∧
        ZSCecOuterInv mode wh dimOff dimCap ρ₁ ρ₂ m₁' m₂') (fun _ _ _ _ => False) := by
    simp only [Func.wp, fnConeRefuteKissat,
      LeanQbe.T.Examples.Cec.Src.ConeSat.cec_cone_refute_kissat_body]
    refine ⟨fun r_db2 mdb2 => r_db2 = (need, ()) ∧
        ZSMemRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ mdb1 mdb2 ∧
        ZSCecOuterInv mode wh dimOff dimCap ρ₁ ρ₂ mdb1 mdb2,
      fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => h⟩
    · refine ⟨fnConeDimacsBytes.body, zs_lookup_coneDimacsBytes, fun hne_sub => ?_⟩
      dsimp only [vals, Arg.val] at hne_sub ⊢
      obtain ⟨fdb2, ⟨need2, ⟨⟩⟩, mdb2, hr_db2, ⟨⟨rfl, _⟩, _⟩, hmdb, hinvdb⟩ :=
        zs_cecConeDimacsBytes_lockstep mode wh dimOff dimCap ρ₁ ρ₂ hg fdb1
          (ρ₁.base 2, lhs₁, rhs₁, nc₁, nv₁, ()) (ρ₂.base 2, lhs₁, rhs₁, nc₁, nv₁, ())
          m₁ m₂ (need, ()) mdb1
          ⟨hcx, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩, trivial⟩
          hm hinv hrun_db1 hne_sub
      exact ⟨fdb2, (need, ()), mdb2, hr_db2, rfl, hmdb, hinvdb⟩
    · rintro ⟨need', ⟨⟩⟩ mdb2 ⟨heq_db, hmdb, hinvdb⟩; cases heq_db
      dsimp only [wp_let, Op.wp, OpCode.wp, wp_load, wp_jnz, wp_ret, vals, Arg.val,
        liftCmp, lift2, CmpOp.evalBits]
      obtain ⟨dcap1, hldcap1, hbr_cap⟩ := hcont_db
      obtain ⟨h64, hlt32, hdimCap, _, _, hdc1, hdc2⟩ := hinvdb.dimBuf
      have := Option.some.inj (hldcap1.symm.trans hdc1); subst dcap1
      refine ⟨BitVec.ofNat 32 dimCap, hdc2, ?_⟩
      cases hgt : (BitVec.setWidth 64 (BitVec.ofNat 32 dimCap)).ult need with
      | true =>
        rcases hbr_cap.1 hgt with ⟨heq, rfl⟩; cases heq
        exact ⟨fun _ => ⟨⟨⟨rfl, trivial⟩, trivial⟩, hmdb, hinvdb⟩, fun h => (by cases h)⟩
      | false =>
        refine ⟨fun h => (by cases h), fun _ => ?_⟩
        have hneed_le : need.toNat ≤ dimCap := by
          simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_setWidth,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32,
            Nat.mod_eq_of_lt (by omega : dimCap < 2 ^ 64)] at hgt
          omega
        obtain ⟨P_wc, X_wc, hcall_wc, hP_wc, hX_wc⟩ := hbr_cap.2 hgt
        obtain ⟨fwc1, ⟨len, ⟨⟩⟩, mwc1, hrun_wc1, hPwc1⟩ :=
            zs_runEnv_elim zs_lookup_writeConeDimacs hcall_wc hX_wc
        dsimp only [vals, Arg.val] at hrun_wc1
        have hcont_wc := hP_wc (len, ()) mwc1 hPwc1
        dsimp only [wp_let, Op.wp, OpCode.wp, wp_load, wp_store, wp_jnz, wp_ret, vals, Arg.val,
          liftCmp, lift2, CmpOp.evalBits] at hcont_wc
        refine ⟨fun r_wc2 mwc2 => r_wc2 = (len, ()) ∧
            ZSMemRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ mwc1 mwc2 ∧
            ZSCecOuterInv mode wh dimOff dimCap ρ₁ ρ₂ mwc1 mwc2,
          fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => h⟩
        · refine ⟨fnWriteConeDimacs.body, zs_lookup_writeConeDimacs, fun hne_sub => ?_⟩
          dsimp only [vals, Arg.val] at hne_sub ⊢
          obtain ⟨fwc2, ⟨len2, ⟨⟩⟩, mwc2, hr_wc2, ⟨⟨rfl, _⟩, _⟩, hmwc, hinvwc⟩ :=
            zs_cecWriteConeDimacs_lockstep mode wh dimOff dimCap ρ₁ ρ₂ hg fwc1
              (ρ₁.base 2, lhs₁, rhs₁, nc₁, nv₁, ()) (ρ₂.base 2, lhs₁, rhs₁, nc₁, nv₁, ())
              mdb1 mdb2 (len, ()) mwc1
              ⟨hcx, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩, trivial⟩
              hmdb hinvdb hrun_wc1 hne_sub
          exact ⟨fwc2, (len, ()), mwc2, hr_wc2, rfl, hmwc, hinvwc⟩
        · rintro ⟨len', ⟨⟩⟩ mwc2 ⟨heq_wc, hmwc, hinvwc⟩; cases heq_wc
          dsimp only [wp_let, Op.wp, OpCode.wp, wp_load, wp_store, wp_jnz, wp_ret, vals, Arg.val,
            liftCmp, lift2, CmpOp.evalBits]
          refine ⟨fun hne_len => ?_, fun hne_len => ?_⟩
          · rcases hcont_wc.1 hne_len with ⟨heq, rfl⟩; cases heq
            exact ⟨⟨⟨rfl, trivial⟩, trivial⟩, hmwc, hinvwc⟩
          · have hlen_eq : len = need := by
              by_cases h : len = need
              · exact h
              · exfalso; simp [h] at hne_len
            subst len
            obtain ⟨⟨j1, hj1⟩, ⟨k1, hk1⟩, db1, hldb1, sw1, hlsw1, we1, hlwe1, sw1', hlsw1',
                sf1, hlsf1, P_sb, X_sb, hcall_sb, hP_sb, hX_sb⟩ :=
              hcont_wc.2 hne_len
            obtain ⟨fsb1, ⟨res, ⟨⟩⟩, msb1, hrun_sb1, hPsb1⟩ :=
                zs_runEnv_elim zs_lookup_solveBytes hcall_sb hX_sb
            dsimp only [vals, Arg.val] at hrun_sb1
            have hchk_st224 : zsCheckStoreAddrHdr (zsCecOuterCfg mode wh) i32 (.scal (.range 0 0 0))
                (.hdr 2 224 224 0) = true := by cases mode <;> cases wh <;> t_kernel_rfl
            have hchk_st228 : zsCheckStoreAddrHdr (zsCecOuterCfg mode wh) i32 (.scal .any)
                (.hdr 2 228 228 0) = true := by cases mode <;> cases wh <;> t_kernel_rfl
            obtain ⟨j2, hj2⟩ := zs_loadInt_of_mapped (m := mwc2) (a := ρ₂.base 2 + 224#64) (n :=
                4) fun j hj => by
              rw [show (224#64 : BitVec 64) =
                BitVec.ofNat 64 224 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
              exact (hmwc.mappedEq 2 h2_lt (224 + j) (by omega)).mp
                (hinvwc.fullMapped₁ _ ⟨2, h2_lt, 224 + j, by omega, rfl⟩)
            obtain ⟨hm_a, hinv_a⟩ := zs_cecOuter_r2_slot_store hvp hmwc hinvwc hchk_st224
              (fun j hj => by change j < 4 at hj; omega) (by decide)
              (v₁ := 0#32) (v₂ := 0#32)
              ⟨rfl, by dsimp only [ZSScalRel]; exact ⟨Nat.le_refl _, Nat.le_refl _,
                by decide⟩⟩ hj1 hj2
            obtain ⟨k2, hk2⟩ := zs_loadInt_of_mapped (m :=
                storeMem mwc2 i32 (ρ₂.base 2 + 224#64) 0#32)
              (a := ρ₂.base 2 + 228#64) (n := 4) fun j hj => by
                rw [show (228#64 : BitVec 64) =
                  BitVec.ofNat 64 228 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
                exact (hm_a.mappedEq 2 h2_lt (228 + j) (by omega)).mp
                  (hinv_a.fullMapped₁ _ ⟨2, h2_lt, 228 + j, by omega, rfl⟩)
            obtain ⟨hm_b, hinv_b⟩ := zs_cecOuter_r2_slot_store hvp hm_a hinv_a hchk_st228
              (fun j hj => by change j < 4 at hj; omega) (by decide) ⟨rfl, trivial⟩ hk1 hk2
            have hchk176 : zsCheckLoadAddrHdr (zsCecOuterCfg mode wh) i64 (.hdr 2 176 176 0) =
                some (.scal .any) := by cases mode <;> cases wh <;> t_kernel_rfl
            have ha176 := zs_r2_hdr_rel hvp (off := 176) (by decide)
            obtain ⟨sf2, hlsf2⟩ := zs_loadVal_hdr_isSome hvp hm_b hchk176 ha176 hlsf1
            obtain ⟨rfl, _⟩ := zs_load_reloc_hdr_sound hvp hm_b hchk176 ha176 hlsf1 hlsf2
            obtain ⟨_, _, hdim_b, hdb1_b, hdb2_b, _, _⟩ := hinv_b.dimBuf
            have hdim_need : dimOff + need.toNat ≤ ρ₁.size 3 := by omega
            have hdb1_eq : db1 = ρ₁.base 3 + BitVec.ofNat 64 dimOff :=
              Option.some.inj (hldb1.symm.trans hdb1_b)
            subst hdb1_eq
            have hsw1'_eq : sw1' = sw1 := Option.some.inj (hlsw1'.symm.trans hlsw1)
            subst sw1'
            have hcont_sb := hP_sb (res, ()) msb1 hPsb1
            obtain ⟨P_ik, X_ik, hcall_ik, hP_ik, hX_ik⟩ := hcont_sb
            obtain ⟨fik1, ⟨ok_ik, ⟨⟩⟩, mik1, hrun_ik1, hPik1⟩ :=
                zs_runEnv_elim zs_lookup_initKitten hcall_ik hX_ik
            dsimp only [vals, Arg.val] at hrun_ik1
            have hcont_ik := hP_ik (ok_ik, ()) mik1 hPik1
            dsimp only [wp_let, Op.wp, OpCode.wp, wp_ret, vals, Arg.val, liftCmp,
              CmpOp.evalBits] at hcont_ik
            rcases hcont_ik with ⟨heq_fin, rfl⟩
            cases heq_fin
            have hneed_bv : BitVec.ofNat 64 need.toNat = need := by
              apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt need.isLt]
            cases mode with
            | noKissat =>
              obtain ⟨subOff, hal_so, hle_so, hlt_so, he1_b, he2_b, hs1_b, hs2_b⟩ := hinv_b.subWork
              have := Option.some.inj (hlwe1.symm.trans he1_b); subst we1
              have := Option.some.inj (hlsw1.symm.trans hs1_b); subst sw1
              have hsub_nk : ∀ b : BitVec 64,
                  (b + BitVec.ofNat 64 (ρ₁.size 3)) - (b + BitVec.ofNat 64 subOff) =
                    BitVec.ofNat 64 (ρ₁.size 3 - subOff) := fun b => by
                have hfit3 := hvp.valid₁.fits 3 (by cases wh <;> decide)
                have hdif : BitVec.ofNat 64 (ρ₁.size 3) - BitVec.ofNat 64 subOff =
                    BitVec.ofNat 64 (ρ₁.size 3 - subOff) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)),
                    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_of_lt (by omega)]
                rw [← hdif]; bv_omega
              have hal1 : (ρ₁.base 3 + BitVec.ofNat 64 subOff).toNat % 8 = 0 := by
                rw [hvp.valid₁.add_ofNat_toNat (by cases wh <;> decide) hle_so]
                have := hvp.valid₁.aligned 3 (by cases wh <;> decide) rfl; omega
              have hal2 : (ρ₂.base 3 + BitVec.ofNat 64 subOff).toNat % 8 = 0 := by
                have hsz3_2 := hvp.sameSize 3 (by cases wh <;> decide)
                rw [hvp.valid₂.add_ofNat_toNat (by cases wh <;> decide) (hsz3_2 ▸ hle_so)]
                have := hvp.valid₂.aligned 3 (by cases wh <;> decide) rfl; omega
              rw [hsub_nk, ← hneed_bv] at hrun_sb1
              obtain ⟨fsb1', hrsb1'⟩ := zs_kissat_solve_bytes_lt3456_interp
                (cnfPtr := ρ₁.base 3 + BitVec.ofNat 64 dimOff) (cnfLen := need.toNat)
                (workPtr := ρ₁.base 3 + BitVec.ofNat 64 subOff) (wlen := ρ₁.size 3 - subOff)
                (fuel := sf1) (m := _) hal1 hlt_so
              obtain ⟨hres_eq, hmsb_eq⟩ := interpFn_ok_eq hrun_sb1 hrsb1'
              have hres0 : res = 0#64 := congrArg Prod.fst hres_eq
              subst hres0; subst hmsb_eq
              obtain ⟨fsb2, hrsb2⟩ := zs_kissat_solve_bytes_lt3456_interp
                (cnfPtr := ρ₂.base 3 + BitVec.ofNat 64 dimOff) (cnfLen := need.toNat)
                (workPtr := ρ₂.base 3 + BitVec.ofNat 64 subOff) (wlen := ρ₁.size 3 - subOff)
                (fuel := sf1) (m := _) hal2 hlt_so
              refine ⟨⟨j2, hj2⟩, ⟨k2, hk2⟩, _, hdb2_b, _, hs2_b, _, he2_b, _, hs2_b, sf1, hlsf2,
                fun r_sb2 msb2 => r_sb2 = (0#64, ()) ∧
                  msb2 = storeMem (storeMem mwc2 i32 (ρ₂.base 2 + 224#64) 0#32) i32 (ρ₂.base 2 +
                    228#64) 0#32,
                fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => h⟩
              · refine ⟨fnSolveBytesLit.body, zs_lookup_solveBytes, fun _ => ?_⟩
                dsimp only [vals, Arg.val]
                rw [hsub_nk, ← hneed_bv]; exact ⟨fsb2, (0#64, ()), _, hrsb2, rfl, rfl⟩
              · rintro _ _ ⟨rfl, rfl⟩
                refine ⟨fun r_ik2 mik2 => r_ik2 = (ok_ik, ()) ∧
                    ZSMemRel (zsCecOuterCfg .noKissat wh) ρ₁ ρ₂ mik1 mik2 ∧
                    ZSCecOuterInv .noKissat wh dimOff dimCap ρ₁ ρ₂ mik1 mik2,
                  fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => h⟩
                · refine ⟨fnInitKitten.body, zs_lookup_initKitten, fun hne_ik => ?_⟩
                  dsimp only [vals, Arg.val] at hne_ik ⊢
                  obtain ⟨fik2, ⟨ok_ik2, ⟨⟩⟩, mik2, hrik2, ⟨⟨rfl, _⟩, _⟩, hmik, hinvik⟩ :=
                    zs_cecInitKitten_lockstep .noKissat wh dimOff dimCap ρ₁ ρ₂ hg fik1 (ρ₁.base 2,
                      ()) (ρ₂.base 2, ())
                      _ _ (ok_ik, ()) mik1 ⟨hcx, trivial⟩ hm_b hinv_b hrun_ik1 hne_ik
                  exact ⟨fik2, (ok_ik, ()), mik2, hrik2, rfl, hmik, hinvik⟩
                · rintro _ mik2 ⟨rfl, hmik, hinvik⟩
                  dsimp only [wp_let, Op.wp, OpCode.wp, wp_ret, vals, Arg.val, liftCmp,
                    CmpOp.evalBits]
                  exact ⟨⟨⟨rfl, trivial⟩, trivial⟩, hmik, hinvik⟩
            | kissatOnly =>
              obtain ⟨h3456, hlt512, he1_b, he2_b, hs1_b, hs2_b⟩ := hinv_b.subWork
              have := Option.some.inj (hlwe1.symm.trans he1_b); subst we1
              have := Option.some.inj (hlsw1.symm.trans hs1_b); subst sw1
              have hsub4 : ∀ b : BitVec 64, (b + BitVec.ofNat 64 (ρ₁.size 4)) - b =
                  BitVec.ofNat 64 (ρ₁.size 4) := fun b => by bv_omega
              have hnum5 : (zsCecOuterCfg .kissatOnly wh).numRegions = 5 := rfl
              have hvp6 := zs_cecTo6_validPair (Or.inl rfl) hvp h3456
              have hm6 := zs_cecOuter_to_run6_ko hvp hm_b hinv_b
              have hsz4_sub : 3456 + (zsCecTo6 ρ₁).size 5 = ρ₁.size 4 := by
                change 3456 + (ρ₁.size 4 - 3456) = _; omega
              have hdim_map : ∀ i < need.toNat,
                  ((storeMem (storeMem mwc1 i32 (ρ₁.base 2 + 224#64) 0#32) i32 (ρ₁.base 2 +
                    228#64) 0#32).get?
                    (ρ₁.base 3 + BitVec.ofNat 64 (dimOff + i))).isSome = true :=
                fun i hi => hinv_b.fullMapped₁ _ ⟨3, by rw [hnum5]; decide, dimOff +
                  i, by omega, rfl⟩
              have hw4_map : ∀ o < 3456,
                  ((storeMem (storeMem mwc1 i32 (ρ₁.base 2 + 224#64) 0#32) i32 (ρ₁.base 2 +
                    228#64) 0#32).get?
                    (ρ₁.base 4 + BitVec.ofNat 64 o)).isSome = true :=
                fun o ho => hinv_b.fullMapped₁ _ ⟨4, by rw [hnum5]; decide, o, by omega, rfl⟩
              have hw5_map : ∀ o < (zsCecTo6 ρ₁).size 5,
                  ((storeMem (storeMem mwc1 i32 (ρ₁.base 2 + 224#64) 0#32) i32 (ρ₁.base 2 +
                    228#64) 0#32).get?
                    ((zsCecTo6 ρ₁).base 5 + BitVec.ofNat 64 o)).isSome = true := fun o ho => by
                change ((storeMem _ i32 _ 0#32).get? ((ρ₁.base 4 + 3456#64) +
                  BitVec.ofNat 64 o)).isSome = true
                rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
                  BitVec.add_assoc, ← BitVec.ofNat_add]
                exact hinv_b.fullMapped₁ _ ⟨4, by rw [hnum5]; decide, 3456 + o,
                  by change o < ρ₁.size 4 - 3456 at ho; omega, rfl⟩
              obtain ⟨fsb1', fsb2, res', msb1', msb2, hrsb1', hrsb2, hr2_sb, hzm6_sb⟩ :=
                zs_cec_kissat_solve_bytes_reloc (mode := .kissatOnly) (Or.inl rfl) hvp6 rfl rfl rfl
                  hdim_need hm6 hdim_map hw4_map hw5_map sf1
              rw [hsz4_sub, hneed_bv] at hrsb1' hrsb2
              rw [hsub4] at hrun_sb1
              obtain ⟨hres_eq, hmsb_eq⟩ := interpFn_ok_eq hrun_sb1 hrsb1'
              have hres_eq' : res = res' := congrArg Prod.fst hres_eq
              subst hres_eq'; subst hmsb_eq
              have hzm5_sb := zs_cecRun6_to_outer (Or.inl rfl) hvp h3456 hzm6_sb
              have hinv_sb := zs_cecOuter_inv_of_r2_eq hinv_b
                (fun p hp => zs_interpFlat_isSome_mono fsb1' hrsb1' p (hinv_b.fullMapped₁ p hp))
                (fun o ho _ => hr2_sb o (by change o < ρ₁.size 2; omega))
              refine ⟨⟨j2, hj2⟩, ⟨k2, hk2⟩, _, hdb2_b, _, hs2_b, _, he2_b, _, hs2_b, sf1, hlsf2,
                fun r_sb2 msb2_r => r_sb2 = (res, ()) ∧ msb2_r = msb2,
                fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => h⟩
              · refine ⟨fnSolveBytesLit.body, zs_lookup_solveBytes, fun _ => ?_⟩
                dsimp only [vals, Arg.val]
                rw [hsub4]; exact ⟨fsb2, (res, ()), msb2, hrsb2, rfl, rfl⟩
              · rintro _ msb2_r ⟨rfl, hmeq2⟩
                rw [hmeq2]
                refine ⟨fun r_ik2 mik2 => r_ik2 = (ok_ik, ()) ∧
                    ZSMemRel (zsCecOuterCfg .kissatOnly wh) ρ₁ ρ₂ mik1 mik2 ∧
                    ZSCecOuterInv .kissatOnly wh dimOff dimCap ρ₁ ρ₂ mik1 mik2,
                  fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => h⟩
                · refine ⟨fnInitKitten.body, zs_lookup_initKitten, fun hne_ik => ?_⟩
                  dsimp only [vals, Arg.val] at hne_ik ⊢
                  obtain ⟨fik2, ⟨ok_ik2, ⟨⟩⟩, mik2, hrik2, ⟨⟨rfl, _⟩, _⟩, hmik, hinvik⟩ :=
                    zs_cecInitKitten_lockstep .kissatOnly wh dimOff dimCap ρ₁ ρ₂ hg fik1 (ρ₁.base 2,
                      ()) (ρ₂.base 2, ())
                      msb1 msb2 (ok_ik, ()) mik1 ⟨hcx, trivial⟩ hzm5_sb hinv_sb hrun_ik1 hne_ik
                  exact ⟨fik2, (ok_ik, ()), mik2, hrik2, rfl, hmik, hinvik⟩
                · rintro _ mik2 ⟨rfl, hmik, hinvik⟩
                  dsimp only [wp_let, Op.wp, OpCode.wp, wp_ret, vals, Arg.val, liftCmp,
                    CmpOp.evalBits]
                  exact ⟨⟨⟨rfl, trivial⟩, trivial⟩, hmik, hinvik⟩
            | withKitten =>
              obtain ⟨h512, he1_b, he2_b, hs1_b, hs2_b⟩ := hinv_b.subWork
              have h3456 : 3456 ≤ ρ₁.size 4 := by omega
              have := Option.some.inj (hlwe1.symm.trans he1_b); subst we1
              have := Option.some.inj (hlsw1.symm.trans hs1_b); subst sw1
              have hsub4 : ∀ b : BitVec 64, (b + BitVec.ofNat 64 (ρ₁.size 4)) - b =
                  BitVec.ofNat 64 (ρ₁.size 4) := fun b => by bv_omega
              have hnum5 : (zsCecOuterCfg .withKitten wh).numRegions = 5 := rfl
              have hvp6 := zs_cecTo6_validPair (Or.inr rfl) hvp h3456
              have hm6 := zs_cecOuter_to_preKitten hvp hm_b hinv_b
              have hsz4_sub : 3456 + (zsCecTo6 ρ₁).size 5 = ρ₁.size 4 := by
                change 3456 + (ρ₁.size 4 - 3456) = _; omega
              have hdim_map : ∀ i < need.toNat,
                  ((storeMem (storeMem mwc1 i32 (ρ₁.base 2 + 224#64) 0#32) i32 (ρ₁.base 2 +
                    228#64) 0#32).get?
                    (ρ₁.base 3 + BitVec.ofNat 64 (dimOff + i))).isSome = true :=
                fun i hi => hinv_b.fullMapped₁ _ ⟨3, by rw [hnum5]; decide, dimOff +
                  i, by omega, rfl⟩
              have hw4_map : ∀ o < 3456,
                  ((storeMem (storeMem mwc1 i32 (ρ₁.base 2 + 224#64) 0#32) i32 (ρ₁.base 2 +
                    228#64) 0#32).get?
                    (ρ₁.base 4 + BitVec.ofNat 64 o)).isSome = true :=
                fun o ho => hinv_b.fullMapped₁ _ ⟨4, by rw [hnum5]; decide, o, by omega, rfl⟩
              have hw5_map : ∀ o < (zsCecTo6 ρ₁).size 5,
                  ((storeMem (storeMem mwc1 i32 (ρ₁.base 2 + 224#64) 0#32) i32 (ρ₁.base 2 +
                    228#64) 0#32).get?
                    ((zsCecTo6 ρ₁).base 5 + BitVec.ofNat 64 o)).isSome = true := fun o ho => by
                change ((storeMem _ i32 _ 0#32).get? ((ρ₁.base 4 + 3456#64) +
                  BitVec.ofNat 64 o)).isSome = true
                rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
                  BitVec.add_assoc, ← BitVec.ofNat_add]
                exact hinv_b.fullMapped₁ _ ⟨4, by rw [hnum5]; decide, 3456 + o,
                  by change o < ρ₁.size 4 - 3456 at ho; omega, rfl⟩
              obtain ⟨fsb1', fsb2, res', msb1', msb2, hrsb1', hrsb2, hr2_sb, hpk_sb⟩ :=
                zs_cec_kissat_solve_bytes_reloc (mode := .withKitten) (Or.inr rfl) hvp6 rfl rfl rfl
                  hdim_need hm6 hdim_map hw4_map hw5_map sf1
              rw [hsz4_sub, hneed_bv] at hrsb1' hrsb2
              rw [hsub4] at hrun_sb1
              obtain ⟨hres_eq, hmsb_eq⟩ := interpFn_ok_eq hrun_sb1 hrsb1'
              have hres_eq' : res = res' := congrArg Prod.fst hres_eq
              subst hres_eq'; subst hmsb_eq
              have hinv_sb := zs_cecOuter_inv_of_r2_eq hinv_b
                (fun p hp => zs_interpFlat_isSome_mono fsb1' hrsb1' p (hinv_b.fullMapped₁ p hp))
                (fun o ho _ => hr2_sb o (by change o < ρ₁.size 2; omega))
              refine ⟨⟨j2, hj2⟩, ⟨k2, hk2⟩, _, hdb2_b, _, hs2_b, _, he2_b, _, hs2_b, sf1, hlsf2,
                fun r_sb2 msb2_r => r_sb2 = (res, ()) ∧ msb2_r = msb2,
                fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => h⟩
              · refine ⟨fnSolveBytesLit.body, zs_lookup_solveBytes, fun _ => ?_⟩
                dsimp only [vals, Arg.val]
                rw [hsub4]; exact ⟨fsb2, (res, ()), msb2, hrsb2, rfl, rfl⟩
              · rintro _ _ ⟨rfl, rfl⟩
                refine ⟨fun r_ik2 mik2 => r_ik2 = (ok_ik, ()) ∧
                    ZSMemRel (zsCecOuterCfg .withKitten wh) ρ₁ ρ₂ mik1 mik2 ∧
                    ZSCecOuterInv .withKitten wh dimOff dimCap ρ₁ ρ₂ mik1 mik2,
                  fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => h⟩
                · refine ⟨fnInitKitten.body, zs_lookup_initKitten, fun hne_ik => ?_⟩
                  dsimp only [vals, Arg.val] at hne_ik ⊢
                  obtain ⟨fik2, mik2, hrik2, hmik, hinvik⟩ :=
                    zs_cecInitKitten_from_preKitten hg hpk_sb hinv_sb hrun_ik1 hne_ik
                  exact ⟨fik2, (ok_ik, ()), mik2, hrik2, rfl, hmik, hinvik⟩
                · rintro _ mik2 ⟨rfl, hmik, hinvik⟩
                  dsimp only [wp_let, Op.wp, OpCode.wp, wp_ret, vals, Arg.val, liftCmp,
                    CmpOp.evalBits]
                  exact ⟨⟨⟨rfl, trivial⟩, trivial⟩, hmik, hinvik⟩
  obtain ⟨f₂, r₂, m₂', hr₂, hret, hm', hinv'⟩ :=
    zs_wp_mayUb_to_interpFn hwf (by t_kernel_rfl) hwp2 hne2
  exact ⟨f₂, r₂, m₂', hr₂, hret, hm', hinv'⟩

/-! ## 6. Full 53-Function `ZSCalleeSpecAnyInv` & `zs_cecRunCtx_lockstep` -/

private def zsCecRunCtxFn : Fn :=
  ⟨"cec_run_ctx", [i64], [i64], LeanQbe.T.Examples.Cec.Src.Driver.cec_run_ctx_body⟩

private theorem zs_eq_of_name_eq_nodup {fns : List Fn} (hnd : (fns.map Fn.name).Nodup)
    {a b : Fn} (ha : a ∈ fns) (hb : b ∈ fns) (hnm : a.name = b.name) : a = b := by
  induction fns with
  | nil => nomatch ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (hnd.1 (hnm ▸ List.mem_map_of_mem hb'))
    · exact False.elim (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha'))
    · exact ih hnd.2 ha' hb'

private theorem zs_cec_outer_only_known (mode : ZSCecMode) (wh : Bool) :
    ∀ fn ∈ cecLinkedMod.fns,
      (zsSigTableLookup (zsCecOuterSigsFor mode wh) fn.name).isEmpty = false →
      fn ∈ zsCecRunCoreFns ∨ fn ∈ zsCecBb7Fns ∨
      (mode = .withKitten ∧ fn ∈ Kitten.fns) ∨ (fn = fnKittenMaxVars) ∨
      fn = fnNextU32 ∨ fn = fnHintU32 ∨ fn = fnCheckCexPi ∨
      fn = fnInitKitten ∨ fn = fnConeRefuteKissat := by
  have hK : ((kissatModule.fns.map Fn.name).all fun nm =>
      (match mode with
       | .withKitten => nm ∈ Kitten.fns.map Fn.name
       | _ => nm == "kitten_max_vars") ||
        (zsSigTableLookup (zsCecOuterSigsFor mode wh) nm).isEmpty) = true := by
    cases mode <;> cases wh <;> t_kernel_rfl
  have hB : ((bbCoreModule.fns.map Fn.name).all fun nm =>
      (zsSigTableLookup (zsCecOuterSigsFor mode wh) nm).isEmpty ||
        (nm ∈ zsCecBb7Fns.map Fn.name)) = true := by cases mode <;> cases wh <;> t_kernel_rfl
  have hC : ((cecCoreFns.map Fn.name).all fun nm =>
      (zsSigTableLookup (zsCecOuterSigsFor mode wh) nm).isEmpty ||
        (nm ∉ ["cec_next_u32", "cec_hint_u32", "cec_check_cex_pi",
               "cec_init_kitten", "cec_cone_refute_kissat",
               "cec_init_ctx", "cec_check_bytes",
               "cec_compute_layout", "cec_init_tables", "cec_parse_gates",
               "cec_parse_outs", "cec_parse_problem"]) ||
        nm == "cec_next_u32" || nm == "cec_hint_u32" || nm == "cec_init_kitten" ||
        nm == "cec_cone_refute_kissat" || nm == "cec_check_cex_pi") = true := by
    cases mode <;> cases wh <;> t_kernel_rfl
  have hndK : (kissatModule.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp LeanQbe.T.Examples.Kissat.Proofs.Full.full_moduleOk.nodup).1
  have hndC : (cecCoreFns.map Fn.name).Nodup := (List.nodup_append.mp cecCoreModule_namesNodup).1
  intro fn hmem hne
  change fn ∈ (kissatModule.fns ++ bbCoreModule.fns) ++ cecCoreFns at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with (hkm | hbm) | hcm
  · have h1 := List.all_eq_true.mp hK fn.name (List.mem_map_of_mem hkm)
    rw [hne] at h1; simp only [Bool.or_false] at h1
    cases mode with
    | withKitten =>
      have ⟨g, hg, hgn⟩ := List.mem_map.mp (decide_eq_true_eq.mp h1)
      have heq := zs_eq_of_name_eq_nodup hndK hkm (zs_kitten_mem_kissat hg) hgn.symm
      exact Or.inr (Or.inr (Or.inl ⟨rfl, heq ▸ hg⟩))
    | noKissat | kissatOnly =>
      have hgn : fn.name = fnKittenMaxVars.name := beq_iff_eq.mp h1
      have heq := zs_eq_of_name_eq_nodup hndK hkm (zs_kitten_mem_kissat List.mem_cons_self) hgn
      exact Or.inr (Or.inr (Or.inr (Or.inl heq)))
  · have h1 := List.all_eq_true.mp hB fn.name (List.mem_map_of_mem hbm)
    rw [hne] at h1; simp only [Bool.false_or, decide_eq_true_eq] at h1
    refine Or.inr (Or.inl ?_)
    unfold zsCecBb7Fns; rw [List.mem_filter]; refine ⟨hbm, ?_⟩
    simp only [List.mem_map] at h1; rcases h1 with ⟨g, hg, hgn⟩
    unfold zsCecBb7Fns at hg; rw [List.mem_filter] at hg; rw [← hgn]; exact hg.2
  · have h1 := List.all_eq_true.mp hC fn.name (List.mem_map_of_mem hcm)
    rw [hne] at h1
    simp only [Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    rcases h1 with ((((hrc | hnm) | hnm) | hnm) | hnm) | hnm
    · exact Or.inl (List.mem_filter.mpr ⟨hcm, decide_eq_true hrc⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (zs_eq_of_name_eq_nodup hndC hcm (zs_mem_cecCore_of_hdr zs_mem_hdr2) hnm)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (zs_eq_of_name_eq_nodup hndC hcm (zs_mem_cecCore_of_hdr zs_mem_hdr3) hnm))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (zs_eq_of_name_eq_nodup hndC hcm (zs_mem_cecCore_of_cone zs_mem_cone3) hnm))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (zs_eq_of_name_eq_nodup hndC hcm (zs_mem_cecCore_of_cone zs_mem_cone8) hnm))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (zs_eq_of_name_eq_nodup hndC hcm (zs_mem_cecCore_of_drv zs_mem_drv6) hnm)))))))

public section

theorem zs_cec_outer_calleeSpec (mode : ZSCecMode) (wh : Bool) (dimOff dimCap : Nat) :
    ZSCalleeSpecAnyInv (zsCecOuterCfg mode wh) (zsSigTableLookup (zsCecOuterSigsFor mode wh))
      cecLinkedMod 2 (ZSCecOuterInv mode wh dimOff dimCap) where
  cfgNoHdr := zs_cec_outer_cfgNoHdr mode wh
  sigsNoRet := zs_cec_outer_sigsForNoRet mode wh
  storeInv := zs_cecOuter_storeInv mode wh dimOff dimCap
  callees := by
    intro f as bs body sig hlook hsig
    obtain ⟨fn, hmem, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlook
    have hne : (zsSigTableLookup (zsCecOuterSigsFor mode wh) fn.name).isEmpty = false := by
      cases hl : zsSigTableLookup (zsCecOuterSigsFor mode wh) fn.name with
      | nil => rw [hl] at hsig; cases hsig
      | cons _ _ => rfl
    have hsig_full := zs_cec_outer_sigsFor_sub mode wh fn.name sig hsig
    rcases zs_cec_outer_only_known mode wh fn hmem hne with
      hrc | hbb | ⟨rfl, hkit⟩ | rfl | rfl | rfl | rfl | rfl | rfl
    · have hchk :=
        List.all_eq_true.mp (List.all_eq_true.mp (zs_cec_outer_run_core_checked mode wh) fn hrc) sig
          hsig
      have hno := List.all_eq_true.mp (List.all_eq_true.mp (zs_cec_outer_noHdr2_checked wh) fn
        (List.mem_append_left _ (List.mem_append_left _ hrc))) sig hsig_full
      dsimp only [zsFnRelocCheck, zsFuncRelocCheck] at hchk
      exact Or.inl ⟨zsCecHints fn.name, hchk, hno, zs_cec_outer_hintsNoHdr fn.name⟩
    · have hchk :=
        List.all_eq_true.mp (List.all_eq_true.mp (zs_cec_outer_bb7_checked mode wh) fn hbb) sig hsig
      have hno := List.all_eq_true.mp (List.all_eq_true.mp (zs_cec_outer_noHdr2_checked wh) fn
        (List.mem_append_left _ (List.mem_append_right _ hbb))) sig hsig_full
      dsimp only [zsFnRelocCheck, zsFuncRelocCheck] at hchk
      exact Or.inl ⟨zsCecHints fn.name, hchk, hno, zs_cec_outer_hintsNoHdr fn.name⟩
    · have hchk :=
        List.all_eq_true.mp (List.all_eq_true.mp (zs_cec_outer_kitten14_checked wh) fn hkit) sig
          hsig
      have hno := List.all_eq_true.mp (List.all_eq_true.mp (zs_cec_outer_noHdr2_checked wh) fn
        (List.mem_append_right _ hkit)) sig hsig_full
      dsimp only [zsFnRelocCheck, zsFuncRelocCheck] at hchk
      exact Or.inl ⟨zsCecHints fn.name, hchk, hno, zs_cec_outer_hintsNoHdr fn.name⟩
    · have hse : sig = ⟨[zsCecScal], [zsCecScal]⟩ := by
        cases wh <;> (change sig ∈ [⟨[zsCecScal], [zsCecScal]⟩] at hsig_full; simpa using hsig_full)
      subst hse; exact Or.inr (zs_kittenMaxVars_lockstep mode wh dimOff dimCap)
    · have hse : sig = ⟨[zsCecCxPtr], [zsCecScal, zsCecScal]⟩ := by
        cases wh <;> (change sig ∈ [⟨[zsCecCxPtr], [zsCecScal,
          zsCecScal]⟩] at hsig_full; simpa using hsig_full)
      subst hse; exact Or.inr (zs_cecNextU32_lockstep mode wh dimOff dimCap)
    · have hse : sig = ⟨[zsCecCxPtr], [zsCecScal, zsCecScal]⟩ := by
        cases wh <;> (change sig ∈ [⟨[zsCecCxPtr], [zsCecScal,
          zsCecScal]⟩] at hsig_full; simpa using hsig_full)
      subst hse; exact Or.inr (zs_cecHintU32_lockstep mode wh dimOff dimCap)
    · have hse : sig = ⟨[zsCecCxPtr, zsCecScal], [zsCecScal]⟩ := by
        cases wh <;> (change sig ∈ [⟨[zsCecCxPtr, zsCecScal],
          [zsCecScal]⟩] at hsig_full; simpa using hsig_full)
      subst hse; exact Or.inr (zs_cecCheckCexPi_lockstep mode wh dimOff dimCap)
    · have hse : sig = ⟨[zsCecCxPtr], [zsCecScal]⟩ := by
        cases wh <;> (change sig ∈ [⟨[zsCecCxPtr],
          [zsCecScal]⟩] at hsig_full; simpa using hsig_full)
      subst hse; exact Or.inr (zs_cecInitKitten_lockstep mode wh dimOff dimCap)
    · have hse : sig = ⟨[zsCecCxPtr, zsCecScal, zsCecScal, zsCecScal, zsCecScal], [zsCecScal]⟩ := by
        cases wh <;>
          (change sig ∈ [⟨[zsCecCxPtr, zsCecScal, zsCecScal, zsCecScal, zsCecScal],
            [zsCecScal]⟩] at hsig_full
           simpa using hsig_full)
      subst hse; exact Or.inr (zs_cecConeRefuteKissat_lockstep mode wh dimOff dimCap)

theorem zs_cecRunCtx_lockstep (mode : ZSCecMode) (wh : Bool) (dimOff dimCap : Nat) :
    ZSFnLockstepGoodAnyInv (zsCecOuterCfg mode wh) cecLinkedMod
      ⟨"cec_run_ctx", [i64], [i64], LeanQbe.T.Examples.Cec.Src.Driver.cec_run_ctx_body⟩
      ⟨[zsCecCxPtr], [zsCecScal]⟩ (ZSCecOuterInv mode wh dimOff dimCap) := by
  have hmem_drv : zsCecRunCtxFn ∈ LeanQbe.T.Examples.Cec.Src.Driver.cec_driver_fns :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
  have hmem : zsCecRunCtxFn ∈ zsCecRunCoreFns := by
    unfold zsCecRunCoreFns; rw [List.mem_filter]
    exact ⟨zs_mem_cecCore_of_drv hmem_drv, by decide⟩
  have hsig : (⟨[zsCecCxPtr], [zsCecScal]⟩ : ZSSig) ∈
      zsSigTableLookup (zsCecOuterSigsFor mode wh) zsCecRunCtxFn.name := by
    cases mode <;> cases wh <;> decide
  exact zsFnRelocCheck_anyFuel_inv (zs_cec_outer_calleeSpec mode wh dimOff dimCap)
    (List.all_eq_true.mp (List.all_eq_true.mp (zs_cec_outer_run_core_checked mode wh) _ hmem) _
      hsig)
    (List.all_eq_true.mp (List.all_eq_true.mp (zs_cec_outer_noHdr2_checked wh) _
      (List.mem_append_left _ (List.mem_append_left _ hmem))) _
      (zs_cec_outer_sigsFor_sub mode wh _ _ hsig))
    (zs_cec_outer_hintsNoHdr zsCecRunCtxFn.name)

theorem zs_cecInitKitten_preKitten_reloc {wh : Bool} {dimOff dimCap : Nat} {ρ₁ ρ₂ : Placement}
    (hg : ZSGoodPair (zsCecOuterCfg .withKitten wh) ρ₁ ρ₂)
    {fuel₁ : Nat} {m₁ m₂ m₁' : Mem 64} {ok₁ : Bool}
    (hm : ZSCecPreKittenRel wh (zsCecTo6 ρ₁) (zsCecTo6 ρ₂) m₁ m₂)
    (hinv : ZSCecOuterInv .withKitten wh dimOff dimCap ρ₁ ρ₂ m₁ m₂)
    (h1 : interpFn cecLinkedMod fuel₁
      ⟨"cec_init_kitten", [i64], [.bool], LeanQbe.T.Examples.Cec.Src.ConeSat.cec_init_kitten_body⟩
      (ρ₁.base 2, ()) m₁ = .ok (ok₁, ()) m₁')
    (hne2 : ∀ f₂, interpFn cecLinkedMod f₂
      ⟨"cec_init_kitten", [i64], [.bool], LeanQbe.T.Examples.Cec.Src.ConeSat.cec_init_kitten_body⟩
      (ρ₂.base 2, ()) m₂ ≠ .ub) :
    ∃ fuel₂ m₂',
      interpFn cecLinkedMod fuel₂
        ⟨"cec_init_kitten", [i64], [.bool], LeanQbe.T.Examples.Cec.Src.ConeSat.cec_init_kitten_body⟩
        (ρ₂.base 2, ()) m₂ = .ok (ok₁, ()) m₂' ∧
      ZSMemRel (zsCecOuterCfg .withKitten wh) ρ₁ ρ₂ m₁' m₂' ∧
      ZSCecOuterInv .withKitten wh dimOff dimCap ρ₁ ρ₂ m₁' m₂' :=
  zs_cecInitKitten_from_preKitten hg hm hinv h1 hne2

theorem zs_cecInitKitten_outer_lockstep (mode : ZSCecMode) (wh : Bool) (dimOff dimCap : Nat) :
    ZSFnLockstepGoodAnyInv (zsCecOuterCfg mode wh) cecLinkedMod
      ⟨"cec_init_kitten", [i64], [.bool], LeanQbe.T.Examples.Cec.Src.ConeSat.cec_init_kitten_body⟩
      ⟨[zsCecCxPtr], [zsCecScal]⟩ (ZSCecOuterInv mode wh dimOff dimCap) :=
  zs_cecInitKitten_lockstep mode wh dimOff dimCap

end

private theorem univNativeBinSlabIndepCecCheck_std3_bundle : True := by
  let _ := @zs_cecLinked_namesNodup
  let _ := @zs_cec_outer_calleeSpec
  let _ := @zs_cecRunCtx_lockstep
  let _ := @zs_cecInitKitten_preKitten_reloc
  let _ := @zs_cecInitKitten_outer_lockstep
  trivial

#assert_std3 univNativeBinSlabIndepCecCheck_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCheck
