/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Driver.ParseProblemHelpers
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Det.Frame
import LeanQbe.T.Det.InlineDet
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# CEC v2 Plan-Inline Determinism Bridge & Separated `cec_parse_problem` No-UB
(`SingleFile/UnivNativeBinSlabIndepCecPlan`)

Strictly arch-free (`0` X64 / Amd64 / Arm64 / AArch64 imports, `<= std3`, `#assert_std3`, `0`
`sorry`, `0` `maxHeartbeats`):
1. **Plan-Inline Determinism Bridge (`cecLinkedMod` ↔ `cecPlanLinkedMod`):**
   - `zs_cecLinkedMod_opsDet`, `zs_cecPlanLinkedMod_opsDet`, `zs_cecPlanLinked_moduleOk_orRun`
   - `zs_cecPlanLinked_of_cecLinked`, `zs_cecLinked_of_cecPlanLinked`
2. **Reusable `zsCecLinkedOfMod` Callee Row Extractors** (shared with `CecNoUb`).
3. **Separated-Placement No-UB for `cec_parse_problem` (`zs_cecParseProblem_no_ub_of_sep`):**
   - Zero-call `240`-byte ctx-only relocation (`zs_ctxOnly_noUb_reloc`) transferring
     `cecComputeLayoutSpec` across separated `cxPtr` / `s.work_base`, combined with
     `cec_init_tables_sep_wp` + `cecNextU32Spec` / `cecParseGatesSpec` / `cecParseOutsSpec`.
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
    throwError "UnivNativeBinSlabIndepCecPlan leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecPlan

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.AigStrash
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.ConeSim
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.Proofs.Driver
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase

/-! ## 1. Plan-Inline Determinism Bridge (`cecLinkedMod` ↔ `cecPlanLinkedMod`) -/

@[expose] public section

mutual
/-- Boolean check that every `call` / `callTable` target in a `TFlat` lies in `sigs` and no `exit`.
-/
def zsTFlatCallsIn (sigs : List SigEntry) {rs : List Ty} (tf : TFlat rs) : Bool :=
  match tf with
  | .let_ _ k | .load _ _ k | .store _ _ k => zsTFlatCallsIn sigs k
  | .call f (as := as) bs _ k _ =>
      decide ((f, as, bs) ∈ sigs) && zsTFlatCallsIn sigs k
  | .callTable tbl (as := as) bs _ _ k =>
      tbl.targets.all (fun f => decide ((f, as, bs) ∈ sigs)) && zsTFlatCallsIn sigs k
  | .roAddr _ _ | .fnAddr _ _ | .callInd _ _ _ _ | .stackalloc _ _ _ _ _ | .hlt => true
  | .exit _ _ => false
  | .jnz _ t e => zsTFlatCallsIn sigs t && zsTFlatCallsIn sigs e
  | .jump _ _ | .ret _ => true
  | .group bs k => zsTBlocksCallsIn sigs bs && zsTFlatCallsIn sigs k

/-- Boolean check over `TBlocks` matching `zsTFlatCallsIn`. -/
def zsTBlocksCallsIn (sigs : List SigEntry) {rs : List Ty} {sig : List (List Ty)}
    (bs : TBlocks rs sig) : Bool :=
  match bs with
  | .nil => true
  | .cons b rest => zsTFlatCallsIn sigs b && zsTBlocksCallsIn sigs rest
end

end

private theorem zs_kissat_tflatCallsIn :
    (kissatModule.fns.all fun fn =>
      zsTFlatCallsIn (kissatModule.fns.map Fn.sig) (reifyFunc fn.body)) = true := by
  t_kernel_rfl

private theorem zs_listGet?_mem {α : Type _} :
    ∀ (l : List α) (k : Nat) (x : α), listGet? l k = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: as, k + 1, x, h => List.mem_cons_of_mem _ (zs_listGet?_mem as k x h)

private theorem zs_pushTBlocks_callsIn {sigs : List SigEntry} {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (acc : List ((_ts : List Ty) × TFlat rs)),
      zsTBlocksCallsIn sigs bs = true →
      (∀ e ∈ acc, zsTFlatCallsIn sigs e.2 = true) →
      ∀ e ∈ pushTBlocks bs acc, zsTFlatCallsIn sigs e.2 = true
  | _, .nil, _, _, hacc, e, he => hacc e he
  | _, .cons b bs, acc, hbs, hacc, e, he => by
    simp only [zsTBlocksCallsIn, Bool.and_eq_true] at hbs
    exact zs_pushTBlocks_callsIn bs (⟨_, b⟩ :: acc) hbs.2
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hbs.1
        · exact hacc x hx') e he

private theorem zs_lookupLabel_callsIn {sigs : List SigEntry} {rs : List Ty} :
    ∀ {ls : List (GroupFrame rs)} {j : Nat}
      {entry : (_ts : List Ty) × TFlat rs × List ((t : Ty) × Val t) × List (GroupFrame rs)},
      (∀ fr ∈ ls, ∀ e ∈ fr.entries, zsTFlatCallsIn sigs e.2 = true) →
      lookupLabel ls j = some entry →
      zsTFlatCallsIn sigs entry.2.1 = true ∧
      (∀ fr ∈ entry.2.2.2, ∀ e ∈ fr.entries, zsTFlatCallsIn sigs e.2 = true)
  | [], _, _, _, h => by cases h
  | fr :: rest, j, entry, hall, h => by
    dsimp only [lookupLabel] at h
    split at h
    · cases hg : listGet? fr.entries j with
      | none => rw [hg] at h; cases h
      | some en =>
        rw [hg] at h; cases h
        exact ⟨hall fr List.mem_cons_self en (zs_listGet?_mem fr.entries j en hg), hall⟩
    · exact zs_lookupLabel_callsIn (fun f hf => hall f (List.mem_cons_of_mem _ hf)) h

private theorem zs_lookupFn_rev_nodup {M₁ M₂ : Module}
    (hnd₁ : M₁.namesNodup) (hnd₂ : M₂.namesNodup) (hsub : ∀ fn ∈ M₁.fns, fn ∈ M₂.fns)
    {f : Sym} {as bs : List Ty} {body : Func as bs}
    (hsig : (f, as, bs) ∈ M₁.fns.map Fn.sig)
    (hl₂ : lookupFn M₂ f as bs = some body) :
    lookupFn M₁ f as bs = some body := by
  obtain ⟨fn₁, hmem₁, hsigEq⟩ := List.mem_map.mp hsig
  rcases fn₁ with ⟨nm₁, as₁, bs₁, body₁⟩
  dsimp only [Fn.sig, Prod.mk.injEq] at hsigEq
  rcases hsigEq with ⟨rfl, rfl, rfl⟩
  have hl₂' := lookupFn_of_mem hnd₂ (hsub _ hmem₁)
  rw [hl₂] at hl₂'; cases hl₂'
  exact lookupFn_of_mem hnd₁ hmem₁

private theorem zs_interpFlat_rev_prefix {M₁ M₂ : Module}
    (hnd₁ : M₁.namesNodup) (hnd₂ : M₂.namesNodup) (hsub : ∀ fn ∈ M₁.fns, fn ∈ M₂.fns)
    (hclosed : ∀ fn ∈ M₁.fns, zsTFlatCallsIn (M₁.fns.map Fn.sig) (reifyFunc fn.body) = true) :
    ∀ {fuel : Nat} {rs : List Ty} {ls : List (GroupFrame rs)}
      {vs : List ((t : Ty) × Val t)} {tf : TFlat rs} {m m' : Mem 64} {r : Tup Val rs},
      zsTFlatCallsIn (M₁.fns.map Fn.sig) tf = true →
      (∀ fr ∈ ls, ∀ e ∈ fr.entries, zsTFlatCallsIn (M₁.fns.map Fn.sig) e.2 = true) →
      interpFlat M₂ fuel ls vs tf m = .ok r m' →
      interpFlat M₁ fuel ls vs tf m = .ok r m'
  | 0, _, _, _, _, _, _, _, _, _, hrun => by cases hrun
  | fuel + 1, _, ls, vs, tf, m, m', r, htf, hls, hrun => by
    cases tf with
    | let_ op k =>
      dsimp only [zsTFlatCallsIn] at htf
      dsimp only [interpFlat] at hrun ⊢; peel1 hrun => _ hev
      exact zs_interpFlat_rev_prefix hnd₁ hnd₂ hsub hclosed htf hls hrun
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | stackalloc _ _ _ _ _ | hlt =>
      dsimp only [interpFlat] at hrun; cases hrun
    | exit _ _ => simp [zsTFlatCallsIn] at htf
    | load t a k =>
      dsimp only [zsTFlatCallsIn] at htf
      dsimp only [interpFlat] at hrun ⊢; peel1 hrun => _ ha; peel1 hrun => _ hl
      exact zs_interpFlat_rev_prefix hnd₁ hnd₂ hsub hclosed htf hls hrun
    | store v a k =>
      dsimp only [zsTFlatCallsIn] at htf
      dsimp only [interpFlat] at hrun ⊢; peel1 hrun => _ hv; peel1 hrun => _ ha; peel1 hrun => _ hl
      exact zs_interpFlat_rev_prefix hnd₁ hnd₂ hsub hclosed htf hls hrun
    | call f bs args k =>
      simp only [zsTFlatCallsIn, Bool.and_eq_true, decide_eq_true_eq] at htf
      dsimp only [interpFlat] at hrun ⊢; peel1 hrun => _ ha; peel1 hrun => body hlook
      have hlook₁ := zs_lookupFn_rev_nodup hnd₁ hnd₂ hsub htf.1 hlook
      rw [hlook₁]; dsimp only at hrun ⊢
      obtain ⟨fn₁, hmem₁, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlook₁
      cases hc : interpFlat M₂ fuel [] (pushTup _ []) (reifyFunc fn₁.body) m with
      | outOfFuel | ub | exit _ _ _ => rw [hc] at hrun; cases hrun
      | ok _ _ =>
        rw [hc] at hrun
        rw [zs_interpFlat_rev_prefix hnd₁ hnd₂ hsub hclosed (hclosed fn₁ hmem₁)
          (fun _ h => by cases h) hc]
        exact zs_interpFlat_rev_prefix hnd₁ hnd₂ hsub hclosed htf.2 hls hrun
    | callTable tbl bs idx args k =>
      simp only [zsTFlatCallsIn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at htf
      dsimp only [interpFlat] at hrun ⊢
      peel1 hrun => _ hi; peel1 hrun => _ ha; peel1 hrun => tgt htgt; peel1 hrun => body hlook
      have hlook₁ := zs_lookupFn_rev_nodup hnd₁ hnd₂ hsub
        (htf.1 tgt (List.mem_of_getElem? htgt)) hlook
      rw [hlook₁]; dsimp only at hrun ⊢
      obtain ⟨fn₁, hmem₁, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlook₁
      cases hc : interpFlat M₂ fuel [] (pushTup _ []) (reifyFunc fn₁.body) m with
      | outOfFuel | ub | exit _ _ _ => rw [hc] at hrun; cases hrun
      | ok _ _ =>
        rw [hc] at hrun
        rw [zs_interpFlat_rev_prefix hnd₁ hnd₂ hsub hclosed (hclosed fn₁ hmem₁)
          (fun _ h => by cases h) hc]
        exact zs_interpFlat_rev_prefix hnd₁ hnd₂ hsub hclosed htf.2 hls hrun
    | jnz c t e =>
      simp only [zsTFlatCallsIn, Bool.and_eq_true] at htf
      dsimp only [interpFlat] at hrun ⊢; peel1 hrun => b hc
      cases b with
      | false => exact zs_interpFlat_rev_prefix hnd₁ hnd₂ hsub hclosed htf.2 hls hrun
      | true => exact zs_interpFlat_rev_prefix hnd₁ hnd₂ hsub hclosed htf.1 hls hrun
    | jump j args =>
      dsimp only [interpFlat] at hrun ⊢; peel1 hrun => _ ha; peel1 hrun => entry hl
      rcases entry with ⟨ts', b', vs', ls'⟩; dsimp only at hrun ⊢
      cases hdec : listTyDecEq ts' _ <;> rw [hdec] at hrun; · cases hrun
      obtain ⟨hb', hls'⟩ := zs_lookupLabel_callsIn hls hl
      exact zs_interpFlat_rev_prefix hnd₁ hnd₂ hsub hclosed hb' hls' hrun
    | ret _ => exact hrun
    | group bs k =>
      simp only [zsTFlatCallsIn, Bool.and_eq_true] at htf
      dsimp only [interpFlat] at hrun ⊢
      refine zs_interpFlat_rev_prefix hnd₁ hnd₂ hsub hclosed htf.2 (fun fr hfr => ?_) hrun
      rcases List.mem_cons.mp hfr with rfl | hfr'
      · exact zs_pushTBlocks_callsIn bs [] htf.1 (fun _ h => by cases h)
      · exact hls fr hfr'

private theorem zs_tflatCallsIn_noExit {M₁ M₂ : Module}
    (hnd₁ : M₁.namesNodup) (hnd₂ : M₂.namesNodup) (hsub : ∀ fn ∈ M₁.fns, fn ∈ M₂.fns)
    (hclosed : ∀ fn ∈ M₁.fns, zsTFlatCallsIn (M₁.fns.map Fn.sig) (reifyFunc fn.body) = true) :
    ∀ (fl : Nat) {rs : List Ty} (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (mv : Mem 64) s ts ys m',
      zsTFlatCallsIn (M₁.fns.map Fn.sig) tf = true →
      (∀ fr ∈ ls, ∀ e ∈ fr.entries, zsTFlatCallsIn (M₁.fns.map Fn.sig) e.2 = true) →
      interpFlat M₂ fl ls vs tf mv ≠ .exit s (as := ts) ys m' := by
  intro fl; induction fl with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ heq; cases heq
  | succ fl ih =>
    intro rs ls vs tf mv s ts ys m' htf hls heq
    cases tf with
    | let_ _ _ =>
      dsimp only [zsTFlatCallsIn] at htf
      dsimp only [interpFlat] at heq; peel1 heq => _ h1
      exact ih _ _ _ _ _ _ _ _ htf hls heq
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | stackalloc _ _ _ _ _ | hlt =>
      dsimp only [interpFlat] at heq; cases heq
    | exit _ _ => simp [zsTFlatCallsIn] at htf
    | load _ _ _ =>
      dsimp only [zsTFlatCallsIn] at htf
      dsimp only [interpFlat] at heq; peel1 heq => _ h1; peel1 heq => _ h2
      exact ih _ _ _ _ _ _ _ _ htf hls heq
    | store _ _ _ =>
      dsimp only [zsTFlatCallsIn] at htf
      dsimp only [interpFlat] at heq; peel1 heq => _ h1; peel1 heq => _ h2; peel1 heq => _ h3
      exact ih _ _ _ _ _ _ _ _ htf hls heq
    | call g bs' args k =>
      simp only [zsTFlatCallsIn, Bool.and_eq_true, decide_eq_true_eq] at htf
      dsimp only [interpFlat] at heq; peel1 heq => _ h1; peel1 heq => b_g hlk_g
      have hlk_g1 := zs_lookupFn_rev_nodup hnd₁ hnd₂ hsub htf.1 hlk_g
      obtain ⟨fg, hfg, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlk_g1
      cases hc : interpFlat M₂ fl [] (pushTup _ []) (reifyFunc fg.body) mv with
      | outOfFuel | ub => rw [hc] at heq; cases heq
      | exit _ _ _ =>
        exact ih [] _ (reifyFunc fg.body) mv _ _ _ _ (hclosed fg hfg) (fun _ h => by cases h) hc
      | ok _ _ => rw [hc] at heq; exact ih _ _ _ _ _ _ _ _ htf.2 hls heq
    | callTable tbl bs' idx args k =>
      simp only [zsTFlatCallsIn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at htf
      dsimp only [interpFlat] at heq
      peel1 heq => _ h1; peel1 heq => _ h2; peel1 heq => tgt htgt; peel1 heq => b_g hlk_g
      have hlk_g1 := zs_lookupFn_rev_nodup hnd₁ hnd₂ hsub
        (htf.1 tgt (List.mem_of_getElem? htgt)) hlk_g
      obtain ⟨fg, hfg, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlk_g1
      cases hc : interpFlat M₂ fl [] (pushTup _ []) (reifyFunc fg.body) mv with
      | outOfFuel | ub => rw [hc] at heq; cases heq
      | exit _ _ _ =>
        exact ih [] _ (reifyFunc fg.body) mv _ _ _ _ (hclosed fg hfg) (fun _ h => by cases h) hc
      | ok _ _ => rw [hc] at heq; exact ih _ _ _ _ _ _ _ _ htf.2 hls heq
    | jnz _ _ _ =>
      simp only [zsTFlatCallsIn, Bool.and_eq_true] at htf
      dsimp only [interpFlat] at heq; peel1 heq => b h1
      cases b with
      | false => exact ih _ _ _ _ _ _ _ _ htf.2 hls heq
      | true => exact ih _ _ _ _ _ _ _ _ htf.1 hls heq
    | jump j args =>
      dsimp only [interpFlat] at heq; peel1 heq => _ h1; peel1 heq => entry hl
      rcases entry with ⟨ts', b', vs', ls'⟩; dsimp only at heq
      cases hdec : listTyDecEq ts' _ <;> rw [hdec] at heq; · cases heq
      obtain ⟨hb', hls'⟩ := zs_lookupLabel_callsIn hls hl
      exact ih ls' _ b' mv _ _ _ _ hb' hls' heq
    | ret _ => dsimp only [interpFlat] at heq; peel1 heq => _ h1
    | group bs' k =>
      simp only [zsTFlatCallsIn, Bool.and_eq_true] at htf
      dsimp only [interpFlat] at heq
      refine ih _ _ k mv _ _ _ _ htf.2 (fun fr hfr => ?_) heq
      rcases List.mem_cons.mp hfr with rfl | hfr'
      · exact zs_pushTBlocks_callsIn bs' [] htf.1 (fun _ h => by cases h)
      · exact hls fr hfr'

private theorem zs_kissatPlan_fnSigs_eq :
    (kissatModule.inlinePlan fullPlan).fns.map Fn.sig = kissatModule.fns.map Fn.sig := by
  have hs := Module.inlinePlan_sigs kissatModule fullPlan
  simpa only [Module.sigs, Module.inlinePlan, kissatModule, List.map_nil, List.append_nil] using hs

private theorem zs_cecLinkedEnv_eq_planEnv : cecPlanLinkedEnv = cecLinkedEnv := by
  funext f as bs xs m Q X
  unfold cecPlanLinkedEnv cecLinkedEnv cecLinkedEnvOf cecKbCoreEnvOf Env.linkUnion
  have h1 : (cecKbCoreModOf (kissatModule.inlinePlan fullPlan)).sigs =
      (cecKbCoreModOf kissatModule).sigs := by
    simp only [cecKbCoreModOf, Module.link, Module.sigs, List.map_append]
    rw [zs_kissatPlan_fnSigs_eq]
    simp only [Module.inlinePlan]
  have h2 : (kissatModule.inlinePlan fullPlan).sigs = kissatModule.sigs :=
    Module.inlinePlan_sigs kissatModule fullPlan
  simp only [h1, h2]

public theorem zs_cecLinkedMod_opsDet : cecLinkedMod.opsDet = true := by
  have hK : kissatModule.opsDet = true := kissatModule_opsDet
  have hB : bbCoreModule.opsDet = true :=
    Module.opsDet_of_exprOpsDet
      (fun fn hfn => cecLinked_uninl_moduleOk.wf_mem
        (List.mem_append_left _ (List.mem_append_right _ hfn))) (by t_kernel_rfl)
  have hC : cecCoreModule.opsDet = true :=
    Module.opsDet_of_exprOpsDet
      (fun fn hfn => cecLinked_uninl_moduleOk.wf_mem (List.mem_append_right _ hfn))
      (by t_kernel_rfl)
  simp only [cecLinkedMod, cecLinkedModOf, cecKbCoreModOf, Module.link, Module.opsDet,
    List.all_append, Bool.and_eq_true] at hK hB hC ⊢
  exact ⟨⟨hK, hB⟩, hC⟩

public theorem zs_cecPlanLinkedMod_opsDet : cecPlanLinkedMod.opsDet = true := by
  have hKwf : ∀ fn ∈ kissatModule.fns, fn.Wf := fun fn hfn => full_moduleOk.wf_mem hfn
  have hK : (kissatModule.inlinePlan fullPlan).opsDet = true :=
    Module.inlinePlan_opsDet fullPlan hKwf kissatModule_opsDet
  have hB : bbCoreModule.opsDet = true :=
    Module.opsDet_of_exprOpsDet
      (fun fn hfn => cecLinked_uninl_moduleOk.wf_mem
        (List.mem_append_left _ (List.mem_append_right _ hfn))) (by t_kernel_rfl)
  have hC : cecCoreModule.opsDet = true :=
    Module.opsDet_of_exprOpsDet
      (fun fn hfn => cecLinked_uninl_moduleOk.wf_mem (List.mem_append_right _ hfn))
      (by t_kernel_rfl)
  simp only [cecPlanLinkedMod, cecLinkedModOf, cecKbCoreModOf, Module.link, Module.opsDet,
    List.all_append, Bool.and_eq_true] at hK hB hC ⊢
  exact ⟨⟨hK, hB⟩, hC⟩

private theorem zs_split_append {α : Type _} {a b pre post : List α} {x : α}
    (h : a ++ b = pre ++ x :: post) :
    (∃ post₁, a = pre ++ x :: post₁ ∧ post = post₁ ++ b) ∨
    (∃ pre₂, b = pre₂ ++ x :: post ∧ pre = a ++ pre₂) := by
  induction a generalizing pre with
  | nil => exact Or.inr ⟨pre, by simpa using h, rfl⟩
  | cons y ys ih =>
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h2⟩; exact Or.inl ⟨ys, rfl, h2.symm⟩
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h2⟩
      rcases ih h2 with ⟨post₁, rfl, rfl⟩ | ⟨pre₂, rfl, rfl⟩
      · exact Or.inl ⟨post₁, rfl, rfl⟩
      · exact Or.inr ⟨pre₂, rfl, rfl⟩

private theorem zs_fullEnv_to_cecLinkedEnv {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {Q : Post bs} {X : XPost}
    (hsig : (f, as, bs) ∈ kissatModule.fns.map Fn.sig)
    (h : fullEnv f as bs xs m Q X) :
    cecLinkedEnv f as bs xs m Q X := by
  have hsK : (f, as, bs) ∈ kissatModule.sigs := List.mem_append_left _ hsig
  have hsKB : (f, as, bs) ∈ (cecKbCoreModOf kissatModule).sigs :=
    List.mem_append_left _ (by
      change (f, as, bs) ∈ (kissatModule.fns ++ bbCoreModule.fns).map Fn.sig
      rw [List.map_append]; exact List.mem_append_left _ hsig)
  exact Env.linkUnion_inl hsKB (Env.linkUnion_inl hsK h)

private theorem zs_runEnv_cecLinked_to_kissat {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {Q : Post bs} {X : XPost}
    (hsig : (f, as, bs) ∈ kissatModule.fns.map Fn.sig)
    (h : runEnv cecLinkedMod f as bs xs m Q X) :
    runEnv kissatModule f as bs xs m Q X := by
  rcases h with ⟨body, fuel, res, hlk, hrun, hne, hok⟩
  have hsub : ∀ fn ∈ kissatModule.fns, fn ∈ cecLinkedMod.fns := fun fn hfn =>
    List.mem_append_left _ (List.mem_append_left _ hfn)
  have hcl := fun fn hfn => List.all_eq_true.mp zs_kissat_tflatCallsIn fn hfn
  have hlk₁ :=
      zs_lookupFn_rev_nodup full_moduleOk.nodup cecLinked_uninl_moduleOk.nodup hsub hsig hlk
  obtain ⟨fn₁, hmem₁, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlk₁
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit s ys m' =>
    exact False.elim (zs_tflatCallsIn_noExit full_moduleOk.nodup cecLinked_uninl_moduleOk.nodup
      hsub hcl fuel [] _ _ m s _ ys m' (hcl fn₁ hmem₁) (fun _ h => by cases h) hrun)
  | ok r m' =>
    have hrun₁ := zs_interpFlat_rev_prefix full_moduleOk.nodup cecLinked_uninl_moduleOk.nodup
      hsub hcl (hcl fn₁ hmem₁) (fun _ h => by cases h) hrun
    exact ⟨fn₁.body, fuel, .ok r m', hlk₁, hrun₁, (fun h => by cases h), hok⟩

private theorem zs_runEnv_kissat_to_cecLinked {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : runEnv kissatModule f as bs xs m Q X) :
    runEnv cecLinkedMod f as bs xs m Q X := by
  rcases h with ⟨body, fuel, res, hlk, hrun, hne, hok⟩
  obtain ⟨fn₁, hmem₁, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlk
  have hcl := fun fn hfn => List.all_eq_true.mp zs_kissat_tflatCallsIn fn hfn
  have hlk₂ := lookupFn_of_mem cecLinked_uninl_moduleOk.nodup
    (List.mem_append_left _ (List.mem_append_left _ hmem₁))
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit s ys m' =>
    exact False.elim (zs_tflatCallsIn_noExit full_moduleOk.nodup full_moduleOk.nodup
      (fun _ h => h) hcl fuel [] _ _ m s _ ys m' (hcl fn₁ hmem₁) (fun _ h => by cases h) hrun)
  | ok r m' =>
    have hrun₂ := interpFn_mono_mod cecLinked_uninl_moduleOk.nodup
      (fun fn hfn => List.mem_append_left _ (List.mem_append_left _ hfn)) hrun
    exact ⟨fn₁.body, fuel, .ok r m', hlk₂, hrun₂, (fun h => by cases h), hok⟩

public theorem zs_cecPlanLinked_moduleOk_orRun :
    ModuleOk (cecLinkedEnv.orRun cecLinkedMod) cecPlanLinkedMod := by
  have hK_plan : ModuleOk (fullEnv.orRun kissatModule) (kissatModule.inlinePlan fullPlan) :=
    Module.inlinePlan_ok fullPlan (full_moduleOk.orRun kissatModule_opsDet)
  have hUninl : ModuleOk (cecLinkedEnv.orRun cecLinkedMod) cecLinkedMod :=
    cecLinked_uninl_moduleOk.orRun zs_cecLinkedMod_opsDet
  refine ⟨cecPlanLinked_moduleOk.nodup, ?_⟩
  intro pre fn post hsplit
  have ⟨hwf, hcalls, hwp_plan⟩ := cecPlanLinked_moduleOk.fnsOk pre fn post hsplit
  refine ⟨hwf, hcalls, ?_⟩
  intro xs m Q X hspec
  rcases hspec with hEnv | hRun
  · rw [← zs_cecLinkedEnv_eq_planEnv] at hEnv
    have hwp := hwp_plan xs m Q X hEnv
    exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hr =>
      Or.inl (zs_cecLinkedEnv_eq_planEnv ▸ hr)) hwp
  · have hsplit' : (kissatModule.inlinePlan fullPlan).fns ++ (bbCoreModule.fns ++ cecCoreModule.fns)
      =
        pre ++ fn :: post := by
      change ((kissatModule.inlinePlan fullPlan).fns ++ bbCoreModule.fns) ++ cecCoreModule.fns =
        _ at hsplit
      rwa [List.append_assoc] at hsplit
    rcases zs_split_append hsplit' with ⟨post₁, hKsplit, _⟩ | ⟨pre₂, hRsplit, hpreEq⟩
    · have hfnSig : fn.sig ∈ kissatModule.fns.map Fn.sig := by
        rw [← zs_kissatPlan_fnSigs_eq, hKsplit, List.map_append]
        exact List.mem_append_right _ List.mem_cons_self
      have hRunK : (fullEnv.orRun kissatModule) fn.name fn.as fn.rs xs m Q X :=
        Or.inr (zs_runEnv_cecLinked_to_kissat hfnSig hRun)
      have hwpK := hK_plan.wp_restrict hKsplit hRunK
      exact Func.spec_env_mono (fun f as bs xs' m' Q' X' hr => by
        have hmemP : (f, as, bs) ∈ pre.map Fn.sig := by
          simpa [Module.inlinePlan, kissatModule] using hr.1
        have hmemK : (f, as, bs) ∈ kissatModule.fns.map Fn.sig := by
          rw [← zs_kissatPlan_fnSigs_eq, hKsplit, List.map_append]
          exact List.mem_append_left _ hmemP
        rcases hr.2 with hFE | hRK
        · exact Or.inl (zs_fullEnv_to_cecLinkedEnv hmemK hFE)
        · exact Or.inr (zs_runEnv_kissat_to_cecLinked hRK)) hwpK
    · have hUninlSplit : cecLinkedMod.fns = (kissatModule.fns ++ pre₂) ++ fn :: post := by
        change (kissatModule.fns ++ bbCoreModule.fns) ++ cecCoreModule.fns = _
        rw [List.append_assoc, hRsplit, ← List.append_assoc]
      exact (hUninl.fnsOk (kissatModule.fns ++ pre₂) fn post hUninlSplit).2.2 xs m Q X (Or.inr hRun)

/-- Forward plan-inline transfer: any `.ok` execution of `cec_check_bytes` in `cecLinkedMod`
produces the exact same `(r, m')` in `cecPlanLinkedMod` (`cecUnit.mod`). -/
public theorem zs_cecPlanLinked_of_cecLinked {fuel₁ : Nat}
    {args : Tup Val [i64, i64, i64, i64, i64, i64]} {m m' : Mem 64} {r : Tup Val [i64]}
    (h1 : interpFn cecLinkedMod fuel₁ cecCheckBytesFn args m = .ok r m') :
    ∃ fuel₂, interpFn cecPlanLinkedMod fuel₂ cecCheckBytesFn args m = .ok r m' := by
  haveI : ModuleNoStackAlloc cecPlanLinkedMod :=
    ModuleNoStackAlloc.of_opsDet zs_cecPlanLinkedMod_opsDet
  have hmemU : cecCheckBytesFn ∈ cecLinkedMod.fns := cecCheckBytesFn_mem_linked kissatModule
  have hmemP : cecCheckBytesFn ∈ cecPlanLinkedMod.fns :=
    cecCheckBytesFn_mem_linked (kissatModule.inlinePlan fullPlan)
  have hlkU := lookupFn_of_mem cecLinked_uninl_moduleOk.nodup hmemU
  have hspec : (cecLinkedEnv.orRun cecLinkedMod) cecCheckBytesFn.name cecCheckBytesFn.as
      cecCheckBytesFn.rs args m (fun r' m'' => r' = r ∧ m'' = m') (fun _ _ _ _ => False) :=
    Or.inr ⟨cecCheckBytesFn.body, fuel₁, .ok r m', hlkU, h1, (fun h => by cases h), ⟨rfl, rfl⟩⟩
  have hwp := zs_cecPlanLinked_moduleOk_orRun.ofModule.wp_mem hmemP
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmemP), hspec⟩
  obtain ⟨fuel₂, r₂, m₂', hr₂, rfl, rfl⟩ :=
    interpFn_terminates_of_wp zs_cecPlanLinked_moduleOk_orRun rfl hmemP hwp
  exact ⟨fuel₂, hr₂⟩

/-- Reverse plan-inline transfer: under `cecCheckBytesSpec`, any `.ok` execution of
`cec_check_bytes` in `cecPlanLinkedMod` matches an execution in `cecLinkedMod`. -/
public theorem zs_cecLinked_of_cecPlanLinked {fuel₁ : Nat}
    {args : Tup Val [i64, i64, i64, i64, i64, i64]} {m m' : Mem 64} {r : Tup Val [i64]}
    (hspec : cecCheckBytesSpec args m (fun _ _ => True) (fun _ _ _ _ => False))
    (h1 : interpFn cecPlanLinkedMod fuel₁ cecCheckBytesFn args m = .ok r m') :
    ∃ fuel₂, interpFn cecLinkedMod fuel₂ cecCheckBytesFn args m = .ok r m' := by
  haveI : ModuleNoStackAlloc cecLinkedMod := ModuleNoStackAlloc.of_opsDet zs_cecLinkedMod_opsDet
  have hmemU : cecCheckBytesFn ∈ cecLinkedMod.fns := cecCheckBytesFn_mem_linked kissatModule
  have hwpU := cecLinked_uninl_moduleOk.ofModule.wp_mem hmemU
    ⟨List.mem_append_left _ (List.mem_map_of_mem hmemU),
     cecLinkedEnvOf_cecCheckBytesSpec kissatModule hspec⟩
  obtain ⟨fuel₂, r₂, m₂', hr₂, _⟩ :=
    interpFn_terminates_of_wp cecLinked_uninl_moduleOk rfl hmemU hwpU
  obtain ⟨fuel₃, hr₃⟩ := zs_cecPlanLinked_of_cecLinked hr₂
  obtain ⟨hreq, hmeq⟩ := interpFn_ok_eq h1 hr₃
  subst hreq; subst hmeq
  exact ⟨fuel₂, hr₂⟩

/-! ## 2. Shared `zsCecLinkedOfMod` Callee Row Extractors -/

public abbrev zsCecLinkedOfMod : Env := Env.ofModule cecLinkedMod cecLinkedEnv

public theorem zs_cecLinked_lookupFn_eq {fn : Fn} {nm : Sym} {as bs : List Ty} {body : Func as bs}
    (hmem : fn ∈ cecLinkedMod.fns) (heq : fn = ⟨nm, as, bs, body⟩) :
    lookupFn cecLinkedMod nm as bs = some body := by
  subst heq; exact lookupFn_of_mem cecLinked_uninl_moduleOk.nodup hmem

public theorem zs_cecLinked_row (i : Nat) (e : SpecEntry)
    (hi : cecSpecTable[i]? = some e)
    (hmemCore : e.sig ∈ cecCoreModule.fns.map Fn.sig)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → zsCecLinkedOfMod e.name e.as e.rs xs m Q X := by
  intro xs m Q X h
  have hsig : e.sig ∈ cecLinkedMod.sigs :=
    List.mem_append_left _ (by
      change e.sig ∈ ((kissatModule.fns ++ bbCoreModule.fns) ++ cecCoreModule.fns).map Fn.sig
      rw [List.map_append]; exact List.mem_append_right _ hmemCore)
  exact ⟨hsig, Env.linkUnion_inr hmemCore (cecEnv_row_at i e hi hno xs m Q X h)⟩

public theorem zs_mem_cecCore_hdr {fn : Fn} (h : fn ∈ LeanQbe.T.Examples.Cec.Src.Header.cec_hdr_fns)
    :
    fn ∈ cecCoreFns := by
  unfold cecCoreFns
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left
    _ h)))

public theorem zs_mem_cecCore_strash {fn : Fn}
    (h : fn ∈ LeanQbe.T.Examples.Cec.Src.AigStrash.cec_strash_fns) : fn ∈ cecCoreFns := by
  unfold cecCoreFns
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h)))

public theorem zs_mem_cecCore_cone {fn : Fn}
    (h : fn ∈ LeanQbe.T.Examples.Cec.Src.ConeSat.cec_cone_fns) : fn ∈ cecCoreFns := by
  unfold cecCoreFns
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

public theorem zs_mem_cecCore_sim {fn : Fn}
    (h : fn ∈ LeanQbe.T.Examples.Cec.Src.ConeSim.cec_sim_fns) : fn ∈ cecCoreFns := by
  unfold cecCoreFns
  exact List.mem_append_left _ (List.mem_append_right _ h)

public theorem zs_mem_cecCore_drv {fn : Fn}
    (h : fn ∈ LeanQbe.T.Examples.Cec.Src.Driver.cec_driver_fns) : fn ∈ cecCoreFns := by
  unfold cecCoreFns
  exact List.mem_append_right _ h

public theorem zs_has_nextU32 : ∀ xs m Q X, cecNextU32Spec xs m Q X →
    zsCecLinkedOfMod "cec_next_u32" [i64] [.bool, i32] xs m Q X :=
  zs_cecLinked_row 2 _ rfl (List.mem_map_of_mem (zs_mem_cecCore_hdr
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

public theorem zs_has_hintU32 : ∀ xs m Q X, cecHintU32Spec xs m Q X →
    zsCecLinkedOfMod "cec_hint_u32" [i64] [.bool, i32] xs m Q X :=
  zs_cecLinked_row 3 _ rfl (List.mem_map_of_mem (zs_mem_cecCore_hdr
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))

public theorem zs_has_readCone : ∀ xs m Q X, cecReadConeSpec xs m Q X →
    zsCecLinkedOfMod "cec_read_cone" [i64, i32] [.bool] xs m Q X :=
  zs_cecLinked_row 5 _ rfl (List.mem_map_of_mem (zs_mem_cecCore_hdr
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))

public theorem zs_has_strashStep : ∀ xs m Q X, cecStrashStepSpec xs m Q X →
    zsCecLinkedOfMod "cec_strash_step" [i64, i32] [.bool] xs m Q X :=
  zs_cecLinked_row 9 _ rfl (List.mem_map_of_mem (zs_mem_cecCore_strash
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))

public theorem zs_has_coneRefute : ∀ xs m Q X, cecConeRefuteSpec xs m Q X →
    zsCecLinkedOfMod "cec_cone_refute" [i64, i32, i32, i32, i64] [.bool] xs m Q X :=
  zs_cecLinked_row 19 _ rfl (List.mem_map_of_mem (zs_mem_cecCore_cone
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self)))))))))))

public theorem zs_has_checkEquivSat : ∀ xs m Q X, cecCheckEquivSatSpec xs m Q X →
    zsCecLinkedOfMod "cec_check_equiv_sat" [i64, i32, i32, i32, i32] [.bool] xs m Q X :=
  zs_cecLinked_row 20 _ rfl (List.mem_map_of_mem (zs_mem_cecCore_cone
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))))))))))

public theorem zs_has_foldMiterXor : ∀ xs m Q X, cecFoldMiterXorSpec xs m Q X →
    zsCecLinkedOfMod "cec_fold_miter_xor" [i64] [i32] xs m Q X :=
  zs_cecLinked_row 21 _ rfl (List.mem_map_of_mem (zs_mem_cecCore_cone
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))))

public theorem zs_has_checkEquivSim : ∀ xs m Q X, cecCheckEquivSimSpec xs m Q X →
    zsCecLinkedOfMod "cec_check_equiv_sim" [i64, i32, i32, i32, i32, i32] [.bool] xs m Q X :=
  zs_cecLinked_row 26 _ rfl (List.mem_map_of_mem (zs_mem_cecCore_sim
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))

public theorem zs_has_parseGates : ∀ xs m Q X, cecParseGatesSpec xs m Q X →
    zsCecLinkedOfMod "cec_parse_gates" [i64] [.bool] xs m Q X :=
  zs_cecLinked_row 29 _ rfl (List.mem_map_of_mem (zs_mem_cecCore_drv
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

public theorem zs_has_parseOuts : ∀ xs m Q X, cecParseOutsSpec xs m Q X →
    zsCecLinkedOfMod "cec_parse_outs" [i64] [.bool] xs m Q X :=
  zs_cecLinked_row 30 _ rfl (List.mem_map_of_mem (zs_mem_cecCore_drv
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))

public theorem zs_has_checkCexPi : ∀ xs m Q X, cecCheckCexPiSpec xs m Q X →
    zsCecLinkedOfMod "cec_check_cex_pi" [i64, i32] [.bool] xs m Q X :=
  zs_cecLinked_row 33 _ rfl (List.mem_map_of_mem (zs_mem_cecCore_drv
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))))))))

/-! ## 3. Separated-Placement No-UB for `cec_parse_problem` -/

@[expose] public section

def zsCtxArgKind (env : List (Option Nat)) {t : Ty} : Arg K t → Option Nat
  | .var i => (listGet? env i).join
  | .imm _ => none

def zsCtxArgIsScal (env : List (Option Nat)) {t : Ty} (a : Arg K t) : Bool :=
  (zsCtxArgKind env a).isNone

def zsCtxArgsAllScal (env : List (Option Nat)) : {ts : List Ty} → Tup (Arg K) ts → Bool
  | [], () => true
  | _ :: _, (a, as) => zsCtxArgIsScal env a && zsCtxArgsAllScal env as

def zsCtxOpCodeKind (env : List (Option Nat)) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg K) sig) : Option (List (Option Nat)) :=
  match code with
  | .add t =>
      match t with
      | .bits n =>
          if h : n = 64 then
            match h ▸ args with
            | (a, .imm c, ()) =>
                match zsCtxArgKind env a with
                | some o => some [some (o + c.toNat)]
                | none => some [none]
            | _ => if zsCtxArgsAllScal env args then some [none] else none
          else if zsCtxArgsAllScal env args then some [none] else none
      | _ => if zsCtxArgsAllScal env args then some [none] else none
  | _ => if zsCtxArgsAllScal env args then some (ts.map fun _ => none) else none

def zsCtxOpKind (env : List (Option Nat)) {ts : List Ty} (op : Op K ts) : Option (List (Option
    Nat)) :=
  zsCtxOpCodeKind env op.code op.args

mutual
/-- Zero-call checker verifying that a `TFlat` only accesses `[cx .. cx + 240)`. -/
def zsCtxOnlyFlat (env : List (Option Nat)) {rs : List Ty} (tf : TFlat rs) : Bool :=
  match tf with
  | .let_ op k =>
      match zsCtxOpKind env op with
      | some ks => zsCtxOnlyFlat (ks.reverse ++ env) k
      | none => false
  | .load t a k =>
      match zsCtxArgKind env a with
      | some o => decide (o + t.bytes ≤ 240) && zsCtxOnlyFlat (none :: env) k
      | none => false
  | .store (t := t) v a k =>
      zsCtxArgIsScal env v &&
      match zsCtxArgKind env a with
      | some o => decide (o + t.bytes ≤ 240) && zsCtxOnlyFlat env k
      | none => false
  | .jnz c t e =>
      zsCtxArgIsScal env c && zsCtxOnlyFlat env t && zsCtxOnlyFlat env e
  | .jump _ args => zsCtxArgsAllScal env args
  | .ret vs => zsCtxArgsAllScal env vs
  | .group bs k => zsCtxOnlyBlocks env bs && zsCtxOnlyFlat env k
  | .roAddr _ _ | .fnAddr _ _ | .call _ _ _ _ _ | .callTable _ _ _ _ _
  | .callInd _ _ _ _ | .stackalloc _ _ _ _ _ | .exit _ _ | .hlt => false

def zsCtxOnlyBlocks (env : List (Option Nat)) {rs : List Ty} {sig : List (List Ty)}
    (bs : TBlocks rs sig) : Bool :=
  match sig, bs with
  | _, .nil => true
  | ts :: _, .cons b rest =>
      zsCtxOnlyFlat (ts.map (fun _ => none) ++ env) b && zsCtxOnlyBlocks env rest
end

end

private theorem zs_cecComputeLayout_ctxOnly :
    zsCtxOnlyFlat [some 0] (reifyFunc cec_compute_layout_body) = true := by
  t_kernel_rfl

private def zsCtxValRel (p₁ p₂ : BitVec 64) (k : Option Nat) {t : Ty} (v₁ v₂ : Val t) : Prop :=
  match k with
  | none => v₁ = v₂
  | some o =>
      ∃ (h : t = i64), cast (congrArg Val h) v₁ = p₁ + BitVec.ofNat 64 o ∧
        cast (congrArg Val h) v₂ = p₂ + BitVec.ofNat 64 o

private def zsCtxEnvRel (p₁ p₂ : BitVec 64) (env : List (Option Nat))
    (vs₁ vs₂ : List ((t : Ty) × Val t)) : Prop :=
  env.length = vs₁.length ∧ vs₁.length = vs₂.length ∧
  ∀ i (hi : i < env.length),
    ∃ (t : Ty) (v₁ v₂ : Val t),
      listGet? vs₁ i = some ⟨t, v₁⟩ ∧ listGet? vs₂ i = some ⟨t, v₂⟩ ∧
      zsCtxValRel p₁ p₂ (env[i]'hi) v₁ v₂

private def zsCtxMemRel (p₁ p₂ : BitVec 64) (m₁ m₂ : Mem 64) : Prop :=
  ∀ o < 240, m₁.get? (p₁ + BitVec.ofNat 64 o) = m₂.get? (p₂ + BitVec.ofNat 64 o) ∧
    (m₁.get? (p₁ + BitVec.ofNat 64 o)).isSome = true

private theorem zs_listGet?_lt {α : Type _} :
    ∀ (l : List α) (k : Nat) (x : α), listGet? l k = some x → k < l.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: as, k + 1, x, h => Nat.succ_lt_succ (zs_listGet?_lt as k x h)

private theorem zs_listGet?_getElem {α : Type _} :
    ∀ (l : List α) (k : Nat) (hk : k < l.length), listGet? l k = some (l[k]'hk)
  | [], _, hk => nomatch hk
  | _ :: _, 0, _ => rfl
  | _ :: as, k + 1, hk => zs_listGet?_getElem as k (Nat.lt_of_succ_lt_succ hk)

private theorem zs_castTy_some : ∀ {t₁ t₂ : Ty} {x : Val t₁} {y : Val t₂},
    castTy t₁ t₂ x = some y → ∃ (h : t₁ = t₂), y = h ▸ x
  | .bool, .bool, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | .bits n₁, .bits n₂, x, y, h => by
      dsimp only [castTy] at h
      split at h
      · next heq => subst heq; cases h; exact ⟨rfl, rfl⟩
      · cases h
  | .float f₁, .float f₂, x, y, h => by
      dsimp only [castTy] at h
      split at h
      · next heq => subst heq; cases h; exact ⟨rfl, rfl⟩
      · cases h
  | .pair a₁ b₁, .pair a₂ b₂, x, y, h => by
      dsimp only [castTy] at h
      cases h1 : tyDecEq a₁ a₂ with
      | isFalse _ => rw [h1] at h; cases h
      | isTrue ha =>
        subst ha; rw [h1] at h
        cases h2 : tyDecEq b₁ b₂ with
        | isFalse _ => rw [h2] at h; cases h
        | isTrue hb => subst hb; rw [h2] at h; cases h; exact ⟨rfl, rfl⟩
  | .bool, .bits _, _, _, h | .bool, .float _, _, _, h | .bool, .pair _ _, _, _, h
  | .bits _, .bool, _, _, h | .bits _, .float _, _, _, h | .bits _, .pair _ _, _, _, h
  | .float _, .bool, _, _, h | .float _, .bits _, _, _, h | .float _, .pair _ _, _, _, h
  | .pair _ _, .bool, _, _, h | .pair _ _, .bits _, _, _, h | .pair _ _, .float _, _, _, h => by
      cases h

private theorem zs_castTy_self : ∀ {t : Ty} (x : Val t), castTy t t x = some x
  | .bool, _ => rfl
  | .bits _, _ => by simp [castTy]
  | .float _, _ => by simp [castTy]
  | .pair a b, x => by
      dsimp only [castTy]
      cases h1 : tyDecEq a a with
      | isFalse hn => exact False.elim (hn rfl)
      | isTrue _ =>
        cases h2 : tyDecEq b b with
        | isFalse hn => exact False.elim (hn rfl)
        | isTrue _ => rfl

private theorem zs_ctxArg_rel {p₁ p₂ : BitVec 64} {env : List (Option Nat)}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : zsCtxEnvRel p₁ p₂ env vs₁ vs₂)
    {t : Ty} (a : Arg K t) {v₁ : Val t} (he1 : evalArg vs₁ a = some v₁) :
    ∃ v₂, evalArg vs₂ a = some v₂ ∧ zsCtxValRel p₁ p₂ (zsCtxArgKind env a) v₁ v₂ := by
  cases a with
  | imm c => dsimp only [evalArg] at he1 ⊢; cases he1; exact ⟨v₁, rfl, rfl⟩
  | var i =>
    dsimp only [evalArg, lookupV] at he1 ⊢
    cases hg1 : listGet? vs₁ i with
    | none => rw [hg1] at he1; cases he1
    | some s₁ =>
      rw [hg1] at he1
      have hiE : i < env.length := henv.1 ▸ zs_listGet?_lt vs₁ i s₁ hg1
      obtain ⟨t', w₁, w₂, h1', h2', hrel⟩ := henv.2.2 i hiE
      rw [h1'] at hg1; cases hg1
      rw [h2']; dsimp only at he1 ⊢
      obtain ⟨ht, hv1⟩ := zs_castTy_some he1
      subst ht; subst hv1
      exact ⟨w₂, zs_castTy_self w₂,
        by simp [zsCtxArgKind, zs_listGet?_getElem env i hiE]; exact hrel⟩

private theorem zs_ctxArgs_scal_eq {p₁ p₂ : BitVec 64} {env : List (Option Nat)}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : zsCtxEnvRel p₁ p₂ env vs₁ vs₂) :
    ∀ {ts : List Ty} (args : Tup (Arg K) ts) {xs₁ : Tup Val ts},
      zsCtxArgsAllScal env args = true → evalArgs vs₁ args = some xs₁ →
      evalArgs vs₂ args = some xs₁
  | [], (), (), _, _ => rfl
  | _ :: _, (a, as), (x, xs), hsc, he1 => by
    simp only [zsCtxArgsAllScal, Bool.and_eq_true, zsCtxArgIsScal, Option.isNone_iff_eq_none] at hsc
    dsimp only [evalArgs] at he1 ⊢
    cases ha1 : evalArg vs₁ a with
    | none => rw [ha1] at he1; cases he1
    | some v₁ =>
      rw [ha1] at he1
      cases has1 : evalArgs vs₁ as with
      | none => rw [has1] at he1; cases he1
      | some vs₁' =>
        rw [has1] at he1; cases he1
        obtain ⟨v₂, ha2, hrel⟩ := zs_ctxArg_rel henv a ha1
        rw [hsc.1] at hrel; dsimp only [zsCtxValRel] at hrel; subst hrel
        rw [ha2, zs_ctxArgs_scal_eq henv as hsc.2 has1]; rfl

private theorem zs_map_none_append_cons {ts : List Ty} {env : List (Option Nat)} :
    (ts.map (fun _ => (none : Option Nat))) ++ (none :: env) =
      (none :: ts.map (fun _ => none)) ++ env := by
  induction ts with
  | nil => rfl
  | cons _ ts' ih => simp [List.map_cons, List.cons_append, ih]

private theorem zs_ctxEnv_push_scal {p₁ p₂ : BitVec 64} {env : List (Option Nat)}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : zsCtxEnvRel p₁ p₂ env vs₁ vs₂) :
    ∀ {ts : List Ty} (xs : Tup Val ts),
      zsCtxEnvRel p₁ p₂ (ts.map (fun _ => none) ++ env) (pushTup xs vs₁) (pushTup xs vs₂)
  | [], () => henv
  | t :: ts, (x, xs) => by
    have h1 : zsCtxEnvRel p₁ p₂ (none :: env) (⟨t, x⟩ :: vs₁) (⟨t, x⟩ :: vs₂) := by
      refine ⟨by simp [henv.1], by simp [henv.2.1], fun i hi => ?_⟩
      cases i with
      | zero => exact ⟨t, x, x, rfl, rfl, rfl⟩
      | succ i' => exact henv.2.2 i' (Nat.lt_of_succ_lt_succ hi)
    have hrec := zs_ctxEnv_push_scal h1 xs
    rw [zs_map_none_append_cons] at hrec
    exact hrec

private theorem zs_ctxOnly_loadVal {p₁ p₂ : BitVec 64} {m₁ m₂ : Mem 64}
    (hm : zsCtxMemRel p₁ p₂ m₁ m₂) {t : Ty} {o : Nat} (ho : o + t.bytes ≤ 240) :
    loadVal m₁ t (p₁ + BitVec.ofNat 64 o) = loadVal m₂ t (p₂ + BitVec.ofNat 64 o) := by
  have hbytes : m₁.loadBytes (p₁ + BitVec.ofNat 64 o) t.bytes =
      m₂.loadBytes (p₂ + BitVec.ofNat 64 o) t.bytes := by
    rw [mem_loadBytes_def, mem_loadBytes_def]
    congr 1; apply List.map_congr_left; intro j hj
    have hj' : j < t.bytes := List.mem_range.mp hj
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hm (o + j) (by omega)).1
  unfold loadVal; rw [mem_loadInt_def, mem_loadInt_def, hbytes]

private theorem zs_ctxOnly_store {p₁ p₂ : BitVec 64} {m₁ m₂ : Mem 64}
    (hp₁ : p₁.toNat + 240 < 2 ^ 64) (hp₂ : p₂.toNat + 240 < 2 ^ 64)
    (hm : zsCtxMemRel p₁ p₂ m₁ m₂) {t : Ty} (v : Val t) {o : Nat} (ho : o + t.bytes ≤ 240) :
    (∃ i₂, m₂.loadInt (p₂ + BitVec.ofNat 64 o) t.bytes = some i₂) ∧
    zsCtxMemRel p₁ p₂ (storeMem m₁ t (p₁ + BitVec.ofNat 64 o) v)
      (storeMem m₂ t (p₂ + BitVec.ofNat 64 o) v) ∧
    (∀ q, (∀ k < 240, q ≠ p₂ + BitVec.ofNat 64 k) →
      (storeMem m₂ t (p₂ + BitVec.ofNat 64 o) v).get? q = m₂.get? q) := by
  have hmap2 : ∀ j < t.bytes, (m₂.get? (p₂ + BitVec.ofNat 64 o + BitVec.ofNat 64 j)).isSome =
      true := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h1 := hm (o + j) (by omega); rw [← h1.1]; exact h1.2
  have hld2 : ∃ i₂, m₂.loadInt (p₂ + BitVec.ofNat 64 o) t.bytes = some i₂ := by
    rw [mem_loadInt_def, mem_loadBytes_def]
    have haux : ∀ (l : List Nat), (∀ k ∈ l, (m₂.get? (p₂ + BitVec.ofNat 64 o +
        BitVec.ofNat 64 k)).isSome = true) →
        ∃ bs, (l.map fun k => m₂.get? (p₂ + BitVec.ofNat 64 o + BitVec.ofNat 64 k)).mapM id =
          some bs := by
      intro l; induction l with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons k ks ih =>
        intro hk
        have hk0 := hk k List.mem_cons_self
        cases hg : m₂.get? (p₂ + BitVec.ofNat 64 o + BitVec.ofNat 64 k) with
        | none => rw [hg] at hk0; cases hk0
        | some b =>
          obtain ⟨bs, hbs⟩ := ih (fun x hx => hk x (List.mem_cons_of_mem _ hx))
          exact ⟨b :: bs, by rw [List.map_cons, List.mapM_cons, hg, hbs]; rfl⟩
    obtain ⟨bs, hbs⟩ := haux (List.range t.bytes) (fun k hk => hmap2 k (List.mem_range.mp hk))
    rw [hbs]; exact ⟨_, rfl⟩
  let bs := Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt
  have hbsLen : bs.length = t.bytes := Int.toBytes_length _ _
  have hstGet : ∀ (m : Mem 64) (p q : BitVec 64),
      (storeMem m t (p + BitVec.ofNat 64 o) v).get? q =
        match (bs.At (p + BitVec.ofNat 64 o)).get? q with
        | some b => some b
        | none => m.get? q := by
    intro m p q
    unfold storeMem
    rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq,
      ExtHashMap.getElem?_union, ← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
    cases (bs.At (p + BitVec.ofNat 64 o)).get? q <;> rfl
  have hAtEq : ∀ (p : BitVec 64) (k : Nat), p.toNat + 240 < 2 ^ 64 → k < 240 →
      (bs.At (p + BitVec.ofNat 64 o)).get? (p + BitVec.ofNat 64 k) =
        if h : o ≤ k ∧ k < o + t.bytes then some (bs[k - o]'(by omega)) else none := by
    intro p k hp hk
    split
    · next hrange =>
      have haddr : p + BitVec.ofNat 64 k = p + BitVec.ofNat 64 o + BitVec.ofNat 64 (k - o) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show o + (k - o) = k by omega]
      rw [haddr]
      rw [get?_At_idx bs (p + BitVec.ofNat 64 o) (k - o) (by omega)
        (by rw [hbsLen]; omega), List.getElem?_eq_getElem (by rw [hbsLen]; omega)]
    · next hnot =>
      rw [ExtHashMap.get?_eq_getElem?]; apply ExtHashMap.getElem?_eq_none; intro hmem
      obtain ⟨j, hj, heq⟩ := (mem_At_iff bs (p + BitVec.ofNat 64 o) _).mp hmem
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
      have hnat := congrArg BitVec.toNat heq
      have hje : j < t.bytes := by omega
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
      exact hnot ⟨by omega, by omega⟩
  refine ⟨hld2, fun k hk => ?_, fun q hq => ?_⟩
  · rw [hstGet m₁ p₁ _, hstGet m₂ p₂ _, hAtEq p₁ k hp₁ hk, hAtEq p₂ k hp₂ hk]
    split
    · exact ⟨rfl, rfl⟩
    · exact hm k hk
  · rw [hstGet m₂ p₂ q]
    have hnone : (bs.At (p₂ + BitVec.ofNat 64 o)).get? q = none := by
      rw [ExtHashMap.get?_eq_getElem?]; apply ExtHashMap.getElem?_eq_none; intro hmem
      obtain ⟨j, hj, heq⟩ := (mem_At_iff bs (p₂ + BitVec.ofNat 64 o) q).mp hmem
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
      exact hq (o + j) (by omega) heq
    rw [hnone]

private inductive ZSCtxFramesRel (p₁ p₂ : BitVec 64) {rs : List Ty} :
    List (GroupFrame rs) → List (GroupFrame rs) → Prop
  | nil : ZSCtxFramesRel p₁ p₂ [] []
  | cons (entries : List ((_ts : List Ty) × TFlat rs))
      (vs₁ vs₂ : List ((t : Ty) × Val t)) (env : List (Option Nat))
      (rest₁ rest₂ : List (GroupFrame rs)) :
      zsCtxEnvRel p₁ p₂ env vs₁ vs₂ →
      (∀ e ∈ entries, zsCtxOnlyFlat (e.1.map (fun _ => none) ++ env) e.2 = true) →
      ZSCtxFramesRel p₁ p₂ rest₁ rest₂ →
      ZSCtxFramesRel p₁ p₂ (⟨entries, vs₁⟩ :: rest₁) (⟨entries, vs₂⟩ :: rest₂)

private theorem zs_ctxOnly_pushTBlocks {env : List (Option Nat)} {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (acc : List ((_ts : List Ty) × TFlat rs)),
      zsCtxOnlyBlocks env bs = true →
      (∀ e ∈ acc, zsCtxOnlyFlat (e.1.map (fun _ => none) ++ env) e.2 = true) →
      ∀ e ∈ pushTBlocks bs acc, zsCtxOnlyFlat (e.1.map (fun _ => none) ++ env) e.2 = true
  | _, .nil, _, _, hacc, e, he => hacc e he
  | _, .cons b bs, acc, hbs, hacc, e, he => by
    simp only [zsCtxOnlyBlocks, Bool.and_eq_true] at hbs
    exact zs_ctxOnly_pushTBlocks bs (⟨_, b⟩ :: acc) hbs.2
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hbs.1
        · exact hacc x hx') e he

private theorem zs_ctxFrames_lookup {p₁ p₂ : BitVec 64} {rs : List Ty} :
    ∀ {ls₁ ls₂ : List (GroupFrame rs)} {j : Nat}
      {en₁ : (_ts : List Ty) × TFlat rs × List ((t : Ty) × Val t) × List (GroupFrame rs)},
      ZSCtxFramesRel p₁ p₂ ls₁ ls₂ →
      lookupLabel ls₁ j = some en₁ →
      ∃ (en₂ : (_ts : List Ty) × TFlat rs × List ((t : Ty) × Val t) × List (GroupFrame rs))
        (env : List (Option Nat)),
        lookupLabel ls₂ j = some en₂ ∧ en₂.1 = en₁.1 ∧ en₂.2.1 = en₁.2.1 ∧
        zsCtxEnvRel p₁ p₂ env en₁.2.2.1 en₂.2.2.1 ∧
        zsCtxOnlyFlat (en₁.1.map (fun _ => none) ++ env) en₁.2.1 = true ∧
        ZSCtxFramesRel p₁ p₂ en₁.2.2.2 en₂.2.2.2
  | _, _, _, _, .nil, h => by cases h
  | _, _, j, en₁, .cons entries vs₁ vs₂ env r₁ r₂ henv hent hrest, h => by
    dsimp only [lookupLabel] at h ⊢
    by_cases hj : j < entries.length
    · simp only [hj, ↓reduceIte] at h ⊢
      cases hg : listGet? entries j with
      | none => rw [hg] at h; cases h
      | some e =>
        rw [hg] at h; cases h
        exact ⟨⟨e.1, e.2, vs₂, ⟨entries, vs₂⟩ :: r₂⟩, env, rfl, rfl, rfl, henv,
          hent e (zs_listGet?_mem entries j e hg),
          .cons entries vs₁ vs₂ env r₁ r₂ henv hent hrest⟩
    · simp only [hj, ↓reduceIte] at h ⊢
      exact zs_ctxFrames_lookup hrest h

private theorem zs_map_none_reverse (ts : List Ty) :
    (ts.map (fun _ => (none : Option Nat))).reverse = ts.map (fun _ => none) := by
  induction ts with
  | nil => rfl
  | cons _ ts' ih =>
    rw [List.map_cons, List.reverse_cons, ih]
    clear ih
    induction ts' with
    | nil => rfl
    | cons _ ts'' ih2 => simp only [List.map_cons, List.cons_append, ih2]

private theorem zs_ctxOp_eval_rel {p₁ p₂ : BitVec 64} {env : List (Option Nat)}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : zsCtxEnvRel p₁ p₂ env vs₁ vs₂)
    {ts : List Ty} (op : Op K ts) {ks : List (Option Nat)} {res₁ : Tup Val ts}
    (hok : zsCtxOpKind env op = some ks) (hev1 : evalOp vs₁ op = some res₁) :
    ∃ res₂, evalOp vs₂ op = some res₂ ∧
      zsCtxEnvRel p₁ p₂ (ks.reverse ++ env) (pushTup res₁ vs₁) (pushTup res₂ vs₂) := by
  rcases op with ⟨code, args⟩
  have hscal_branch : zsCtxArgsAllScal env args = true → ks = ts.map (fun _ => none) →
      ∃ res₂, evalOp vs₂ ⟨code, args⟩ = some res₂ ∧
        zsCtxEnvRel p₁ p₂ (ks.reverse ++ env) (pushTup res₁ vs₁) (pushTup res₂ vs₂) := by
    intro hsc hks; subst hks
    dsimp only [evalOp] at hev1 ⊢
    cases ha1 : evalArgs vs₁ args with
    | none => rw [ha1] at hev1; cases hev1
    | some xs =>
      rw [ha1] at hev1; rw [zs_ctxArgs_scal_eq henv args hsc ha1]
      refine ⟨res₁, hev1, ?_⟩
      rw [zs_map_none_reverse]; exact zs_ctxEnv_push_scal henv res₁
  cases code with
  | add t =>
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64
        rcases args with ⟨a, b, ⟨⟩⟩
        cases b with
        | imm c =>
          simp only [zsCtxOpKind, zsCtxOpCodeKind, ↓reduceDIte] at hok
          dsimp only [evalOp, evalArgs] at hev1 ⊢
          cases ha1 : evalArg vs₁ a with
          | none => rw [ha1] at hev1; cases hev1
          | some v₁ =>
            rw [ha1] at hev1
            obtain ⟨v₂, ha2, hrel⟩ := zs_ctxArg_rel henv a ha1
            rw [ha2]
            cases hka : zsCtxArgKind env a with
            | none =>
              rw [hka] at hok hrel; cases hok; dsimp only [zsCtxValRel] at hrel; subst hrel
              refine ⟨res₁, hev1, ?_⟩
              cases hev1
              refine ⟨by simp [pushTup, henv.1], by simp [pushTup, henv.2.1], fun i hi => ?_⟩
              cases i with
              | zero => exact ⟨i64, _, _, rfl, rfl, rfl⟩
              | succ i' => exact henv.2.2 i' (Nat.lt_of_succ_lt_succ hi)
            | some o =>
              rw [hka] at hok hrel; cases hok
              rcases hrel with ⟨_, h1, h2⟩
              dsimp only [cast_eq] at h1 h2; subst h1; subst h2
              dsimp only [OpCode.eval?, lift2] at hev1 ⊢
              cases hev1
              refine ⟨(p₂ + BitVec.ofNat 64 o + c, ()), rfl, ?_⟩
              have hadd : ∀ p : BitVec 64, p + BitVec.ofNat 64 o + c =
                  p + BitVec.ofNat 64 (o + c.toNat) := fun p => by
                rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
              refine ⟨by simp [pushTup, henv.1], by simp [pushTup, henv.2.1], fun i hi => ?_⟩
              cases i with
              | zero => exact ⟨i64, _, _, rfl, rfl, ⟨rfl, hadd p₁, hadd p₂⟩⟩
              | succ i' => exact henv.2.2 i' (Nat.lt_of_succ_lt_succ hi)
        | var j =>
          simp only [zsCtxOpKind, zsCtxOpCodeKind, ↓reduceDIte] at hok
          split at hok
          · next hsc => cases hok; exact hscal_branch hsc rfl
          · cases hok
      · simp only [zsCtxOpKind, zsCtxOpCodeKind, h64, ↓reduceDIte] at hok
        split at hok
        · next hsc => cases hok; exact hscal_branch hsc rfl
        · cases hok
    | bool | float _ | pair _ _ =>
      dsimp only [zsCtxOpKind, zsCtxOpCodeKind] at hok; split at hok
      · next hsc => cases hok; exact hscal_branch hsc rfl
      · cases hok
  | _ =>
    dsimp only [zsCtxOpKind, zsCtxOpCodeKind] at hok; split at hok
    · next hsc => cases hok; exact hscal_branch hsc rfl
    · cases hok

private theorem zs_ctxOnly_noUb_reloc {M : Module} {p₁ p₂ : BitVec 64}
    (hp₁ : p₁.toNat + 240 < 2 ^ 64) (hp₂ : p₂.toNat + 240 < 2 ^ 64) :
    ∀ (fuel : Nat) {rs : List Ty} (ls₁ ls₂ : List (GroupFrame rs))
      (env : List (Option Nat)) (vs₁ vs₂ : List ((t : Ty) × Val t))
      (tf : TFlat rs) (m₁ m₂ m₁' : Mem 64) (r : Tup Val rs),
      ZSCtxFramesRel p₁ p₂ ls₁ ls₂ →
      zsCtxEnvRel p₁ p₂ env vs₁ vs₂ →
      zsCtxOnlyFlat env tf = true →
      zsCtxMemRel p₁ p₂ m₁ m₂ →
      interpFlat M fuel ls₁ vs₁ tf m₁ = .ok r m₁' →
      ∃ m₂', interpFlat M fuel ls₂ vs₂ tf m₂ = .ok r m₂' ∧
        zsCtxMemRel p₁ p₂ m₁' m₂' ∧
        (∀ q, (∀ k < 240, q ≠ p₂ + BitVec.ofNat 64 k) → m₂'.get? q = m₂.get? q)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrun => by cases hrun
  | fuel + 1, _, ls₁, ls₂, env, vs₁, vs₂, tf, m₁, m₂, m₁', r, hfr, henv, hchk, hm, hrun => by
    cases tf with
    | let_ op k =>
      dsimp only [zsCtxOnlyFlat] at hchk
      cases hok : zsCtxOpKind env op with
      | none => rw [hok] at hchk; cases hchk
      | some ks =>
        rw [hok] at hchk; dsimp only [interpFlat] at hrun ⊢
        cases hev1 : evalOp vs₁ op with
        | none => rw [hev1] at hrun; cases hrun
        | some res₁ =>
          rw [hev1] at hrun; dsimp only at hrun
          obtain ⟨res₂, hev2, henv'⟩ := zs_ctxOp_eval_rel henv op hok hev1
          rw [hev2]; dsimp only
          exact zs_ctxOnly_noUb_reloc hp₁ hp₂ fuel ls₁ ls₂ _ _ _ k m₁ m₂ m₁' r hfr henv' hchk hm
            hrun
    | load t a k =>
      dsimp only [zsCtxOnlyFlat] at hchk
      cases hka : zsCtxArgKind env a with
      | none => rw [hka] at hchk; cases hchk
      | some o =>
        rw [hka] at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        dsimp only [interpFlat] at hrun ⊢
        cases ha1 : evalArg vs₁ a with
        | none => rw [ha1] at hrun; cases hrun
        | some addr₁ =>
          rw [ha1] at hrun; dsimp only at hrun
          obtain ⟨addr₂, ha2, hrel⟩ := zs_ctxArg_rel henv a ha1
          rw [hka] at hrel; rcases hrel with ⟨_, h1, h2⟩
          dsimp only [cast_eq] at h1 h2; subst h1; subst h2
          rw [ha2]; dsimp only; rw [← zs_ctxOnly_loadVal hm hchk.1]
          cases hl1 : loadVal m₁ t (p₁ + BitVec.ofNat 64 o) with
          | none => rw [hl1] at hrun; cases hrun
          | some v =>
            rw [hl1] at hrun; dsimp only at hrun ⊢
            have henv' : zsCtxEnvRel p₁ p₂ (none :: env) (⟨t, v⟩ :: vs₁) (⟨t, v⟩ :: vs₂) :=
              ⟨by simp [henv.1], by simp [henv.2.1], fun i hi => by
                cases i with
                | zero => exact ⟨t, v, v, rfl, rfl, rfl⟩
                | succ i' => exact henv.2.2 i' (Nat.lt_of_succ_lt_succ hi)⟩
            exact zs_ctxOnly_noUb_reloc hp₁ hp₂ fuel ls₁ ls₂ _ _ _ k m₁ m₂ m₁' r hfr henv' hchk.2 hm
              hrun
    | @store t v a k =>
      dsimp only [zsCtxOnlyFlat] at hchk
      simp only [Bool.and_eq_true, zsCtxArgIsScal, Option.isNone_iff_eq_none] at hchk
      cases hka : zsCtxArgKind env a with
      | none => rw [hka] at hchk; cases hchk.2
      | some o =>
        rw [hka] at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        dsimp only [interpFlat] at hrun ⊢
        cases hv1 : evalArg vs₁ v with
        | none => rw [hv1] at hrun; cases hrun
        | some val₁ =>
          rw [hv1] at hrun
          cases ha1 : evalArg vs₁ a with
          | none => rw [ha1] at hrun; cases hrun
          | some addr₁ =>
            rw [ha1] at hrun; dsimp only at hrun
            obtain ⟨val₂, hv2, hvr⟩ := zs_ctxArg_rel henv v hv1
            rw [hchk.1] at hvr; dsimp only [zsCtxValRel] at hvr; subst hvr
            obtain ⟨addr₂, ha2, hrel⟩ := zs_ctxArg_rel henv a ha1
            rw [hka] at hrel; rcases hrel with ⟨_, h1, h2⟩
            dsimp only [cast_eq] at h1 h2; subst h1; subst h2
            cases hli1 : m₁.loadInt (p₁ + BitVec.ofNat 64 o) t.bytes with
            | none => rw [hli1] at hrun; cases hrun
            | some _ =>
              rw [hli1] at hrun
              obtain ⟨⟨i₂, hli2⟩, hm', hpres⟩ := zs_ctxOnly_store hp₁ hp₂ hm val₁ hchk.2.1
              rw [hv2, ha2]; dsimp only; rw [hli2]; dsimp only at hrun ⊢
              obtain ⟨m₂', hr₂, hmf, hpres2⟩ :=
                zs_ctxOnly_noUb_reloc hp₁ hp₂ fuel ls₁ ls₂ env vs₁ vs₂ k _ _ m₁' r hfr henv hchk.2.2
                  hm' hrun
              exact ⟨m₂', hr₂, hmf, fun q hq => (hpres2 q hq).trans (hpres q hq)⟩
    | jnz c t e =>
      simp only [zsCtxOnlyFlat, Bool.and_eq_true, zsCtxArgIsScal, Option.isNone_iff_eq_none] at hchk
      dsimp only [interpFlat] at hrun ⊢
      cases hc1 : evalArg vs₁ c with
      | none => rw [hc1] at hrun; cases hrun
      | some b =>
        rw [hc1] at hrun
        obtain ⟨b₂, hc2, hrel⟩ := zs_ctxArg_rel henv c hc1
        rw [hchk.1.1] at hrel; dsimp only [zsCtxValRel] at hrel; subst hrel
        rw [hc2]
        cases b with
        | false =>
          exact zs_ctxOnly_noUb_reloc hp₁ hp₂ fuel ls₁ ls₂ env vs₁ vs₂ e m₁ m₂ m₁' r hfr henv hchk.2
            hm hrun
        | true =>
          exact zs_ctxOnly_noUb_reloc hp₁ hp₂ fuel ls₁ ls₂ env vs₁ vs₂ t m₁ m₂ m₁' r hfr henv
            hchk.1.2 hm hrun
    | jump j args =>
      dsimp only [interpFlat] at hrun ⊢
      cases ha1 : evalArgs vs₁ args with
      | none => rw [ha1] at hrun; cases hrun
      | some xs =>
        rw [ha1] at hrun; rw [zs_ctxArgs_scal_eq henv args hchk ha1]; dsimp only at hrun ⊢
        cases hl1 : lookupLabel ls₁ j with
        | none => rw [hl1] at hrun; cases hrun
        | some en₁ =>
          rw [hl1] at hrun; dsimp only at hrun
          obtain ⟨en₂, env', hl2, hts, hbody, henv', hchkb, hfr'⟩ := zs_ctxFrames_lookup hfr hl1
          rw [hl2]; dsimp only
          rcases en₁ with ⟨ts₁, b₁, evs₁, els₁⟩; rcases en₂ with ⟨ts₂, b₂, evs₂, els₂⟩
          dsimp only at hts hbody henv' hchkb hfr'; subst hts; subst hbody
          cases hdec : listTyDecEq ts₂ _ with
          | isFalse _ => rw [hdec] at hrun; cases hrun
          | isTrue ht =>
            subst ht; rw [hdec] at hrun; dsimp only at hrun ⊢
            exact zs_ctxOnly_noUb_reloc hp₁ hp₂ fuel els₁ els₂ _ _ _ b₂ m₁ m₂ m₁' r hfr'
              (zs_ctxEnv_push_scal henv' xs) hchkb hm hrun
    | ret vs =>
      dsimp only [interpFlat] at hrun ⊢
      cases hv1 : evalArgs vs₁ vs with
      | none => rw [hv1] at hrun; cases hrun
      | some xs =>
        rw [hv1] at hrun; rw [zs_ctxArgs_scal_eq henv vs hchk hv1]; cases hrun
        exact ⟨m₂, rfl, hm, fun _ _ => rfl⟩
    | group bs k =>
      simp only [zsCtxOnlyFlat, Bool.and_eq_true] at hchk
      dsimp only [interpFlat] at hrun ⊢
      exact zs_ctxOnly_noUb_reloc hp₁ hp₂ fuel _ _ env vs₁ vs₂ k m₁ m₂ m₁' r
        (.cons (pushTBlocks bs []) vs₁ vs₂ env ls₁ ls₂ henv
          (zs_ctxOnly_pushTBlocks bs [] hchk.1 (fun _ h => by cases h)) hfr)
        henv hchk.2 hm hrun
    | roAddr _ _ | fnAddr _ _ | call _ _ _ _ _ | callTable _ _ _ _ _
    | callInd _ _ _ _ | stackalloc _ _ _ _ _ | exit _ _ | hlt =>
      simp [zsCtxOnlyFlat] at hchk

private theorem zs_cecComputeLayout_sep_wp {cxPtr tailPtr : BitVec 64} {s : CecCtxState}
    {tailBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hwb_add : s.work_base + 240#64 = tailPtr)
    (hwb8 : s.work_base.toNat % 8 = 0)
    (hwb_fit : s.work_base.toNat + 240 + tailBs.length = s.work_end.toNat)
    (hcx_fit : cxPtr.toNat + 240 < 2 ^ 64)
    (hk0 : s.kitten_ok = 0#32)
    (horig : s.n_pi.toNat + 1 + s.n_gates.toNat = s.orig_len.toNat ∧
      s.orig_len.toNat < cecMaxNodesNat)
    (hnc : ((s.orig_len.toNat + 4 * s.n_out.toNat + 1) / 2) * 2 = s.new_cap.toNat)
    (hncMax : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat)
    (hout : 1 ≤ s.n_out.toNat ∧ s.n_out.toNat ≤ cecMaxOutNat)
    (hm : (cecCtxMem cxPtr s ⋆ bytesMem tailPtr tailBs ⋆ R) m) :
    ∃ (ok : Bool) (s' : CecCtxState) (f : Nat) (m' : Mem 64),
      interpFn cecLinkedMod f ⟨"cec_compute_layout", [i64], [.bool], cec_compute_layout_body⟩
        (cxPtr, ()) m = .ok (ok, ()) m' ∧
      (ok = true →
        s' = { s with orig_aig := s'.orig_aig, new_aig := s'.new_aig, subst := s'.subst,
                      ht := s'.ht, out_pairs := s'.out_pairs, node_to_local := s'.node_to_local,
                      local_to_node := s'.local_to_node, cone_buf := s'.cone_buf,
                      lits_buf := s'.lits_buf, dimacs_buf := s'.dimacs_buf,
                      sub_work := s'.sub_work, ht_cap := s'.ht_cap, dimacs_cap := s'.dimacs_cap } ∧
        16 ≤ s'.ht_cap.toNat ∧ s'.ht_cap.toNat ≤ 0x10000000 ∧
        (∃ k, s'.ht_cap.toNat = 2 ^ k) ∧ 2 * s'.new_cap.toNat ≤ s'.ht_cap.toNat ∧
        ∃ b : CecBufs, CecLayoutInv s' b ∧
          (cecCtxMem cxPtr s' ⋆ array64 s'.orig_aig b.origW ⋆ array64 s'.new_aig b.newW ⋆
            array (t := i32) s'.subst b.sub ⋆
            bytesMem (s'.subst + BitVec.ofNat 64 (4 * s'.orig_len.toNat)) b.subPad ⋆
            array (t := i32) s'.ht b.ht ⋆ array64 s'.out_pairs b.outW ⋆
            array (t := i32) s'.node_to_local b.n2l ⋆ array (t := i32) s'.local_to_node b.l2n ⋆
            array (t := i32) s'.cone_buf b.cone ⋆ array (t := i32) s'.lits_buf b.lits ⋆
            bytesMem s'.dimacs_buf b.dimBs ⋆
            cecSubWorkMem s'.sub_work (s'.work_end.toNat - s'.sub_work.toNat)
              (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat ⋆ R) m') := by
  haveI : ModuleNoStackAlloc cecLinkedMod := ModuleNoStackAlloc.of_opsDet zs_cecLinkedMod_opsDet
  have hwb_lt : s.work_base.toNat + 240 < 2 ^ 64 := by have := s.work_end.isLt; omega
  have hdisj_v : ((toCecCtx s).toBytes.At s.work_base).inter (tailBs.At tailPtr) = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff, mem_At_iff] at ha
    rcases ha with ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩
    have hlen240 : (toCecCtx s).toBytes.length = 240 := toCecCtx_toBytes_len s
    have hnat := congrArg BitVec.toNat (h1.symm.trans h2)
    have htp : tailPtr.toNat = s.work_base.toNat + 240 := by
      rw [← hwb_add, BitVec.toNat_add, show (240#64 : BitVec 64).toNat = 240 from rfl,
        Nat.mod_eq_of_lt hwb_lt]
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by have := s.work_end.isLt; omega)] at hnat
    omega
  let m_v : Mem 64 := ((toCecCtx s).toBytes.At s.work_base).union (tailBs.At tailPtr)
  have hmv_sep : (cecCtxMem s.work_base s ⋆
      bytesMem (s.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆ emp) m_v := by
    rw [sep_emp, cecCtxMem_eq_At, show s.work_base + BitVec.ofNat 64 cecCtxBytesNat =
      tailPtr from hwb_add]
    have hbt : bytesMem tailPtr tailBs (tailBs.At tailPtr) := by
      rw [bytesMem_eq_At tailPtr tailBs (by have := s.work_end.isLt; omega)]
    exact sep_iff.mpr ⟨_, _, rfl, hdisj_v, rfl, hbt⟩
  have hmemLay : (⟨"cec_compute_layout", [i64], [.bool],
      cec_compute_layout_body⟩ : Fn) ∈ cecLinkedMod.fns :=
    List.mem_append_right _ (zs_mem_cecCore_drv List.mem_cons_self)
  have hwp_v := cecLinked_uninl_moduleOk.ofModule.wp_mem hmemLay
    (zs_cecLinked_row 27 ⟨"cec_compute_layout", [i64], [.bool], cecComputeLayoutSpec, true⟩ rfl
      (List.mem_map_of_mem (zs_mem_cecCore_drv List.mem_cons_self))
      (hno := fun _ _ _ _ h => h)
      (s.work_base, ()) m_v
      (fun (ok, ()) m_v' => ∃ s' b, if ok then
        s' = { s with orig_aig := s'.orig_aig, new_aig := s'.new_aig, subst := s'.subst,
                      ht := s'.ht, out_pairs := s'.out_pairs, node_to_local := s'.node_to_local,
                      local_to_node := s'.local_to_node, cone_buf := s'.cone_buf,
                      lits_buf := s'.lits_buf, dimacs_buf := s'.dimacs_buf,
                      sub_work := s'.sub_work, ht_cap := s'.ht_cap, dimacs_cap := s'.dimacs_cap } ∧
        16 ≤ s'.ht_cap.toNat ∧ s'.ht_cap.toNat ≤ 0x10000000 ∧
        (∃ k, s'.ht_cap.toNat = 2 ^ k) ∧ 2 * s'.new_cap.toNat ≤ s'.ht_cap.toNat ∧
        CecLayoutInv s' b ∧ (cecArenaMem s' b ⋆ emp) m_v'
        else True)
      (fun _ _ _ _ => False)
      ⟨s, tailBs, emp, rfl, hwb8, hwb_fit, hk0, horig, hnc, hncMax, hout, hmv_sep,
        fun ok s' b mv' hpost => ⟨s', b, by
          cases ok
          · exact trivial
          · simpa using hpost⟩⟩)
  obtain ⟨f, ⟨ok, ⟨⟩⟩, m_v', hrun_v, s', b, hpost_v⟩ :=
    interpFn_terminates_of_wp cecLinked_uninl_moduleOk rfl hmemLay hwp_v
  have hm_assoc : (cecCtxMem cxPtr s ⋆ (bytesMem tailPtr tailBs ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hm_assoc with ⟨m_ctx, m_rest, hmu, hmdisj, hmctx, hmrest⟩
  rw [cecCtxMem_eq_At] at hmctx
  have hget_union_left : ∀ {mA mB : Mem 64} {a : BitVec 64} {v : UInt8},
      mA.inter mB = ∅ → mA.get? a = some v → (mA.union mB).get? a = some v := by
    intro mA mB a v hdj hg
    have hnotB : a ∉ mB := fun hmB => by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hdj
      exact hdj a (by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr (by
          rw [← ExtHashMap.get?_eq_getElem?, hg]; rfl), hmB⟩)
    rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.getElem?_eq_none hnotB, Option.none_or, ← ExtHashMap.get?_eq_getElem?, hg]
  have hm_rel : zsCtxMemRel s.work_base cxPtr m_v m := by
    intro o ho
    have hlen : (toCecCtx s).toBytes.length = 240 := toCecCtx_toBytes_len s
    have hg_at : ∀ (p : BitVec 64), p.toNat + 240 < 2 ^ 64 →
        ((toCecCtx s).toBytes.At p).get? (p + BitVec.ofNat 64 o) =
          some ((toCecCtx s).toBytes[o]'(by omega)) := fun p _ => by
      rw [get?_At_idx (toCecCtx s).toBytes p o (by omega) (by rw [hlen]; decide),
        List.getElem?_eq_getElem (by omega)]
    have hget_v : m_v.get? (s.work_base + BitVec.ofNat 64 o) =
        some ((toCecCtx s).toBytes[o]'(by omega)) :=
      hget_union_left hdisj_v (hg_at s.work_base hwb_lt)
    have hget_m : m.get? (cxPtr + BitVec.ofNat 64 o) =
        some ((toCecCtx s).toBytes[o]'(by omega)) := by
      rw [← hmu]
      exact hget_union_left hmdisj (by rw [← hmctx]; exact hg_at cxPtr hcx_fit)
    rw [hget_v, hget_m]; exact ⟨rfl, rfl⟩
  have henv0 : zsCtxEnvRel s.work_base cxPtr [some 0]
      (pushTup (as := [i64]) (s.work_base, ()) []) (pushTup (as := [i64]) (cxPtr, ()) []) :=
    ⟨rfl, rfl, fun i hi => by
      cases i with
      | zero => exact ⟨i64, s.work_base, cxPtr, rfl, rfl,
          ⟨rfl, by dsimp only [cast_eq]; rw [show BitVec.ofNat 64 0 =
            0#64 from rfl, BitVec.add_zero],
                by dsimp only [cast_eq]; rw [show BitVec.ofNat 64 0 =
                  0#64 from rfl, BitVec.add_zero]⟩⟩
      | succ _ => simp at hi⟩
  obtain ⟨m', hrun', hm'_rel, hm'_pres⟩ := zs_ctxOnly_noUb_reloc hwb_lt hcx_fit f [] []
    [some 0] _ _ (reifyFunc cec_compute_layout_body) m_v m m_v' (ok, ())
    .nil henv0 zs_cecComputeLayout_ctxOnly hm_rel hrun_v
  refine ⟨ok, s', f, m', hrun', fun hok => ?_⟩
  subst hok
  rcases hpost_v with ⟨hs'Eq, hhtLo, hhtHi, hhtPow, hht2Nc, hlay, harena_v⟩
  rw [sep_emp] at harena_v
  have hctx'_eq : ∀ o (ho : o < 240), m'.get? (cxPtr + BitVec.ofNat 64 o) =
      some ((toCecCtx s').toBytes[o]'(by rw [toCecCtx_toBytes_len]; exact ho)) := by
    intro o ho
    rw [← (hm'_rel o ho).1]
    unfold cecArenaMem at harena_v; rw [cecCtxMem_eq_At] at harena_v
    have harena_a : (Eq ((toCecCtx s').At s'.work_base) ⋆
        (array64 s'.orig_aig b.origW ⋆ array64 s'.new_aig b.newW ⋆
          array (t := i32) s'.subst b.sub ⋆
          bytesMem (s'.subst + BitVec.ofNat 64 (4 * s'.orig_len.toNat)) b.subPad ⋆
          array (t := i32) s'.ht b.ht ⋆ array64 s'.out_pairs b.outW ⋆
          array (t := i32) s'.node_to_local b.n2l ⋆ array (t := i32) s'.local_to_node b.l2n ⋆
          array (t := i32) s'.cone_buf b.cone ⋆ array (t := i32) s'.lits_buf b.lits ⋆
          bytesMem s'.dimacs_buf b.dimBs ⋆
          cecSubWorkMem s'.sub_work (s'.work_end.toNat - s'.sub_work.toNat)
            (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat)) m_v' := by fperm harena_v
    rcases sep_iff.mp harena_a with ⟨mc, mr, hvu, hvdj, hmc, _⟩
    subst hmc
    have hwb' : s'.work_base = s.work_base := by rw [hs'Eq]
    rw [← hvu, ← hwb']
    exact hget_union_left hvdj (by
      rw [get?_At_idx (toCecCtx s').toBytes s'.work_base o (by omega)
        (by rw [toCecCtx_toBytes_len]; decide),
        List.getElem?_eq_getElem (by rw [toCecCtx_toBytes_len]; exact ho)])
  have hm'_split : (cecCtxMem cxPtr s' ⋆ (bytesMem tailPtr tailBs ⋆ R)) m' := by
    have hdisj' : ((toCecCtx s').toBytes.At cxPtr).inter m_rest = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hmdisj ⊢
      intro a ha; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff] at ha
      rcases ha with ⟨⟨i, hi, rfl⟩, har⟩
      rw [toCecCtx_toBytes_len] at hi
      exact hmdisj _ (by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ← hmctx, mem_At_iff]
        exact ⟨⟨i, by rw [toCecCtx_toBytes_len]; exact hi, rfl⟩, har⟩)
    have hmeq : m' = ((toCecCtx s').toBytes.At cxPtr).union m_rest := by
      apply ExtHashMap.ext_getElem?; intro a
      rw [← ExtHashMap.get?_eq_getElem?]
      by_cases hin : ∃ o < 240, a = cxPtr + BitVec.ofNat 64 o
      · rcases hin with ⟨o, ho, rfl⟩
        rw [hctx'_eq o ho, ← ExtHashMap.get?_eq_getElem?]
        exact (hget_union_left hdisj' (by
          rw [get?_At_idx (toCecCtx s').toBytes cxPtr o (by omega)
            (by rw [toCecCtx_toBytes_len]; decide),
            List.getElem?_eq_getElem (by rw [toCecCtx_toBytes_len]; exact ho)])).symm
      · have hall : ∀ k < 240, a ≠ cxPtr + BitVec.ofNat 64 k := fun k hk heq => hin ⟨k, hk, heq⟩
        rw [hm'_pres a hall, ← hmu, ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq,
          ExtHashMap.getElem?_union, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?,
          ← ExtHashMap.get?_eq_getElem?]
        have hn1 : m_ctx.get? a = none := by
          rw [← hmctx, ExtHashMap.get?_eq_getElem?]; apply ExtHashMap.getElem?_eq_none; intro hm1
          obtain ⟨k, hk, heq⟩ := (mem_At_iff _ _ _).mp hm1
          rw [toCecCtx_toBytes_len] at hk; exact hall k hk heq
        have hn2 : ((toCecCtx s').toBytes.At cxPtr).get? a = none := by
          rw [ExtHashMap.get?_eq_getElem?]; apply ExtHashMap.getElem?_eq_none; intro hm1
          obtain ⟨k, hk, heq⟩ := (mem_At_iff _ _ _).mp hm1
          rw [toCecCtx_toBytes_len] at hk; exact hall k hk heq
        rw [hn1, hn2]
    rw [cecCtxMem_eq_At]
    exact sep_iff.mpr ⟨(toCecCtx s').toBytes.At cxPtr, m_rest, hmeq.symm, hdisj', rfl, hmrest⟩
  have hwb' : s'.work_base = s.work_base := by rw [hs'Eq]
  have hwe' : s'.work_end = s.work_end := by rw [hs'Eq]
  have hkok' : s'.kitten_ok = 0#32 := by rw [hs'Eq]; exact hk0
  have htail_sep : ∃ b' : CecBufs, CecLayoutInv s' b' ∧
      (array64 s'.orig_aig b'.origW ⋆ array64 s'.new_aig b'.newW ⋆
        array (t := i32) s'.subst b'.sub ⋆
        bytesMem (s'.subst + BitVec.ofNat 64 (4 * s'.orig_len.toNat)) b'.subPad ⋆
        array (t := i32) s'.ht b'.ht ⋆ array64 s'.out_pairs b'.outW ⋆
        array (t := i32) s'.node_to_local b'.n2l ⋆ array (t := i32) s'.local_to_node b'.l2n ⋆
        array (t := i32) s'.cone_buf b'.cone ⋆ array (t := i32) s'.lits_buf b'.lits ⋆
        bytesMem s'.dimacs_buf b'.dimBs ⋆
        cecSubWorkMem s'.sub_work (s'.work_end.toNat - s'.sub_work.toNat)
          (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat) (tailBs.At tailPtr) := by
    have hdisj_s' : ((toCecCtx s').toBytes.At s'.work_base).inter (tailBs.At tailPtr) = ∅ := by
      rw [hwb']; rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hdisj_v ⊢
      intro a ha; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff] at ha
      rcases ha with ⟨⟨i, hi, rfl⟩, hat⟩; rw [toCecCtx_toBytes_len] at hi
      exact hdisj_v _ (by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff]
        exact ⟨⟨i, by rw [toCecCtx_toBytes_len]; exact hi, rfl⟩, hat⟩)
    let m_tmp := ((toCecCtx s').toBytes.At s'.work_base).union (tailBs.At tailPtr)
    have htmp : (cecCtxMem s'.work_base s' ⋆
        bytesMem (s'.work_base + BitVec.ofNat 64 cecCtxBytesNat) tailBs ⋆ emp) m_tmp := by
      rw [sep_emp, cecCtxMem_eq_At, hwb', show s.work_base + BitVec.ofNat 64 cecCtxBytesNat =
        tailPtr from hwb_add]
      exact sep_iff.mpr ⟨_, _, rfl, hwb' ▸ hdisj_s', by rw [hwb'],
        by rw [bytesMem_eq_At tailPtr tailBs (by have := s.work_end.isLt; omega)]⟩
    rcases hlay with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, _⟩
    obtain ⟨b', hlay', hba'⟩ := cecArenaMem_of_raw_tail h1 h2 h3 h4 hkok' h19 h20 h6 h7 h8
      (h5 ▸ h9) h10 h11 h12 h13 h14 h15 h16 (h5 ▸ h17) h18 (by rw [hwb', hwe']; exact hwb_fit) htmp
    rw [sep_emp] at hba'; unfold cecArenaMem at hba'; rw [cecCtxMem_eq_At] at hba'
    have hba_a : (Eq ((toCecCtx s').At s'.work_base) ⋆
        (array64 s'.orig_aig b'.origW ⋆ array64 s'.new_aig b'.newW ⋆
          array (t := i32) s'.subst b'.sub ⋆
          bytesMem (s'.subst + BitVec.ofNat 64 (4 * s'.orig_len.toNat)) b'.subPad ⋆
          array (t := i32) s'.ht b'.ht ⋆ array64 s'.out_pairs b'.outW ⋆
          array (t := i32) s'.node_to_local b'.n2l ⋆ array (t := i32) s'.local_to_node b'.l2n ⋆
          array (t := i32) s'.cone_buf b'.cone ⋆ array (t := i32) s'.lits_buf b'.lits ⋆
          bytesMem s'.dimacs_buf b'.dimBs ⋆
          cecSubWorkMem s'.sub_work (s'.work_end.toNat - s'.sub_work.toNat)
            (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat)) m_tmp := by fperm hba'
    rcases sep_iff.mp hba_a with ⟨mc, mt, htu, htdisj, hmc, hmt⟩
    subst hmc
    have hmt_eq : mt = tailBs.At tailPtr := by
      apply ExtHashMap.ext_getElem?; intro a
      have hsame := congrArg (fun x => x[a]?) htu
      simp only [m_tmp, ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hsame
      cases hg : ((toCecCtx s').toBytes.At s'.work_base)[a]? with
      | some _ =>
        have hnot1 : a ∉ mt := fun hm1 => by
          rw [ExtHashMap.eq_empty_iff_forall_not_mem] at htdisj
          exact htdisj a (by
            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
            exact ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hg]; rfl), hm1⟩)
        have hnot2 : a ∉ tailBs.At tailPtr := fun hm2 => by
          rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hdisj_s'
          exact hdisj_s' a (by
            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
            exact ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hg]; rfl), hm2⟩)
        rw [ExtHashMap.getElem?_eq_none hnot1, ExtHashMap.getElem?_eq_none hnot2]
      | none => rw [hg] at hsame; simpa using hsame
    exact ⟨b', hlay', hmt_eq ▸ hmt⟩
  obtain ⟨b', hlay', hbt'⟩ := htail_sep
  refine ⟨hs'Eq, hhtLo, hhtHi, hhtPow, hht2Nc, b', hlay', ?_⟩
  have hrep : ∀ x, bytesMem tailPtr tailBs x →
      (array64 s'.orig_aig b'.origW ⋆ array64 s'.new_aig b'.newW ⋆
        array (t := i32) s'.subst b'.sub ⋆
        bytesMem (s'.subst + BitVec.ofNat 64 (4 * s'.orig_len.toNat)) b'.subPad ⋆
        array (t := i32) s'.ht b'.ht ⋆ array64 s'.out_pairs b'.outW ⋆
        array (t := i32) s'.node_to_local b'.n2l ⋆ array (t := i32) s'.local_to_node b'.l2n ⋆
        array (t := i32) s'.cone_buf b'.cone ⋆ array (t := i32) s'.lits_buf b'.lits ⋆
        bytesMem s'.dimacs_buf b'.dimBs ⋆
        cecSubWorkMem s'.sub_work (s'.work_end.toNat - s'.sub_work.toNat)
          (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat) x := by
    intro x hx; rw [bytesMem_eq_At tailPtr tailBs (by have := s.work_end.isLt; omega)] at hx
    subst hx; exact hbt'
  have hm'_front : (bytesMem tailPtr tailBs ⋆ (cecCtxMem cxPtr s' ⋆ R)) m' := by fperm hm'_split
  have hm'' := sep_mono hrep hm'_front
  fperm hm''

private structure SafeFillSt (bound cap : Nat) where
  i : BitVec 32
  xs : List (BitVec 32)
  hi_le : i.toNat ≤ bound
  hlen : xs.length = cap

private theorem cec_init_tables_sep_wp (Γ : Env)
    {cxPtr : BitVec 64} {s : CecCtxState} {newW : List (BitVec 64)}
    {sub ht n2l : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hnpi : s.n_pi.toNat + 1 ≤ s.orig_len.toNat)
    (_holNc : s.orig_len.toNat ≤ s.new_cap.toNat)
    (hncMax : s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat)
    (hsubLen : sub.length = s.orig_len.toNat)
    (hhtLen : ht.length = s.ht_cap.toNat)
    (hn2lLen : n2l.length = s.new_cap.toNat)
    (hm : (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.subst sub ⋆
      array (t := i32) s.ht ht ⋆ array (t := i32) s.node_to_local n2l ⋆ R) m)
    (hQ : ∀ (s' : CecCtxState) (sub' ht' n2l' : List (BitVec 32)) m',
      s' = { s with cur := BitVec.ofNat 32 (s.n_pi.toNat + 1),
                    new_len := BitVec.ofNat 32 (s.n_pi.toNat + 1),
                    out_ok := 0#32, cex_found := 0#32 } →
      (cecCtxMem cxPtr s' ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.subst sub' ⋆
        array (t := i32) s.ht ht' ⋆ array (t := i32) s.node_to_local n2l' ⋆ R) m' → Q () m') :
    Func.wp Γ cec_init_tables_body (cxPtr, ()) m Q X := by
  have hmax : cecMaxNodesNat = 0x04000000 := rfl
  have hmaxO : cecMaxOutNat = 1048576 := rfl
  have hnpi32 : s.n_pi.toNat + 1 < 2 ^ 32 := by omega
  have hsubPos : 0 < sub.length := by omega
  have hsubFit : sub.length ≤ 2 ^ 61 := by omega
  let R1 := array64 s.new_aig newW ⋆ array (t := i32) s.ht ht ⋆
      array (t := i32) s.node_to_local n2l ⋆ R
  rw [cecCtxMem_eq_At] at hm
  have hmR1 : (Eq ((toCecCtx s).At cxPtr) ⋆ array (t := i32) s.subst sub ⋆ R1) m := by
    dsimp only [R1]; fperm hm
  clear hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_while_record (ts := [i32])
          (proj := fun st : SafeFillSt (s.n_pi.toNat + 1) s.orig_len.toNat => (st.i, ()))
          (μ := fun st => s.n_pi.toNat + 1 - st.i.toNat)
          (Inv := fun st => st.xs.length = s.orig_len.toNat)
          (MemPred := fun st => Eq ((toCecCtx s).At cxPtr) ⋆ array (t := i32) s.subst st.xs)
          (R := R1) ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic =>
              refine hJ ⟨1#32, sub.set 0 0#32, cec_one32_le_succ _,
                  by simp [hsubLen]⟩ _ (by simp [hsubLen]) ?_
              rename_i hm_s; fold_pk at hm_s; dsimp only; fperm hm_s
        · rintro J st ml hlen1 hm1 ih
          dsimp only; rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hilt : st.i.toNat ≤ s.n_pi.toNat := ‹st.i.toNat ≤ s.n_pi.toNat›
                have hi1 : (st.i + 1#32).toNat = st.i.toNat + 1 := cec_bv32_add1_le hilt hnpi32
                have hib : st.i.toNat < st.xs.length := by omega
                have hfit : st.xs.length ≤ 2 ^ 61 := by omega
                sym =>
                  fsteps
                  ftactic =>
                    refine ih ⟨st.i + 1#32, st.xs.set st.i.toNat (2#32 * st.i),
                      by omega, by simp [hlen1]⟩ _ (by dsimp only; omega) (by simp [hlen1]) ?_
                    rename_i hm_s; fold_pk at hm_s; dsimp only; fperm hm_s
            · ftactic =>
                have hiEq : st.i.toNat = s.n_pi.toNat + 1 :=
                  cec_eq_succ_of_le_not_le st.hi_le ‹¬ st.i.toNat ≤ s.n_pi.toNat›
                refine wp_while_record (ts := [i32])
                  (proj := fun st2 : SafeFillSt s.orig_len.toNat s.orig_len.toNat => (st2.i, ()))
                  (μ := fun st2 => s.orig_len.toNat - st2.i.toNat)
                  (Inv := fun _ => True)
                  (MemPred := fun st2 => Eq ((toCecCtx s).At cxPtr) ⋆
                    array (t := i32) s.subst st2.xs)
                  (R := R1) ?_ ?_
                · intro J2 hJ2
                  sym => fsteps; ftactic => exact hJ2 ⟨st.i, st.xs, by omega, hlen1⟩ _ trivial hm1
                · rintro J2 st2 ml2 _ hm2 ih2
                  dsimp only; rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hilt : st2.i.toNat < s.orig_len.toNat :=
                            ‹st2.i.toNat < s.orig_len.toNat›
                        have hi1 : (st2.i + 1#32).toNat = st2.i.toNat + 1 :=
                            cec_bv32_add1_lit_lt hilt
                        have hslen := st2.hlen
                        have hib : st2.i.toNat < st2.xs.length := by omega
                        have hfit : st2.xs.length ≤ 2 ^ 61 := by omega
                        sym =>
                          fsteps
                          ftactic =>
                            refine ih2 ⟨st2.i + 1#32, st2.xs.set st2.i.toNat cecNone32,
                              by omega, by simp [hslen]⟩ _ (by dsimp only; omega) trivial ?_
                            unfold cecNone32; rename_i hm_s; fold_pk at hm_s; dsimp only; fperm hm_s
                    · ftactic =>
                        let R3 := array64 s.new_aig newW ⋆ array (t := i32) s.subst st2.xs ⋆
                          array (t := i32) s.node_to_local n2l ⋆ R
                        have hm2R3 : (Eq ((toCecCtx s).At cxPtr) ⋆ array (t := i32) s.ht ht ⋆
                            R3) ml2 := by
                          dsimp only [R1] at hm2; dsimp only [R3]; fperm hm2
                        clear hm2
                        refine wp_while_record (ts := [i32])
                          (proj := fun st3 : SafeFillSt s.ht_cap.toNat s.ht_cap.toNat => (st3.i,
                            ()))
                          (μ := fun st3 => s.ht_cap.toNat - st3.i.toNat)
                          (Inv := fun _ => True)
                          (MemPred := fun st3 => Eq ((toCecCtx s).At cxPtr) ⋆
                            array (t := i32) s.ht st3.xs)
                          (R := R3) ?_ ?_
                        · intro J3 hJ3
                          sym =>
                            fsteps
                            ftactic => exact hJ3 ⟨0#32, ht, Nat.zero_le _, hhtLen⟩ _ trivial hm2R3
                        · rintro J3 st3 ml3 _ hm3 ih3
                          dsimp only; rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hlt : st3.i.toNat < s.ht_cap.toNat :=
                                    ‹st3.i.toNat < s.ht_cap.toNat›
                                have hi1 : (st3.i + 1#32).toNat = st3.i.toNat + 1 :=
                                    cec_bv32_add1_lit_lt hlt
                                have hslen := st3.hlen
                                have hib : st3.i.toNat < st3.xs.length := by omega
                                have hfit : st3.xs.length ≤ 2 ^ 61 := by
                                  have := s.ht_cap.isLt; omega
                                sym =>
                                  fsteps
                                  ftactic =>
                                    refine ih3 ⟨st3.i + 1#32, st3.xs.set st3.i.toNat cecNone32,
                                      by omega, by simp [hslen]⟩ _ (by dsimp only; omega) trivial ?_
                                    unfold cecNone32
                                    rename_i hm_s; fold_pk at hm_s; dsimp only; fperm hm_s
                            · ftactic =>
                                let R4 := array64 s.new_aig newW ⋆ array (t := i32) s.subst st2.xs ⋆
                                  array (t := i32) s.ht st3.xs ⋆ R
                                have hm3R4 : (Eq ((toCecCtx s).At cxPtr) ⋆
                                    array (t := i32) s.node_to_local n2l ⋆ R4) ml3 := by
                                  dsimp only [R3] at hm3; dsimp only [R4]; fperm hm3
                                clear hm3
                                refine wp_while_record (ts := [i32])
                                  (proj := fun st4 : SafeFillSt s.new_cap.toNat s.new_cap.toNat =>
                                    (st4.i, ()))
                                  (μ := fun st4 => s.new_cap.toNat - st4.i.toNat)
                                  (Inv := fun _ => True)
                                  (MemPred := fun st4 => Eq ((toCecCtx s).At cxPtr) ⋆
                                    array (t := i32) s.node_to_local st4.xs)
                                  (R := R4) ?_ ?_
                                · intro J4 hJ4
                                  sym =>
                                    fsteps
                                    ftactic =>
                                      exact hJ4 ⟨0#32, n2l, Nat.zero_le _, hn2lLen⟩ _ trivial hm3R4
                                · rintro J4 st4 ml4 _ hm4 ih4
                                  dsimp only; rw [Blocks.get_here]; dsimp only
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hlt : st4.i.toNat < s.new_cap.toNat :=
                                            ‹st4.i.toNat < s.new_cap.toNat›
                                        have hi1 : (st4.i + 1#32).toNat = st4.i.toNat + 1 :=
                                            cec_bv32_add1_lit_lt hlt
                                        have hslen := st4.hlen
                                        have hib : st4.i.toNat < st4.xs.length := by omega
                                        have hfit : st4.xs.length ≤ 2 ^ 61 := by omega
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            refine ih4 ⟨st4.i +
                                                1#32, st4.xs.set st4.i.toNat cecNone32,
                                              by omega,
                                                by simp [hslen]⟩ _ (by dsimp only; omega) trivial ?_
                                            unfold cecNone32
                                            rename_i hm_s; fold_pk at hm_s; dsimp only; fperm hm_s
                                    · ftactic =>
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            have hn1 : s.n_pi + 1#32 =
                                                BitVec.ofNat 32 (s.n_pi.toNat + 1) := by
                                              apply BitVec.eq_of_toNat_eq
                                              rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat =
                                                1 from rfl,
                                                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnpi32]
                                            simp only [hn1, toCecCtx_set_cur, toCecCtx_set_new_len,
                                              toCecCtx_set_out_ok, toCecCtx_set_cex_found,
                                              ← cecCtxMem_eq_At] at *
                                            refine hQ _ st2.xs st3.xs st4.xs _ rfl ?_
                                            dsimp only [R4] at *; fperm

private def zsSafeParseEnv : Env :=
  fun f as bs xs m Q X =>
    Env.ofModule cecLinkedMod (cecLinkedEnv.orRun cecLinkedMod) f as bs xs m Q X ∨
    (∃ (_ : f = "cec_init_tables") (h2 : as = [i64]) (h3 : bs = []),
      Func.wp zsCecLinkedOfMod cec_init_tables_body (h2 ▸ xs) m (fun r m' => Q (h3 ▸ r) m') X)

private theorem zs_safeParseEnv_sound : ModuleEnvSound zsSafeParseEnv cecLinkedMod := by
  have hOrRun : ModuleEnvSound (Env.ofModule cecLinkedMod (cecLinkedEnv.orRun cecLinkedMod))
      cecLinkedMod := (cecLinked_uninl_moduleOk.orRun zs_cecLinkedMod_opsDet).env_sound rfl
  have hwf_tab : cec_init_tables_body.Wf :=
    LeanQbe.T.Examples.Cec.Src.Driver.fns_wf _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hlk_tab : lookupFn cecLinkedMod "cec_init_tables" [i64] [] = some cec_init_tables_body :=
    zs_cecLinked_lookupFn_eq (List.mem_append_right _ (zs_mem_cecCore_drv
      (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
  intro f as bs xs m Q X h
  rcases h with hB | ⟨rfl, rfl, rfl, hTab⟩
  · obtain ⟨body, hlk, hwp⟩ := hOrRun f as bs xs m Q X hB
    exact ⟨body, hlk, wp_env_mono (fun _ _ _ _ _ _ _ hr => Or.inl hr) _ m hwp⟩
  · refine ⟨cec_init_tables_body, hlk_tab, ?_⟩
    have hren : denote Val Cont (reifyFunc cec_init_tables_body) (pushTup xs []) [] =
        cec_init_tables_body Val Cont xs := by
      have hr := congrFun (congrFun (congrFun (Func.renorm_eq_self hwf_tab) Val) Cont) xs
      simpa [Func.renorm, denoteFunc] using hr
    rw [hren]
    exact wp_env_mono (fun _ _ _ _ _ _ _ hr => Or.inl ⟨hr.1, Or.inl hr.2⟩) _ m hTab

private theorem zs_safeParse_of_linked {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : zsCecLinkedOfMod f as bs xs m Q X) : zsSafeParseEnv f as bs xs m Q X :=
  Or.inl ⟨h.1, Or.inl h.2⟩

private theorem wp_next_u32_sep {cxPtr tailPtr : BitVec 64} {s0 : CecCtxState}
    {tailBs probBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (K : Tup Val [.bool, i32] → Expr Val Cont [.bool]) (k : Nat) (hk : k ≤ 16)
    (hm : (cecCtxMem cxPtr { s0 with pos_ptr := s0.prob_ptr + BitVec.ofNat 64 k } ⋆
      bytesMem tailPtr tailBs ⋆ bytesMem s0.prob_ptr probBs ⋆ R) m)
    (hpend : s0.prob_end.toNat = s0.prob_ptr.toNat + probBs.length)
    (hle : k ≤ probBs.length)
    (hFail : wp zsSafeParseEnv (fun _ _ => True) (fun _ _ _ _ => False) (K (false, 0#32, ())) m)
    (hOk : ∀ m', k + 4 ≤ probBs.length →
      (cecCtxMem cxPtr { s0 with pos_ptr := s0.prob_ptr + BitVec.ofNat 64 (k + 4) } ⋆
        bytesMem tailPtr tailBs ⋆ bytesMem s0.prob_ptr probBs ⋆ R) m' →
      wp zsSafeParseEnv (fun _ _ => True) (fun _ _ _ _ => False)
        (K (true, (rd32At probBs k).toBitVec, ())) m') :
    wp zsSafeParseEnv (fun _ _ => True) (fun _ _ _ _ => False)
      (Expr.call (rs := [.bool]) (as := [i64]) (bs := [.bool, i32])
        "cec_next_u32" (Arg.var cxPtr, ()) K) m := by
  have hm0 : (cecCtxMem cxPtr { s0 with pos_ptr := s0.prob_ptr + BitVec.ofNat 64 k } ⋆
      bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) [] ⋆
      bytesMem s0.prob_ptr probBs ⋆ (bytesMem tailPtr tailBs ⋆ R)) m := by
    have hnil : bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) [] = emp := by
      funext x; simp [bytesMem, array]
    rw [hnil, sep_emp]; fperm hm
  refine wp_next_u32_prob (fun xs m' Q' X' hs =>
      zs_safeParse_of_linked (zs_has_nextU32 xs m' Q' X' hs)) K k hk
    hm0 hpend hle (fun _ => hFail) (fun m' hk4 hm' => ?_)
  have hnil : bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) [] = emp := by
    funext x; simp [bytesMem, array]
  rw [hnil, sep_emp] at hm'
  exact hOk m' hk4 (by fperm hm')

/-- **Separated-Placement No-UB for `cec_parse_problem`:** holds on ANY placement (including `ρ_mid`
with disjoint `CecCtx` at `cxPtr` and `tail` at `tailPtr = s.work_base + 240#64`). -/
public theorem zs_cecParseProblem_no_ub_of_sep {cxPtr tailPtr : BitVec 64} {s : CecCtxState}
    {tailBs probBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hwb_add : s.work_base + 240#64 = tailPtr)
    (hwb8 : s.work_base.toNat % 8 = 0)
    (hwb_fit : s.work_base.toNat + 240 + tailBs.length = s.work_end.toNat)
    (hcx_fit : cxPtr.toNat + 240 < 2 ^ 64)
    (hstr0 : StreamReadable s.prob_ptr s.pos_ptr s.prob_end probBs)
    (hpos0 : s.pos_ptr = s.prob_ptr)
    (hk0 : s.kitten_ok = 0#32)
    (hm : (cecCtxMem cxPtr s ⋆ bytesMem tailPtr tailBs ⋆ bytesMem s.prob_ptr probBs ⋆ R) m)
    (fuel : Nat) :
    interpFn cecLinkedMod fuel
      ⟨"cec_parse_problem", [i64], [.bool], cec_parse_problem_body⟩ (cxPtr, ()) m ≠ .ub := by
  have hpend := hstr0.2.2
  have hm0 : (cecCtxMem cxPtr { s with pos_ptr := s.prob_ptr + BitVec.ofNat 64 0 } ⋆
      bytesMem tailPtr tailBs ⋆ bytesMem s.prob_ptr probBs ⋆ R) m := by
    rw [show s.prob_ptr + BitVec.ofNat 64 0 = s.pos_ptr by simp [hpos0]]; exact hm
  have hwp : Func.wp zsSafeParseEnv cec_parse_problem_body (cxPtr, ()) m
      (fun _ _ => True) (fun _ _ _ _ => False) := by
    apply wp_next_u32_sep _ 0 (by omega) hm0 hpend (Nat.zero_le _)
    · sym => fsteps; ftactic => trivial
    intro m1 h4 hm1
    sym =>
      fsteps_nogrp
      · ftactic => trivial
      · ftactic =>
          apply wp_next_u32_sep _ 4 (by omega) hm1 hpend h4
          · sym => fsteps; ftactic => trivial
          intro m2 h8 hm2
          sym =>
            fsteps_nogrp
            · ftactic => trivial
            · ftactic =>
                apply wp_next_u32_sep _ 8 (by omega) hm2 hpend h8
                · sym => fsteps; ftactic => trivial
                intro m3 h12 hm3
                sym =>
                  fsteps_nogrp
                  · ftactic => trivial
                  · ftactic =>
                      generalize hnPi_eq : (rd32At probBs 8).toBitVec = nPi
                      have hnPiLt : nPi.toNat < cecMaxNodesNat - 1 := by
                        have hnot : ¬ (67108864#32 - 1#32 : BitVec 32).toNat ≤ nPi.toNat := by
                          rw [← hnPi_eq]; assumption
                        unfold cecMaxNodesNat; wnf_omega
                      rw [show BitVec.ofNat 64 (8 + 4) = BitVec.ofNat 64 12 from rfl] at hm3
                      dsimp only [Prod.fst, Prod.snd]
                      apply wp_next_u32_sep _ 12 (by omega) hm3 hpend h12
                      · dsimp only [Prod.fst]; rw [wp_jnz]
                        exact ⟨fun h => (by cases h), fun _ => by rw [wp_ret]; trivial⟩
                      intro m4 h16 hm4
                      dsimp only [Prod.fst, Prod.snd]; rw [wp_jnz]
                      refine ⟨fun _ => ?_, fun h => (by cases h)⟩
                      rw [wp_let]
                      dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, Ty.hasFloat,
                        Bool.false_eq_true, ite_false]
                      rw [wp_let]
                      dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2, Ty.hasFloat,
                        Bool.false_eq_true, ite_false]
                      rw [wp_let]
                      dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits,
                        Ty.hasFloat, Bool.false_eq_true, ite_false]
                      rw [wp_jnz]; refine ⟨fun _ => by rw [wp_ret]; trivial, fun hlt => ?_⟩
                      generalize hnG_eq : (rd32At probBs 12).toBitVec = nGates
                      have horigMax : nPi.toNat + 1 + nGates.toNat < cecMaxNodesNat := by
                        rw [hnG_eq] at hlt
                        have hlt2 := of_decide_eq_false hlt
                        unfold cecMaxNodesNat at hnPiLt ⊢; wnf_omega
                      apply wp_next_u32_sep _ 16 (by decide) hm4 hpend h16
                      · dsimp only [Prod.fst]; rw [wp_jnz]
                        exact ⟨fun h => (by cases h), fun _ => by rw [wp_ret]; trivial⟩
                      intro m5 h20 hm5
                      dsimp only [Prod.fst, Prod.snd]; rw [wp_jnz]
                      refine ⟨fun _ => ?_, fun h => (by cases h)⟩
                      rw [wp_let]
                      dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits,
                        Ty.hasFloat, Bool.false_eq_true, ite_false]
                      rw [wp_jnz]; refine ⟨fun _ => by rw [wp_ret]; trivial, fun hnz => ?_⟩
                      rw [wp_let]
                      dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits,
                        Ty.hasFloat, Bool.false_eq_true, ite_false]
                      rw [wp_jnz]; refine ⟨fun _ => by rw [wp_ret]; trivial, fun hle => ?_⟩
                      generalize hnO_eq : (rd32At probBs 16).toBitVec = nOut
                      have houtBd : 1 ≤ nOut.toNat ∧ nOut.toNat ≤ cecMaxOutNat := by
                        rw [hnO_eq] at hnz hle
                        have hnz2 := of_decide_eq_false hnz
                        have hle2 := of_decide_eq_false hle
                        unfold cecMaxOutNat; wnf_omega
                      let origLen := nPi + 1#32 + nGates
                      let newCap := (origLen + 4#32 * nOut + 1#32) &&& 4294967294#32
                      let s5 : CecCtxState :=
                        { s with pos_ptr := s.prob_ptr + BitVec.ofNat 64 (16 + 4) }
                      let s5d : CecCtxState :=
                        { s5 with
                          n_pi := nPi, n_gates := nGates, orig_len := origLen, n_out := nOut }
                      let s6 : CecCtxState := { s5d with new_cap := newCap }
                      have hm5_nil : (cecCtxMem cxPtr s5 ⋆
                          bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) [] ⋆
                          bytesMem s.prob_ptr probBs ⋆ (bytesMem tailPtr tailBs ⋆ R)) m5 := by
                        have hnil : bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) [] = emp := by
                          funext x; simp [bytesMem, array]
                        rw [hnil, sep_emp]; fperm hm5
                      apply wp_parse_hdr_store4 nPi nGates nOut _ rfl hm5_nil
                      intro m5d hm5d
                      have hnil : bytesMem (cxPtr + BitVec.ofNat 64 cecCtxBytesNat) [] = emp := by
                        funext x; simp [bytesMem, array]
                      rw [hnil, sep_emp, cecCtxMem_eq_At] at hm5d
                      sym =>
                        fsteps
                        ftactic =>
                          rename_i m6 hm6
                          have hm6_ctx : (cecCtxMem cxPtr s6 ⋆ bytesMem tailPtr tailBs ⋆
                              (bytesMem s.prob_ptr probBs ⋆ R)) m6 := by
                            rw [cecCtxMem_eq_At, ← toCecCtx_set_new_cap s5d newCap]
                            dsimp only [s5d, s5]; fperm hm6
                          have horigSum : nPi.toNat + 1 + nGates.toNat = origLen.toNat := by
                            dsimp only [origLen]; unfold cecMaxNodesNat at horigMax; wnf_omega
                          have hncNat : (origLen + 4#32 * nOut + 1#32).toNat =
                              origLen.toNat + 4 * nOut.toNat + 1 := by
                            unfold cecMaxNodesNat cecMaxOutNat at *; wnf_omega
                          have hncAlign : ((origLen.toNat + 4 * nOut.toNat + 1) / 2) * 2 =
                              newCap.toNat := by
                            dsimp only [newCap]
                            rw [show (4294967294#32 : BitVec 32) =
                              0xFFFFFFFE#32 from rfl, bv32_align2_toNat, hncNat]
                          have hncBd : newCap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat := by
                            rw [← hncAlign]; unfold cecMaxNodesNat cecMaxOutNat at *; omega
                          obtain ⟨okL, s7, fL, m7, hrunL, hokL⟩ :=
                            zs_cecComputeLayout_sep_wp (s := s6) hwb_add hwb8 hwb_fit hcx_fit hk0
                              ⟨horigSum, by change origLen.toNat < cecMaxNodesNat; omega⟩
                              hncAlign hncBd houtBd hm6_ctx
                          have hlkL := zs_cecLinked_lookupFn_eq
                            (List.mem_append_right _ (zs_mem_cecCore_drv List.mem_cons_self)) rfl
                          have hsigL : ("cec_compute_layout", [i64], [.bool]) ∈ cecLinkedMod.sigs :=
                            List.mem_append_left _ (List.mem_map_of_mem
                              (List.mem_append_right _ (zs_mem_cecCore_drv List.mem_cons_self)))
                          apply wp_call_of_spec
                          refine Or.inl ⟨hsigL, Or.inr
                            ⟨cec_compute_layout_body, fL, .ok (okL, ()) m7, hlkL, hrunL,
                             (fun h => by cases h), ?_⟩⟩
                          dsimp only [InterpOk, Prod.fst]
                          cases okL with
                          | false =>
                            rw [wp_jnz]
                            exact ⟨fun h => (by cases h), fun _ => by rw [wp_ret]; trivial⟩
                          | true =>
                            rw [wp_jnz]; refine ⟨fun _ => ?_, fun h => (by cases h)⟩
                            obtain ⟨hs7Eq, _, _, _, _, b7, hlay7, hm7⟩ := hokL rfl
                            have hpi7 : s7.n_pi = nPi := by rw [hs7Eq]
                            have hng7 : s7.n_gates = nGates := by rw [hs7Eq]
                            have hol7 : s7.orig_len = origLen := by rw [hs7Eq]
                            have hno7 : s7.n_out = nOut := by rw [hs7Eq]
                            have hnc7 : s7.new_cap = newCap := by rw [hs7Eq]
                            have hL7 := hlay7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                            let Rtab := array64 s7.orig_aig b7.origW ⋆
                              bytesMem (s7.subst +
                                BitVec.ofNat 64 (4 * s7.orig_len.toNat)) b7.subPad ⋆
                              array64 s7.out_pairs b7.outW ⋆
                                array (t := i32) s7.local_to_node b7.l2n ⋆
                              array (t := i32) s7.cone_buf b7.cone ⋆
                                array (t := i32) s7.lits_buf b7.lits ⋆
                              bytesMem s7.dimacs_buf b7.dimBs ⋆
                              cecSubWorkMem s7.sub_work (s7.work_end.toNat - s7.sub_work.toNat)
                                (s7.kitten_ok != 0#32) s7.kissat_hdr s7.kitten_max_v.toNat ⋆
                              bytesMem s.prob_ptr probBs ⋆ R
                            apply wp_call_of_spec
                            refine Or.inr ⟨rfl, rfl, rfl,
                              cec_init_tables_sep_wp zsCecLinkedOfMod (s := s7) (R := Rtab)
                                (by rw [hpi7, hol7]; omega) (by rw [hol7, hnc7]; omega)
                                (by rw [hnc7]; exact hncBd) hL7.2.2.1 hL7.2.2.2.1 hL7.2.2.2.2.2.1
                                (by dsimp only [Rtab]; fperm hm7) ?_⟩
                            intro s8 sub8 ht8 n2l8 m8 hs8Eq hm8
                            have hprob8 : s8.prob_ptr = s.prob_ptr := by rw [hs8Eq, hs7Eq]
                            have hpos8 : s8.pos_ptr = s.prob_ptr + 20#64 := by rw [hs8Eq, hs7Eq]
                            have hpend8 : s8.prob_end = s.prob_end := by rw [hs8Eq, hs7Eq]
                            have hstr8 : StreamReadable s8.prob_ptr s8.pos_ptr s8.prob_end probBs :=
                                by
                              have hp20 : (s.prob_ptr + 20#64).toNat = s.prob_ptr.toNat + 20 := by
                                rw [BitVec.toNat_add, show (20#64 : BitVec 64).toNat = 20 from rfl,
                                  Nat.mod_eq_of_lt (by have := s.prob_end.isLt; omega)]
                              rw [hprob8, hpos8, hpend8]; exact ⟨by omega, by omega, hpend⟩
                            let Rgates := array64 s7.new_aig b7.newW ⋆
                                array (t := i32) s7.subst sub8 ⋆
                              array (t := i32) s7.ht ht8 ⋆ array (t := i32) s7.node_to_local n2l8 ⋆
                              bytesMem (s7.subst +
                                BitVec.ofNat 64 (4 * s7.orig_len.toNat)) b7.subPad ⋆
                              array64 s7.out_pairs b7.outW ⋆
                                array (t := i32) s7.local_to_node b7.l2n ⋆
                              array (t := i32) s7.cone_buf b7.cone ⋆
                                array (t := i32) s7.lits_buf b7.lits ⋆
                              bytesMem s7.dimacs_buf b7.dimBs ⋆
                              cecSubWorkMem s7.sub_work (s7.work_end.toNat - s7.sub_work.toNat)
                                (s7.kitten_ok != 0#32) s7.kissat_hdr s7.kitten_max_v.toNat ⋆ R
                            apply wp_call_of_spec
                            refine zs_safeParse_of_linked (zs_has_parseGates _ _ _ _
                              ⟨s8, b7.origW, probBs, Rgates, hstr8, by rw [hs8Eq]; exact hL7.1,
                                by rw [hs8Eq, hpi7, hng7, hol7]; exact horigSum,
                                by rw [hs8Eq, hol7]; omega,
                                by dsimp only [Rtab, Rgates] at hm8 ⊢; rw [hprob8,
                                  show s8.orig_aig = s7.orig_aig by rw [hs8Eq]]; fperm hm8, ?_⟩)
                            intro okG s9 origW9 m9 _ hs9Eq hm9 hokG
                            cases okG with
                            | false =>
                              rw [wp_jnz]
                              exact ⟨fun h => (by cases h), fun _ => by rw [wp_ret]; trivial⟩
                            | true =>
                              rw [wp_jnz]; refine ⟨fun _ => ?_, fun h => (by cases h)⟩
                              have hstr9 := (hokG rfl).1
                              let Routs := array64 s8.orig_aig origW9 ⋆ array64 s7.new_aig b7.newW ⋆
                                array (t := i32) s7.subst sub8 ⋆ array (t := i32) s7.ht ht8 ⋆
                                array (t := i32) s7.node_to_local n2l8 ⋆
                                bytesMem (s7.subst +
                                  BitVec.ofNat 64 (4 * s7.orig_len.toNat)) b7.subPad ⋆
                                array (t := i32) s7.local_to_node b7.l2n ⋆
                                array (t := i32) s7.cone_buf b7.cone ⋆
                                  array (t := i32) s7.lits_buf b7.lits ⋆
                                bytesMem s7.dimacs_buf b7.dimBs ⋆
                                cecSubWorkMem s7.sub_work (s7.work_end.toNat - s7.sub_work.toNat)
                                  (s7.kitten_ok != 0#32) s7.kissat_hdr s7.kitten_max_v.toNat ⋆ R
                              apply wp_call_of_spec
                              refine zs_safeParse_of_linked (zs_has_parseOuts _ _ _ _
                                ⟨s9, b7.outW, probBs, Routs, hstr9,
                                  by rw [← hs9Eq, hs8Eq]; exact hL7.2.2.2.2.1,
                                  by rw [← hs9Eq, hs8Eq, hno7]; exact houtBd.1,
                                  by rw [← hs9Eq, hs8Eq, hno7]; exact houtBd.2,
                                  by dsimp only [Rgates, Routs] at hm9 ⊢
                                     rw [show s9.out_pairs = s7.out_pairs by rw [← hs9Eq, hs8Eq],
                                         show s9.prob_ptr = s8.prob_ptr by rw [← hs9Eq]]; fperm hm9,
                                  fun _ _ _ _ _ _ _ _ => by dsimp only; rw [wp_ret]; trivial⟩)
  have hwf : cec_parse_problem_body.Wf :=
    LeanQbe.T.Examples.Cec.Src.Driver.fns_wf _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
  intro hub
  have hok := interpFn_sound cecLinkedMod zsSafeParseEnv zs_safeParseEnv_sound
    ⟨"cec_parse_problem", [i64], [.bool], cec_parse_problem_body⟩ (cxPtr, ()) m
    (fun _ _ => True) (fun _ _ _ _ => False) hwf hwp fuel
  rw [hub] at hok; exact hok

#assert_std3 zsTFlatCallsIn
#assert_std3 zsTBlocksCallsIn
#assert_std3 zs_cecLinkedMod_opsDet
#assert_std3 zs_cecPlanLinkedMod_opsDet
#assert_std3 zs_cecPlanLinked_moduleOk_orRun
#assert_std3 zs_cecPlanLinked_of_cecLinked
#assert_std3 zs_cecLinked_of_cecPlanLinked
#assert_std3 zsCecLinkedOfMod
#assert_std3 zs_cecLinked_lookupFn_eq
#assert_std3 zs_cecLinked_row
#assert_std3 zs_mem_cecCore_hdr
#assert_std3 zs_mem_cecCore_strash
#assert_std3 zs_mem_cecCore_cone
#assert_std3 zs_mem_cecCore_sim
#assert_std3 zs_mem_cecCore_drv
#assert_std3 zs_has_nextU32
#assert_std3 zs_has_hintU32
#assert_std3 zs_has_readCone
#assert_std3 zs_has_strashStep
#assert_std3 zs_has_coneRefute
#assert_std3 zs_has_checkEquivSat
#assert_std3 zs_has_foldMiterXor
#assert_std3 zs_has_checkEquivSim
#assert_std3 zs_has_parseGates
#assert_std3 zs_has_parseOuts
#assert_std3 zs_has_checkCexPi
#assert_std3 zsCtxArgKind
#assert_std3 zsCtxArgIsScal
#assert_std3 zsCtxArgsAllScal
#assert_std3 zsCtxOpCodeKind
#assert_std3 zsCtxOpKind
#assert_std3 zsCtxOnlyFlat
#assert_std3 zsCtxOnlyBlocks
#assert_std3 zs_cecParseProblem_no_ub_of_sep

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecPlan
