module

public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.ExpandSound
public import LeanQbe.T.LeanLCNF.Sem.LowerSound3
public import LeanQbe.T.LeanLCNF.Sem.LowerSound3Cases
import LeanQbe.T.LeanLCNF.Sem.LowerSound1b
import LeanQbe.T.LeanLCNF.Sem.LowerSound1c
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.Bytes

/-!
# End-to-End FBIP Lowering Soundness (`Passes.ResetReuse.LowerFbipSound`)

Bridges Tier-H `HWpFbip` (produced by `expandResetReuse_hwpFbip_sound` and by
`perceus_sound` / `perceus_sound_idx` via `HWp_to_HWpFbip_of_noTagDel`) directly to
`LeanLCNF.LExprSem` (`LExpr.wp` and `Func.wp`):

1. **FBIP First-Order Fragment (`LcVal.inFbip`, `LcCode.inFbip`, `LcDecl.inFbip`,
   `LcModule.inFbipFragment`)**: extends `inFirstOrder` with `.isShared`, `.oset`, `.uset`,
   `.sset`, `.setTag`, and `.del`.
2. **Body Simulation (`lowerCode_fbip_sound`)**: proves `HWpFbip` → `LExpr.wp` across all
   Phase-1 constructs (via `lowerVal_sound_core` and `lowerCases_sound_generic`) plus all six
   FBIP heap/RC constructs (`.isShared`, `.oset`, `.uset`, `.sset`, `.setTag`, `.del`).
3. **Pass Composition (`lowerCode_fbip_sound`, `expandResetReuse_lowerCode_sound`)**.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T.LeanLCNF.Sem

/-- FBIP first-order fragment check for a single `LcVal` bound at type `ty`:
extends `LcVal.inFirstOrder` with `LcVal.isShared` at return type `.uint8`. -/
@[expose] def LcVal.inFbip (decls : List LcDecl) (ty : LcTy) : LcVal → Bool
  | .isShared _ => ty == .uint8
  | v => v.inFirstOrder decls ty

mutual
/-- FBIP first-order fragment check for impure `LcCode`: extends `LcCode.inFirstOrder` with
`.oset`, `.uset`, `.sset`, `.setTag`, and `.del`. -/
@[expose] def LcCode.inFbip (decls : List LcDecl)
    (jps : List (Nat × List LcTy)) : LcCode → Bool
  | .let_ _ ty v k => v.inFbip decls ty && k.inFbip decls jps
  | .jp j ps body k =>
    let jps' := (j, ps.map (·.ty)) :: jps
    body.inFbip decls jps' && k.inFbip decls jps'
  | .jmp j as =>
    match jps.lookup j with
    | some ts => argsOkForTys as ts
    | none => false
  | .cases _ alts => LcAlts.inFbip decls jps alts
  | .ret _ | .unreach => true
  | .inc _ _ _ k | .dec _ _ _ k => k.inFbip decls jps
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .del _ k => k.inFbip decls jps

/-- FBIP first-order fragment check for `cases` alternatives (all constructor tags `< 256`). -/
@[expose] def LcAlts.inFbip (decls : List LcDecl)
    (jps : List (Nat × List LcTy)) : List (LcPat × LcCode) → Bool
  | [] => true
  | (p, b) :: rest =>
    let patOk := match p with | .ctor ci _ => decide (ci < 256) | .dflt => true
    patOk && b.inFbip decls jps && LcAlts.inFbip decls jps rest
end

/-- FBIP first-order fragment check for one declaration in `decls`. -/
@[expose] def LcDecl.inFbip (decls : List LcDecl) (d : LcDecl) : Bool :=
  !isPrimName d.name &&
  !(d.params.isEmpty && !d.retTy.isScalar) &&
  decide (d.params.length ≤ regArgs + rtExtraSlots) &&
  d.body.inFbip decls []

/-- Whole-module FBIP first-order fragment predicate. -/
@[expose] def LcModule.inFbipFragment (m : LcModule) : Bool :=
  symsNodup (m.decls.map (·.name)) &&
  symsNodup (m.decls.map fun d => mangleLc d.name) &&
  m.decls.all (LcDecl.inFbip m.decls)

end LeanQbe.T.LeanLCNF

namespace LeanQbe.T.LeanLCNF.Passes.ResetReuse

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open LeanQbe.T.LeanLCNF.Sem
open Std.ExtHashMap

/-! ## 1. `LMMono`, Fragment Helpers, and `cases` Bridges -/

private theorem inFbipFragment_noConst {m : LcModule} (hfrag : m.inFbipFragment = true) :
    ∀ d ∈ m.decls, !(d.params.isEmpty && !d.retTy.isScalar) = true := by
  simp only [LcModule.inFbipFragment, Bool.and_eq_true, List.all_eq_true] at hfrag
  intro d hd
  have hdi := hfrag.2 d hd
  simp only [LcDecl.inFbip, Bool.and_eq_true] at hdi
  exact hdi.1.1.2

private theorem inFbipFragment_ndNames {m : LcModule} (hfrag : m.inFbipFragment = true) :
    symsNodup (m.decls.map (·.name)) = true := by
  simp only [LcModule.inFbipFragment, Bool.and_eq_true] at hfrag
  exact hfrag.1.1

theorem firstOrderLEnv_ok_of_fbip {m : LcModule} (hfrag : m.inFbipFragment = true) :
    LEnvOk m (firstOrderLEnv m) := by
  have hnd := nodup_of_symsNodup (inFbipFragment_ndNames hfrag)
  intro f d
  dsimp only [firstOrderLEnv]
  have haux :
      ∀ (ds : List LcDecl) (acc : List (String × LcDecl)),
        (ds.map (·.name)).Nodup →
        (∀ d' ∈ ds, ∀ p ∈ acc, d'.name ≠ p.1) →
        (∀ g d', acc.lookup g = some d' ↔ (g, d') ∈ acc) →
        ((ds.foldl (fun s x => (x.name, x) :: s) acc).lookup f = some d ↔
          (d ∈ ds ∧ d.name = f) ∨ (f, d) ∈ acc) := by
    intro ds
    induction ds with
    | nil => intro acc _ _ hacc; simp [hacc]
    | cons x xs ih =>
      intro acc hnd0 hdisj hacc
      rcases List.nodup_cons.mp hnd0 with ⟨hxnot, hxsnd⟩
      have hdisj' : ∀ d' ∈ xs, ∀ p ∈ (x.name, x) :: acc, d'.name ≠ p.1 := by
        intro d' hd' p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · intro heq; exact hxnot (List.mem_map.mpr ⟨d', hd', heq⟩)
        · exact hdisj d' (List.mem_cons_of_mem _ hd') p hp'
      have hacc' : ∀ g d',
          ((x.name, x) :: acc).lookup g = some d' ↔ (g, d') ∈ (x.name, x) :: acc := by
        intro g d'
        dsimp only [List.lookup]
        cases hg : (g == x.name) with
        | true =>
          have heq : g = x.name := eq_of_beq hg
          subst heq
          simp only [Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and]
          exact ⟨fun h => Or.inl h.symm, fun h => by
            rcases h with rfl | hmem
            · rfl
            · exact absurd rfl (hdisj x List.mem_cons_self (x.name, d') hmem)⟩
        | false =>
          have hne : g ≠ x.name := fun he => by subst he; simp at hg
          simp only [hacc g d', List.mem_cons, Prod.mk.injEq, hne, false_and, false_or]
      have hrec := ih ((x.name, x) :: acc) hxsnd hdisj' hacc'
      simp only [List.foldl_cons, hrec, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (⟨hmem, rfl⟩ | ⟨rfl, rfl⟩ | hmem)
        · exact Or.inl ⟨Or.inr hmem, rfl⟩
        · exact Or.inl ⟨Or.inl rfl, rfl⟩
        · exact Or.inr hmem
      · rintro (⟨rfl | hmem, rfl⟩ | hmem)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl ⟨hmem, rfl⟩
        · exact Or.inr (Or.inr hmem)
  simpa using haux m.decls [] hnd (fun _ _ _ hp => by cases hp)
    (fun _ _ => by simp [List.lookup])

private theorem lowerVal_mono_of_fbip {m : LcModule} {env : LEnv}
    (hfrag : m.inFbipFragment = true) (henv : LEnvOk m env)
    (c : LCtx) (ty : LcTy) (v : LcVal) (hval : v.inFbip m.decls ty = true)
    {k : LArg → LM LExpr} (hk : ∀ r, LMMono (k r)) :
    LMMono (lowerVal env c ty v k) := by
  by_cases his : ∃ x, v = .isShared x
  · rcases his with ⟨x, rfl⟩
    dsimp only [lowerVal]
    exact bind_mono (var_mono c x) (fun _ =>
      loadAt_mono (fun _ => cmpOp_mono (fun _ => boolToU8_mono hk)))
  · have hfo : v.inFirstOrder m.decls ty = true := by
      cases v <;> first | exact hval | (exfalso; exact his ⟨_, rfl⟩)
    exact lowerVal_mono_core (inFbipFragment_noConst hfrag) henv c ty v hfo hk

private theorem inFbip_of_mem_alts {decls : List LcDecl} {jps : List (Nat × List LcTy)} :
    ∀ {alts : List (LcPat × LcCode)},
      LcAlts.inFbip decls jps alts = true →
      ∀ p ∈ alts, (∀ ci nm, p.1 = .ctor ci nm → ci < 256) ∧ p.2.inFbip decls jps = true
  | [], _, _, hp => by cases hp
  | (pat, b) :: rest, h, p, hp => by
    simp only [LcAlts.inFbip, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp'
    · refine ⟨fun ci nm hpat => ?_, h.1.2⟩
      subst hpat; exact decide_eq_true_eq.mp h.1.1
    · exact inFbip_of_mem_alts h.2 p hp'

private theorem lowerAlts_eq_map_fbip (env : LEnv) (c : LCtx) :
    ∀ (alts : List (LcPat × LcCode)),
      lowerAlts env c alts = alts.map fun p => (p.1, lowerCode env c p.2)
  | [] => rfl
  | (pat, b) :: rest => by
    rw [lowerAlts.eq_2, List.map_cons, lowerAlts_eq_map_fbip env c rest]

private theorem sizeOf_snd_lt_of_mem_alts {x : Nat} :
    ∀ {alts : List (LcPat × LcCode)} {p : LcPat × LcCode},
      p ∈ alts → sizeOf p.2 < sizeOf (LcCode.cases x alts)
  | [], _, hp => by cases hp
  | (pat, b) :: rest, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp only [LcCode.cases.sizeOf_spec, List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega
    · have ih := sizeOf_snd_lt_of_mem_alts (x := x) hp'
      simp only [LcCode.cases.sizeOf_spec, List.cons.sizeOf_spec] at ih ⊢; omega

theorem lowerCode_mono_of_fbip {m : LcModule} {env : LEnv}
    (hfrag : m.inFbipFragment = true) (henv : LEnvOk m env) :
    ∀ (code : LcCode) (c : LCtx),
      code.inFbip m.decls (c.jps.map fun p => (p.1, p.2.2)) = true →
      LMMono (lowerCode env c code)
  | .let_ x ty v k, c, hc => by
    rw [lowerCode.eq_1]
    rw [LcCode.inFbip.eq_1, Bool.and_eq_true] at hc
    cases hst : selfTailJump? c (.let_ x ty v k) with
    | some jump =>
      dsimp only [selfTailJump?] at hst
      cases hcl : c.loop? with
      | none => simp [hcl] at hst
      | some lbl =>
        simp only [hcl] at hst
        cases hv : v with
        | fap f as =>
          subst hv; simp only at hst
          split at hst
          · injection hst with hj; subst hj
            exact bind_mono (mapM_mono _ (fun p _ => argAt_mono c p.1 p.2))
              (fun _ => pure_mono _)
          · cases hst
        | _ => simp [hv] at hst
    | none =>
      exact lowerVal_mono_of_fbip hfrag henv c ty v hc.1
        (fun r => lowerCode_mono_of_fbip hfrag henv k (c.bind x r ty) hc.2)
  | .jp j ps body k, c, hc => by
    rw [lowerCode.eq_2]
    rw [LcCode.inFbip.eq_2, Bool.and_eq_true] at hc
    refine bind_mono fresh_mono (fun lbl => ?_)
    refine bind_mono (mapM_mono ps (fun p _ => freshVar_mono p.ty.toTTy)) (fun pvs => ?_)
    let c' : LCtx := { c with jps := (j, lbl, ps.map (·.ty)) :: c.jps }
    have hcBody : body.inFbip m.decls
        ((c'.bindAll ps (pvs.map vArg)).jps.map fun p => (p.1, p.2.2)) = true := by
      have hJps : ∀ (c0 : LCtx) (pairs : List (LcParam × LArg)),
          (pairs.foldl (fun cc x => cc.bind x.1.id x.2 x.1.ty) c0).jps = c0.jps := by
        intro c0 pairs
        induction pairs generalizing c0 with
        | nil => rfl
        | cons _ rest ih => exact ih _
      rw [show (c'.bindAll ps (pvs.map vArg)).jps = c'.jps from hJps c' _]; exact hc.1
    refine bind_mono (lowerCode_mono_of_fbip hfrag henv body _ hcBody) (fun _ => ?_)
    exact bind_mono (lowerCode_mono_of_fbip hfrag henv k c' hc.2) (fun _ => pure_mono _)
  | .jmp j as, c, _ => by
    rw [lowerCode.eq_3]
    cases List.lookup j c.jps with
    | none => exact lfail_mono
    | some p =>
      rcases p with ⟨_, ts⟩
      dsimp only
      split
      · exact lfail_mono
      · exact bind_mono (mapM_mono _ (fun q _ => argAt_mono c q.1 q.2)) (fun _ => pure_mono _)
  | .cases x alts, c, hc => by
    rw [lowerCode.eq_4]
    rw [LcCode.inFbip.eq_4] at hc
    rw [lowerAlts_eq_map_fbip]
    refine lowerCases_mono c x _ (fun p hp => ?_)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hlt : sizeOf q.2 < sizeOf (LcCode.cases x alts) := sizeOf_snd_lt_of_mem_alts hq
    exact lowerCode_mono_of_fbip hfrag henv q.2 c (inFbip_of_mem_alts hc q hq).2
  | .ret a, c, _ => by
    rw [lowerCode.eq_5]
    exact bind_mono (argAt_mono c a c.retTy) (fun _ => pure_mono _)
  | .unreach, _, _ => by
    rw [lowerCode.eq_6]; exact pure_mono _
  | .oset x _ y k, c, hc => by
    rw [lowerCode.eq_7]
    exact bind_mono (var_mono c x) (fun _ =>
      bind_mono (argAt_mono c y .tobject) (fun _ =>
        storeAt_mono (lowerCode_mono_of_fbip hfrag henv k c hc)))
  | .uset x _ y k, c, hc => by
    rw [lowerCode.eq_8]
    exact bind_mono (var_mono c y) (fun _ =>
      bind_mono (var_mono c x) (fun _ =>
        storeAt_mono (lowerCode_mono_of_fbip hfrag henv k c hc)))
  | .sset x _ _ y ty k, c, hc => by
    rw [lowerCode.eq_9]
    exact bind_mono (argAt_mono c (.var y) ty) (fun _ =>
      bind_mono (var_mono c x) (fun _ =>
        storeAt_mono (lowerCode_mono_of_fbip hfrag henv k c hc)))
  | .setTag x _ k, c, hc => by
    rw [lowerCode.eq_10]
    exact bind_mono (var_mono c x) (fun _ =>
      storeAt_mono (lowerCode_mono_of_fbip hfrag henv k c hc))
  | .inc x cnt chk k, c, hc => by
    rw [lowerCode.eq_11]
    exact bind_mono (var_mono c x) (fun _ =>
      emitInc_mono (lowerCode_mono_of_fbip hfrag henv k c hc))
  | .dec x cnt chk k, c, hc => by
    rw [lowerCode.eq_12]
    exact bind_mono (var_mono c x) (fun _ =>
      emitDec_mono (lowerCode_mono_of_fbip hfrag henv k c hc) cnt)
  | .del x k, c, hc => by
    rw [lowerCode.eq_13]
    exact bind_mono (var_mono c x) (fun _ =>
      call0_mono (lowerCode_mono_of_fbip hfrag henv k c hc))
termination_by code => sizeOf code
decreasing_by
  all_goals first
    | (simp only [LcCode.let_.sizeOf_spec]; omega)
    | (simp only [LcCode.jp.sizeOf_spec]; omega)
    | (simp only [LcCode.oset.sizeOf_spec]; omega)
    | (simp only [LcCode.uset.sizeOf_spec]; omega)
    | (simp only [LcCode.sset.sizeOf_spec]; omega)
    | (simp only [LcCode.setTag.sizeOf_spec]; omega)
    | (simp only [LcCode.inc.sizeOf_spec]; omega)
    | (simp only [LcCode.dec.sizeOf_spec]; omega)
    | (simp only [LcCode.del.sizeOf_spec]; omega)
    | exact hlt

private theorem altsPred_mono_local {tag : Nat} {B : LcCode → Prop} {d₁ d₂ : Prop}
    (hd : d₁ → d₂) :
    ∀ (alts : List (LcPat × LcCode)), altsPred tag B alts d₁ → altsPred tag B alts d₂
  | [], h => hd h
  | (.ctor ci _, _) :: rest, h => by
    dsimp only [altsPred] at h ⊢
    by_cases hci : ci = tag
    · simp only [hci, ↓reduceIte] at h ⊢; exact h
    · simp only [hci, ↓reduceIte] at h ⊢; exact altsPred_mono_local hd rest h
  | (.dflt, _) :: rest, h => altsPred_mono_local hd rest h

private theorem hwpFbipDfltAlts_iff_dfltPred {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {J : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost} {σ : HState} :
    ∀ (alts : List (LcPat × LcCode)),
      HWpFbipDfltAlts Δ rt retTy J ρ Q X alts σ ↔
        dfltPred (fun b => HWpFbip Δ rt retTy J ρ Q X b σ) alts
  | [] => by rw [HWpFbipDfltAlts.eq_1]; rfl
  | (.dflt, _) :: _ => by rw [HWpFbipDfltAlts.eq_2]; rfl
  | (.ctor _ _, _) :: rest => by
    rw [HWpFbipDfltAlts.eq_3]; exact hwpFbipDfltAlts_iff_dfltPred rest

private theorem hwpFbipCtorAlts_iff_altsPred {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {J : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost} {tag : Nat} {kD : HState → Prop}
    {σ : HState} :
    ∀ (alts : List (LcPat × LcCode)),
      HWpFbipCtorAlts Δ rt retTy J ρ Q X tag alts kD σ ↔
        altsPred tag (fun b => HWpFbip Δ rt retTy J ρ Q X b σ) alts (kD σ)
  | [] => by rw [HWpFbipCtorAlts.eq_1]; rfl
  | (.ctor ci _, _) :: rest => by
    rw [HWpFbipCtorAlts.eq_2]; dsimp only [altsPred]
    by_cases hci : ci = tag
    · simp [hci]
    · simp only [hci, ↓reduceIte]; exact hwpFbipCtorAlts_iff_altsPred rest
  | (.dflt, _) :: rest => by
    rw [HWpFbipCtorAlts.eq_3]; exact hwpFbipCtorAlts_iff_altsPred rest

/-! ## 2. Separation-Logic Store & FreeLemmas for FBIP Object Mutation -/

private theorem tag_ne_special_fbip {t : Nat} (ht : t ≤ 244) :
    t ≠ closureTag ∧ t ≠ arrayTag ∧ t ≠ sarrayTag ∧ t ≠ stringTag ∧ t ≠ mpzTag := by
  unfold closureTag arrayTag sarrayTag stringTag mpzTag; omega

private theorem lcnfObjMem_ctor_eq (o : LcnfObj) (htag : o.tag ≤ 244) :
    lcnfObjMem o =
      (cell64 o.addr o.header ⋆ array64 (o.addr + 8#64) o.fields ⋆
        bytes (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)) o.scalarData ⋆
        region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
          (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tag_ne_special_fbip htag
  simp only [lcnfObjMem, h1, h2, h3, h4, h5, ↓reduceIte]

private theorem lcnfObjMem_store_field {o : LcnfObj} {i : Nat} (yv : BitVec 64)
    {F : Mem 64 → Prop} {m : Mem 64}
    (htag : o.tag ≤ 244) (hi : i < o.fields.length) (hm : (lcnfObjMem o ⋆ F) m) :
    storeOk m i64 (o.addr + BitVec.ofNat 64 (8 + 8 * i)) ∧
      (lcnfObjMem { o with fields := o.fields.set i yv } ⋆ F)
        (storeMem m i64 (o.addr + BitVec.ofNat 64 (8 + 8 * i)) yv) := by
  let tail : Mem 64 → Prop :=
    cell64 o.addr o.header ⋆
      bytes (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)) o.scalarData ⋆
      region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
        (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length)) ⋆ F
  have hmArr : (array64 (o.addr + 8#64) o.fields ⋆ tail) m := by
    rw [lcnfObjMem_ctor_eq o htag] at hm
    exact sep_cast hm (by dsimp only [tail]; ac_rfl)
  obtain ⟨hok, hm'⟩ := store_array64 yv hi hmArr
  have hptr : o.addr + 8#64 + BitVec.ofNat 64 (8 * i) =
      o.addr + BitVec.ofNat 64 (8 + 8 * i) := ptr_add_nat_p o.addr 8 (8 * i)
  rw [hptr] at hok hm'
  refine ⟨hok, ?_⟩
  let o' : LcnfObj := { o with fields := o.fields.set i yv }
  have htag' : o'.tag ≤ 244 := htag
  rw [lcnfObjMem_ctor_eq o' htag']
  have hhdr : o'.header = o.header := rfl
  have hlen : o'.fields.length = o.fields.length := List.length_set
  dsimp only [o'] at hhdr hlen ⊢
  rw [hhdr, hlen]
  exact sep_cast hm' (by dsimp only [tail]; ac_rfl)

private theorem toBytes_readNatLE_fbip :
    ∀ (k : Nat) (bs : List UInt8) (off : Nat),
      off + k ≤ bs.length →
      Int.toBytes k (readNatLE bs off k : Int) = (bs.drop off).take k
  | 0, _, _, _ => by rw [readNatLE.eq_1, Int.toBytes.eq_1]; rfl
  | k + 1, bs, off, hk => by
    have hlt : off < bs.length := by omega
    have hget : bs.getD off 0 = bs[off] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [readNatLE.eq_2, hget, Int.toBytes.eq_2]
    have hb : (bs[off]'hlt).toNat < 256 := (bs[off]'hlt).toNat_lt
    have htake :
        ((((bs[off]'hlt).toNat + 256 * readNatLE bs (off + 1) k : Nat) : Int).take
          8).toNat.toUInt8 = bs[off]'hlt := by
      simp only [Int.take, show (2 ^ 8 : Int) = 256 by decide]
      have hm :
          (((bs[off]'hlt).toNat + 256 * readNatLE bs (off + 1) k : Nat) : Int) % 256 =
            ((bs[off]'hlt).toNat : Int) := by omega
      rw [hm, Int.toNat_natCast]; exact UInt8.ofNat_toNat
    have hdiv :
        (((bs[off]'hlt).toNat + 256 * readNatLE bs (off + 1) k : Nat) : Int) / 256 =
          (readNatLE bs (off + 1) k : Int) := by omega
    rw [htake, hdiv, toBytes_readNatLE_fbip k bs (off + 1) (by omega),
      List.drop_eq_getElem_cons hlt, List.take_succ_cons]

private theorem list_split_three {α : Type} (bs : List α) (off k : Nat) :
    bs = bs.take off ++ ((bs.drop off).take k ++ bs.drop (off + k)) := by
  have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
  have h2 : bs.drop off = (bs.drop off).take k ++ (bs.drop off).drop k :=
    (List.take_append_drop k (bs.drop off)).symm
  rw [List.drop_drop] at h2
  exact h1.trans (congrArg (bs.take off ++ ·) h2)

private theorem lcnfObjMem_store_scalar {o : LcnfObj} {bOff w : Nat} (vv : BitVec w)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : o.Wf) (htag : o.tag ≤ 244)
    (hw8 : w = 8 * (Ty.bits w).bytes)
    (hoff : bOff + (Ty.bits w).bytes ≤ o.scalarData.length)
    (hm : (lcnfObjMem o ⋆ F) m) :
    let nbytes := (Ty.bits w).bytes
    let addr := o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + bOff)
    let scal' := writeBytesAt o.scalarData bOff (writeNatLE vv.toNat nbytes)
    storeOk m (.bits w) addr ∧
      (lcnfObjMem { o with scalarData := scal' } ⋆ F) (storeMem m (.bits w) addr vv) := by
  dsimp only
  let nbytes := (Ty.bits w).bytes
  obtain ⟨h1, h2, h3, h4, h5⟩ := tag_ne_special_fbip htag
  have hspec := hwf.2.2.2.2.2.2.2.2.2
  simp only [h1, h2, h3, h4, h5, ↓reduceIte] at hspec
  have hlen64 : o.scalarData.length ≤ 2 ^ 64 := by have := hwf.2.2.2.1; omega
  let base := o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)
  let pre := o.scalarData.take bOff
  let mid := (o.scalarData.drop bOff).take nbytes
  let suf := o.scalarData.drop (bOff + nbytes)
  have hpreLen : pre.length = bOff := by simp [pre]; omega
  have hmidLen : mid.length = nbytes := by simp [mid]; omega
  have hsufLen : suf.length = o.scalarData.length - (bOff + nbytes) := by simp [suf]
  have hsplit1 :
      bytes base o.scalarData =
        (Eq (pre.At base) ⋆ Eq (mid.At (base + BitVec.ofNat 64 bOff)) ⋆
          Eq (suf.At (base + BitVec.ofNat 64 bOff + BitVec.ofNat 64 nbytes))) := by
    rw [bytes.eq_1, list_split_three o.scalarData bOff nbytes]
    change Eq ((pre ++ (mid ++ suf)).At base) = _
    rw [Mem.At_append_sep pre (mid ++ suf) base
        (by rw [List.length_append, hpreLen, hmidLen, hsufLen]; omega),
      hpreLen,
      Mem.At_append_sep mid suf (base + BitVec.ofNat 64 bOff)
        (by rw [hmidLen, hsufLen]; omega),
      hmidLen, sep_assoc]
  have hmidEq : mid = Int.toBytes nbytes (readNatLE o.scalarData bOff nbytes : Int) :=
    (toBytes_readNatLE_fbip nbytes o.scalarData bOff hoff).symm
  let rest : Mem 64 → Prop :=
    cell64 o.addr o.header ⋆ array64 (o.addr + 8#64) o.fields ⋆
      Eq (pre.At base) ⋆
      Eq (suf.At (base + BitVec.ofNat 64 bOff + BitVec.ofNat 64 nbytes)) ⋆
      region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
        (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length)) ⋆ F
  have hmMid :
      (Eq ((Int.toBytes nbytes (readNatLE o.scalarData bOff nbytes : Int)).At
          (base + BitVec.ofNat 64 bOff)) ⋆ rest) m := by
    rw [lcnfObjMem_ctor_eq o htag] at hm
    change (_ ⋆ _ ⋆ bytes base o.scalarData ⋆ _ ⋆ _) m at hm
    rw [hsplit1, hmidEq] at hm
    exact sep_cast hm (by dsimp only [rest]; ac_rfl)
  have hptr : base + BitVec.ofNat 64 bOff =
      o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + bOff) :=
    ptr_add_nat_p o.addr (8 + 8 * o.fields.length) bOff
  have hnbLe : nbytes ≤ 2 ^ 64 := by omega
  obtain ⟨hok, hm'⟩ := store_toBytes_bits vv hw8 hnbLe hmMid
  rw [hptr] at hok
  refine ⟨hok, ?_⟩
  rw [← hptr]
  let patch := writeNatLE vv.toNat nbytes
  have hpatchEq : Int.toBytes nbytes (vv.toNat : Int) = patch :=
    (writeNatLE_eq_toBytes nbytes vv.toNat).symm
  rw [hpatchEq] at hm'
  have hpatchLen : patch.length = nbytes := by
    rw [← hpatchEq, Int.toBytes_length]
  let scal' := writeBytesAt o.scalarData bOff patch
  have hscalEq : scal' = pre ++ (patch ++ suf) := by
    simp [scal', writeBytesAt, pre, suf, hpatchLen, List.append_assoc]
  have hscalLen : scal'.length = o.scalarData.length := by
    rw [hscalEq, List.length_append, List.length_append, hpreLen, hpatchLen, hsufLen]; omega
  have hsplit2 :
      bytes base scal' =
        (Eq (pre.At base) ⋆ Eq (patch.At (base + BitVec.ofNat 64 bOff)) ⋆
          Eq (suf.At (base + BitVec.ofNat 64 bOff + BitVec.ofNat 64 nbytes))) := by
    rw [bytes.eq_1, hscalEq,
      Mem.At_append_sep pre (patch ++ suf) base
        (by rw [List.length_append, hpreLen, hpatchLen, hsufLen]; omega),
      hpreLen,
      Mem.At_append_sep patch suf (base + BitVec.ofNat 64 bOff)
        (by rw [hpatchLen, hsufLen]; omega),
      hpatchLen, sep_assoc]
  let o' : LcnfObj := { o with scalarData := scal' }
  rw [lcnfObjMem_ctor_eq o' htag]
  have hhdr : o'.header = o.header := rfl
  dsimp only [o'] at hhdr ⊢
  rw [hhdr, hscalLen]
  change (cell64 o.addr o.header ⋆ array64 (o.addr + 8#64) o.fields ⋆
    bytes base scal' ⋆ _ ⋆ F) _
  rw [hsplit2]
  exact sep_cast hm' (by dsimp only [rest]; ac_rfl)

private theorem toBytes_split_pow :
    ∀ (k m v : Nat),
      Int.toBytes (k + m) (v : Int) =
        Int.toBytes k ((v % 2 ^ (8 * k) : Nat) : Int) ++
          Int.toBytes m ((v / 2 ^ (8 * k) : Nat) : Int)
  | 0, m, v => by
    simp [Int.toBytes.eq_1]
  | k + 1, m, v => by
    rw [Nat.succ_add, Int.toBytes.eq_2, Int.toBytes.eq_2, List.cons_append]
    have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
      rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    have hmod256 : (v % 2 ^ (8 * (k + 1))) % 256 = v % 256 := by
      rw [hpow, Nat.mod_mul_right_mod]
    have htake :
        (((v % 2 ^ (8 * (k + 1)) : Nat) : Int).take 8).toNat.toUInt8 =
          ((v : Int).take 8).toNat.toUInt8 := by
      simp only [Int.take, show (2 ^ 8 : Int) = 256 by decide]
      have hm1 : ((v % 2 ^ (8 * (k + 1)) : Nat) : Int) % 256 =
          (((v % 2 ^ (8 * (k + 1))) % 256 : Nat) : Int) := by omega
      have hm2 : (v : Int) % 256 = ((v % 256 : Nat) : Int) := by omega
      rw [hm1, hm2, hmod256]
    have hdiv1 : ((v : Int) / 256) = ((v / 256 : Nat) : Int) := by omega
    have hdiv2 :
        (((v % 2 ^ (8 * (k + 1)) : Nat) : Int) / 256) =
          (((v / 256) % 2 ^ (8 * k) : Nat) : Int) := by
      rw [hpow]
      have hq : (v % (256 * 2 ^ (8 * k))) / 256 = (v / 256) % 2 ^ (8 * k) := by
        rw [Nat.mod_mul_right_div_self]
      have hi : ((v % (256 * 2 ^ (8 * k)) : Nat) : Int) / 256 =
          (((v % (256 * 2 ^ (8 * k))) / 256 : Nat) : Int) := by omega
      rw [hi, hq]
    have hdiv3 : (v / 256) / 2 ^ (8 * k) = v / 2 ^ (8 * (k + 1)) := by
      rw [hpow, Nat.div_div_eq_div_mul]
    rw [htake, hdiv1, hdiv2, toBytes_split_pow k m (v / 256), hdiv3]

private theorem lcnfObjMem_store_tag {o : LcnfObj} (cidx : Nat)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : o.Wf) (htag : o.tag ≤ 244) (hcidx : cidx ≤ 244)
    (hm : (lcnfObjMem o ⋆ F) m) :
    storeOk m i8 (o.addr + 7#64) ∧
      (lcnfObjMem { o with tag := cidx } ⋆ F)
        (storeMem m i8 (o.addr + 7#64) (BitVec.ofNat 8 cidx)) := by
  let o' : LcnfObj := { o with tag := cidx }
  have hlowEq : o'.header.toNat % 2 ^ 56 = o.header.toNat % 2 ^ 56 := by
    have h56 : BitVec.setWidth 56 o'.header = BitVec.setWidth 56 o.header := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [o', LcnfObj.header, hi]
    simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat h56
  have hhiNew : o'.header.toNat / 2 ^ 56 = cidx := by
    have hht := LcnfObj.header_tag o' hwf.2.2.2.1 hwf.2.2.2.2.1 (by omega : cidx < 256)
    have hto := congrArg BitVec.toNat hht
    simpa [o', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : cidx < 2 ^ 64)] using hto
  have hcellEq : ∀ hdr : BitVec 64,
      cell64 o.addr hdr =
        (Eq ((Int.toBytes 7 ((hdr.toNat % 2 ^ 56 : Nat) : Int)).At o.addr) ⋆
          Eq ((Int.toBytes 1 ((hdr.toNat / 2 ^ 56 : Nat) : Int)).At (o.addr + 7#64))) := by
    intro hdr
    rw [cell64_eq_word8]
    change Eq ((Int.toBytes (7 + 1) (hdr.toNat : Int)).At o.addr) = _
    rw [toBytes_split_pow 7 1 hdr.toNat,
      Mem.At_append_sep _ _ o.addr (by rw [Int.toBytes_length, Int.toBytes_length]; decide),
      Int.toBytes_length]
  let bodyRest : Mem 64 → Prop :=
    Eq ((Int.toBytes 7 ((o.header.toNat % 2 ^ 56 : Nat) : Int)).At o.addr) ⋆
      array64 (o.addr + 8#64) o.fields ⋆
      bytes (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)) o.scalarData ⋆
      region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
        (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length)) ⋆ F
  have hmTag :
      (Eq ((Int.toBytes (Ty.bits 8).bytes ((o.header.toNat / 2 ^ 56 : Nat) : Int)).At
          (o.addr + 7#64)) ⋆ bodyRest) m := by
    rw [lcnfObjMem_ctor_eq o htag, hcellEq o.header] at hm
    change (Eq ((Int.toBytes 1 ((o.header.toNat / 2 ^ 56 : Nat) : Int)).At (o.addr + 7#64)) ⋆
      bodyRest) m
    exact sep_cast hm (by dsimp only [bodyRest]; ac_rfl)
  obtain ⟨hok, hm'⟩ := store_toBytes_bits (BitVec.ofNat 8 cidx) rfl (by decide) hmTag
  refine ⟨hok, ?_⟩
  have hbvNat : (BitVec.ofNat 8 cidx).toNat = cidx :=
    Nat.mod_eq_of_lt (by omega : cidx < 256)
  have hhiEq :
      Int.toBytes (Ty.bits 8).bytes ((BitVec.ofNat 8 cidx).toNat : Int) =
        Int.toBytes 1 ((o'.header.toNat / 2 ^ 56 : Nat) : Int) := by
    rw [hbvNat, ← hhiNew]; rfl
  rw [hhiEq] at hm'
  rw [lcnfObjMem_ctor_eq o' hcidx]
  change (cell64 o.addr o'.header ⋆ array64 (o.addr + 8#64) o.fields ⋆
    bytes (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)) o.scalarData ⋆
    region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
      (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length)) ⋆ F) _
  rw [hcellEq o'.header, hlowEq]
  exact sep_cast hm' (by dsimp only [bodyRest]; ac_rfl)

/-! ## 3. Dedicated Value / Instruction Simulation Helpers -/

private theorem lowerIsShared_sound {decls : List LcDecl} {env : LEnv} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx} {ty : LcTy} {x n n' : Nat}
    {k : LArg → LM LExpr} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64} {K : HPost} {X : HXPost}
    (hval : LcVal.inFbip decls ty (.isShared x) = true)
    (hrun : (lowerVal env c ty (.isShared x) k).run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hwp : HVal.wp Δ rt ρH ty (.isShared x) K X σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv)
        (nr nk : Nat) (w : Word) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρL → JEnvAgreeBelow n J' JL →
      (hw : w.1 = ty.toTTy) → LArg.eval ρ' ty.toTTy r = some (hw ▸ w.2) →
      HInv rt σ' → (σ'.mem rt ⋆ R) m' → K w σ' →
      LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  have hty : ty = .uint8 := beq_iff_eq.mp hval
  subst hty
  dsimp only [HVal.wp] at hwp
  cases hx : ρH.getBV64? x with
  | none => simp [hx] at hwp
  | some addr =>
    simp only [hx] at hwp
    rcases hwp with ⟨o, hoMem, haddr, hK⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hoMem
    obtain ⟨la, ty', hlu, _, hEvLa⟩ := hsim.varRel.getBV64? hx
    have hlaId := ctxIdsBelow_lookup_var hsim.idsOk hlu
    simp only [lowerVal, lm_bind_run] at hrun
    rcases hrun with ⟨⟨xa, xt⟩, n1, hvar, hloadRun⟩
    obtain ⟨hn1, hlu2⟩ := ctxVar_run_eq hvar
    subst n1
    rw [hlu] at hlu2
    injection hlu2 with hpe
    have hxa : xa = la := (congrArg Prod.fst hpe).symm
    subst xa
    have hmObj :
        (lcnfObjMem σ.objs[idx] ⋆
          (bigNumRtInv rt σ.st σ.scr σ.scrLimbs ⋆
            (lcnfHeap (σ.objs.take idx) ⋆ lcnfHeap (σ.objs.drop (idx + 1))) ⋆ R)) mem := by
      rw [HState.mem.eq_1, lcnfHeap_focus σ.objs hidx] at hm
      exact sep_cast hm (by ac_rfl)
    have hld0 := lcnfObjMem_load_i32_rc hmObj
    have hload : loadVal mem i32 (addr + BitVec.ofNat 64 0) = some σ.objs[idx].rc := by
      rw [haddr] at hld0; simpa using hld0
    refine lm_loadAt_wp hloadRun hEvLa hlaId hload ?_
    intro rcArg ek1 ρ1 nr1 hnr1 hek1 _ hagr1 hrcEv
    refine cmpOp_wp hek1 hrcEv (LArg.eval_imm_self ρ1 i32 1#32) ?_
    intro bArg ek2 ρ2 hek2 _ hagr2 hbEv
    have hcEq : CmpOp.evalBits .ne σ.objs[idx].rc 1#32 = decide (σ.objs[idx].rc ≠ 1#32) := rfl
    rw [hcEq] at hbEv
    refine boolToU8_wp hek2 hbEv ?_
    intro rArg ek3 ρ3 hek3 hrId hagr3 hrEv
    have hagrAll : VEnvAgreeBelow n ρ3 ρL :=
      ((hagr3.mono (Nat.le_trans (by omega) (Nat.le_succ nr1))).trans
        (hagr2.mono (by omega : n ≤ nr1))).trans hagr1
    have hifEq :
        (if decide (σ.objs[idx].rc ≠ 1#32) = true then (1#8 : BitVec 8) else 0#8) =
          (if σ.objs[idx].rc ≠ 1#32 then 1#8 else 0#8) := by
      by_cases hne : σ.objs[idx].rc ≠ 1#32 <;> simp [hne]
    rw [hifEq] at hrEv
    exact hk rArg ek3 ρ3 JL (nr1 + 1 + 1) n'
      (Word.i8 (if σ.objs[idx].rc ≠ 1#32 then 1#8 else 0#8)) σ mem
      (by omega) hek3 hrId hagrAll (JEnvAgreeBelow.refl n JL) rfl
      (by dsimp only [LcTy.toTTy, Word.i8]; exact hrEv) hinv hm hK

private theorem freeObj_mem_sigs : ("lcnf_free_obj", [i64, i64], []) ∈ rtCoreCallSigs := by
  decide

private theorem lowerDel_fbip_sound {m : LcModule} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx} {x n n' : Nat}
    {k : LM LExpr} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64} {K : HState → Prop}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (do call0 "lcnf_free_obj" [i64, i64] [c.rt, (← c.var x).1] k).run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hwp : match ρH.getBV64? x with
      | some addr =>
        if (addr &&& 1#64) ≠ 0#64 then K σ
        else
          ∃ (idx : Nat) (hidx : idx < σ.objs.length),
            σ.objs[idx].addr = addr ∧ (σ.objs[idx]'hidx).Wf ∧
            ∀ st', st'.PreservesMeta σ.st → st'.rem = σ.st.rem → st'.workBuf = σ.st.workBuf →
              K { σ with st := st', objs := σ.objs.eraseIdx idx }
      | none => False)
    (hk : ∀ (ek : LExpr) (σ' : HState) (m' : Mem 64),
      k.run n = .ok (ek, n') → HInv rt σ' → (σ'.mem rt ⋆ R) m' → K σ' →
      LExpr.wp Γ QT XT ek ρL JL m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  cases hx : ρH.getBV64? x with
  | none => simp [hx] at hwp
  | some addr =>
    simp only [hx] at hwp
    obtain ⟨la, _, hlu, _, hEvLa⟩ := hsim.varRel.getBV64? hx
    rw [lm_bind_run] at hrun
    rcases hrun with ⟨⟨xa, _⟩, n1, hvar, hcallRun⟩
    obtain ⟨hn1, hlu2⟩ := ctxVar_run_eq hvar
    subst n1
    rw [hlu] at hlu2
    injection hlu2 with hpe
    have hxa : xa = la := (congrArg Prod.fst hpe).symm
    subst xa
    have hevArgs : evalArgs ρL [i64, i64] [c.rt, la] = some (rt, addr, ()) :=
      evalArgs_cons hsim.rtOk (evalArgs_cons hEvLa (evalArgs_nil ρL))
    let E0 : XPost := fun _ _ _ _ => False
    by_cases hsc : (addr &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hsc] at hwp
      let P0 : Post [] := fun _ m' => m' = mem
      have hspec : lcnfFreeObjSpec (rt, addr, ()) mem P0 E0 := by
        dsimp only [lcnfFreeObjSpec]
        rw [ite_eq_left hsc]
        refine ⟨σ.st,
          cell64 (rt + 33672#64) σ.scr ⋆
            cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
            array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R, ?_, rfl⟩
        rw [hstate_mem_unfold] at hm
        exact sep_cast hm (by ac_rfl)
      have hcall := hΓ.rt freeObj_mem_sigs (Runtime.Proofs.Full.rtC0CoreEnv_lcnf_free_obj hspec)
      refine call0_wp hcallRun hevArgs hcall (fun _ _ _ _ hf => False.elim hf) ?_
      intro ek hek m' hmEq
      dsimp only [P0] at hmEq
      subst m'
      exact hk ek σ mem hek hinv hm hwp
    · rw [ite_eq_right hsc] at hwp
      rcases hwp with ⟨idx, hidx, haddr, hoWf, hK⟩
      let o := σ.objs[idx]'hidx
      let restHeap : Mem 64 → Prop :=
        cell64 (rt + 33672#64) σ.scr ⋆
          cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
          array64 σ.scr σ.scrLimbs ⋆
          (lcnfHeap (σ.objs.take idx) ⋆ lcnfHeap (σ.objs.drop (idx + 1))) ⋆ R
      let P0 : Post [] := fun _ m' =>
        ∃ st' : RtC0State,
          st'.PreservesMeta σ.st ∧ st'.rem = σ.st.rem ∧ st'.workBuf = σ.st.workBuf ∧
          (rtC0Inv rt st' ⋆ restHeap) m'
      have hspec : lcnfFreeObjSpec (rt, addr, ()) mem P0 E0 := by
        dsimp only [lcnfFreeObjSpec]
        rw [ite_eq_right hsc]
        have hmFocus : (rtC0Inv rt σ.st ⋆ lcnfObjMem o ⋆ restHeap) mem := by
          rw [hstate_mem_unfold, lcnfHeap_focus σ.objs hidx] at hm
          exact sep_cast hm (by dsimp only [o, restHeap]; ac_rfl)
        have hmFree : (rtC0Inv rt σ.st ⋆ freeObjLayout addr o.totalBytes o.header ⋆ restHeap)
            mem := by
          rw [← haddr]
          rcases sep_iff.mp hmFocus with ⟨mRtObj, mRest, hu1, hd1, hRtObj, hRest⟩
          rcases sep_iff.mp hRtObj with ⟨mRt, mObj, hu2, hd2, hRt, hObj⟩
          exact sep_iff.mpr ⟨mRtObj, mRest, hu1, hd1,
            sep_iff.mpr ⟨mRt, mObj, hu2, hd2, hRt, lcnfObjMem_to_freeObjLayout hoWf hObj⟩, hRest⟩
        refine ⟨σ.st, o.header, o.totalBytes, restHeap,
          haddr ▸ hoWf.1, haddr ▸ hoWf.2.1,
          hoWf.2.2.2.2.2.2.1, hoWf.2.2.2.2.2.2.2.1, hoWf.2.2.2.2.2.2.2.2.1,
          hmFree, fun st' m' m1 m2 m3 hm' => ⟨st', m1, m2, m3, hm'⟩⟩
      have hcall := hΓ.rt freeObj_mem_sigs (Runtime.Proofs.Full.rtC0CoreEnv_lcnf_free_obj hspec)
      refine call0_wp hcallRun hevArgs hcall (fun _ _ _ _ hf => False.elim hf) ?_
      intro ek hek m' ⟨st', m1, m2, m3, hm'⟩
      let σ' : HState := { σ with st := st', objs := σ.objs.eraseIdx idx }
      have hinv' : HInv rt σ' := hinv_of_preservesMeta hinv m1
      have hmσ' : (σ'.mem rt ⋆ R) m' := by
        dsimp only [σ']
        rw [hstate_mem_unfold]
        dsimp only
        rw [Runtime.Proofs.Lib.lcnfHeap_eraseIdx]
        exact sep_cast hm' (by dsimp only [restHeap]; ac_rfl)
      exact hk ek σ' m' hek hinv' hmσ' (hK st' m1 m2 m3)

/-! ## 4. Full Body Simulation (`lowerCode_fbip_sound`) -/

private theorem LcVal.inFirstOrder_fap_of_find_fbip {decls : List LcDecl} {ty : LcTy}
    {f : String} {as : List LcArg} {d : LcDecl}
    (hf : LcVal.inFbip decls ty (.fap f as) = true)
    (hfind : decls.find? (·.name == f) = some d) :
    !Sem.isPrimName f = true ∧ d.params.length ≤ regArgs + rtExtraSlots ∧
      argsOkForTys as (d.params.map (·.ty)) = true := by
  simp only [LcVal.inFbip, LcVal.inFirstOrder, hfind] at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  exact ⟨hf.1.1, hf.1.2, hf.2⟩

private theorem word_bits_eq_fbip {w1 w2 n0 : Nat} (h : w1 = w2) (rv0 : BitVec n0) :
    (⟨Ty.bits w2, BitVec.setWidth w2 rv0⟩ : Word) = ⟨Ty.bits w1, BitVec.setWidth w1 rv0⟩ := by
  subst h; rfl

private theorem evalArgAt_selfTail_ret_fbip {ρH : HValEnv} {x : Nat} {ty retTy : LcTy}
    {r r' w : Word}
    (htoW : Word.toWidth ty.width r = some r')
    (hev : (ρH.set x ty r').evalArgAt (.var x) retTy = some w) :
    ∃ rw, Word.toWidth retTy.width r = some rw ∧ rw = w := by
  have hset : (ρH.set x ty r') x = some (ty, r') := by simp [HValEnv.set]
  simp only [HValEnv.evalArgAt, hset] at hev
  split at hev
  · next heq =>
    injection hev with hw; subst hw
    rcases r with ⟨rt0, rv0⟩
    cases rt0 with
    | bits n0 =>
      dsimp only [Word.toWidth] at htoW
      injection htoW with hr'; subst hr'
      have hwid : ty.width = retTy.width := Ty.bits.inj heq
      exact ⟨⟨Ty.bits retTy.width, BitVec.setWidth retTy.width rv0⟩, rfl,
        word_bits_eq_fbip hwid rv0⟩
    | bool | float _ | pair _ _ => simp [Word.toWidth] at htoW
  · cases hev

private theorem bindAll_fields_fbip (ps : List LcParam) (as : List LArg) (c : LCtx) :
    (c.bindAll ps as).jps = c.jps ∧
      (c.bindAll ps as).loop? = c.loop? ∧
      (c.bindAll ps as).fn = c.fn ∧
      (c.bindAll ps as).params = c.params ∧
      (c.bindAll ps as).retTy = c.retTy ∧
      (c.bindAll ps as).rt = c.rt := by
  dsimp only [LCtx.bindAll]
  induction ps.zip as generalizing c with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons _ _ ih => simp only [List.foldl_cons]; exact ih _

private theorem loopRel_of_eq_fbip {Δ : HEnv} {rt : BitVec 64} {R : Mem 64 → Prop}
    {c1 c2 : LCtx} {QH : HPost} {XH : HXPost} {JL : Frontend.C0.JEnv}
    (hloop : c1.loop? = c2.loop?) (hfn : c1.fn = c2.fn)
    (hps : c1.params = c2.params) (hret : c1.retTy = c2.retTy)
    (hRel : LoopRel Δ rt R c2 QH XH JL) : LoopRel Δ rt R c1 QH XH JL := by
  rcases c1 with ⟨_, _, _, _, _, _, _⟩
  rcases c2 with ⟨_, _, _, _, _, _, _⟩
  dsimp only at hloop hfn hps hret
  subst hloop; subst hfn; subst hps; subst hret; exact hRel

private theorem post_cast_wp_fbip {Γ : Env} {t1 t2 : LcTy} (h : t1 = t2)
    {Q : Post [t2.toTTy]} {X : XPost} {e : LExpr} {ρ : Frontend.C0.VEnv}
    {J : JEnv} {m : Mem 64} :
    LExpr.wp Γ (h.symm ▸ Q) X e ρ J m → LExpr.wp Γ Q X e ρ J m := by
  subst h; exact id

private theorem postRel_cast_fbip {rt : BitVec 64} {t1 t2 : LcTy} (h : t1 = t2)
    {R : Mem 64 → Prop} {QH : HPost} {QT : Post [t2.toTTy]}
    (hP : HPostRel rt t2 R QH QT) : HPostRel rt t1 R QH (h.symm ▸ QT) := by
  subst h; exact hP

private theorem jenv_set_cast_eq_fbip (JL : JEnv) (n : Nat) {ts1 ts2 : List Ty}
    (h : ts1 = ts2) (k : Cont ts1) :
    JL.set n ts1 k = JL.set n ts2 (h ▸ k) := by
  cases h; rfl

private theorem tup_apply_cast_fbip {ts1 ts2 : List Ty} (h : ts1 = ts2) (k : Cont ts1)
    (xs : Tup Val ts2) (m : Mem 64) : k (h.symm ▸ xs) m → (h ▸ k) xs m := by
  cases h; exact id

private theorem mkFreshVars_id_ge_fbip (ts : List Ty) (m1 : Nat) (x1 : Frontend.C0.LVar)
    (hx : x1 ∈ mkFreshVars ts m1) : m1 ≤ x1.id := by
  induction ts generalizing m1 with
  | nil => simp [mkFreshVars] at hx
  | cons _ _ ih =>
    simp only [mkFreshVars, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (ih _ hx')

private theorem jprel_push_jp_params_fbip {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx}
    {JH : HJEnv} {JL : Frontend.C0.JEnv} {n j lbl : Nat} {ps : List LcParam}
    {k : Cont (ps.map (·.ty.toTTy))}
    (hids : ctxIdsBelow c n) (hjp : JpRel rt R c JH JL) (hle : n ≤ lbl) :
    let Jj := fun ws σ => HInv rt σ →
      ∀ (xs : Tup Val (ps.map (·.ty.toTTy))), wordsOfTup xs = ws →
        ∀ m', (HState.mem rt σ ⋆ R) m' → k xs m'
    JpRel rt R { c with jps := (j, lbl, ps.map (·.ty)) :: c.jps }
      (JH.set j Jj) (JL.set lbl (ps.map (·.ty.toTTy)) k) := by
  have hmap : ps.map (·.ty.toTTy) = (ps.map (·.ty)).map LcTy.toTTy := by
    simp only [List.map_map]; rfl
  revert k; rw [hmap]; intro k
  exact JpRel.push_jp hids hjp hle

private theorem list_mapM_map_fbip {α β γ : Type} (f : α → β) (g : β → LM γ) (xs : List α) :
    xs.mapM (fun x => g (f x)) = (xs.map f).mapM g := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.mapM_cons, List.map_cons, ih]

private theorem lookup_map_jps_none_fbip (j : Nat) :
    ∀ (jps : List (Nat × Nat × List LcTy)),
      jps.lookup j = none → (jps.map fun p => (p.1, p.2.2)).lookup j = none
  | [], _ => rfl
  | (k, _, _) :: rest, h => by
    simp only [List.lookup, List.map_cons] at h ⊢
    cases hbeq : (j == k)
    · simp only [hbeq] at h; exact lookup_map_jps_none_fbip j rest h
    · simp only [hbeq] at h; cases h

private theorem lookup_map_jps_some_fbip (j lbl : Nat) (ts : List LcTy) :
    ∀ (jps : List (Nat × Nat × List LcTy)),
      jps.lookup j = some (lbl, ts) → (jps.map fun p => (p.1, p.2.2)).lookup j = some ts
  | [], h => by cases h
  | (k, _, _) :: rest, h => by
    simp only [List.lookup, List.map_cons] at h ⊢
    cases hbeq : (j == k)
    · simp only [hbeq] at h; exact lookup_map_jps_some_fbip j lbl ts rest h
    · simp only [hbeq] at h; injection h with hp; cases hp; rfl

private theorem lowerSelfTail_fbip_sound {m : LcModule} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx} {x n n' : Nat} {ty : LcTy}
    {v : LcVal} {k : LcCode} {jump : LM LExpr} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64}
    (hc1 : v.inFbip m.decls ty = true)
    (hst : selfTailJump? c (.let_ x ty v k) = some jump)
    (hrun : jump.run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hloop : ∀ lbl, c.loop? = some lbl →
      ∃ d, m.decls.find? (·.name == c.fn) = some d ∧ c.params = d.params.map (·.ty))
    (hinv : HInv rt σ) (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : HWpFbip Δ rt c.retTy JH ρH QH XH (.let_ x ty v k) σ) :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [selfTailJump?] at hst
  cases hcl : c.loop? with
  | none => simp [hcl] at hst
  | some lbl =>
    simp only [hcl] at hst
    cases hv : v with
    | fap f as =>
      subst hv; simp only at hst
      by_cases hself : isSelfTail c.fn c.params.length (.let_ x ty (.fap f as) k) = true
      · simp only [hself, ↓reduceIte] at hst
        injection hst with hj; subst hj
        cases hk : k with
        | ret arg =>
          cases arg with
          | var y =>
            dsimp only [isSelfTail] at hself
            simp only [hk, Bool.and_eq_true, beq_iff_eq] at hself
            rcases hself with ⟨⟨rfl, rfl⟩, _⟩
            obtain ⟨d, hfind, hcParams⟩ := hloop lbl hcl
            obtain ⟨hnPrim, _, hargsOk⟩ := LcVal.inFirstOrder_fap_of_find_fbip hc1 hfind
            have hargsOkC : argsOkForTys as c.params = true := hcParams ▸ hargsOk
            rw [HWpFbip.eq_1] at hwp
            dsimp only [HVal.wpFbip] at hwp
            rw [HVal.wp.eq_10] at hwp
            cases hevH : ρH.evalArgsOwn as with
            | none => simp [hevH] at hwp
            | some ws =>
              have hnp : isPrimName c.fn = false := by
                revert hnPrim; cases isPrimName c.fn <;> decide
              simp only [hevH] at hwp
              split at hwp
              · next ht => rw [hnp] at ht; cases ht
              · have ⟨P, E, hcall, hP, hE⟩ :
                    ∃ P E, Δ c.fn ws σ P E ∧
                      (∀ r σ', P r σ' → ∃ r', r.toWidth ty.width = some r' ∧
                        HWpFbip Δ rt c.retTy JH (ρH.set x ty r') QH XH k σ') ∧
                      (∀ code σ', E code σ' → XH code σ') := by
                  by_cases hreg : as.length ≤ regArgs
                  · rw [ite_eq_left hreg] at hwp; exact hwp
                  · rw [ite_eq_right hreg] at hwp; exact hwp σ.st.extraArgs σ.st.extraLen
                rw [lm_bind_run] at hrun
                rcases hrun with ⟨las, n1, hmap, hpure⟩
                obtain ⟨hpe1, hn1Eq⟩ := pure_run_eq hpure
                subst hpe1; subst hn1Eq
                obtain ⟨rfl, _, xs, hevL, hws⟩ :=
                  mapM_argAt_tys_spec hargsOkC hevH hsim.idsOk hsim.varRel hmap
                obtain ⟨kLoop, hgetLoop, hkLoop⟩ := hsim.loopRel lbl hcl
                refine Sem.wp_jump hgetLoop hevL (hkLoop ws σ P E hcall hinv ?_ hE xs hws mem hm)
                intro r σ' hrP
                obtain ⟨r', htoW, hretWp⟩ := hP r σ' hrP
                rw [hk, HWpFbip.eq_5] at hretWp
                cases hevRet : (ρH.set x ty r').evalArgAt (.var x) c.retTy with
                | none => simp [hevRet] at hretWp
                | some w =>
                  simp only [hevRet] at hretWp
                  obtain ⟨rw, hrw, rfl⟩ := evalArgAt_selfTail_ret_fbip htoW hevRet
                  exact ⟨rw, hrw, hretWp⟩
          | erased => simp [isSelfTail, hk] at hself
        | _ => simp [isSelfTail, hk] at hself
      · simp [hself] at hst
    | _ => simp [hv] at hst

private theorem lcTy_width_eq_eight_bytes (ty : LcTy) :
    ty.width = 8 * (Ty.bits ty.width).bytes := by
  cases ty <;> decide

private theorem lowerOset_fbip_sound {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx} {x i n n' : Nat} {y : LcArg}
    {k : LM LExpr} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64} {K : HState → Prop}
    (hrun : (do
      let (xa, _) ← c.var x
      storeAt i64 (← argAt c y .tobject) xa (8 + 8 * i) k).run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : match ρH.getBV64? x, (ρH.evalArgAt y .tobject).bind Word.toBV64? with
      | some addr, some yv =>
        ∃ (idx : Nat) (hidx : idx < σ.objs.length),
          let o := σ.objs[idx]'hidx
          o.addr = addr ∧ o.tag ≤ 244 ∧ i < o.fields.length ∧
          K { σ with objs := σ.objs.set idx { o with fields := o.fields.set i yv } }
      | _, _ => False)
    (hk : ∀ (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nk : Nat) (σ' : HState) (m' : Mem 64),
      k.run nk = .ok (ek, n') → HSimInv Δ rt R c nk QH XH QT XT JH ρH ρ' JL →
      HInv rt σ' → (HState.mem rt σ' ⋆ R) m' → K σ' →
      LExpr.wp Γ QT XT ek ρ' JL m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  cases hx : ρH.getBV64? x with
  | none => simp [hx] at hwp
  | some addr =>
    cases hyAt : ρH.evalArgAt y .tobject with
    | none => simp [hx, hyAt] at hwp
    | some wy =>
      cases hbv : wy.toBV64? with
      | none => simp [hx, hyAt, hbv] at hwp
      | some yv =>
        simp only [hx, hyAt, Option.bind_some, hbv] at hwp
        rcases hwp with ⟨idx, hidx, haddr, htag, hi, hwpK⟩
        obtain ⟨laY, htyY, hrunY, hEvY⟩ := hsim.varRel.evalArgAt hyAt
        obtain ⟨laX, _, hluX, _, hEvX⟩ := hsim.varRel.getBV64? hx
        have hlaXId := ctxIdsBelow_lookup_var hsim.idsOk hluX
        have hlaYId : argIdsBelow laY n := by
          cases y with
          | erased =>
            have h0 := hrunY n; dsimp only [argAt] at h0
            injection h0 with hp; have h1 := (congrArg Prod.fst hp).symm
            subst h1; exact argIdsBelow_imm _ _ _
          | var yid =>
            have h0 := hrunY n; dsimp only [argAt] at h0
            rw [lm_bind_run] at h0
            rcases h0 with ⟨⟨ya, yt⟩, n0, hvarY, hifY⟩
            obtain ⟨_, hluY⟩ := ctxVar_run_eq hvarY
            split at hifY
            · injection hifY with hp; have h1 := (congrArg Prod.fst hp).symm
              subst h1; exact ctxIdsBelow_lookup_var hsim.idsOk hluY
            · cases hifY
        rcases wy with ⟨wt, wv⟩
        dsimp only [LcTy.toTTy] at htyY hEvY
        cases htyY
        dsimp only [Word.toBV64?] at hbv
        injection hbv with hEq
        subst hEq
        rw [lm_bind_run] at hrun
        rcases hrun with ⟨⟨xa, _⟩, n1, hvarX, hrest1⟩
        obtain ⟨hn1, hluX2⟩ := ctxVar_run_eq hvarX
        subst n1; rw [hluX] at hluX2; injection hluX2 with hpX
        have hxaEq : xa = laX := (congrArg Prod.fst hpX).symm; subst xa
        rw [lm_bind_run] at hrest1
        rcases hrest1 with ⟨ya, n2, hyaRun, hstoreRun⟩
        rw [hrunY n] at hyaRun; injection hyaRun with hpY
        have hyaEq : ya = laY := (congrArg Prod.fst hpY).symm
        have hn2Eq : n2 = n := (congrArg Prod.snd hpY).symm
        subst ya; subst n2
        let frameF : Mem 64 → Prop :=
          bigNumRtInv rt σ.st σ.scr σ.scrLimbs ⋆
            (lcnfHeap (σ.objs.take idx) ⋆ lcnfHeap (σ.objs.drop (idx + 1))) ⋆ R
        have hmObj : (lcnfObjMem (σ.objs[idx]'hidx) ⋆ frameF) mem := by
          rw [HState.mem.eq_1, lcnfHeap_focus σ.objs hidx] at hm
          exact sep_cast hm (by dsimp only [frameF]; ac_rfl)
        obtain ⟨hok, hmStored⟩ := lcnfObjMem_store_field wv htag hi hmObj
        have hptr : (σ.objs[idx]'hidx).addr + BitVec.ofNat 64 (8 + 8 * i) =
            addr + BitVec.ofNat 64 (8 + 8 * i) := by rw [haddr]
        rw [hptr] at hok hmStored
        refine storeAt_wp hstoreRun hEvY hlaYId hEvX hlaXId hok ?_
        intro ek ρ' nk hnk hek hagr
        have hsim' := HSimInv.transfer hsim hnk hagr (JEnvAgreeBelow.refl n JL)
        let o' : LcnfObj :=
          { σ.objs[idx]'hidx with fields := (σ.objs[idx]'hidx).fields.set i wv }
        have hmNext :
            (HState.mem rt { σ with objs := σ.objs.set idx o' } ⋆ R)
              (storeMem mem i64 (addr + BitVec.ofNat 64 (8 + 8 * i)) wv) := by
          rw [HState.mem.eq_1]; dsimp only
          rw [lcnfHeap_set σ.objs hidx o']
          exact sep_cast hmStored (by dsimp only [frameF, o']; ac_rfl)
        exact hk ek ρ' nk { σ with objs := σ.objs.set idx o' } _ hek hsim' hinv hmNext hwpK

private theorem lowerUset_fbip_sound {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx} {x i y n n' : Nat}
    {k : LM LExpr} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64} {K : HState → Prop}
    (hrun : (do storeAt i64 (← c.var y).1 (← c.var x).1 (8 + 8 * i) k).run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : match ρH.getBV64? x, ρH.getBV64? y with
      | some addr, some yv =>
        ∃ (idx : Nat) (hidx : idx < σ.objs.length),
          let o := σ.objs[idx]'hidx
          o.addr = addr ∧ o.Wf ∧ o.tag ≤ 244 ∧ o.fields.length ≤ i ∧
          let bOff := 8 * (i - o.fields.length)
          bOff + 8 ≤ o.scalarData.length ∧
          let scal' := writeBytesAt o.scalarData bOff (writeNatLE yv.toNat 8)
          K { σ with objs := σ.objs.set idx { o with scalarData := scal' } }
      | _, _ => False)
    (hk : ∀ (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nk : Nat) (σ' : HState) (m' : Mem 64),
      k.run nk = .ok (ek, n') → HSimInv Δ rt R c nk QH XH QT XT JH ρH ρ' JL →
      HInv rt σ' → (HState.mem rt σ' ⋆ R) m' → K σ' →
      LExpr.wp Γ QT XT ek ρ' JL m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  cases hx : ρH.getBV64? x with
  | none => simp [hx] at hwp
  | some addr =>
    cases hy : ρH.getBV64? y with
    | none => simp [hx, hy] at hwp
    | some yv =>
      simp only [hx, hy] at hwp
      rcases hwp with ⟨idx, hidx, haddr, hoWf, htag, hfl, hboff, hwpK⟩
      obtain ⟨laY, _, hluY, _, hEvY⟩ := hsim.varRel.getBV64? hy
      obtain ⟨laX, _, hluX, _, hEvX⟩ := hsim.varRel.getBV64? hx
      have hlaYId := ctxIdsBelow_lookup_var hsim.idsOk hluY
      have hlaXId := ctxIdsBelow_lookup_var hsim.idsOk hluX
      rw [lm_bind_run] at hrun
      rcases hrun with ⟨⟨ya, _⟩, n1, hvarY, hrest1⟩
      obtain ⟨hn1, hluY2⟩ := ctxVar_run_eq hvarY
      subst n1; rw [hluY] at hluY2; injection hluY2 with hpY
      have hyaEq : ya = laY := (congrArg Prod.fst hpY).symm; subst ya
      rw [lm_bind_run] at hrest1
      rcases hrest1 with ⟨⟨xa, _⟩, n2, hvarX, hstoreRun⟩
      obtain ⟨hn2, hluX2⟩ := ctxVar_run_eq hvarX
      subst n2; rw [hluX] at hluX2; injection hluX2 with hpX
      have hxaEq : xa = laX := (congrArg Prod.fst hpX).symm; subst xa
      let o := σ.objs[idx]'hidx
      let frameF : Mem 64 → Prop :=
        bigNumRtInv rt σ.st σ.scr σ.scrLimbs ⋆
          (lcnfHeap (σ.objs.take idx) ⋆ lcnfHeap (σ.objs.drop (idx + 1))) ⋆ R
      have hmObj : (lcnfObjMem o ⋆ frameF) mem := by
        rw [HState.mem.eq_1, lcnfHeap_focus σ.objs hidx] at hm
        exact sep_cast hm (by dsimp only [o, frameF]; ac_rfl)
      obtain ⟨hok, hmStored⟩ :=
        lcnfObjMem_store_scalar (bOff := 8 * (i - o.fields.length)) yv hoWf htag rfl hboff hmObj
      have hptr : o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + 8 * (i - o.fields.length)) =
          addr + BitVec.ofNat 64 (8 + 8 * i) := by
        dsimp only [o] at hfl ⊢
        rw [haddr]; congr 2; omega
      rw [hptr] at hok hmStored
      refine storeAt_wp hstoreRun hEvY hlaYId hEvX hlaXId hok ?_
      intro ek ρ' nk hnk hek hagr
      have hsim' := HSimInv.transfer hsim hnk hagr (JEnvAgreeBelow.refl n JL)
      let o' : LcnfObj :=
        { o with scalarData :=
            writeBytesAt o.scalarData (8 * (i - o.fields.length)) (writeNatLE yv.toNat 8) }
      have hmNext :
          (HState.mem rt { σ with objs := σ.objs.set idx o' } ⋆ R)
            (storeMem mem i64 (addr + BitVec.ofNat 64 (8 + 8 * i)) yv) := by
        rw [HState.mem.eq_1]; dsimp only
        rw [lcnfHeap_set σ.objs hidx o']
        exact sep_cast hmStored (by dsimp only [frameF, o', o]; ac_rfl)
      exact hk ek ρ' nk { σ with objs := σ.objs.set idx o' } _ hek hsim' hinv hmNext hwpK

private theorem lowerSset_fbip_sound {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx} {x nFld off y n n' : Nat}
    {ty : LcTy} {k : LM LExpr} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64} {K : HState → Prop}
    (hrun : (do
      storeAt ty.toTTy (← argAt c (.var y) ty) (← c.var x).1 (8 + 8 * nFld + off) k).run n =
      .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : match ρH.getBV64? x, (ρH.evalArgAt (.var y) ty).bind Word.toNat? with
      | some addr, some yNat =>
        ∃ (idx : Nat) (hidx : idx < σ.objs.length),
          let o := σ.objs[idx]'hidx
          o.addr = addr ∧ o.Wf ∧ o.tag ≤ 244 ∧ o.fields.length ≤ nFld ∧
          let bOff := 8 * (nFld - o.fields.length) + off
          let nbytes := ty.toTTy.bytes
          bOff + nbytes ≤ o.scalarData.length ∧
          let scal' := writeBytesAt o.scalarData bOff (writeNatLE yNat nbytes)
          K { σ with objs := σ.objs.set idx { o with scalarData := scal' } }
      | _, _ => False)
    (hk : ∀ (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nk : Nat) (σ' : HState) (m' : Mem 64),
      k.run nk = .ok (ek, n') → HSimInv Δ rt R c nk QH XH QT XT JH ρH ρ' JL →
      HInv rt σ' → (HState.mem rt σ' ⋆ R) m' → K σ' →
      LExpr.wp Γ QT XT ek ρ' JL m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  cases hx : ρH.getBV64? x with
  | none => simp [hx] at hwp
  | some addr =>
    cases hyAt : ρH.evalArgAt (.var y) ty with
    | none => simp [hx, hyAt] at hwp
    | some wy =>
      cases hnat : wy.toNat? with
      | none => simp [hx, hyAt, hnat] at hwp
      | some yNat =>
        simp only [hx, hyAt, Option.bind_some, hnat] at hwp
        rcases hwp with ⟨idx, hidx, haddr, hoWf, htag, hfl, hboff, hwpK⟩
        obtain ⟨laY, htyY, hrunY, hEvY⟩ := hsim.varRel.evalArgAt hyAt
        obtain ⟨laX, _, hluX, _, hEvX⟩ := hsim.varRel.getBV64? hx
        have hlaXId := ctxIdsBelow_lookup_var hsim.idsOk hluX
        have hlaYId : argIdsBelow laY n := by
          have h0 := hrunY n; dsimp only [argAt] at h0
          rw [lm_bind_run] at h0
          rcases h0 with ⟨⟨ya, yt⟩, n0, hvarY, hifY⟩
          obtain ⟨_, hluY⟩ := ctxVar_run_eq hvarY
          split at hifY
          · injection hifY with hp; have h1 := (congrArg Prod.fst hp).symm
            subst h1; exact ctxIdsBelow_lookup_var hsim.idsOk hluY
          · cases hifY
        rw [lm_bind_run] at hrun
        rcases hrun with ⟨ya, n1, hyaRun, hrest1⟩
        rw [hrunY n] at hyaRun; injection hyaRun with hpY
        have hyaEq : ya = laY := (congrArg Prod.fst hpY).symm
        have hn1Eq : n1 = n := (congrArg Prod.snd hpY).symm
        subst ya; subst n1
        rw [lm_bind_run] at hrest1
        rcases hrest1 with ⟨⟨xa, _⟩, n2, hvarX, hstoreRun⟩
        obtain ⟨hn2, hluX2⟩ := ctxVar_run_eq hvarX
        subst n2; rw [hluX] at hluX2; injection hluX2 with hpX
        have hxaEq : xa = laX := (congrArg Prod.fst hpX).symm; subst xa
        let o := σ.objs[idx]'hidx
        let frameF : Mem 64 → Prop :=
          bigNumRtInv rt σ.st σ.scr σ.scrLimbs ⋆
            (lcnfHeap (σ.objs.take idx) ⋆ lcnfHeap (σ.objs.drop (idx + 1))) ⋆ R
        have hmObj : (lcnfObjMem o ⋆ frameF) mem := by
          rw [HState.mem.eq_1, lcnfHeap_focus σ.objs hidx] at hm
          exact sep_cast hm (by dsimp only [o, frameF]; ac_rfl)
        rcases wy with ⟨wt, wv⟩
        dsimp only [LcTy.toTTy] at htyY hEvY
        cases htyY
        dsimp only [Word.toNat?] at hnat
        injection hnat with hyNatEq
        subst hyNatEq
        obtain ⟨hok, hmStored⟩ :=
          lcnfObjMem_store_scalar (bOff := 8 * (nFld - o.fields.length) + off) wv
            hoWf htag (lcTy_width_eq_eight_bytes ty) hboff hmObj
        have hptr :
            o.addr + BitVec.ofNat 64
                (8 + 8 * o.fields.length + (8 * (nFld - o.fields.length) + off)) =
              addr + BitVec.ofNat 64 (8 + 8 * nFld + off) := by
          dsimp only [o] at hfl ⊢
          rw [haddr]; congr 2; omega
        rw [hptr] at hok hmStored
        refine storeAt_wp hstoreRun hEvY hlaYId hEvX hlaXId hok ?_
        intro ek ρ' nk hnk hek hagr
        have hsim' := HSimInv.transfer hsim hnk hagr (JEnvAgreeBelow.refl n JL)
        let scal' :=
          writeBytesAt o.scalarData (8 * (nFld - o.fields.length) + off)
            (writeNatLE wv.toNat ty.toTTy.bytes)
        let o' : LcnfObj := { o with scalarData := scal' }
        have hmNext :
            (HState.mem rt { σ with objs := σ.objs.set idx o' } ⋆ R)
              (storeMem mem ty.toTTy (addr + BitVec.ofNat 64 (8 + 8 * nFld + off)) wv) := by
          rw [HState.mem.eq_1]; dsimp only
          rw [lcnfHeap_set σ.objs hidx o']
          exact sep_cast hmStored (by dsimp only [frameF, o', scal', o, LcTy.toTTy]; ac_rfl)
        exact hk ek ρ' nk { σ with objs := σ.objs.set idx o' } _ hek hsim' hinv hmNext hwpK

private theorem lowerSetTag_fbip_sound {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx} {x cidx n n' : Nat}
    {k : LM LExpr} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64} {K : HState → Prop}
    (hrun : (do storeAt i8 (imm 8 cidx) (← c.var x).1 7 k).run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : match ρH.getBV64? x with
      | some addr =>
        ∃ (idx : Nat) (hidx : idx < σ.objs.length),
          let o := σ.objs[idx]'hidx
          o.addr = addr ∧ o.Wf ∧ o.tag ≤ 244 ∧ cidx ≤ 244 ∧
          K { σ with objs := σ.objs.set idx { o with tag := cidx } }
      | none => False)
    (hk : ∀ (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nk : Nat) (σ' : HState) (m' : Mem 64),
      k.run nk = .ok (ek, n') → HSimInv Δ rt R c nk QH XH QT XT JH ρH ρ' JL →
      HInv rt σ' → (HState.mem rt σ' ⋆ R) m' → K σ' →
      LExpr.wp Γ QT XT ek ρ' JL m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  cases hx : ρH.getBV64? x with
  | none => simp [hx] at hwp
  | some addr =>
    simp only [hx] at hwp
    rcases hwp with ⟨idx, hidx, haddr, hoWf, htag, hcidx, hwpK⟩
    obtain ⟨laX, _, hluX, _, hEvX⟩ := hsim.varRel.getBV64? hx
    have hlaXId := ctxIdsBelow_lookup_var hsim.idsOk hluX
    rw [lm_bind_run] at hrun
    rcases hrun with ⟨⟨xa, _⟩, n1, hvarX, hstoreRun⟩
    obtain ⟨hn1, hluX2⟩ := ctxVar_run_eq hvarX
    subst n1; rw [hluX] at hluX2; injection hluX2 with hpX
    have hxaEq : xa = laX := (congrArg Prod.fst hpX).symm; subst xa
    let o := σ.objs[idx]'hidx
    let frameF : Mem 64 → Prop :=
      bigNumRtInv rt σ.st σ.scr σ.scrLimbs ⋆
        (lcnfHeap (σ.objs.take idx) ⋆ lcnfHeap (σ.objs.drop (idx + 1))) ⋆ R
    have hmObj : (lcnfObjMem o ⋆ frameF) mem := by
      rw [HState.mem.eq_1, lcnfHeap_focus σ.objs hidx] at hm
      exact sep_cast hm (by dsimp only [o, frameF]; ac_rfl)
    obtain ⟨hok, hmStored⟩ := lcnfObjMem_store_tag cidx hoWf htag hcidx hmObj
    have hptr : o.addr + 7#64 = addr + 7#64 := by dsimp only [o]; rw [haddr]
    rw [hptr] at hok hmStored
    refine storeAt_wp hstoreRun (LArg.eval_imm_self ρL i8 (BitVec.ofNat 8 cidx))
      (argIdsBelow_imm _ _ _) hEvX hlaXId hok ?_
    intro ek ρ' nk hnk hek hagr
    have hsim' := HSimInv.transfer hsim hnk hagr (JEnvAgreeBelow.refl n JL)
    let o' : LcnfObj := { o with tag := cidx }
    have hmNext :
        (HState.mem rt { σ with objs := σ.objs.set idx o' } ⋆ R)
          (storeMem mem i8 (addr + 7#64) (BitVec.ofNat 8 cidx)) := by
      rw [HState.mem.eq_1]; dsimp only
      rw [lcnfHeap_set σ.objs hidx o']
      exact sep_cast hmStored (by dsimp only [frameF, o', o]; ac_rfl)
    exact hk ek ρ' nk { σ with objs := σ.objs.set idx o' } _ hek hsim' hinv hmNext hwpK

/-- **FBIP Body Lowering Simulation (`lowerCode_fbip_sound_aux`)**:
for any `LcCode` in `LcCode.inFbip`, Tier-H `HWpFbip` implies `LExpr.wp` of `lowerCode`
against `LeanLCNF.LExprSem`. -/
theorem lowerCode_fbip_sound_aux {m : LcModule} {env : LEnv}
    (hfrag : m.inFbipFragment = true) (henv : LEnvOk m env)
    {Δ : HEnv} {Γ : Env} (hΓ : HCallEnvOk m Δ Γ) (hret : HEnv.RetTyped m Δ) :
    ∀ (code : LcCode) (c : LCtx) (n n' : Nat) (e : LExpr)
      {rt : BitVec 64} {R : Mem 64 → Prop} {QH : HPost} {XH : HXPost}
      {QT : Post [c.retTy.toTTy]} {XT : XPost} {JH : HJEnv} {ρH : HValEnv}
      {ρL : Frontend.C0.VEnv} {JL : Frontend.C0.JEnv} {σ : HState} {mem : Mem 64},
      code.inFbip m.decls (c.jps.map fun p => (p.1, p.2.2)) = true →
      (lowerCode env c code).run n = .ok (e, n') →
      HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL →
      (∀ lbl, c.loop? = some lbl →
        ∃ d, m.decls.find? (·.name == c.fn) = some d ∧ c.params = d.params.map (·.ty)) →
      HInv rt σ → (HState.mem rt σ ⋆ R) mem →
      HWpFbip Δ rt c.retTy JH ρH QH XH code σ →
      LExpr.wp Γ QT XT e ρL JL mem
  | .let_ x ty v k, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, hrun, hsim, hloop, hinv, hm, hwp => by
    rw [lowerCode.eq_1] at hrun
    rw [LcCode.inFbip.eq_1, Bool.and_eq_true] at hc
    cases hst : selfTailJump? c (.let_ x ty v k) with
    | some jump =>
      rw [hst] at hrun; dsimp only at hrun
      exact lowerSelfTail_fbip_sound hc.1 hst hrun hsim hloop hinv hm hwp
    | none =>
      rw [hst] at hrun; dsimp only at hrun
      rw [HWpFbip.eq_1] at hwp
      by_cases his : ∃ y, v = .isShared y
      · rcases his with ⟨y, rfl⟩
        dsimp only [HVal.wpFbip] at hwp
        refine lowerIsShared_sound hc.1 hrun hsim hinv hm hwp ?_
        intro r ek ρ' J' nr nk w σ' m' hnr hek hrId hagr hJ hw hrEv hinv' hm' hwpK
        have hsim' := (hsim.transfer hnr hagr hJ).bind_lcVar (x := x) hrId hw hrEv
        exact lowerCode_fbip_sound_aux hfrag henv hΓ hret k (c.bind x r ty) nr nk ek
          hc.2 hek hsim' hloop hinv' hm' hwpK
      · have hfo : v.inFirstOrder m.decls ty = true := by
          cases v <;> first | exact hc.1 | (exfalso; exact his ⟨_, rfl⟩)
        have hwpVal : HVal.wp Δ rt ρH ty v
            (fun r σ' => HWpFbip Δ rt c.retTy JH (ρH.set x ty r) QH XH k σ') XH σ := by
          cases v <;> first | exact hwp | simp [LcVal.inFirstOrder] at hfo
        have hkMono : ∀ r, LMMono (lowerCode env (c.bind x r ty) k) :=
          fun r => lowerCode_mono_of_fbip hfrag henv k (c.bind x r ty) hc.2
        refine lowerVal_sound_core (inFbipFragment_ndNames hfrag) (inFbipFragment_noConst hfrag)
          henv hΓ hret hfo hrun hkMono hsim hinv hm hsim.xpostRel hwpVal ?_
        intro r ek ρ' J' nr nk w σ' m' hnr hek hrId hagr hJ hw hrEv hinv' hm' hwpK
        have hsim' := (hsim.transfer hnr hagr hJ).bind_lcVar (x := x) hrId hw hrEv
        exact lowerCode_fbip_sound_aux hfrag henv hΓ hret k (c.bind x r ty) nr nk ek
          hc.2 hek hsim' hloop hinv' hm' hwpK
  | .jp j ps body k, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, hrun, hsim, hloop, hinv, hm, hwp => by
    rw [lowerCode.eq_2] at hrun
    rw [LcCode.inFbip.eq_2, Bool.and_eq_true] at hc
    simp only [lm_bind_run] at hrun
    rcases hrun with ⟨lbl, n1, hfresh, pvs, n2, hpvs, b, n3, hbRun, kk, n4, hkkRun, hpure⟩
    simp only [fresh, modifyGet, StateT.run, MonadStateOf.modifyGet, StateT.modifyGet,
      Except.pure, Pure.pure, Except.ok.injEq, Prod.mk.injEq] at hfresh
    rcases hfresh with ⟨rfl, rfl⟩
    rw [list_mapM_map_fbip (fun p : LcParam => p.ty.toTTy) freshVar ps,
      mapM_freshVar_run] at hpvs
    injection hpvs with hpvPair
    have hpvEq : pvs = mkFreshVars (ps.map (·.ty.toTTy)) (n + 1) :=
      (congrArg Prod.fst hpvPair).symm
    have hn2Eq : n2 = n + 1 + ps.length := by
      have h2 := congrArg Prod.snd hpvPair
      simp only [List.length_map] at h2; exact h2.symm
    subst hpvEq; subst hn2Eq
    obtain ⟨hpe1, hn4Eq⟩ := pure_run_eq hpure
    subst hpe1; subst hn4Eq
    let c' : LCtx := { c with jps := (j, n, ps.map (·.ty)) :: c.jps }
    have hpvTy : (mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty) = ps.map (·.ty.toTTy) :=
      mkFreshVars_map_ty _ (n + 1)
    rw [LExpr.wp.eq_10]
    intro Js hcl
    rcases Js with ⟨kL, ⟨⟩⟩
    have hJLbind : JL.bind (lBlockIds [(n, mkFreshVars (ps.map (·.ty.toTTy)) (n + 1), b)])
        (lBlockSig [(n, mkFreshVars (ps.map (·.ty.toTTy)) (n + 1), b)]) (kL, PUnit.unit) =
        JL.set n ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty)) kL := rfl
    rw [hJLbind] at hcl ⊢
    rw [LExpr.closed.eq_2] at hcl
    let kTyped : Cont (ps.map (·.ty.toTTy)) := hpvTy ▸ kL
    have hkSetEq : JL.set n ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty)) kL =
        JL.set n (ps.map (·.ty.toTTy)) kTyped :=
      jenv_set_cast_eq_fbip JL n hpvTy kL
    rw [hkSetEq] at hcl ⊢
    let Jj : List Word → HState → Prop := fun ws σ' =>
      HInv rt σ' → ∀ (xs : Tup Val (ps.map (·.ty.toTTy))), wordsOfTup xs = ws →
        ∀ m', (HState.mem rt σ' ⋆ R) m' → kTyped xs m'
    rw [HWpFbip.eq_2] at hwp
    have hBodyRule : ∀ (as : List Word) (σ' : HState), paramsMatch ps as →
        HWpFbip Δ rt c.retTy (JH.set j Jj) (ρH.bindAll ps as) QH XH body σ' → Jj as σ' := by
      intro as σ' hpm hbodyWp hinv' xs hws m' hm'
      refine tup_apply_cast_fbip hpvTy kL xs m' (hcl.1 (hpvTy.symm ▸ xs) m' ?_)
      let pvsL := (mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map vArg
      let cBody : LCtx := c'.bindAll ps pvsL
      obtain ⟨hJpsEq, hLoopEq, hFnEq, hParamsEq, hRetEq, hRtEq⟩ := bindAll_fields_fbip ps pvsL c'
      have hcIds1 : ctxIdsBelow c (n + 1) := ctxIdsBelow_mono (Nat.le_succ n) hsim.idsOk
      have hc'Ids1 : ctxIdsBelow c' (n + 1) := ctxIdsBelow_pushJp hcIds1 (Nat.lt_succ_self n)
      have hc'BindIds : ctxIdsBelow cBody (n + 1 + ps.length) :=
        ctxIdsBelow_bindAll (ctxIdsBelow_mono (by omega) hc'Ids1) (fun a ha => by
          have ha' := mkFreshVars_vArg_ltBound a ha
          simpa [List.length_map] using ha')
      have hrt' : LArg.eval
          (ρL.bind (mkFreshVars (ps.map (·.ty.toTTy)) (n + 1))
            ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty)) (hpvTy.symm ▸ xs))
          i64 cBody.rt = some rt := by
        rw [hRtEq, LArg.eval_bind_of_ltBound (n := n + 1)]
        · exact hsim.rtOk
        · exact argIdsBelow_mono (Nat.le_succ n) hsim.idsOk.1
        · intro b1 hb1; exact mkFreshVars_id_ge_fbip _ (n + 1) b1 hb1
      have hvar' : VarRel cBody (ρH.bindAll ps as)
          (ρL.bind (mkFreshVars (ps.map (·.ty.toTTy)) (n + 1))
            ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty)) (hpvTy.symm ▸ xs)) :=
        VarRel.bindAll_of_pushJp hc'Ids1 hsim.varRel hpm hws
      have hjp' : JpRel rt R c' (JH.set j Jj) (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
        jprel_push_jp_params_fbip hsim.idsOk hsim.jpRel (Nat.le_refl n)
      have hjpBind : JpRel rt R cBody (JH.set j Jj) (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
        fun jj ll ts hlu => hjp' jj ll ts (hJpsEq ▸ hlu)
      have hloopBind : LoopRel Δ rt R cBody QH XH (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
        loopRel_of_eq_fbip hLoopEq hFnEq hParamsEq hRetEq
          (LoopRel.push_jp hsim.idsOk hsim.loopRel (Nat.le_refl n))
      have hsimBody : HSimInv Δ rt R cBody (n + 1 + ps.length) QH XH (hRetEq.symm ▸ QT) XT
          (JH.set j Jj) (ρH.bindAll ps as)
          (ρL.bind (mkFreshVars (ps.map (·.ty.toTTy)) (n + 1))
            ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty)) (hpvTy.symm ▸ xs))
          (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
        HSimInv.mk hc'BindIds hrt' hvar' hjpBind hloopBind
          (postRel_cast_fbip hRetEq hsim.postRel) hsim.xpostRel
      have hcBodyFbip : body.inFbip m.decls (cBody.jps.map fun p => (p.1, p.2.2)) = true := by
        rw [hJpsEq]; exact hc.1
      have hloopBody : ∀ lbl_l, cBody.loop? = some lbl_l →
          ∃ d, m.decls.find? (·.name == cBody.fn) = some d ∧
            cBody.params = d.params.map (·.ty) := by
        intro lbl_l heq; rw [hLoopEq] at heq; rw [hFnEq, hParamsEq]; exact hloop lbl_l heq
      have hbodyWp' :
          HWpFbip Δ rt cBody.retTy (JH.set j Jj) (ρH.bindAll ps as) QH XH body σ' := by
        rw [hRetEq]; exact hbodyWp
      exact post_cast_wp_fbip hRetEq
        (lowerCode_fbip_sound_aux hfrag henv hΓ hret body cBody (n + 1 + ps.length) n3 b
          hcBodyFbip hbRun hsimBody hloopBody hinv' hm' hbodyWp')
    have hkWp := hwp Jj hBodyRule
    have hc1Bind : body.inFbip m.decls
        ((c'.bindAll ps ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map vArg)).jps.map
          fun p => (p.1, p.2.2)) = true := by
      rw [(bindAll_fields_fbip ps _ c').1]; exact hc.1
    have hn3 : n + 1 + ps.length ≤ n3 :=
      lowerCode_mono_of_fbip hfrag henv body _ hc1Bind _ _ _ hbRun
    have hc'IdsN3 : ctxIdsBelow c' n3 :=
      ctxIdsBelow_mono hn3 (ctxIdsBelow_mono (by omega)
        (ctxIdsBelow_pushJp (ctxIdsBelow_mono (Nat.le_succ n) hsim.idsOk) (Nat.lt_succ_self n)))
    have hsimK : HSimInv Δ rt R c' n3 QH XH QT XT (JH.set j Jj) ρH ρL
        (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
      HSimInv.mk hc'IdsN3 hsim.rtOk hsim.varRel
        (jprel_push_jp_params_fbip hsim.idsOk hsim.jpRel (Nat.le_refl n))
        (LoopRel.push_jp hsim.idsOk hsim.loopRel (Nat.le_refl n))
        hsim.postRel hsim.xpostRel
    exact lowerCode_fbip_sound_aux hfrag henv hΓ hret k c' n3 n4 kk
      hc.2 hkkRun hsimK hloop hinv hm hkWp
  | .jmp j as, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, hrun, hsim, _, hinv, hm, hwp => by
    rw [lowerCode.eq_3] at hrun
    rw [LcCode.inFbip.eq_3] at hc
    rw [HWpFbip.eq_3] at hwp
    cases hlu : List.lookup j c.jps with
    | none => simp [lookup_map_jps_none_fbip j c.jps hlu] at hc
    | some p =>
      rcases p with ⟨lbl, ts⟩
      simp only [lookup_map_jps_some_fbip j lbl ts c.jps hlu] at hc
      have hneB : (as.length != ts.length) = false := by simp [argsOkForTys_length hc]
      simp only [hlu, hneB, Bool.false_eq_true, ↓reduceIte] at hrun
      cases hevH : ρH.evalArgsOwn as with
      | none => simp [hevH] at hwp
      | some ws =>
        simp only [hevH] at hwp
        rw [lm_bind_run] at hrun
        rcases hrun with ⟨las, n1, hmap, hpure⟩
        obtain ⟨hpe1, hn1Eq⟩ := pure_run_eq hpure
        subst hpe1; subst hn1Eq
        obtain ⟨rfl, _, xs, hevL, hws⟩ :=
          mapM_argAt_tys_spec hc hevH hsim.idsOk hsim.varRel hmap
        obtain ⟨kL, hgetL, hkL⟩ := hsim.jpRel j lbl ts hlu
        exact Sem.wp_jump hgetL hevL (hkL ws σ hwp hinv xs hws mem hm)
  | .cases x alts, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, hrun, hsim, hloop, hinv, hm, hwp => by
    rw [lowerCode.eq_4] at hrun
    rw [LcCode.inFbip.eq_4] at hc
    rw [HWpFbip.eq_4] at hwp
    rcases hwp with ⟨tag, htag, hcAlts⟩
    have hwpPred : ∃ tag, σ.casesTag ρH x tag ∧
        altsPred tag (fun b => HWpFbip Δ rt c.retTy JH ρH QH XH b σ) alts
          (dfltPred (fun b => HWpFbip Δ rt c.retTy JH ρH QH XH b σ) alts) :=
      ⟨tag, htag, altsPred_mono_local (fun hd => (hwpFbipDfltAlts_iff_dfltPred alts).mp hd)
        alts ((hwpFbipCtorAlts_iff_altsPred alts).mp hcAlts)⟩
    refine lowerCases_sound_generic (lowerCode env c)
      (fun b => HWpFbip Δ rt c.retTy JH ρH QH XH b σ)
      (lowerAlts_eq_map_fbip env c alts)
      (fun p hp => (inFbip_of_mem_alts hc p hp).1)
      (fun p hp => by
        have hlt : sizeOf p.2 < sizeOf (LcCode.cases x alts) := sizeOf_snd_lt_of_mem_alts hp
        exact lowerCode_mono_of_fbip hfrag henv p.2 c (inFbip_of_mem_alts hc p hp).2)
      hrun hsim hm hwpPred ?_
    intro p hp nr nr' ek ρ' J' _ _ _ hek hsim' hwpP
    have hlt : sizeOf p.2 < sizeOf (LcCode.cases x alts) := sizeOf_snd_lt_of_mem_alts hp
    exact lowerCode_fbip_sound_aux hfrag henv hΓ hret p.2 c nr nr' ek
      (inFbip_of_mem_alts hc p hp).2 hek hsim' hloop hinv hm hwpP
  | .ret a, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      _, hrun, hsim, _, hinv, hm, hwp => by
    rw [lowerCode.eq_5] at hrun
    rw [HWpFbip.eq_5] at hwp
    cases hevH : ρH.evalArgAt a c.retTy with
    | none => simp [hevH] at hwp
    | some w =>
      simp only [hevH] at hwp
      obtain ⟨la, htyEq, hargRun, hEvLa⟩ := hsim.varRel.evalArgAt hevH
      rw [lm_bind_run] at hrun
      rcases hrun with ⟨la', n1, hlaRun, hpure⟩
      rw [hargRun n] at hlaRun
      injection hlaRun with hlaPair
      have hlaEq : la' = la := (congrArg Prod.fst hlaPair).symm
      rw [hlaEq] at hpure
      obtain ⟨hpe1, hn1Eq⟩ := pure_run_eq hpure
      subst hpe1; subst hn1Eq
      have hevArgs : evalArgs ρL [c.retTy.toTTy] [la] = some (htyEq ▸ w.snd, ()) := by
        rw [evalArgs.eq_2, evalArgs.eq_1, hEvLa]
      exact Sem.wp_ret hevArgs (hsim.postRel w σ hwp htyEq mem hinv hm)
  | .unreach, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      _, hrun, hsim, _, _, hm, hwp => by
    rw [lowerCode.eq_6] at hrun
    rw [HWpFbip.eq_6] at hwp
    obtain ⟨hpe1, hnEq⟩ := pure_run_eq hrun
    subst hpe1; subst hnEq
    have himm : LArg.eval ρL i64 (imm64 panicUnreachable) =
        some (BitVec.ofNat 64 panicUnreachable) :=
      LArg.eval_imm_self ρL i64 _
    have hevExit : evalArgs ρL [i64, i64] [c.rt, imm64 panicUnreachable] =
        some (rt, BitVec.ofNat 64 panicUnreachable, ()) := by
      rw [evalArgs.eq_2, evalArgs.eq_2, evalArgs.eq_1, hsim.rtOk, himm]
    exact Sem.wp_exit hevExit (hsim.xpostRel _ σ hwp mem hm)
  | .oset x i y k, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, hrun, hsim, hloop, hinv, hm, hwp => by
    rw [lowerCode.eq_7] at hrun; rw [HWpFbip.eq_7] at hwp
    refine lowerOset_fbip_sound hrun hsim hinv hm hwp ?_
    intro ek ρ' nk σ' m' hek hsim' hinv' hm' hwpK
    exact lowerCode_fbip_sound_aux hfrag henv hΓ hret k c nk n' ek hc hek hsim' hloop hinv' hm'
      hwpK
  | .uset x i y k, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, hrun, hsim, hloop, hinv, hm, hwp => by
    rw [lowerCode.eq_8] at hrun; rw [HWpFbip.eq_8] at hwp
    refine lowerUset_fbip_sound hrun hsim hinv hm hwp ?_
    intro ek ρ' nk σ' m' hek hsim' hinv' hm' hwpK
    exact lowerCode_fbip_sound_aux hfrag henv hΓ hret k c nk n' ek hc hek hsim' hloop hinv' hm'
      hwpK
  | .sset x nFld off y ty k, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, hrun, hsim, hloop, hinv, hm, hwp => by
    rw [lowerCode.eq_9] at hrun; rw [HWpFbip.eq_9] at hwp
    refine lowerSset_fbip_sound hrun hsim hinv hm hwp ?_
    intro ek ρ' nk σ' m' hek hsim' hinv' hm' hwpK
    exact lowerCode_fbip_sound_aux hfrag henv hΓ hret k c nk n' ek hc hek hsim' hloop hinv' hm'
      hwpK
  | .setTag x cidx k, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, hrun, hsim, hloop, hinv, hm, hwp => by
    rw [lowerCode.eq_10] at hrun; rw [HWpFbip.eq_10] at hwp
    refine lowerSetTag_fbip_sound hrun hsim hinv hm hwp ?_
    intro ek ρ' nk σ' m' hek hsim' hinv' hm' hwpK
    exact lowerCode_fbip_sound_aux hfrag henv hΓ hret k c nk n' ek hc hek hsim' hloop hinv' hm'
      hwpK
  | .inc x cnt chk k, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, hrun, hsim, hloop, hinv, hm, hwp => by
    rw [lowerCode.eq_11] at hrun
    rw [HWpFbip.eq_11] at hwp
    cases hρ : ρH.getTypedBV64? x with
    | none => simp [hρ] at hwp
    | some p =>
      rcases p with ⟨ty, addr⟩
      obtain ⟨la, hlu, _, hEvLa⟩ := hsim.varRel.getTypedBV64? hρ
      have hlaId : argIdsBelow la n := ctxIdsBelow_lookup_var hsim.idsOk hlu
      rw [lm_bind_run] at hrun
      rcases hrun with ⟨⟨xa, xt⟩, n1, hvar, hrunInc⟩
      obtain ⟨hn1, hlu2⟩ := ctxVar_run_eq hvar
      subst n1; rw [hlu] at hlu2; injection hlu2 with hlap
      have rfl_xa : xa = la := (congrArg Prod.fst hlap).symm
      have rfl_xt : xt = ty := (congrArg Prod.snd hlap).symm
      subst xa; subst xt
      have hkMono : LMMono (lowerCode env c k) := lowerCode_mono_of_fbip hfrag henv k c hc
      refine emitInc_wp hrunInc hkMono hEvLa hlaId hinv hm ?_
      simp only [hρ] at hwp
      split
      · next hskip =>
        split at hwp
        · intro ek hek
          exact lowerCode_fbip_sound_aux hfrag henv hΓ hret k c n n' ek hc hek hsim hloop hinv hm
            hwp
        · exact absurd hskip ‹_›
      · next hnoSkip =>
        split at hwp
        · exact absurd ‹_› hnoSkip
        · split
          · next hbit =>
            split at hwp
            · rcases hwp with ⟨rfl, rfl, hwpK⟩
              refine ⟨rfl, rfl, fun ek ρ' J' nr nk hnr hek hagr hJ => ?_⟩
              have hsim' := HSimInv.transfer hsim hnr hagr hJ
              exact lowerCode_fbip_sound_aux hfrag henv hΓ hret k c nr nk ek hc hek hsim' hloop
                hinv hm hwpK
            · exact absurd hbit ‹_›
          · next hnbit =>
            split at hwp
            · exact absurd ‹_› hnbit
            · rcases hwp with ⟨idx, hidx, haddr, hwfO, _, hwpK⟩
              refine ⟨idx, hidx, haddr, hwfO,
                fun ek ρ' J' nr nk m' hnr hek hagr hJ hinv' hm' => ?_⟩
              have hsim' := HSimInv.transfer hsim hnr hagr hJ
              exact lowerCode_fbip_sound_aux hfrag henv hΓ hret k c nr nk ek hc hek hsim' hloop
                hinv' hm' hwpK
  | .dec x cnt chk k, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, hrun, hsim, hloop, hinv, hm, hwp => by
    rw [lowerCode.eq_12] at hrun
    rw [HWpFbip.eq_12] at hwp
    cases hρ : ρH.getTypedBV64? x with
    | none => simp [hρ] at hwp
    | some p =>
      rcases p with ⟨ty, addr⟩
      obtain ⟨la, hlu, _, hEvLa⟩ := hsim.varRel.getTypedBV64? hρ
      have hlaId : argIdsBelow la n := ctxIdsBelow_lookup_var hsim.idsOk hlu
      rw [lm_bind_run] at hrun
      rcases hrun with ⟨⟨xa, xt⟩, n1, hvar, hrunDec⟩
      obtain ⟨hn1, hlu2⟩ := ctxVar_run_eq hvar
      subst n1; rw [hlu] at hlu2; injection hlu2 with hlap
      have rfl_xa : xa = la := (congrArg Prod.fst hlap).symm
      have rfl_xt : xt = ty := (congrArg Prod.snd hlap).symm
      subst xa; subst xt
      have hkMono : LMMono (lowerCode env c k) := lowerCode_mono_of_fbip hfrag henv k c hc
      simp only [hρ] at hwp
      refine emitDec_wp hΓ hkMono cnt n n' e ρL JL σ mem hrunDec hsim.rtOk hsim.idsOk.1
        hEvLa hlaId hinv hm hwp ?_
      intro ek ρ' J' nr nk σ' m' hnr hek hagr hJ hinv' hm' hwpK
      have hsim' := HSimInv.transfer hsim hnr hagr hJ
      exact lowerCode_fbip_sound_aux hfrag henv hΓ hret k c nr nk ek hc hek hsim' hloop hinv' hm'
        hwpK
  | .del x k, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem,
      hc, hrun, hsim, hloop, hinv, hm, hwp => by
    rw [lowerCode.eq_13] at hrun
    rw [HWpFbip.eq_13] at hwp
    refine lowerDel_fbip_sound hΓ hrun hsim hinv hm hwp ?_
    intro ek σ' m' hek hinv' hm' hwpK
    exact lowerCode_fbip_sound_aux hfrag henv hΓ hret k c n n' ek hc hek hsim hloop hinv' hm' hwpK
termination_by code => sizeOf code
decreasing_by
  all_goals first
    | (simp only [LcCode.let_.sizeOf_spec]; omega)
    | (simp only [LcCode.jp.sizeOf_spec]; omega)
    | (simp only [LcCode.oset.sizeOf_spec]; omega)
    | (simp only [LcCode.uset.sizeOf_spec]; omega)
    | (simp only [LcCode.sset.sizeOf_spec]; omega)
    | (simp only [LcCode.setTag.sizeOf_spec]; omega)
    | (simp only [LcCode.inc.sizeOf_spec]; omega)
    | (simp only [LcCode.dec.sizeOf_spec]; omega)
    | (simp only [LcCode.del.sizeOf_spec]; omega)
    | exact hlt

/-! ## 5. Top-Level FBIP Lowering & Composition Theorems -/

/-- **`lowerCode` FBIP Soundness**: any `LcCode` in the FBIP fragment (`inFbip`) lowered by
`lowerCode (firstOrderLEnv m)` satisfies `LExpr.wp` against `LeanLCNF.LExprSem` whenever
`HWpFbip` holds. -/
theorem lowerCode_fbip_sound {m : LcModule} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx} {n n' : Nat} {code : LcCode} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64}
    (hfrag : m.inFbipFragment = true)
    (hΓ : HCallEnvOk m Δ Γ) (hret : HEnv.RetTyped m Δ)
    (hc : code.inFbip m.decls (c.jps.map fun p => (p.1, p.2.2)) = true)
    (hrun : (lowerCode (firstOrderLEnv m) c code).run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hloop : ∀ lbl, c.loop? = some lbl →
      ∃ d, m.decls.find? (·.name == c.fn) = some d ∧ c.params = d.params.map (·.ty))
    (hinv : HInv rt σ) (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : HWpFbip Δ rt c.retTy JH ρH QH XH code σ) :
    LExpr.wp Γ QT XT e ρL JL mem :=
  lowerCode_fbip_sound_aux hfrag (firstOrderLEnv_ok_of_fbip hfrag) hΓ hret code c n n' e
    hc hrun hsim hloop hinv hm hwp

/-- **End-to-End `expandResetReuse` → `LExpr.wp` Soundness**: expanding `.reset`/`.reuse` pairs
via `expandResetReuse` and lowering via `lowerCode` is sound directly against `LExprSem`. -/
theorem expandResetReuse_lowerCode_sound {m : LcModule} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx} {n n' : Nat} {code : LcCode} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64}
    (hfrag : m.inFbipFragment = true)
    (hΓ : HCallEnvOk m Δ Γ) (hret : HEnv.RetTyped m Δ)
    (hwf : ResetContWf code = true)
    (hc : (expandResetReuse code).inFbip m.decls (c.jps.map fun p => (p.1, p.2.2)) = true)
    (hrun : (lowerCode (firstOrderLEnv m) c (expandResetReuse code)).run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hloop : ∀ lbl, c.loop? = some lbl →
      ∃ d, m.decls.find? (·.name == c.fn) = some d ∧ c.params = d.params.map (·.ty))
    (hinv : HInv rt σ) (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : HWpFbip Δ rt c.retTy JH ρH QH XH code σ) :
    LExpr.wp Γ QT XT e ρL JL mem :=
  lowerCode_fbip_sound hfrag hΓ hret hc hrun hsim hloop hinv hm
    (expandResetReuse_hwpFbip_sound hwf hwp)

end LeanQbe.T.LeanLCNF.Passes.ResetReuse

end
