module

public import LeanQbe.T.LeanLCNF.Sem.PerceusInc
public import LeanQbe.T.LeanLCNF.Sem.PerceusMut1
public import LeanQbe.T.LeanLCNF.Sem.PerceusPrims1
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap

/-!
# LCNF Perceus-Sound Simulation: `dec` Step

Non-cold reference-counting invariant preservation and stepwise simulation lemma for
`LcCode.dec`, showing `safeNonColdDec` + `perceusCodeWf` keeps execution off `DecColdRel`
and maintains `RcInv`, `SharedBoolVars`, `SharedBoolPreds`, `ExclCtorHeap`, `ShadowOk`,
and `EntryPres`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

section DecStep

/-- Any `isTaggedPVal` non-scalar `ValRep` evaluates to an odd `BitVec 64` word. -/
public theorem isTaggedPVal_odd {ty : LcTy} {pv : PVal} {bv : BitVec 64} {objs : List LcnfObj}
    (hns : ¬ty.isScalar = true) (htag : isTaggedPVal pv = true)
    (hrep : ValRep ty pv (.i64 bv) objs) : bv &&& 1#64 ≠ 0#64 := by
  simp only [ValRep, hns] at hrep
  obtain ⟨bv0, hw, hobj, _⟩ := hrep
  cases hw
  cases pv with
  | erased =>
    dsimp only [ObjRep] at hobj; rw [hobj]; decide
  | bits w v =>
    have hwlt : w < 64 := by simpa [isTaggedPVal] using htag
    dsimp only [ObjRep] at hobj
    rcases hobj with ⟨_, hbv⟩ | ⟨hw64, _⟩
    · rw [hbv]
      intro h0
      have hbit := congrArg (·.getLsbD 0) h0
      simp at hbit
    · omega
  | nat n =>
    have hnlt : n < 2 ^ 63 := by simpa [isTaggedPVal] using htag
    dsimp only [ObjRep] at hobj
    rw [(natRep_small hnlt).mp hobj]
    intro h0
    have := boxNat_and1_eq_one n
    rw [h0] at this; cases this
  | ctor cidx fs sc =>
    have hc : fs = [] ∧ sc = [] ∧ cidx < 2 ^ 63 := by
      cases fs <;> cases sc <;> simp [isTaggedPVal] at htag
      exact ⟨rfl, rfl, htag⟩
    obtain ⟨rfl, rfl, hclt⟩ := hc
    dsimp only [ObjRep] at hobj
    rcases hobj with ⟨_, _, _, hbv⟩ | ⟨hne, _⟩
    · rw [hbv]
      intro h0
      have := boxNat_and1_eq_one cidx
      rw [h0] at this; cases this
    · exact absurd ⟨rfl, rfl⟩ hne
  | str _ | arr _ | barr _ | int _ | clo _ _ _ => simp [isTaggedPVal] at htag

/-- `ShadowOk` agrees on `PVal.tag?` for every live variable in `ctx`. -/
public theorem shadow_tag?_eq {sm : List (Nat × Nat × List Bool)} {ctx : RcCtx}
    {ρP envP : PValEnv} (hshd : ShadowOk sm ctx ρP envP)
    {v : RcVar} (hv : v ∈ ctx.vars) (hlive : v.isLive = true) :
    (ρP v.id).bind PVal.tag? = (envP v.id).bind PVal.tag? := by
  have hs := hshd v hv hlive
  cases hi : isVarScalarInit sm v.id
  · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hs
    obtain ⟨_, _, _, cidx, fs, pscal, hscal, hρ, hE, _⟩ := hs
    rw [hρ, hE]; rfl
  · simp only [hi, ite_true] at hs
    rw [hs]

/-- `ShadowOk` preserves `isTaggedPVal` between `ρP` and `envP`. -/
public theorem shadow_isTaggedPVal {sm : List (Nat × Nat × List Bool)} {ctx : RcCtx}
    {ρP envP : PValEnv} (hshd : ShadowOk sm ctx ρP envP)
    {v : RcVar} (hv : v ∈ ctx.vars) (hlive : v.isLive = true)
    {pv : PVal} (hρ : ρP v.id = some pv) (htag : isTaggedPVal pv = true) :
    ∃ pv', envP v.id = some pv' ∧ isTaggedPVal pv' = true := by
  have hs := hshd v hv hlive
  cases hi : isVarScalarInit sm v.id
  · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hs
    obtain ⟨_, _, _, cidx, fs, pscal, hscal, hρ0, hE0, hpl, hhl, _⟩ := hs
    rw [hρ] at hρ0; cases hρ0
    have hfp : fs = [] ∧ pscal = [] := by
      cases fs <;> cases pscal <;> simp_all [isTaggedPVal]
    obtain ⟨rfl, rfl⟩ := hfp
    have hhs0 : hscal = [] := List.length_eq_zero_iff.mp (by simp at hpl; omega)
    subst hhs0
    exact ⟨.ctor cidx [] [], hE0, htag⟩
  · simp only [hi, ite_true] at hs
    exact ⟨pv, hs.symm.trans hρ, htag⟩

private theorem tobject_of_ne_even_dec {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) {x : Nat} {v : RcVar} (hget : rf.ctx.get? x = some v)
    (hlive : v.isLive = true) (hneeds : v.ty.needsRc = true) {bv : BitVec 64}
    (henvh : rf.envH x = some (v.ty, .i64 bv)) (hodd : bv &&& 1#64 ≠ 0#64) :
    v.ty = .tobject := by
  have ⟨hvm, hxid⟩ := RcCtx.get?_mem hget
  have hnonsc : ¬v.ty.isScalar = true := by
    cases hty : v.ty <;> simp_all [LcTy.needsRc, LcTy.isScalar]
  have ⟨_, wu, _, hwu, hrep, _⟩ := hinv.2.2.2.1 v hvm hlive
  rw [← hxid, hwu] at henvh; cases henvh
  simp only [ValRep, hnonsc] at hrep
  obtain ⟨bvp, hwp, _, hobj_even, _⟩ := hrep
  cases hwp
  cases hty : v.ty with
  | object => exact absurd (hobj_even hty) hodd
  | tobject => rfl
  | tagged | erased | void | uint8 | uint16 | uint32 | uint64 | usize | float =>
    rw [hty] at hneeds; cases hneeds

private theorem consumeVar_vars_eq_of_vars_eq {ctxA ctxB ctxA' : RcCtx} {x n : Nat}
    (hvars : ctxA.vars = ctxB.vars) (hcons : ctxA.consumeVar x n = .ok ctxA') :
    ∃ ctxB', ctxB.consumeVar x n = .ok ctxB' ∧ ctxB'.vars = ctxA'.vars := by
  have hget : ctxB.get? x = ctxA.get? x := by simp [RcCtx.get?, hvars]
  unfold RcCtx.consumeVar at hcons ⊢
  rw [hget]
  cases hga : ctxA.get? x with
  | none => simp [hga] at hcons
  | some v =>
    rw [hga] at hcons; dsimp only at hcons ⊢
    cases h1 : (v.noRc || v.persistent)
    · cases h2 : (n == 0)
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hcons ⊢
        by_cases hlt : v.owned < n
        · simp [hlt] at hcons
        · simp only [hlt, ↓reduceIte] at hcons ⊢
          have hput_vars : ∀ w : RcVar, (ctxB.put w).vars = (ctxA.put w).vars :=
            fun w => by simp [RcCtx.put, hvars]
          cases hiz : ((v.owned - n == 0) && !v.borrowed)
          · simp only [hiz, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
              Except.ok.injEq] at hcons ⊢
            subst hcons
            exact ⟨_, rfl, hput_vars _⟩
          · simp only [hiz, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hcons ⊢
            subst hcons
            refine ⟨_, rfl, ?_⟩
            simp [RcCtx.invalidateChildren, hput_vars _]
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq] at hcons ⊢
        subst hcons; exact ⟨ctxB, rfl, hvars.symm⟩
    · simp only [h1, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hcons ⊢
      subst hcons; exact ⟨ctxB, rfl, hvars.symm⟩

private theorem rcInv_consumeVar_no_sp {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    {x n : Nat} {ctx1 : RcCtx} (hcons : rf.ctx.consumeVar x n = .ok ctx1) :
    let rf1 : RcFrame := { rf with ctx := ctx1 }
    (localHandles rf.ctx rf.envH).Perm (localHandles ctx1 rf.envH ++ consumeVarHandles rf x n) ∧
    (∀ s ≠ x, (localHandlesExcept rf.ctx rf.envH s).Perm
      (localHandlesExcept ctx1 rf.envH s ++ consumeVarHandles rf x n)) ∧
    HeapClean rt σ ∧ (ctx1.vars.map RcVar.id).Nodup ∧
    HandlesRcSound (frameHandles rf1) σ.objs ∧ (∀ v ∈ ctx1.vars, VarInv v rf1 σ.objs) ∧
    CleanVars ctx1 ∧ ParentsOwned ctx1 ∧
    (∀ v, rf.ctx.get? x = some v → ∀ vx', ctx1.get? x = some vx' →
      vx'.owned = (if v.noRc || v.persistent || n == 0 then v.owned else v.owned - n)) := by
  let ctx0 : RcCtx := { vars := rf.ctx.vars, sharedPreds := [] }
  let rf0 : RcFrame := { rf with ctx := ctx0 }
  obtain ⟨ctx0', hcons0, hveq⟩ :=
    consumeVar_vars_eq_of_vars_eq (ctxA := rf.ctx) (ctxB := ctx0) (ctxA' := ctx1) rfl hcons
  have hinv0 : RcInv rt rf0 σ :=
    ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, fun _ hp => by cases hp⟩
  have hstep := rcInv_consumeVar_step hinv0 hclean hpo hcons0 (fun _ hp => by cases hp)
  obtain ⟨hpl, hpex, hinv0', hclean', hpo', hown⟩ := hstep
  have hlh_eq : localHandles ctx1 rf.envH = localHandles ctx0' rf.envH := by
    simp [localHandles, hveq]
  have hlhex_eq : ∀ s, localHandlesExcept ctx1 rf.envH s = localHandlesExcept ctx0' rf.envH s :=
    fun s => by simp [localHandlesExcept, hveq]
  have hcv_eq : consumeVarHandles rf x n = consumeVarHandles rf0 x n := by
    simp [consumeVarHandles, rf0, RcCtx.get?, ctx0]
  have hget0' : ∀ z, ctx1.get? z = ctx0'.get? z := fun z => by simp [RcCtx.get?, hveq]
  have hclean1 : CleanVars ctx1 := fun u hu => hclean' u (hveq ▸ hu)
  have hpo1 : ParentsOwned ctx1 := fun u hu p hpu => by
    obtain ⟨pv, hpvm, hpvid, hp1, hp2, hp3, hp4⟩ := hpo' u (hveq ▸ hu) p hpu
    exact ⟨pv, hveq ▸ hpvm, hpvid, hp1, hp2, hp3, hp4⟩
  have hsound1 : HandlesRcSound (frameHandles { rf with ctx := ctx1 }) σ.objs := by
    simpa [frameHandles, hlh_eq] using hinv0'.2.2.1
  have hvars1 : ∀ v ∈ ctx1.vars, VarInv v { rf with ctx := ctx1 } σ.objs := by
    intro v hv hvl
    simpa [frameHandles, hlh_eq, hveq] using hinv0'.2.2.2.1 v (hveq ▸ hv) hvl
  refine ⟨?_, ?_, hinv0'.1, ?_, hsound1, hvars1, hclean1, hpo1, ?_⟩
  · have h1 : localHandles ctx1 rf.envH = (List.map (varHandles rf.envH) ctx0'.vars).flatten := by
      simp [localHandles, hveq]
    rw [h1, hcv_eq]
    exact hpl
  · intro s hs
    have h1 : localHandlesExcept ctx1 rf.envH s =
        (List.map (varHandles rf.envH) (ctx0'.vars.filter fun v => v.id != s)).flatten := by
      simp [localHandlesExcept, hveq]
    rw [h1, hcv_eq]
    exact hpex s hs
  · simpa [hveq] using hinv0'.2.1
  · intro v hgx vx' hgx'
    exact hown v hgx vx' (hget0' x ▸ hgx')

private theorem HDecN_skip {bv : BitVec 64} {ty : LcTy} {chk : Bool} {K : HState → Prop}
    {σ : HState} (hnodup : (σ.objs.map LcnfObj.addr).Nodup) (hwf : ∀ o ∈ σ.objs, o.Wf)
    (hcond : ¬ty.needsRc = true ∨ (bv &&& 1#64 ≠ 0#64 ∧ chk = true ∧ ty = .tobject) ∨
      (bv &&& 1#64 = 0#64 ∧ ∃ o ∈ σ.objs, o.addr = bv ∧ o.rc = 0#32)) :
    ∀ n : Nat, K σ → HDecN bv ty chk n K σ := by
  intro n hK
  induction n with
  | zero => exact hK
  | succ k ih =>
    rcases hcond with hnr | ⟨hodd, rfl, rfl⟩ | ⟨hev, o, ho, hoa, horc0⟩
    · have hnr' : (!ty.needsRc) = true := by simp [hnr]
      refine ⟨by simp [HDec1Pre, hnr'], fun σ' hrel => ?_⟩
      simp only [HDec1Rel, hnr', ite_true] at hrel; rw [hrel]; exact ih
    · refine ⟨by simp [HDec1Pre, hodd], fun σ' hrel => ?_⟩
      simp only [HDec1Rel, LcTy.needsRc, Bool.not_true, Bool.false_eq_true, ite_false] at hrel
      split at hrel <;> simp_all
    · by_cases hnr : ty.needsRc = true
      · refine ⟨?_, fun σ' hrel => ?_⟩
        · simp only [HDec1Pre, hnr, Bool.not_true, Bool.false_eq_true, ite_false, hev, ne_eq,
            not_true_eq_false]
          exact ⟨o, ho, hoa, hwf o ho, fun h1 => by rw [horc0] at h1; cases h1⟩
        · simp only [HDec1Rel, hnr, Bool.not_true, Bool.false_eq_true, ite_false, hev, ne_eq,
            not_true_eq_false] at hrel
          rcases hrel with ⟨_, _, _, _, rfl⟩ | ⟨idx, hidx, haddr, hgt, _⟩ | hcold
          · exact ih
          · exfalso
            have hoe := obj_eq_of_addr_nodup hnodup (List.getElem_mem hidx) ho
              (haddr.trans hoa.symm)
            rw [hoe, horc0] at hgt; simp at hgt
          · exfalso
            obtain ⟨obj, hobj, hobja, hobj1⟩ := hcold.2.2.2.2.2.1
            have hoe := obj_eq_of_addr_nodup hnodup hobj ho (hobja.trans hoa.symm)
            rw [hoe, horc0] at hobj1; cases hobj1
      · have hnr' : (!ty.needsRc) = true := by simp [hnr]
        refine ⟨by simp [HDec1Pre, hnr'], fun σ' hrel => ?_⟩
        simp only [HDec1Rel, hnr', ite_true] at hrel; rw [hrel]; exact ih

private theorem bv32_sub_step {rc : BitVec 32} (hbd : rc.toNat < 2 ^ 31 - 1)
    {k : Nat} (hk : k + 1 < rc.toNat) :
    (rc - 1#32) - BitVec.ofNat 32 k = rc - BitVec.ofNat 32 (k + 1) := by
  have : k + 1 < 2 ^ 32 := by omega
  bv_omega

private theorem HDecN_nonCold_run {bv : BitVec 64} {ty : LcTy} {chk : Bool}
    (hne : ty.needsRc = true) (hev : bv &&& 1#64 = 0#64) {idx : Nat} {K : HState → Prop} :
    ∀ (k : Nat) (σ : HState),
      (σ.objs.map LcnfObj.addr).Nodup → ∀ (hidx : idx < σ.objs.length), σ.objs[idx].addr = bv →
      (∀ o ∈ σ.objs, o.Wf) →
      σ.objs[idx].rc.toNat < 2 ^ 31 - 1 → k < σ.objs[idx].rc.toNat →
      K { σ with
          objs := σ.objs.set idx
            (σ.objs[idx].withRc (σ.objs[idx].rc - BitVec.ofNat 32 k)) } →
      HDecN bv ty chk k K σ := by
  intro k
  induction k with
  | zero =>
    intro σ _ hidx _ _ _ _ hK
    have hrc0 : σ.objs[idx].withRc (σ.objs[idx].rc - BitVec.ofNat 32 0) = σ.objs[idx] := by
      cases ho : σ.objs[idx]; simp [LcnfObj.withRc]
    rw [hrc0, List.set_getElem_self] at hK
    exact hK
  | succ k ih =>
    intro σ hnodup hidx haddr hwf hbd hlt hK
    have hgt1 : 1 < σ.objs[idx].rc.toInt := by
      have h0 : 0 ≤ σ.objs[idx].rc.toInt := by
        rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      have : σ.objs[idx].rc.toInt = ↑σ.objs[idx].rc.toNat := by
        rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      omega
    have hne1 : σ.objs[idx].rc ≠ 1#32 := fun h => by
      rw [h] at hgt1; simp at hgt1
    refine ⟨?_, fun σ' hrel => ?_⟩
    · simp only [HDec1Pre, hne, Bool.not_true, Bool.false_eq_true, ite_false, hev, ne_eq,
        not_true_eq_false]
      exact ⟨σ.objs[idx], List.getElem_mem hidx, haddr, hwf _ (List.getElem_mem hidx),
        fun h => absurd h hne1⟩
    · simp only [HDec1Rel, hne, Bool.not_true, Bool.false_eq_true, ite_false, hev, ne_eq,
        not_true_eq_false] at hrel
      rcases hrel with ⟨o0, ho0, h0a, h0rc, _⟩ | ⟨j, hj, hja, _, rfl⟩ | hcold
      · exfalso
        have hoe := obj_eq_of_addr_nodup hnodup ho0 (List.getElem_mem hidx) (h0a.trans haddr.symm)
        rw [hoe] at h0rc; rw [h0rc] at hlt; simp at hlt
      · have hj_eq : j = idx := nodup_map_getElem_inj hnodup hj hidx (hja.trans haddr.symm)
        subst j
        have hidx' : idx < (σ.objs.set idx
            (σ.objs[idx].withRc (σ.objs[idx].rc - 1#32))).length := by
          simp only [List.length_set]; exact hidx
        have hnodup' : ((σ.objs.set idx
            (σ.objs[idx].withRc (σ.objs[idx].rc - 1#32))).map LcnfObj.addr).Nodup := by
          rw [list_map_addr_set_eq hidx
            (rfl : (σ.objs[idx].withRc (σ.objs[idx].rc - 1#32)).addr = σ.objs[idx].addr)]
          exact hnodup
        have hwf' : ∀ o ∈ σ.objs.set idx (σ.objs[idx].withRc (σ.objs[idx].rc - 1#32)), o.Wf := by
          intro o ho; rw [list_mem_set_iff hidx] at ho
          rcases ho with rfl | ⟨j, hj, _, rfl⟩
          · exact lcnfObj_wf_withRc (hwf _ (List.getElem_mem hidx)) (by
              have hle1 : (1#32 : BitVec 32) ≤ σ.objs[idx].rc := by
                rw [BitVec.le_def]; simp; omega
              rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub_of_le hle1]
              simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
              split <;> omega)
          · exact hwf _ (List.getElem_mem hj)
        have hrc_sub := rc_sub_nat_eq hbd hgt1
        have hsub_step := bv32_sub_step hbd hlt
        refine ih _ hnodup' hidx' (by simp [LcnfObj.withRc, haddr]) hwf' ?_ ?_ ?_
        · simp only [List.getElem_set_self, LcnfObj.withRc, hrc_sub]; omega
        · simp only [List.getElem_set_self, LcnfObj.withRc, hrc_sub]; omega
        · simpa [List.set_set, LcnfObj.withRc, hsub_step] using hK
      · exfalso
        obtain ⟨o1, ho1, h1a, h1rc⟩ := hcold.2.2.2.2.2.1
        have hoe := obj_eq_of_addr_nodup hnodup ho1 (List.getElem_mem hidx) (h1a.trans haddr.symm)
        rw [hoe] at h1rc; exact hne1 h1rc

private theorem dec_rc'_facts {rc : BitVec 32} {n : Nat} (hn : 0 < n) (hnlt : n < rc.toNat)
    (hbd : rc.toNat < 2 ^ 31 - 1) :
    let rc' := rc - BitVec.ofNat 32 n
    BitVec.ofNat 32 n ≤ rc ∧ rc'.toNat = rc.toNat - n ∧ rc'.toNat < 2 ^ 31 - 1 ∧
      0 < rc'.toInt ∧ rc ≠ 0#32 ∧ rc' ≠ 0#32 := by
  intro rc'
  have hle : BitVec.ofNat 32 n ≤ rc := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
    omega
  have hnat : rc'.toNat = rc.toNat - n := by
    rw [show rc' = rc - BitVec.ofNat 32 n from rfl, BitVec.toNat_sub_of_le hle,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
  have hlt' : rc'.toNat < 2 ^ 31 - 1 := by omega
  have hpos' : 0 < rc'.toInt := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  exact ⟨hle, hnat, hlt', hpos',
    fun h => by rw [h] at hnlt; simp at hnlt, fun h => by rw [h] at hpos'; simp at hpos'⟩

private theorem dec_heap_sound_vars {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx)
    {x n : Nat} (hn : 0 < n) {v : RcVar} (hget : rf.ctx.get? x = some v)
    (hno : v.noRc = false) (hpers : v.persistent = false)
    {bv : BitVec 64} (henvh : rf.envH x = some (v.ty, .i64 bv)) (hev : bv &&& 1#64 = 0#64)
    {idx : Nat} (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    (hnlt : n < σ.objs[idx].rc.toNat)
    {ctx1 : RcCtx} (hcons : rf.ctx.consumeVar x n = .ok ctx1)
    (hperm_lh : (localHandles rf.ctx rf.envH).Perm
      (localHandles ctx1 rf.envH ++ consumeVarHandles rf x n))
    (hclean1 : CleanVars ctx1) (hnd1 : (ctx1.vars.map RcVar.id).Nodup)
    (hpo1 : ParentsOwned ctx1)
    (hvars1 : ∀ u ∈ ctx1.vars, VarInv u { rf with ctx := ctx1 } σ.objs) :
    let rc' := σ.objs[idx].rc - BitVec.ofNat 32 n
    let σ' : HState := { σ with objs := σ.objs.set idx (σ.objs[idx].withRc rc') }
    let rf' : RcFrame := { rf with ctx := ctx1 }
    HeapClean rt σ' ∧ HandlesRcSound (frameHandles rf') σ'.objs ∧
    (∀ u ∈ ctx1.vars, VarInv u rf' σ'.objs) ∧
    (∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ σ'.objs,
      ObjDataEq q q' ∧ (q.rc = 0#32 → q'.rc = 0#32) ∧
      (0 < q.rc.toInt → 0 < q'.rc.toInt) ∧ (q'.rc = 0#32 → q.rc = 0#32)) ∧
    (∀ a, nonPersistRefs σ'.objs a = nonPersistRefs σ.objs a) ∧
    (∀ a, (frameHandles rf').count a + (if a = bv then n else 0) = (frameHandles rf).count a) := by
  intro rc' σ' rf'
  have ⟨hheap, hnodup, hsound, _, _⟩ := hinv
  have hwf_all := hheap.1.2.1
  have hnodup_objs := hheap.2
  have hrc_all := hheap.1.2.2.2.2
  have hbd_idx := hrc_all _ (List.getElem_mem hidx)
  have hrc_pos : 0 < σ.objs[idx].rc.toInt :=
    rc_toInt_pos_of_ne_zero (hwf_all _ (List.getElem_mem hidx)).2.2.1
      (fun h => by rw [h] at hnlt; simp at hnlt)
  obtain ⟨_, hrc'_nat, hrc'_lt, hrc'_pos, hrc_nz, hrc'_nz⟩ := dec_rc'_facts hn hnlt hbd_idx
  change 0 < rc'.toInt at hrc'_pos
  change rc'.toNat = σ.objs[idx].rc.toNat - n at hrc'_nat
  obtain ⟨hheap', hmap, hnpre⟩ := heapClean_set_withRc hheap hidx (Int.le_of_lt hrc'_pos) hrc'_lt
    ⟨fun h => absurd h hrc_nz, fun h => absurd h hrc'_nz⟩ (fun _ => hrc'_pos)
  change ∀ a, nonPersistRefs σ'.objs a = nonPersistRefs σ.objs a at hnpre
  have hnodup_objs' := hheap'.2
  have hcons_h : consumeVarHandles rf x n = List.replicate n bv := by
    have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
    have hbev : (bv &&& 1#64 == 0#64) = true := beq_iff_eq.mpr hev
    simp [consumeVarHandles, hget, hno, hpers, hn0, henvh, Word.i64, Word.toBV64?, hbev]
  have hcnt_f : ∀ a, (frameHandles rf').count a + (if a = bv then n else 0) =
      (frameHandles rf).count a := by
    intro a
    have hp := hperm_lh.count_eq a
    rw [List.count_append, hcons_h] at hp
    simp only [frameHandles, rf', List.count_append]
    by_cases hab : bv = a
    · subst hab
      simp only [List.count_replicate, beq_self_eq_true, ite_true] at hp ⊢
      omega
    · have hrc0 : (List.replicate n bv).count a = 0 := by
        rw [List.count_eq_zero]
        intro hm
        exact hab (List.eq_of_mem_replicate hm).symm
      rw [hrc0, Nat.add_zero] at hp
      simp only [Ne.symm hab, ite_false]
      omega
  have hsound' : HandlesRcSound (frameHandles rf') σ'.objs := by
    refine ⟨?_, ?_⟩
    · intro p hp hp0 f hf hevf
      dsimp only [σ'] at hp; rw [list_mem_set_iff hidx] at hp
      rcases hp with rfl | ⟨j, hj, _, rfl⟩
      · simp [LcnfObj.withRc] at hp0; rw [hp0] at hrc'_pos; simp at hrc'_pos
      · obtain ⟨q, hq, hqa, hq0⟩ := hsound.1 _ (List.getElem_mem hj) hp0 f hf hevf
        obtain ⟨q', hq', hdeq, h0, _⟩ := hmap q hq (hwf_all q hq)
        exact ⟨q', hq', hdeq.1.trans hqa, h0 hq0⟩
    · intro q hq hqpos
      dsimp only [σ'] at hq; rw [list_mem_set_iff hidx] at hq
      rcases hq with rfl | ⟨j, hj, hji, rfl⟩
      · simp only [LcnfObj.withRc]
        have hb := hsound.2 _ (List.getElem_mem hidx) hrc_pos
        have hn_a := hnpre σ.objs[idx].addr
        have hc_a := hcnt_f bv
        rw [haddr] at hb hn_a ⊢
        simp only [ite_true] at hc_a
        omega
      · have hjne : σ.objs[j].addr ≠ bv := fun h =>
          hji (nodup_map_getElem_inj hnodup_objs hj hidx (h.trans haddr.symm))
        have hb := hsound.2 _ (List.getElem_mem hj) hqpos
        have hn_a := hnpre σ.objs[j].addr
        have hc_a := hcnt_f σ.objs[j].addr
        simp only [ite_eq_right hjne] at hc_a
        omega
  have hmap_rc : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ σ'.objs,
      q'.addr = q.addr ∧ q'.childFields = q.childFields ∧
      (q.rc = 0#32 → q'.rc = 0#32) ∧ (0 < q.rc.toInt → q'.rc ≠ 0#32) := by
    intro q hq hqwf
    obtain ⟨q', hq', hdeq, h0, hpos, _⟩ := hmap q hq hqwf
    exact ⟨q', hq', hdeq.1, objDataEq_childFields hdeq, h0, fun hp h0' => by
      have := hpos hp; simp [h0'] at this⟩
  have howned' : ∀ pv ∈ ctx1.vars, pv.noRc = false → pv.persistent = false →
      pv.resetTok = false → 0 < pv.owned → ∃ ty w, rf'.envH pv.id = some (ty, w) := by
    intro pv hpvm _ _ _ hppos
    obtain ⟨_, wu, _, hwu, _⟩ := hvars1 pv hpvm (by simp [RcVar.isLive, hppos])
    exact ⟨pv.ty, wu, hwu⟩
  have hv_own_le : ¬v.owned < n := by
    intro hlt
    unfold RcCtx.consumeVar at hcons
    simp [hget, hno, hpers, beq_false_of_ne (by omega : n ≠ 0), hlt] at hcons
  have hvars' : ∀ u ∈ ctx1.vars, VarInv u rf' σ'.objs := by
    intro u hu hul
    obtain ⟨pu, wu, hp, hh, hrep, hnon⟩ := hvars1 u hu hul
    have hrep' : ValRep u.ty pu wu σ'.objs := by
      refine valRep_mono_pred (P := fun _ => True)
        (fun q hq hqwf _ => let ⟨q', hq', hdeq, _⟩ := hmap q hq hqwf; ⟨q', hq', hdeq⟩)
        (fun _ _ _ _ _ _ _ => trivial) hrep (fun _ _ _ _ => trivial)
    refine ⟨pu, wu, hp, hh, hrep', fun hns => ?_⟩
    obtain ⟨bvu, hwu, hno_u, hpers_u, hex_u, hbor_u⟩ := hnon hns
    refine ⟨bvu, hwu, hno_u, fun hp' hev' => ?_, fun hex' => ?_, fun hn0' hp0' hb0' hevu => ?_⟩
    · obtain ⟨q, hq, hqa, hq0⟩ := hpers_u hp' hev'
      obtain ⟨q', hq', hdeq, h0, _⟩ := hmap q hq (hwf_all q hq)
      exact ⟨q', hq', hdeq.1.trans hqa, h0 hq0⟩
    · obtain ⟨hx1, hx2, hx3, hxo⟩ := hex_u hex'
      refine ⟨hx1, hx2, hx3, fun hevu => ?_⟩
      obtain ⟨o_u, ho_u, ho_ua, ho_urc⟩ := hxo hevu
      have hu_ne : u.id ≠ x := by
        intro hux
        have hgu := rcCtx_get?_of_mem hnd1 hu
        obtain ⟨w0, hw0, _, _, _, _, _, _, hw0_ex⟩ :=
          consumeVar_get?_live_back hnodup hclean hcons u.id hgu hul
        have hweq : w0 = v := by have h := hw0; rw [hux, hget] at h; cases h; rfl
        have hw0_ex' := (hw0_ex hex').2 hux
        rcases hw0_ex' with h0 | hsum
        · omega
        · obtain ⟨_, _, _, _, _, hnon_w0⟩ := hinv.2.2.2.1 v (RcCtx.get?_mem hget).1
            (by simp [RcVar.isLive]; omega)
          have hns_v : ¬v.ty.isScalar = true := fun hs => by
            have := (hclean v (RcCtx.get?_mem hget).1).1.2 hs; rw [hno] at this; cases this
          obtain ⟨_, _, _, _, hex_v, _⟩ := hnon_w0 hns_v
          have hv_own1 := (hex_v (hweq ▸ (hw0_ex hex').1)).2.2.1
          rw [hweq, hv_own1] at hsum
          omega
      have hbne : bvu ≠ bv := by
        intro heqb
        have hrt_v := (hclean v (RcCtx.get?_mem hget).1).2.2.2.2
        have hbev : (bv &&& 1#64 == 0#64) = true := beq_iff_eq.mpr hev
        have hvh_v : (varHandles rf.envH v).count bv = v.owned := by
          simp [varHandles, hno, hpers, hrt_v, beq_false_of_ne (by omega : v.owned ≠ 0),
            (RcCtx.get?_mem hget).2 ▸ henvh, Word.i64, Word.toBV64?, hbev]
        have hgu := rcCtx_get?_of_mem hnd1 hu
        obtain ⟨w0, hw0, _, hw0_no, hw0_ps, _, hw0_le, _, _⟩ :=
          consumeVar_get?_live_back hnodup hclean hcons u.id hgu hul
        have hw0_id : w0.id = u.id := (RcCtx.get?_mem hw0).2
        have hw0_mem := (RcCtx.get?_mem hw0).1
        have hw0_rt := (hclean w0 hw0_mem).2.2.2.2
        have hw0_own_pos : 0 < w0.owned := by omega
        have henv_w0 : rf.envH w0.id = some (u.ty, .i64 bv) := by
          rw [hw0_id, hh, hwu, heqb]
        have hw0_vh : 1 ≤ (varHandles rf.envH w0).count bv := by
          have hnz : w0.owned ≠ 0 := by omega
          simp [varHandles, hw0_no, hx1, hw0_ps, hx2, hw0_rt, beq_false_of_ne hnz,
            henv_w0, Word.i64, Word.toBV64?, hbev]
          omega
        have hsub_w0 : (varHandles rf.envH w0).Sublist
            (localHandlesExcept rf.ctx rf.envH v.id) := by
          simp only [localHandlesExcept]
          exact List.sublist_flatten_of_mem (List.mem_map.mpr
            ⟨w0, List.mem_filter.mpr ⟨hw0_mem, bne_iff_ne.mpr
              (by rw [hw0_id, (RcCtx.get?_mem hget).2]; exact hu_ne)⟩, rfl⟩)
        have hlh := localHandles_count_eq_add hnodup rf.envH (RcCtx.get?_mem hget).1 bv
        have hs := hsound.2 o_u ho_u (by rw [ho_urc]; decide)
        rw [ho_urc] at hs
        simp only [frameHandles, List.count_append, ho_ua, heqb, BitVec.toNat_ofNat] at hs
        have hcle := hsub_w0.count_le bv
        rw [(RcCtx.get?_mem hget).2] at hlh hcle
        omega
      exact ⟨o_u, obj_set_mem_of_ne hidx _ ho_u (by rw [ho_ua, haddr]; exact hbne), ho_ua, ho_urc⟩
    · obtain ⟨_, hbk2⟩ := hbor_u hn0' hp0' hb0' hevu
      have hbk2' : Backed σ'.objs ((match u.parent? with
          | none => []
          | some p => match rf'.envH p with
            | some (_, w) => match w.toBV64? with | some bp => [bp] | none => []
            | none => []) ++ (rf'.extH ++ rf'.ghostH)) bvu := by
        cases hpar : u.parent? with
        | none =>
          rw [hpar] at hbk2; dsimp only at hbk2 ⊢
          exact backed_mono_rc_pos hmap_rc hwf_all (fun _ hr => hr) hbk2
        | some p =>
          rw [hpar] at hbk2; dsimp only at hbk2 ⊢
          obtain ⟨pv, hpvm, hpvid, hp1, hp2, hp3, hp_bk⟩ := hbk2
          exact backed_mono_rc_pos hmap_rc hwf_all (fun _ hr => hr) hp_bk
      refine ⟨varInv_backed_parent hheap'.1.2.1 howned' hclean1 hpo1 hu hbk2', ?_⟩
      cases hpar : u.parent? with
      | none =>
        rw [hpar] at hbk2; dsimp only at hbk2 ⊢
        exact backed_mono_rc_pos hmap_rc hwf_all (fun _ hr => hr) hbk2
      | some p =>
        rw [hpar] at hbk2; dsimp only at hbk2 ⊢
        obtain ⟨pv, hpvm, hpvid, hp1, hp2, hp3, hp_bk⟩ := hbk2
        exact ⟨pv, hpvm, hpvid, hp1, hp2, hp3,
          backed_mono_rc_pos hmap_rc hwf_all (fun _ hr => hr) hp_bk⟩
  exact ⟨hheap', hsound', hvars', hmap, hnpre, hcnt_f⟩

private theorem dec_sp_target_info {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) (hsth : SharedTargetsHeap rf) (hsbp : SharedBoolPreds rf.ctx)
    {x n : Nat} {ctx1 : RcCtx} (hcons : rf.ctx.consumeVar x n = .ok ctx1)
    {p : Nat × Nat} (hp : p ∈ ctx1.sharedPreds) {vs1 : RcVar} (hgs1 : ctx1.get? p.2 = some vs1)
    (hsno : vs1.noRc = false) (hspers : vs1.persistent = false) :
    ∃ (_hp0 : p ∈ rf.ctx.sharedPreds) (vb0 vs0 : RcVar) (bvs : BitVec 64),
      rf.ctx.get? p.1 = some vb0 ∧ rf.ctx.get? p.2 = some vs0 ∧ vb0.isLive = true ∧
      vs0.noRc = false ∧ vs0.persistent = false ∧ vs0.ty = vs1.ty ∧
      rf.envH p.2 = some (vs0.ty, .i64 bvs) ∧ bvs &&& 1#64 = 0#64 := by
  have hnodup := hinv.2.1
  have hp0 := consumeVar_sharedPreds_sub hcons p hp
  obtain ⟨vb0, hgb0, hvb0_no⟩ := hsbp p hp0
  have hvb0_live : vb0.isLive = true := by simp [RcVar.isLive, hvb0_no]
  have hflg_s := consumeVar_preserves_flags hnodup hcons p.2
  cases hg0 : rf.ctx.get? p.2 with
  | none => rw [hg0, hgs1] at hflg_s; cases hflg_s
  | some w0 =>
    rw [hg0, hgs1] at hflg_s
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hflg_s
    have hno0 : w0.noRc = false := hflg_s.1.symm.trans hsno
    have hps0 : w0.persistent = false := hflg_s.2.1.symm.trans hspers
    obtain ⟨bvs, henvs0, hevs⟩ := hsth p hp0 w0 hg0 hno0
    exact ⟨hp0, vb0, w0, bvs, hgb0, rfl, hvb0_live, hno0, hps0, hflg_s.2.2.symm, henvs0, hevs⟩

private theorem dec_sp_tag0_back {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx)
    {x n : Nat} {ctx1 : RcCtx} (hcons : rf.ctx.consumeVar x n = .ok ctx1)
    {p : Nat × Nat} (hp0 : p ∈ rf.ctx.sharedPreds) {vb0 vs0 vs1 : RcVar} {bvs : BitVec 64}
    (hgb0 : rf.ctx.get? p.1 = some vb0) (hgs0 : rf.ctx.get? p.2 = some vs0)
    (hvb0_live : vb0.isLive = true) (hvs0_no : vs0.noRc = false) (hvs0_ps : vs0.persistent = false)
    (hgs1 : ctx1.get? p.2 = some vs1) (hspos : 0 < vs1.owned)
    (henvs0 : rf.envH p.2 = some (vs0.ty, .i64 bvs))
    (htag : (rf.envP p.1).bind PVal.tag? = some 0) :
    vs1.owned ≤ vs0.owned ∧
    nonPersistRefs σ.objs bvs +
      (localHandlesExcept rf.ctx rf.envH p.2 ++ rf.extH ++ rf.ghostH).count bvs = 0 ∧
    ∃ o_s ∈ σ.objs, o_s.addr = bvs ∧ o_s.rc.toNat = vs0.owned := by
  have hl_s1 : vs1.isLive = true := by simp [RcVar.isLive, hspos]
  obtain ⟨w0, hw0, _, _, _, _, hw0_le, _⟩ :=
    consumeVar_get?_live_back hinv.2.1 hclean hcons p.2 hgs1 hl_s1
  have hweq : w0 = vs0 := by have h := hw0.symm.trans hgs0; cases h; rfl
  subst w0
  obtain ⟨bvs', henvs', _, hrest⟩ :=
    (hinv.2.2.2.2 p hp0 vb0 vs0 hgb0 hgs0 hvb0_live hvs0_no hvs0_ps).1 htag
  have hbeq : bvs' = bvs := by have h := henvs'.symm.trans henvs0; cases h; rfl
  subst bvs'
  exact ⟨hw0_le, hrest (by omega)⟩

private theorem dec_sp_tag1_back {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx)
    {x n : Nat} {ctx1 : RcCtx} (hcons : rf.ctx.consumeVar x n = .ok ctx1)
    {p : Nat × Nat} (hp0 : p ∈ rf.ctx.sharedPreds) {vb0 vs0 vs1 : RcVar} {bvs : BitVec 64}
    (hgb0 : rf.ctx.get? p.1 = some vb0) (hgs0 : rf.ctx.get? p.2 = some vs0)
    (hvb0_live : vb0.isLive = true) (hvs0_no : vs0.noRc = false) (hvs0_ps : vs0.persistent = false)
    (hgs1 : ctx1.get? p.2 = some vs1) (hspos : 0 < vs1.owned)
    (henvs0 : rf.envH p.2 = some (vs0.ty, .i64 bvs))
    (htag : (rf.envP p.1).bind PVal.tag? = some 1) :
    vs1.owned ≤ vs0.owned ∧
    ∃ o_s ∈ σ.objs, o_s.addr = bvs ∧ (o_s.rc = 0#32 ∨ vs0.owned < o_s.rc.toNat) := by
  have hl_s1 : vs1.isLive = true := by simp [RcVar.isLive, hspos]
  obtain ⟨w0, hw0, _, _, _, _, hw0_le, _⟩ :=
    consumeVar_get?_live_back hinv.2.1 hclean hcons p.2 hgs1 hl_s1
  have hweq : w0 = vs0 := by have h := hw0.symm.trans hgs0; cases h; rfl
  subst w0
  obtain ⟨bvs', henvs', _, o_s, ho_s, ho_sa', horc⟩ :=
    (hinv.2.2.2.2 p hp0 vb0 vs0 hgb0 hgs0 hvb0_live hvs0_no hvs0_ps).2 htag (by omega)
  have hbeq : bvs' = bvs := by have h := henvs'.symm.trans henvs0; cases h; rfl
  exact ⟨hw0_le, o_s, ho_s, ho_sa'.trans hbeq, horc⟩

private theorem dec_sp_ne_owned_eq {rf : RcFrame} {ctx1 : RcCtx}
    (hnodup : (rf.ctx.vars.map RcVar.id).Nodup) (hclean : CleanVars rf.ctx)
    (hnd1 : (ctx1.vars.map RcVar.id).Nodup) (hclean1 : CleanVars ctx1)
    {p2 : Nat} {vs0 vs1 : RcVar} {bvs : BitVec 64}
    (hgs0 : rf.ctx.get? p2 = some vs0) (hgs1 : ctx1.get? p2 = some vs1)
    (hvs0_no : vs0.noRc = false) (hvs0_ps : vs0.persistent = false)
    (hsno : vs1.noRc = false) (hspers : vs1.persistent = false)
    (hle : vs1.owned ≤ vs0.owned) (hspos : 0 < vs1.owned)
    (henvs0 : rf.envH p2 = some (vs0.ty, .i64 bvs)) (hvs0_ty : vs0.ty = vs1.ty)
    (hevs : bvs &&& 1#64 = 0#64)
    (hlhc : (localHandles rf.ctx rf.envH).count bvs = (localHandles ctx1 rf.envH).count bvs)
    (hpex : (localHandlesExcept rf.ctx rf.envH p2).count bvs =
      (localHandlesExcept ctx1 rf.envH p2).count bvs) :
    vs1.owned = vs0.owned := by
  have hlh0 := localHandles_count_eq_add hnodup rf.envH (RcCtx.get?_mem hgs0).1 bvs
  have hlh1 := localHandles_count_eq_add hnd1 rf.envH (RcCtx.get?_mem hgs1).1 bvs
  have hrt0 := (hclean vs0 (RcCtx.get?_mem hgs0).1).2.2.2.2
  have hrt1 := (hclean1 vs1 (RcCtx.get?_mem hgs1).1).2.2.2.2
  have hevs_b : (bvs &&& 1#64 == 0#64) = true := beq_iff_eq.mpr hevs
  have hvh0 : (varHandles rf.envH vs0).count bvs = vs0.owned := by
    have : vs0.owned ≠ 0 := by omega
    simp [varHandles, hvs0_no, hvs0_ps, hrt0, beq_false_of_ne this,
      (RcCtx.get?_mem hgs0).2 ▸ henvs0, Word.i64, Word.toBV64?, hevs_b]
  have hvh1 : (varHandles rf.envH vs1).count bvs = vs1.owned := by
    have : vs1.owned ≠ 0 := by omega
    simp [varHandles, hsno, hspers, hrt1, beq_false_of_ne this,
      (RcCtx.get?_mem hgs1).2 ▸ hvs0_ty ▸ henvs0, Word.i64, Word.toBV64?, hevs_b]
  rw [(RcCtx.get?_mem hgs0).2, hvh0] at hlh0
  rw [(RcCtx.get?_mem hgs1).2, hvh1] at hlh1
  omega

private theorem dec_sharedPredInv {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx)
    (hsth : SharedTargetsHeap rf) (hsbp : SharedBoolPreds rf.ctx)
    {x n : Nat} (hn : 0 < n) {v : RcVar} (hget : rf.ctx.get? x = some v)
    (hno : v.noRc = false) (hpers : v.persistent = false)
    {bv : BitVec 64} (henvh : rf.envH x = some (v.ty, .i64 bv)) (hev : bv &&& 1#64 = 0#64)
    {idx : Nat} (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    (hnlt : n < σ.objs[idx].rc.toNat)
    {ctx1 : RcCtx} (hcons : rf.ctx.consumeVar x n = .ok ctx1)
    (hsh_dec : n < v.owned ∨ ∀ p ∈ rf.ctx.sharedPreds, ∀ vb vt,
      rf.ctx.get? p.1 = some vb → rf.ctx.get? p.2 = some vt →
      (!vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 || p.2 == x || vt.excl) = true)
    (hclean1 : CleanVars ctx1) (hnd1 : (ctx1.vars.map RcVar.id).Nodup)
    (hperm_ex : ∀ s ≠ x, (localHandlesExcept rf.ctx rf.envH s).Perm
      (localHandlesExcept ctx1 rf.envH s ++ consumeVarHandles rf x n))
    (hown_x : ∀ v0, rf.ctx.get? x = some v0 → ∀ vx', ctx1.get? x = some vx' →
      vx'.owned = (if v0.noRc || v0.persistent || n == 0 then v0.owned else v0.owned - n)) :
    let rc' := σ.objs[idx].rc - BitVec.ofNat 32 n
    let σ' : HState := { σ with objs := σ.objs.set idx (σ.objs[idx].withRc rc') }
    (∀ a, nonPersistRefs σ'.objs a = nonPersistRefs σ.objs a) →
    (∀ a, (frameHandles { rf with ctx := ctx1 }).count a + (if a = bv then n else 0) =
      (frameHandles rf).count a) →
    (∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ σ'.objs,
      ObjDataEq q q' ∧ (q.rc = 0#32 → q'.rc = 0#32) ∧
      (0 < q.rc.toInt → 0 < q'.rc.toInt) ∧ (q'.rc = 0#32 → q.rc = 0#32)) →
    SharedPredInv { rf with ctx := ctx1 } σ'.objs := by
  intro rc' σ' hnpre hcnt_f hmap p hp vb1 vs1 hgb1 hgs1 _ hsno hspers
  have ⟨hheap, hnodup, hsound, hvars, hsp⟩ := hinv
  have hwf_all := hheap.1.2.1
  have hnodup_objs := hheap.2
  have hnodup_objs' : (σ'.objs.map LcnfObj.addr).Nodup := by
    dsimp only [σ']
    rw [list_map_addr_set_eq hidx (rfl : (σ.objs[idx].withRc rc').addr = σ.objs[idx].addr)]
    exact hnodup_objs
  have hrc_bd := hheap.1.2.2.2.2 _ (List.getElem_mem hidx)
  obtain ⟨_, hrc'_nat, _, _, _, _⟩ := dec_rc'_facts hn hnlt hrc_bd
  change rc'.toNat = σ.objs[idx].rc.toNat - n at hrc'_nat
  have hn0_b : (n == 0) = false := beq_false_of_ne (by omega)
  have hv_own_le : ¬v.owned < n := fun hlt => by
    unfold RcCtx.consumeVar at hcons; simp [hget, hno, hpers, hn0_b, hlt] at hcons
  obtain ⟨hp0, vb0, vs0, bvs, hgb0, hgs0, hvb0_live, hvs0_no, hvs0_ps, hvs0_ty, henvs0, hevs⟩ :=
    dec_sp_target_info hinv hsth hsbp hcons hp hgs1 hsno hspers
  have henvs : rf.envH p.2 = some (vs1.ty, .i64 bvs) := hvs0_ty ▸ henvs0
  have hcons_h : consumeVarHandles rf x n = List.replicate n bv := by
    have hbev : (bv &&& 1#64 == 0#64) = true := beq_iff_eq.mpr hev
    simp [consumeVarHandles, hget, hno, hpers, hn0_b, henvh, Word.i64, Word.toBV64?, hbev]
  have hrt_v := (hclean v (RcCtx.get?_mem hget).1).2.2.2.2
  have hbev : (bv &&& 1#64 == 0#64) = true := beq_iff_eq.mpr hev
  have hvh_v : (varHandles rf.envH v).count bv = v.owned := by
    simp [varHandles, hno, hpers, hrt_v, beq_false_of_ne (by omega : v.owned ≠ 0),
      (RcCtx.get?_mem hget).2 ▸ henvh, Word.i64, Word.toBV64?, hbev]
  have h_sub_v_ex : p.2 ≠ x →
      (varHandles rf.envH v).Sublist (localHandlesExcept rf.ctx rf.envH p.2) :=
    fun hpx => by
      simp only [localHandlesExcept]
      exact List.sublist_flatten_of_mem (List.mem_map.mpr ⟨v, List.mem_filter.mpr
        ⟨(RcCtx.get?_mem hget).1,
          bne_iff_ne.mpr (by rw [(RcCtx.get?_mem hget).2]; exact Ne.symm hpx)⟩, rfl⟩)
  have h_px_eq : p.2 = x → vs0 = v ∧ bvs = bv := fun hpx =>
    ⟨by have h := hgs0.symm.trans (hpx ▸ hget); cases h; rfl, by
      have h1 := congrArg (Option.bind · (fun q => q.2.toBV64?))
        (henvs0.symm.trans (hpx ▸ henvh))
      simpa [Word.i64, Word.toBV64?] using h1⟩
  refine ⟨fun htag => ⟨bvs, henvs, hevs, fun hspos => ?_⟩, fun htag hspos => ?_⟩
  · obtain ⟨hw0_le, hc0, o_s, ho_s, ho_sa, ho_src⟩ :=
      dec_sp_tag0_back hinv hclean hcons hp0 hgb0 hgs0 hvb0_live hvs0_no hvs0_ps hgs1 hspos
        henvs0 htag
    by_cases hpx : p.2 = x
    · obtain ⟨hvs0_eq, hb_eq⟩ := h_px_eq hpx
      have ho_seq : o_s = σ.objs[idx] :=
        obj_eq_of_addr_nodup hnodup_objs ho_s (List.getElem_mem hidx)
          (ho_sa.trans (hb_eq ▸ haddr.symm))
      subst o_s
      have hown1 : vs1.owned = v.owned - n := by
        have h1 := hown_x v hget vs1 (hpx ▸ hgs1)
        simp [hno, hpers, hn0_b] at h1; exact h1
      have hlh0 := localHandles_count_eq_add hnodup rf.envH (RcCtx.get?_mem hgs0).1 bvs
      have hlh1 := localHandles_count_eq_add hnd1 rf.envH (RcCtx.get?_mem hgs1).1 bvs
      have hrt_1 : vs1.resetTok = false := (hclean1 vs1 (RcCtx.get?_mem hgs1).1).2.2.2.2
      have hvs1_vh : (varHandles rf.envH vs1).count bvs = vs1.owned := by
        have : vs1.owned ≠ 0 := by omega
        have hevs_b : (bvs &&& 1#64 == 0#64) = true := beq_iff_eq.mpr hevs
        simp [varHandles, hsno, hspers, hrt_1, beq_false_of_ne this,
          (RcCtx.get?_mem hgs1).2 ▸ henvs, Word.i64, Word.toBV64?, hevs_b]
      have hvh_s0 : (varHandles rf.envH vs0).count bvs = vs0.owned := by
        rw [hvs0_eq, hb_eq]; exact hvh_v
      have hvs0_own : vs0.owned = v.owned := by rw [hvs0_eq]
      have hc_bvs := hcnt_f bvs
      have hif_eq : (if bvs = bv then n else 0) = n := ite_eq_left hb_eq
      simp only [frameHandles, List.count_append, hif_eq] at hc_bvs
      rw [(RcCtx.get?_mem hgs0).2, hvh_s0] at hlh0
      rw [(RcCtx.get?_mem hgs1).2, hvs1_vh] at hlh1
      simp only [List.count_append] at hc0 ⊢
      refine ⟨by rw [hnpre bvs]; omega, σ.objs[idx].withRc rc',
        (list_mem_set_iff hidx).mpr (Or.inl rfl), haddr.trans hb_eq.symm, ?_⟩
      simp [LcnfObj.withRc]; rw [hrc'_nat]; omega
    · have hne_bv : bvs ≠ bv := fun heq => by
        have hle := (h_sub_v_ex hpx).count_le bv
        rw [heq] at hc0; simp only [List.count_append] at hc0; omega
      have hpex := (hperm_ex p.2 hpx).count_eq bvs
      have hcr : (List.replicate n bv).count bvs = 0 :=
        List.count_eq_zero.mpr fun hm => hne_bv (List.eq_of_mem_replicate hm)
      rw [List.count_append, hcons_h, hcr, Nat.add_zero] at hpex
      have hc_bvs := hcnt_f bvs
      simp only [frameHandles, List.count_append, ite_eq_right hne_bv] at hc_bvs
      have hown_eq := dec_sp_ne_owned_eq hnodup hclean hnd1 hclean1 hgs0 hgs1 hvs0_no hvs0_ps
        hsno hspers hw0_le hspos henvs0 hvs0_ty hevs (by omega) hpex
      simp only [List.count_append] at hc0 ⊢
      refine ⟨by rw [hnpre bvs]; omega, o_s,
        obj_set_mem_of_ne hidx _ ho_s (by rw [ho_sa, haddr]; exact hne_bv),
        ho_sa, ho_src.trans hown_eq.symm⟩
  · obtain ⟨hw0_le, o_s, ho_s, ho_sa, horc⟩ :=
      dec_sp_tag1_back hinv hclean hcons hp0 hgb0 hgs0 hvb0_live hvs0_no hvs0_ps hgs1 hspos
        henvs0 htag
    refine ⟨bvs, henvs, hevs, ?_⟩
    by_cases hpx : p.2 = x
    · obtain ⟨hvs0_eq, hb_eq⟩ := h_px_eq hpx
      have ho_seq : o_s = σ.objs[idx] :=
        obj_eq_of_addr_nodup hnodup_objs ho_s (List.getElem_mem hidx)
          (ho_sa.trans (hb_eq ▸ haddr.symm))
      rw [ho_seq] at horc
      have hown1 : vs1.owned = v.owned - n := by
        have h1 := hown_x v hget vs1 (hpx ▸ hgs1)
        simp [hno, hpers, hn0_b] at h1; exact h1
      refine ⟨σ.objs[idx].withRc rc', (list_mem_set_iff hidx).mpr (Or.inl rfl),
        haddr.trans hb_eq.symm, ?_⟩
      rcases horc with h0 | hlt
      · exfalso; rw [h0] at hnlt; simp at hnlt
      · right; simp [LcnfObj.withRc]; rw [hrc'_nat]; rw [hvs0_eq] at hlt; omega
    · by_cases heqb : bvs = bv
      · have ho_seq : o_s = σ.objs[idx] :=
          obj_eq_of_addr_nodup hnodup_objs ho_s (List.getElem_mem hidx)
            (ho_sa.trans (heqb ▸ haddr.symm))
        rw [ho_seq] at horc
        rcases horc with h0 | hlt
        · exfalso; rw [h0] at hnlt; simp at hnlt
        · have hrt0 := (hclean vs0 (RcCtx.get?_mem hgs0).1).2.2.2.2
          have hevs_b : (bvs &&& 1#64 == 0#64) = true := beq_iff_eq.mpr hevs
          have hvh0 : (varHandles rf.envH vs0).count bvs = vs0.owned := by
            have : vs0.owned ≠ 0 := by omega
            simp [varHandles, hvs0_no, hvs0_ps, hrt0, beq_false_of_ne this,
              (RcCtx.get?_mem hgs0).2 ▸ henvs0, Word.i64, Word.toBV64?, hevs_b]
          have hlh0 := localHandles_count_eq_add hnodup rf.envH (RcCtx.get?_mem hgs0).1 bvs
          rw [(RcCtx.get?_mem hgs0).2, hvh0] at hlh0
          have hs := hsound.2 _ (List.getElem_mem hidx)
            (rc_toInt_pos_of_ne_zero (hwf_all _ (List.getElem_mem hidx)).2.2.1
              (fun h => by rw [h] at hnlt; simp at hnlt))
          simp only [frameHandles, List.count_append, haddr, ← heqb] at hs
          have hle := (h_sub_v_ex hpx).count_le bvs
          have hvh_v_bvs : (varHandles rf.envH v).count bvs = v.owned := by rw [heqb]; exact hvh_v
          rcases hsh_dec with hnv | hall
          · refine ⟨σ.objs[idx].withRc rc', (list_mem_set_iff hidx).mpr (Or.inl rfl),
              haddr.trans heqb.symm, Or.inr (by simp [LcnfObj.withRc]; rw [hrc'_nat]; omega)⟩
          · exfalso
            have hp_ok := hall p hp0 vb0 vs0 hgb0 hgs0
            simp only [hvb0_live, Bool.not_true, hvs0_no, hvs0_ps,
              beq_false_of_ne (by omega : vs0.owned ≠ 0), Bool.false_or,
              beq_false_of_ne hpx] at hp_ok
            obtain ⟨_, _, _, hhu_s, _, hnon_s⟩ :=
              hvars vs0 (RcCtx.get?_mem hgs0).1 (by simp [RcVar.isLive]; omega)
            have hns_s : ¬vs0.ty.isScalar = true := fun hs => by
              have := (hclean vs0 (RcCtx.get?_mem hgs0).1).1.2 hs; rw [hvs0_no] at this; cases this
            obtain ⟨bvx, hwx, _, _, hex_s, _⟩ := hnon_s hns_s
            have hbx : bvx = bvs := by
              have h1 := congrArg (Option.bind · (fun q => q.2.toBV64?))
                (((RcCtx.get?_mem hgs0).2 ▸ henvs0).symm.trans (hwx ▸ hhu_s))
              exact (by simpa [Word.i64, Word.toBV64?] using h1 : bvs = bvx).symm
            obtain ⟨_, _, _, hox⟩ := hex_s hp_ok
            obtain ⟨ox, hox_m, hox_a, hox_rc⟩ := hox (hbx ▸ hevs)
            have hoeq := obj_eq_of_addr_nodup hnodup_objs hox_m (List.getElem_mem hidx)
              (hox_a.trans (hbx.trans (heqb.trans haddr.symm)))
            rw [← hoeq, hox_rc] at hs; simp only [BitVec.toNat_ofNat] at hs; omega
      · obtain ⟨o_s', ho_s', hdeq, h0, _, _⟩ := hmap o_s ho_s (hwf_all o_s ho_s)
        refine ⟨o_s', ho_s', hdeq.1.trans ho_sa, ?_⟩
        rcases horc with h0eq | hlt
        · exact Or.inl (h0 h0eq)
        · right
          have ho_s_eq : o_s' = o_s := obj_eq_of_addr_nodup hnodup_objs' ho_s'
            (obj_set_mem_of_ne hidx _ ho_s (by rw [ho_sa, haddr]; exact heqb)) hdeq.1
          rw [ho_s_eq]; omega

private theorem dec_sharedPredInv_same_heap {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx)
    (hsth : SharedTargetsHeap rf) (hsbp : SharedBoolPreds rf.ctx)
    {x n : Nat} (_hn : 0 < n) {v : RcVar} (hget : rf.ctx.get? x = some v)
    (hno : v.noRc = false) (hpers : v.persistent = false)
    {bv : BitVec 64} (henvh : rf.envH x = some (v.ty, .i64 bv))
    (hzero : bv &&& 1#64 = 0#64 → ∃ o ∈ σ.objs, o.addr = bv ∧ o.rc = 0#32)
    {ctx1 : RcCtx} (hcons : rf.ctx.consumeVar x n = .ok ctx1)
    (hclean1 : CleanVars ctx1) (hnd1 : (ctx1.vars.map RcVar.id).Nodup)
    (hperm_lh : (localHandles rf.ctx rf.envH).Perm
      (localHandles ctx1 rf.envH ++ consumeVarHandles rf x n))
    (hperm_ex : ∀ s ≠ x, (localHandlesExcept rf.ctx rf.envH s).Perm
      (localHandlesExcept ctx1 rf.envH s ++ consumeVarHandles rf x n)) :
    SharedPredInv { rf with ctx := ctx1 } σ.objs := by
  intro p hp vb1 vs1 hgb1 hgs1 _ hsno hspers
  have ⟨hheap, hnodup, _, _, _⟩ := hinv
  have hn0_b : (n == 0) = false := beq_false_of_ne (by omega)
  obtain ⟨hp0, vb0, vs0, bvs, hgb0, hgs0, hvb0_live, hvs0_no, hvs0_ps, hvs0_ty, henvs0, hevs⟩ :=
    dec_sp_target_info hinv hsth hsbp hcons hp hgs1 hsno hspers
  have henvs : rf.envH p.2 = some (vs1.ty, .i64 bvs) := hvs0_ty ▸ henvs0
  have hzero_case : ∀ (h0 : ∃ o ∈ σ.objs, o.addr = bvs ∧ o.rc = 0#32),
      (((rf.envP p.1).bind PVal.tag? = some 0 →
        ∃ bv, rf.envH p.2 = some (vs1.ty, .i64 bv) ∧ bv &&& 1#64 = 0#64 ∧
          (0 < vs1.owned → nonPersistRefs σ.objs bv +
            (localHandlesExcept ctx1 rf.envH p.2 ++ rf.extH ++ rf.ghostH).count bv = 0 ∧
            ∃ o ∈ σ.objs, o.addr = bv ∧ o.rc.toNat = vs1.owned)) ∧
       ((rf.envP p.1).bind PVal.tag? = some 1 → 0 < vs1.owned →
        ∃ bv, rf.envH p.2 = some (vs1.ty, .i64 bv) ∧ bv &&& 1#64 = 0#64 ∧
          ∃ o ∈ σ.objs, o.addr = bv ∧ (o.rc = 0#32 ∨ vs1.owned < o.rc.toNat))) := by
    rintro ⟨oz, hoz, hoza, hoz0⟩
    refine ⟨fun htag => ⟨bvs, henvs, hevs, fun hspos => ?_⟩,
      fun _ _ => ⟨bvs, henvs, hevs, oz, hoz, hoza, Or.inl hoz0⟩⟩
    exfalso
    obtain ⟨_, _, o_s, ho_s, ho_sa, ho_src⟩ :=
      dec_sp_tag0_back hinv hclean hcons hp0 hgb0 hgs0 hvb0_live hvs0_no hvs0_ps hgs1 hspos
        henvs0 htag
    have hoe := obj_eq_of_addr_nodup hheap.2 ho_s hoz (ho_sa.trans hoza.symm)
    rw [hoe, hoz0] at ho_src; simp at ho_src; omega
  by_cases hpx : p.2 = x
  · have hb_eq : bvs = bv := by
      have h1 := congrArg (Option.bind · (fun q => q.2.toBV64?))
        (henvs0.symm.trans (hpx ▸ henvh))
      simpa [Word.i64, Word.toBV64?] using h1
    obtain ⟨o, ho, hoa, horc⟩ := hzero (hb_eq ▸ hevs)
    exact hzero_case ⟨o, ho, hb_eq ▸ hoa, horc⟩
  · by_cases heqb : bvs = bv
    · obtain ⟨o, ho, hoa, horc⟩ := hzero (heqb ▸ hevs)
      exact hzero_case ⟨o, ho, heqb ▸ hoa, horc⟩
    · have hcons_cnt : (consumeVarHandles rf x n).count bvs = 0 := by
        by_cases hev : bv &&& 1#64 = 0#64
        · have hbev : (bv &&& 1#64 == 0#64) = true := beq_iff_eq.mpr hev
          have hch : consumeVarHandles rf x n = List.replicate n bv := by
            simp [consumeVarHandles, hget, hno, hpers, hn0_b, henvh, Word.i64, Word.toBV64?, hbev]
          rw [hch, List.count_eq_zero]
          exact fun hm => heqb (List.eq_of_mem_replicate hm)
        · have hbev : (bv &&& 1#64 == 0#64) = false := beq_false_of_ne hev
          have hch : consumeVarHandles rf x n = [] := by
            simp [consumeVarHandles, hget, hno, hpers, hn0_b, henvh, Word.i64, Word.toBV64?, hbev]
          simp [hch]
      have hlhc := hperm_lh.count_eq bvs
      have hpex := (hperm_ex p.2 hpx).count_eq bvs
      rw [List.count_append, hcons_cnt, Nat.add_zero] at hlhc hpex
      refine ⟨fun htag => ⟨bvs, henvs, hevs, fun hspos => ?_⟩, fun htag hspos => ?_⟩
      · obtain ⟨hw0_le, hc0, o_s, ho_s, ho_sa, ho_src⟩ :=
          dec_sp_tag0_back hinv hclean hcons hp0 hgb0 hgs0 hvb0_live hvs0_no hvs0_ps
            hgs1 hspos henvs0 htag
        have hown_eq := dec_sp_ne_owned_eq hnodup hclean hnd1 hclean1 hgs0 hgs1 hvs0_no hvs0_ps
          hsno hspers hw0_le hspos henvs0 hvs0_ty hevs hlhc hpex
        simp only [List.count_append] at hc0 ⊢
        exact ⟨by omega, o_s, ho_s, ho_sa, ho_src.trans hown_eq.symm⟩
      · obtain ⟨hw0_le, o_s, ho_s, ho_sa, horc⟩ :=
          dec_sp_tag1_back hinv hclean hcons hp0 hgb0 hgs0 hvb0_live hvs0_no hvs0_ps
            hgs1 hspos henvs0 htag
        refine ⟨bvs, henvs, hevs, o_s, ho_s, ho_sa, ?_⟩
        rcases horc with h0 | hlt
        · exact Or.inl h0
        · exact Or.inr (Nat.lt_of_le_of_lt hw0_le hlt)

private theorem dec_aux_invs {rt : BitVec 64} {rf rf0 : RcFrame} {σ σ0 : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hnorc : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hepres : EntryPres rf0 σ0 rf σ) (hsbp : SharedBoolPreds rf.ctx) (hexcl : ExclCtorHeap rf)
    {sm : List (Nat × Nat × List Bool)}
    {ρP : PValEnv} (hshdP : ShadowOk sm rf.ctx ρP rf.envP)
    {rem wr rcr : Nat} (hres : ResStateInv σ rem wr rcr)
    {x n : Nat} (hn : 0 < n) {v : RcVar} (hget : rf.ctx.get? x = some v)
    (hno : v.noRc = false) (hpers : v.persistent = false)
    {bv : BitVec 64} (henvh : rf.envH x = some (v.ty, .i64 bv)) (_hev : bv &&& 1#64 = 0#64)
    {idx : Nat} (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    (hnlt : n < σ.objs[idx].rc.toNat)
    {ctx1 : RcCtx} (hcons : rf.ctx.consumeVar x n = .ok ctx1)
    (hmap : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ (σ.objs.set idx
        (σ.objs[idx].withRc (σ.objs[idx].rc - BitVec.ofNat 32 n))),
      ObjDataEq q q' ∧ (q.rc = 0#32 → q'.rc = 0#32) ∧
      (0 < q.rc.toInt → 0 < q'.rc.toInt) ∧ (q'.rc = 0#32 → q.rc = 0#32))
    (_hnodup_objs' : ((σ.objs.set idx
        (σ.objs[idx].withRc (σ.objs[idx].rc - BitVec.ofNat 32 n))).map LcnfObj.addr).Nodup) :
    let rc' := σ.objs[idx].rc - BitVec.ofNat 32 n
    let σ' : HState := { σ with objs := σ.objs.set idx (σ.objs[idx].withRc rc') }
    let rf' : RcFrame := { rf with ctx := ctx1 }
    NoRcCorrect rf'.ctx ∧ ParentChildBacked rf' σ'.objs ∧ SharedTargetsHeap rf' ∧
    HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs ∧ EntryPres rf0 σ0 rf' σ' ∧
    SharedBoolVars rf'.ctx ∧ SharedBoolPreds rf'.ctx ∧ ExclCtorHeap rf' ∧
    ShadowOk sm rf'.ctx ρP rf'.envP ∧ ResStateInv σ' rem wr rcr := by
  intro rc' σ' rf'
  have hnodup := hinv.2.1
  have hwf_all := hinv.1.1.2.1
  have hnodup_objs := hinv.1.2
  have hmap_rc : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ σ'.objs,
      q'.addr = q.addr ∧ q'.childFields = q.childFields ∧
      (q.rc = 0#32 → q'.rc = 0#32) ∧ (0 < q.rc.toInt → q'.rc ≠ 0#32) := by
    intro q hq hqwf
    obtain ⟨q', hq', hdeq, h0, hpos, _⟩ := hmap q hq hqwf
    exact ⟨q', hq', hdeq.1, objDataEq_childFields hdeq, h0, fun hp h0' => by
      have := hpos hp; simp [h0'] at this⟩
  have hnorc1 := noRcCorrect_consumeVar hnodup hnorc hcons
  have hpcb0 := parentChildBacked_consumeVar hnodup hclean hcons hpcb
  have hpcb1 : ParentChildBacked rf' σ'.objs := by
    intro u hu hul huno hupers hubor q hpar bvu henvu hevu
    rcases hpcb0 u hu hul huno hupers hubor q hpar bvu henvu hevu with hext | hch
    · exact Or.inl (backed_mono_rc_pos hmap_rc hwf_all (fun _ hr => hr) hext)
    · obtain ⟨wp, o_q, hwp, hqa, ho_q, o_mid, ho_mid, hreach_mid, hcf⟩ := hch
      obtain ⟨o_q', ho_q', hdeq, _⟩ := hmap o_q ho_q (hwf_all o_q ho_q)
      obtain ⟨o_mid', ho_mid', hdeq_m, _⟩ := hmap o_mid ho_mid (hwf_all o_mid ho_mid)
      have hreach' := nonPersistReach_mono_rc_pos hmap_rc hwf_all hreach_mid
      rw [← hdeq.1, ← hdeq_m.1] at hreach'
      exact Or.inr ⟨wp, o_q', hwp, hqa.trans (congrArg some hdeq.1.symm), ho_q',
        o_mid', ho_mid', hreach', objDataEq_childFields hdeq_m ▸ hcf⟩
  have hsth1 := sharedTargetsHeap_consumeVar hnodup hsth hcons
  have hhih1 : HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs := by
    intro a ha
    obtain ⟨q, hq, hqa⟩ := hhih a ha
    obtain ⟨q', hq', hdeq, _⟩ := hmap q hq (hwf_all q hq)
    exact ⟨q', hq', hdeq.1.trans hqa⟩
  have hown_le : ¬v.owned < n := fun hlt => by
    unfold RcCtx.consumeVar at hcons
    simp [hget, hno, hpers, beq_false_of_ne (by omega : n ≠ 0), hlt] at hcons
  have hrc_bd := hinv.1.1.2.2.2.2 _ (List.getElem_mem hidx)
  obtain ⟨hle_n, hrc'_nat, _, _, hrc_nz, hrc'_nz⟩ := dec_rc'_facts hn hnlt hrc_bd
  have hhs_step : HeapStepRel (rf0.extH ++ rf0.ghostH) σ σ' := by
    refine ⟨by simp [σ', RtC0State.PreservesCallMeta], rfl, rfl, fun q hq hqwf _ => ?_,
      fun a hb => backed_mono_rc_pos hmap_rc hwf_all (fun _ hr => hr) hb⟩
    obtain ⟨q', hq', hdeq, h0, hpos, _⟩ := hmap q hq hqwf
    exact ⟨q', hq', hdeq, h0, hpos⟩
  have hclean1 := (rcInv_consumeVar_no_sp hinv hclean hpo hcons).2.2.2.2.2.2.1
  have hepres1 : EntryPres rf0 σ0 rf' σ' := by
    refine entryPres_avoid hepres hhs_step rfl rfl
      (fun q hq hne => obj_set_mem_of_ne hidx _ hq (by rw [haddr]; exact hne))
      (fun a _ => nonPersistRefs_set_withRc hidx
        ⟨fun h => absurd h hrc_nz, fun h => absurd h hrc'_nz⟩ a)
      (fun a hiso _ u hu hul hns w hw => by
        have hnd1 := consumeVar_nodup hnodup hcons
        obtain ⟨w0, hw0, w0_l, _, _, _, _, _, _⟩ :=
          consumeVar_get?_live_back hnodup hclean hcons u.id (rcCtx_get?_of_mem hnd1 hu) hul
        have hw0_ty := (consumeVar_preserves_flags hnodup hcons u.id).symm
        rw [rcCtx_get?_of_mem hnd1 hu, hw0] at hw0_ty
        have hty : w0.ty = u.ty := by simpa using congrArg (Option.map (·.2.2)) hw0_ty
        exact hiso.1 w0 (RcCtx.get?_mem hw0).1 w0_l (hty ▸ hns) w
          ((RcCtx.get?_mem hw0).2 ▸ hty ▸ hw))
      (fun a hiso heq => hiso.1 v (RcCtx.get?_mem hget).1
        (by simp [RcVar.isLive]; omega)
        (by have := (hclean v (RcCtx.get?_mem hget).1).1.2
            cases h : v.ty.isScalar <;> simp_all)
        (.i64 bv) ((RcCtx.get?_mem hget).2 ▸ henvh) (by subst heq; rfl))
  have hsbp1 := sharedBoolPreds_consumeVar hnodup hsbp hcons
  have hsbv1 := sharedBoolPreds_vars hsbp1
  have hexcl1 := exclCtorHeap_consumeVar hnodup hclean hcons hexcl
  have hshd1 := shadowOk_consumeVar hnodup hclean hcons hshdP
  have hres1 : ResStateInv σ' rem wr rcr := by
    refine ⟨hres.1, by simpa [σ'] using hres.2.1, ?_⟩
    have hm : maxObjRc σ'.objs ≤ maxObjRc σ.objs := by
      apply maxObjRc_set_le
      intro _
      simp only [LcnfObj.withRc]; dsimp only [rc']; rw [hrc'_nat]; omega
    have hmax_le : Nat.max 1 (maxObjRc σ'.objs) ≤ Nat.max 1 (maxObjRc σ.objs) :=
      Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hm (Nat.le_max_right _ _)⟩
    have := hres.2.2; omega
  exact ⟨hnorc1, hpcb1, hsth1, hhih1, hepres1, hsbv1, hsbp1, hexcl1, hshd1, hres1⟩

/-! ## 4a. Cold-`dec` Helpers (`DecColdRel` cascade) -/

private theorem HDecN_split_last {bv : BitVec 64} {ty : LcTy} {chk : Bool}
    {K : HState → Prop} :
    ∀ (m : Nat) (σ : HState),
      HDecN bv ty chk m (HDecN bv ty chk 1 K) σ → HDecN bv ty chk (m + 1) K σ
  | 0, _, h => h
  | m + 1, σ, h => by
    rw [HDecN.eq_2] at h ⊢
    exact ⟨h.1, fun σ' hrel => HDecN_split_last m σ' (h.2 σ' hrel)⟩

private theorem nonPersistRefs_eq_map_sum (objs : List LcnfObj) (a : BitVec 64) :
    nonPersistRefs objs a =
      (objs.map (fun p => if p.rc = 0#32 then 0 else p.childFields.count a)).sum := by
  have aux : ∀ (l : List LcnfObj) (acc : Nat),
      l.foldl (fun k p => if p.rc = 0#32 then k else k + p.childFields.count a) acc =
        acc + (l.map (fun p => if p.rc = 0#32 then 0 else p.childFields.count a)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p ps ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases hrc : p.rc = 0#32
      · simp only [hrc, ↓reduceIte]; rw [ih]; omega
      · simp only [hrc, ↓reduceIte]; rw [ih]; omega
  simpa [nonPersistRefs] using aux objs 0

private theorem map_sum_filter_split (l : List LcnfObj) (pred : LcnfObj → Bool)
    (g : LcnfObj → Nat) :
    ((l.filter pred).map g).sum + ((l.filter (fun p => !pred p)).map g).sum =
      (l.map g).sum := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.filter_cons]
    cases pred p <;> simp [List.map_cons, List.sum_cons] <;> omega

private theorem map_sum_le_of_addr_nodup (g : LcnfObj → Nat) :
    ∀ (l1 l2 : List LcnfObj),
      (l1.map LcnfObj.addr).Nodup →
      (∀ x ∈ l1, ∃ y ∈ l2, y.addr = x.addr ∧ g y = g x) →
      (l1.map g).sum ≤ (l2.map g).sum
  | [], _, _, _ => by simp
  | x :: xs, l2, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨y, hy, hya, hgy⟩ := hmem x List.mem_cons_self
    obtain ⟨l2a, l2b, rfl⟩ := List.mem_iff_append.mp hy
    have ih := map_sum_le_of_addr_nodup g xs (l2a ++ l2b) hnd.2 fun z hz => by
      obtain ⟨w, hw, hwa, hgw⟩ := hmem z (List.mem_cons_of_mem _ hz)
      have hne : w.addr ≠ y.addr := fun h => hnd.1 ⟨z, hz, hwa.symm.trans (h.trans hya)⟩
      rcases List.mem_append.mp hw with hw | hw
      · exact ⟨w, List.mem_append_left _ hw, hwa, hgw⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact absurd rfl hne
        · exact ⟨w, List.mem_append_right _ hw, hwa, hgw⟩
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at ih ⊢
    omega

private theorem list_len_eq_map_ones_sum (l : List LcnfObj) :
    l.length = (l.map (fun _ => 1)).sum := by
  induction l <;> simp [List.sum_cons, Nat.add_comm, *]

private theorem objDataEq_of_decCold {o o' : LcnfObj}
    (hoa : o.addr = o'.addr)
    (hwf : o'.Wf) (hcs : o'.csSz = o.csSz) (hot : o'.other = o.other)
    (htg : o'.tag = o.tag) (hcp : o'.cap = o.cap)
    (has : o'.arrSize = o.arrSize) (hsl : o'.strLen = o.strLen)
    (hfd : o'.fields = o.fields) (hsd : o'.scalarData = o.scalarData)
    (hlm : o'.limbs = o.limbs) :
    ObjDataEq o o' :=
  ⟨hoa.symm, hwf, htg, hfd, hsd, has, hsl, hlm, hcp, hot, hcs⟩

private theorem dec_cold_nonPersistRefs_le {objs_m objs' : List LcnfObj}
    (_hndm : (objs_m.map LcnfObj.addr).Nodup) (hnd' : (objs'.map LcnfObj.addr).Nodup)
    (hrel : ∀ o' ∈ objs', ∃ o ∈ objs_m, o.addr = o'.addr ∧ o'.tag = o.tag ∧
      o'.fields = o.fields ∧ ((o.rc = 0#32 ∧ o'.rc = 0#32) ∨ (0 < o.rc.toInt ∧ 0 < o'.rc.toInt)))
    (a : BitVec 64) :
    nonPersistRefs objs' a + nonPersistRefs (freedObjs objs_m objs') a ≤
      nonPersistRefs objs_m a := by
  rw [nonPersistRefs_eq_map_sum, nonPersistRefs_eq_map_sum, nonPersistRefs_eq_map_sum]
  let pred (p : LcnfObj) : Bool := (objs'.map LcnfObj.addr).contains p.addr
  have hle := map_sum_le_of_addr_nodup
      (fun p => if p.rc = 0#32 then 0 else p.childFields.count a)
      objs' (objs_m.filter pred) hnd' fun o' ho' => by
    obtain ⟨o, ho, hoa, htg, hfd, hrc⟩ := hrel o' ho'
    have hcont : pred o = true := List.contains_iff_mem.mpr (hoa ▸ List.mem_map_of_mem ho')
    refine ⟨o, List.mem_filter.mpr ⟨ho, hcont⟩, hoa, ?_⟩
    have hcf : o'.childFields = o.childFields := by unfold LcnfObj.childFields; rw [htg, hfd]
    rcases hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · have hn1 : o.rc ≠ 0#32 := fun h => by simp [h] at h1
      have hn2 : o'.rc ≠ 0#32 := fun h => by simp [h] at h2
      simp [hn1, hn2, hcf]
  have hsp := map_sum_filter_split objs_m pred
    (fun p => if p.rc = 0#32 then 0 else p.childFields.count a)
  have hfr : freedObjs objs_m objs' = objs_m.filter (fun p => !pred p) := rfl
  rw [← hfr] at hsp
  omega

private theorem dec_cold_nonPersistReach {objs objs_m objs' : List LcnfObj}
    (hnd : (objs.map LcnfObj.addr).Nodup) (hndm : (objs_m.map LcnfObj.addr).Nodup)
    (hcl' : lcnfHeapClosed objs')
    (hrel : ∀ o' ∈ objs', ∃ o ∈ objs_m, o.addr = o'.addr ∧ o'.tag = o.tag ∧
      o'.fields = o.fields ∧ ((o.rc = 0#32 ∧ o'.rc = 0#32) ∨ (0 < o.rc.toInt ∧ 0 < o'.rc.toInt)))
    (hm_orig : ∀ q ∈ objs_m, ∃ q0 ∈ objs, q0.addr = q.addr ∧
      q0.tag = q.tag ∧ q0.fields = q.fields ∧ (q0.rc = 0#32 ↔ q.rc = 0#32))
    {r a : BitVec 64} (hr_keep : ∃ r' ∈ objs', r'.addr = r)
    (hreach : NonPersistReach objs r a) :
    NonPersistReach objs' r a ∧ ∃ a' ∈ objs', a'.addr = a := by
  induction hreach with
  | refl h0 =>
    obtain ⟨r', hr', hr'a⟩ := hr_keep
    obtain ⟨rm, hrm, hrma, _, _, hrc⟩ := hrel r' hr'
    obtain ⟨r0, hr0, hr0a, _, _, hiff0⟩ := hm_orig rm hrm
    obtain ⟨o0, ho0, ho0a, ho0nz⟩ := h0
    have heq := obj_eq_of_addr_nodup hnd hr0 ho0 ((hr0a.trans hrma).trans (hr'a.trans ho0a.symm))
    have hrm_nz : rm.rc ≠ 0#32 := fun hz => ho0nz (heq ▸ hiff0.mpr hz)
    have hr'_nz : r'.rc ≠ 0#32 := by
      rcases hrc with ⟨h1, _⟩ | ⟨_, hp⟩
      · exact absurd h1 hrm_nz
      · exact fun hz => by simp [hz] at hp
    exact ⟨NonPersistReach.refl ⟨r', hr', hr'a, hr'_nz⟩, r', hr', hr'a⟩
  | @step u v _ hmem hevf hcnz ih =>
    obtain ⟨hreach', q', hq', hq'a⟩ := ih
    obtain ⟨qm, hqm, hqma, htg, hfd, _⟩ := hrel q' hq'
    obtain ⟨q0, hq0, hq0a, htg0, hfd0, _⟩ := hm_orig qm hqm
    obtain ⟨qu, hqu, hqua, hcf⟩ := hmem
    have heq := obj_eq_of_addr_nodup hnd hq0 hqu ((hq0a.trans hqma).trans (hq'a.trans hqua.symm))
    have hcf' : v ∈ q'.childFields := by
      unfold LcnfObj.childFields at hcf ⊢; rw [htg, hfd, ← htg0, ← hfd0, heq]; exact hcf
    obtain ⟨v', hv', hv'a⟩ := hcl' q' hq' v hcf' hevf
    obtain ⟨vm, hvm, hvma, _, _, hrc_v⟩ := hrel v' hv'
    obtain ⟨v0, hv0, hv0a, _, _, hiff_v⟩ := hm_orig vm hvm
    obtain ⟨ov, hov, hova, hovnz⟩ := hcnz
    have heqv := obj_eq_of_addr_nodup hnd hv0 hov ((hv0a.trans hvma).trans (hv'a.trans hova.symm))
    have hvm_nz : vm.rc ≠ 0#32 := fun hz => hovnz (heqv ▸ hiff_v.mpr hz)
    have hv'_nz : v'.rc ≠ 0#32 := by
      rcases hrc_v with ⟨h1, _⟩ | ⟨_, hp⟩
      · exact absurd h1 hvm_nz
      · exact fun hz => by simp [hz] at hp
    have _ := hndm
    exact ⟨NonPersistReach.step hreach' ⟨q', hq', hq'a, hcf'⟩ hevf ⟨v', hv', hv'a, hv'_nz⟩,
      v', hv', hv'a⟩

private theorem dec_cold_backed {objs objs_m objs' : List LcnfObj}
    (hnd : (objs.map LcnfObj.addr).Nodup) (hndm : (objs_m.map LcnfObj.addr).Nodup)
    (hcl' : lcnfHeapClosed objs')
    (hrel : ∀ o' ∈ objs', ∃ o ∈ objs_m, o.addr = o'.addr ∧ o'.tag = o.tag ∧
      o'.fields = o.fields ∧ ((o.rc = 0#32 ∧ o'.rc = 0#32) ∨ (0 < o.rc.toInt ∧ 0 < o'.rc.toInt)))
    (hm_orig : ∀ q ∈ objs_m, ∃ q0 ∈ objs, q0.addr = q.addr ∧
      q0.tag = q.tag ∧ q0.fields = q.fields ∧ (q0.rc = 0#32 ↔ q.rc = 0#32))
    (horig_m : ∀ q0 ∈ objs, q0.rc = 0#32 → ∃ q ∈ objs_m, q.addr = q0.addr ∧ q.rc = 0#32)
    (hzero : ∀ o ∈ objs_m, o.rc = 0#32 → ∃ o' ∈ objs', o'.addr = o.addr ∧ o'.rc = 0#32)
    {roots : List (BitVec 64)} {a : BitVec 64}
    (hroots : ∀ r ∈ roots, (∃ o ∈ objs, o.addr = r ∧ o.rc ≠ 0#32) → ∃ r' ∈ objs', r'.addr = r)
    (hb : Backed objs roots a) :
    Backed objs' roots a ∧ ∃ a' ∈ objs', a'.addr = a := by
  rcases hb with ⟨o, ho, hoa, horc⟩ | ⟨r, hr, hreach⟩
  · obtain ⟨qm, hqm, hqma, hqm0⟩ := horig_m o ho horc
    obtain ⟨o', ho', ho'a, ho'0⟩ := hzero qm hqm hqm0
    exact ⟨Or.inl ⟨o', ho', ho'a.trans (hqma.trans hoa), ho'0⟩,
      o', ho', ho'a.trans (hqma.trans hoa)⟩
  · have hnz : ∃ o ∈ objs, o.addr = r ∧ o.rc ≠ 0#32 := by
      clear hroots
      induction hreach with
      | refl h => exact h
      | step _ _ _ _ ih => exact ih
    obtain ⟨hreach', a', ha', ha'a⟩ :=
      dec_cold_nonPersistReach hnd hndm hcl' hrel hm_orig (hroots r hr hnz) hreach
    exact ⟨Or.inr ⟨r, hr, hreach'⟩, a', ha', ha'a⟩

private theorem maxObjRc_le_of_all {objs : List LcnfObj} {k : Nat}
    (h : ∀ o ∈ objs, o.rc.toNat ≤ k) : maxObjRc objs ≤ k := by
  have aux : ∀ (l : List LcnfObj) (acc : Nat), acc ≤ k → (∀ o ∈ l, o.rc.toNat ≤ k) →
      l.foldl (fun a o => Nat.max a o.rc.toNat) acc ≤ k := by
    intro l
    induction l with
    | nil => intro acc ha _; exact ha
    | cons x xs ih =>
      intro acc ha hx
      simp only [List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨ha, hx x List.mem_cons_self⟩)
        (fun y hy => hx y (List.mem_cons_of_mem _ hy))
  exact aux objs 0 (Nat.zero_le _) h

private theorem consumeVar_cold_sharedPreds_ne {ctx ctx1 : RcCtx} {x n : Nat}
    {v : RcVar} (hget : ctx.get? x = some v) (hno : v.noRc = false)
    (hpers : v.persistent = false) (hn : 0 < n) (hown : v.owned = n)
    (hbor : v.borrowed = false) (hcons : ctx.consumeVar x n = .ok ctx1) :
    ∀ p ∈ ctx1.sharedPreds, p.2 ≠ x := by
  intro p hp
  unfold RcCtx.consumeVar at hcons
  simp only [hget, hno, hpers, beq_false_of_ne (by omega : n ≠ 0), Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, hown, Nat.lt_irrefl, Nat.sub_self, beq_self_eq_true,
    hbor, Bool.not_false, Bool.and_self, pure, Except.pure, Except.ok.injEq] at hcons
  rw [← hcons] at hp
  simp only [RcCtx.invalidateChildren, List.mem_filter, bne_iff_ne] at hp
  exact hp.2

private theorem dec_cold_keep_fh_fn {rt : BitVec 64} {rf : RcFrame} {σ σ_mid σ' : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx)
    (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    {x n : Nat} (hn : 0 < n) {v : RcVar} (hget : rf.ctx.get? x = some v)
    (hno : v.noRc = false) (hpers : v.persistent = false)
    {bv : BitVec 64} (henvh : rf.envH x = some (v.ty, .i64 bv)) (hev : bv &&& 1#64 = 0#64)
    {idx : Nat} (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    (hrc_eq : σ.objs[idx].rc.toNat = n) (hown_eq : v.owned = n)
    {ctx1 : RcCtx} (_hcons : rf.ctx.consumeVar x n = .ok ctx1)
    (hclean1 : CleanVars ctx1)
    (hvars1 : ∀ u ∈ ctx1.vars, VarInv u { rf with ctx := ctx1 } σ.objs)
    (hperm_lh : (localHandles rf.ctx rf.envH).Perm
      (localHandles ctx1 rf.envH ++ consumeVarHandles rf x n))
    (hmid_eq : σ_mid =
      { σ with objs := σ.objs.set idx (σ.objs[idx].withRc 1#32) })
    (hnodup' : (σ'.objs.map LcnfObj.addr).Nodup)
    (hcold : DecColdRel bv σ_mid.objs σ'.objs) :
    let rf' : RcFrame := { rf with ctx := ctx1 }
    (∀ a, (frameHandles rf').count a + (if a = bv then n else 0) = (frameHandles rf).count a) ∧
    (frameHandles rf').count bv = 0 ∧
    (∀ a, nonPersistRefs σ_mid.objs a = nonPersistRefs σ.objs a) ∧
    (∀ a, 0 < (frameHandles rf').count a → ∃ q' ∈ σ'.objs, q'.addr = a) := by
  intro rf'
  have hnodup := hinv.2.1
  have hwf_all := hinv.1.1.2.1
  have hnodup_objs := hinv.1.2
  have hsound := hinv.2.2.1
  have hcons_h : consumeVarHandles rf x n = List.replicate n bv := by
    have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
    have hbev : (bv &&& 1#64 == 0#64) = true := beq_iff_eq.mpr hev
    simp [consumeVarHandles, hget, hno, hpers, hn0, henvh, Word.i64, Word.toBV64?, hbev]
  have hcnt_f : ∀ a, (frameHandles rf').count a + (if a = bv then n else 0) =
      (frameHandles rf).count a := by
    intro a
    have hp := hperm_lh.count_eq a
    rw [List.count_append, hcons_h] at hp
    simp only [frameHandles, rf', List.count_append]
    by_cases hab : bv = a
    · subst hab; simp only [List.count_replicate, beq_self_eq_true, ite_true] at hp ⊢; omega
    · have hrc0 : (List.replicate n bv).count a = 0 :=
        List.count_eq_zero.mpr fun hm => hab (List.eq_of_mem_replicate hm).symm
      rw [hrc0, Nat.add_zero] at hp; simp only [Ne.symm hab, ite_false]; omega
  have hrt_v := (hclean v (RcCtx.get?_mem hget).1).2.2.2.2
  have hbev : (bv &&& 1#64 == 0#64) = true := beq_iff_eq.mpr hev
  have hvh_v : (varHandles rf.envH v).count bv = n := by
    rw [← hown_eq]
    simp [varHandles, hno, hpers, hrt_v, beq_false_of_ne (by omega : v.owned ≠ 0),
      (RcCtx.get?_mem hget).2 ▸ henvh, Word.i64, Word.toBV64?, hbev]
  have hle_lh := localHandles_count_eq_add hnodup rf.envH (RcCtx.get?_mem hget).1 bv
  rw [(RcCtx.get?_mem hget).2, hvh_v] at hle_lh
  have hidx_pos : 0 < σ.objs[idx].rc.toInt :=
    rc_toInt_pos_of_ne_zero (hwf_all _ (List.getElem_mem hidx)).2.2.1
      (fun hz => by rw [hz] at hrc_eq; simp at hrc_eq; omega)
  have hbd_idx := hsound.2 _ (List.getElem_mem hidx) hidx_pos
  simp only [frameHandles, List.count_append, haddr, hrc_eq] at hbd_idx
  have hbv_cnt0 : (frameHandles rf').count bv = 0 := by
    have := hcnt_f bv; simp only [ite_true, frameHandles, List.count_append] at this ⊢; omega
  have hndm : (σ_mid.objs.map LcnfObj.addr).Nodup := by
    rw [hmid_eq]; dsimp only
    rw [list_map_addr_set_eq hidx (rfl : (σ.objs[idx].withRc 1#32).addr = σ.objs[idx].addr)]
    exact hnodup_objs
  have hmid_np : ∀ a, nonPersistRefs σ_mid.objs a = nonPersistRefs σ.objs a := fun a => by
    rw [hmid_eq]; dsimp only
    exact _root_.LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon.nonPersistRefs_set_same_nz
      σ.objs hidx (fun h => by rw [h] at hrc_eq; simp at hrc_eq; omega) (by decide) a
  rcases hcold with ⟨_, _, _, _, hall', _, _, hzero', hdrop⟩
  have hrel_sub : ∀ o' ∈ σ'.objs, ∃ o ∈ σ_mid.objs, o.addr = o'.addr ∧ o'.tag = o.tag ∧
      o'.fields = o.fields ∧
      ((o.rc = 0#32 ∧ o'.rc = 0#32) ∨ (0 < o.rc.toInt ∧ 0 < o'.rc.toInt)) := by
    intro o' ho'
    obtain ⟨_, _, o, ho, hoa, _, _, htg, _, _, _, _, _, hfd, _, _, hrc⟩ := hall' o' ho'
    refine ⟨o, ho, hoa, htg, hfd, ?_⟩
    rcases hrc with h1 | ⟨hp1, hp2, _⟩
    · exact Or.inl h1
    · exact Or.inr ⟨hp1, hp2⟩
  refine ⟨hcnt_f, hbv_cnt0, hmid_np, fun a hpos => ?_⟩
  by_cases ha_in : (σ'.objs.map LcnfObj.addr).contains a
  · obtain ⟨_, hq'm, hq'a⟩ := List.mem_map.mp (List.contains_iff_mem.mp ha_in)
    exact ⟨_, hq'm, hq'a⟩
  · exfalso
    have hne_bv : a ≠ bv := fun h => by subst h; omega
    have ha_orig : ∃ q ∈ σ.objs, q.addr = a := by
      simp only [frameHandles, List.count_append] at hpos
      by_cases hh_ex : 0 < (rf'.extH ++ rf'.ghostH).count a
      · have hh_mem := List.count_pos_iff.mp hh_ex
        exact hhih a hh_mem
      · dsimp only [rf'] at hpos hh_ex
        simp only [List.count_append] at hh_ex hpos
        have hlh_pos : 0 < (localHandles ctx1 rf'.envH).count a := by
          dsimp only [rf']; omega
        have ⟨u, hu, hu_pos⟩ : ∃ u ∈ ctx1.vars, 0 < (varHandles rf'.envH u).count a := by
          rw [localHandles] at hlh_pos
          suffices h : ∀ vs : List RcVar,
              0 < (vs.map (varHandles rf'.envH)).flatten.count a →
              ∃ u ∈ vs, 0 < (varHandles rf'.envH u).count a from h ctx1.vars hlh_pos
          intro vs hvs
          induction vs with
          | nil => simp at hvs
          | cons w ws ih =>
            simp only [List.map_cons, List.flatten_cons, List.count_append] at hvs
            by_cases hcw : 0 < (varHandles rf'.envH w).count a
            · exact ⟨w, List.mem_cons_self, hcw⟩
            · obtain ⟨u, hu, hup⟩ := ih (by omega)
              exact ⟨u, List.mem_cons_of_mem _ hu, hup⟩
        have hu_nl :
            u.noRc = false ∧ u.persistent = false ∧ u.resetTok = false ∧ u.owned ≠ 0 := by
          unfold varHandles at hu_pos
          cases hb1 : u.noRc <;> cases hb2 : u.persistent <;> cases hb3 : u.resetTok <;>
            cases hb4 : (u.owned == 0) <;> simp_all
        have hu_live : u.isLive = true := by
          simp [RcVar.isLive, hu_nl.1, Nat.pos_of_ne_zero hu_nl.2.2.2]
        obtain ⟨_, wu, _, hhu, hrep, hnon⟩ := hvars1 u hu hu_live
        have hns : ¬u.ty.isScalar = true := fun hs => by
          have := (hclean1 u hu).1.2 hs; rw [hu_nl.1] at this; cases this
        obtain ⟨bvu, hwu, _, _, _, _⟩ := hnon hns
        have hbv_a : bvu = a ∧ bvu &&& 1#64 = 0#64 := by
          unfold varHandles at hu_pos
          dsimp only [rf'] at hu_pos
          rw [hu_nl.1, hu_nl.2.1, hu_nl.2.2.1, beq_false_of_ne hu_nl.2.2.2, hhu, hwu] at hu_pos
          simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Word.i64, Word.toBV64?]
            at hu_pos
          split at hu_pos
          · rename_i hevb
            simp only [beq_iff_eq] at hevb
            exact ⟨(List.eq_of_mem_replicate (List.count_pos_iff.mp hu_pos)).symm, hevb⟩
          · simp at hu_pos
        obtain ⟨q, hq, hqa⟩ := valRep_even_mem (hwu ▸ hrep) hns hbv_a.2
        exact ⟨q, hq, hqa.trans hbv_a.1⟩
    obtain ⟨q, hq, hqa⟩ := ha_orig
    have hqm : q ∈ σ_mid.objs := by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      have hij : j ≠ idx := fun h => by subst h; exact hne_bv (hqa.symm.trans haddr)
      rw [hmid_eq]; dsimp only
      exact (list_mem_set_iff hidx).mpr (Or.inr ⟨j, hj, hij, rfl⟩)
    have hq_fr : q ∈ freedObjs σ_mid.objs σ'.objs := by
      dsimp only [freedObjs]
      exact List.mem_filter.mpr
        ⟨hqm, by simp only [hqa, Bool.not_eq_true']; exact Bool.eq_false_of_ne_true ha_in⟩
    have hq_pos : 0 < q.rc.toInt := by
      by_cases hrc0 : q.rc = 0#32
      · obtain ⟨q', hq', hq'a, _⟩ := hzero' q hqm hrc0
        exact absurd (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q', hq', hq'a.trans hqa⟩))
          ha_in
      · exact rc_toInt_pos_of_ne_zero (hwf_all q hq).2.2.1 hrc0
    have hdrop_q := (hdrop q hqm hq_pos).2 hq_fr
    have hrc_d := hdrop_q.1
    have hif0 : (if q.addr = bv then 1 else 0) = 0 := ite_eq_right (hqa ▸ hne_bv)
    rw [hif0, Nat.zero_add] at hrc_d
    have hle_np : nonPersistRefs (freedObjs σ_mid.objs σ'.objs) q.addr ≤
        nonPersistRefs σ.objs q.addr := by
      have := dec_cold_nonPersistRefs_le hndm hnodup' hrel_sub q.addr
      rw [hmid_np] at this; omega
    have hs := hsound.2 q hq hq_pos
    have hcnt_a : (frameHandles rf).count q.addr = (frameHandles rf').count q.addr := by
      have := hcnt_f q.addr; rw [ite_eq_right (hqa ▸ hne_bv)] at this; omega
    simp only [hqa] at hcnt_a hs hrc_d hle_np ⊢
    omega

private theorem dec_cold_heap_vars {rt : BitVec 64} {rf : RcFrame} {σ σ_mid σ' : HState}
    (hinv : RcInv rt rf σ) (hpo : ParentsOwned rf.ctx)
    {x n : Nat} (hn : 0 < n) {v : RcVar} (hget : rf.ctx.get? x = some v)
    {bv : BitVec 64} {idx : Nat} (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    (hrc_eq : σ.objs[idx].rc.toNat = n)
    {ctx1 : RcCtx} (hclean1 : CleanVars ctx1) (hpo1 : ParentsOwned ctx1)
    (hvars1 : ∀ u ∈ ctx1.vars, VarInv u { rf with ctx := ctx1 } σ.objs)
    (hmid_eq : σ_mid =
      { σ with objs := σ.objs.set idx (σ.objs[idx].withRc 1#32) })
    (hpm : σ'.st.PreservesMeta σ_mid.st) (hscr : σ'.scr = σ_mid.scr)
    (hlim : σ'.scrLimbs = σ_mid.scrLimbs)
    (hnodup' : (σ'.objs.map LcnfObj.addr).Nodup)
    (hcold : DecColdRel bv σ_mid.objs σ'.objs)
    (hcnt_f : ∀ a, (frameHandles { rf with ctx := ctx1 }).count a +
      (if a = bv then n else 0) = (frameHandles rf).count a)
    (hmid_np : ∀ a, nonPersistRefs σ_mid.objs a = nonPersistRefs σ.objs a)
    (hkeep_fh : ∀ a, 0 < (frameHandles { rf with ctx := ctx1 }).count a →
      ∃ q' ∈ σ'.objs, q'.addr = a) :
    let rf' : RcFrame := { rf with ctx := ctx1 }
    HeapClean rt σ' ∧ HandlesRcSound (frameHandles rf') σ'.objs ∧
    (∀ u ∈ ctx1.vars, VarInv u rf' σ'.objs) ∧
    (∀ u ∈ ctx1.vars, u.isLive = true → ¬u.ty.isScalar = true →
      ∀ bvu, rf'.envH u.id = some (u.ty, .i64 bvu) → bvu &&& 1#64 = 0#64 →
        ∃ q' ∈ σ'.objs, q'.addr = bvu) := by
  intro rf'
  have _ := hpo
  have _ := hget
  have hwf_all := hinv.1.1.2.1
  have hnodup_objs := hinv.1.2
  have hsound := hinv.2.2.1
  have hst_eq : σ_mid.st = σ.st := by subst hmid_eq; rfl
  have hscr_eq : σ_mid.scr = σ.scr := by subst hmid_eq; rfl
  have hlim_eq : σ_mid.scrLimbs = σ.scrLimbs := by subst hmid_eq; rfl
  have hpm_s : σ'.st.PreservesMeta σ.st := hst_eq ▸ hpm
  have hscr_s : σ'.scr = σ.scr := hscr.trans hscr_eq
  have hlim_s : σ'.scrLimbs = σ.scrLimbs := hlim.trans hlim_eq
  have hndm : (σ_mid.objs.map LcnfObj.addr).Nodup := by
    rw [hmid_eq]; dsimp only
    rw [list_map_addr_set_eq hidx (rfl : (σ.objs[idx].withRc 1#32).addr = σ.objs[idx].addr)]
    exact hnodup_objs
  have hm_orig : ∀ q ∈ σ_mid.objs, ∃ q0 ∈ σ.objs, q0.addr = q.addr ∧
      q0.tag = q.tag ∧ q0.fields = q.fields ∧ (q0.rc = 0#32 ↔ q.rc = 0#32) := by
    intro q hqm
    rw [hmid_eq] at hqm; dsimp only at hqm
    rw [list_mem_set_iff hidx] at hqm
    rcases hqm with rfl | ⟨j, hj, _, rfl⟩
    · refine ⟨σ.objs[idx], List.getElem_mem hidx, rfl, rfl, rfl, ?_⟩
      simp only [LcnfObj.withRc]
      constructor
      · intro h0; rw [h0] at hrc_eq; simp at hrc_eq; omega
      · intro h0; cases h0
    · exact ⟨σ.objs[j], List.getElem_mem hj, rfl, rfl, rfl, Iff.rfl⟩
  have hm_eq_ne : ∀ q ∈ σ_mid.objs, q.addr ≠ bv → q ∈ σ.objs := by
    intro q hqm hne
    rw [hmid_eq] at hqm; dsimp only at hqm
    rw [list_mem_set_iff hidx] at hqm
    rcases hqm with rfl | ⟨j, hj, _, rfl⟩
    · exact absurd haddr hne
    · exact List.getElem_mem hj
  have horig_m : ∀ q0 ∈ σ.objs, q0.rc = 0#32 →
      ∃ q ∈ σ_mid.objs, q.addr = q0.addr ∧ q.rc = 0#32 := by
    intro q0 hq0 hq0z
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq0
    have hij : j ≠ idx := fun h => by
      subst h; rw [hq0z] at hrc_eq; simp at hrc_eq; omega
    exact ⟨σ.objs[j], by
      rw [hmid_eq]; dsimp only
      exact (list_mem_set_iff hidx).mpr (Or.inr ⟨j, hj, hij, rfl⟩), rfl, hq0z⟩
  rcases hcold with ⟨_, hwf_m, hcl_m, hcl', hall', hpers', hrc_sound', hzero', hdrop⟩
  have hrel_sub : ∀ o' ∈ σ'.objs, ∃ o ∈ σ_mid.objs, o.addr = o'.addr ∧ o'.tag = o.tag ∧
      o'.fields = o.fields ∧
      ((o.rc = 0#32 ∧ o'.rc = 0#32) ∨ (0 < o.rc.toInt ∧ 0 < o'.rc.toInt)) := by
    intro o' ho'
    obtain ⟨_, _, o, ho, hoa, _, _, htg, _, _, _, _, _, hfd, _, _, hrc⟩ := hall' o' ho'
    refine ⟨o, ho, hoa, htg, hfd, ?_⟩
    rcases hrc with h1 | ⟨hp1, hp2, _⟩
    · exact Or.inl h1
    · exact Or.inr ⟨hp1, hp2⟩
  have hkeep_fh_roots : ∀ r ∈ frameHandles rf',
      (∃ o ∈ σ.objs, o.addr = r ∧ o.rc ≠ 0#32) → ∃ r' ∈ σ'.objs, r'.addr = r :=
    fun r hr _ => hkeep_fh r (List.count_pos_iff.mpr hr)
  have horig_of_keep : ∀ o' ∈ σ'.objs, ∃ o ∈ σ.objs, ObjDataEq o o' ∧ o'.addr ≠ bv ∧
      ((o.rc = 0#32 ∧ o'.rc = 0#32) ∨
       (0 < o.rc.toInt ∧ 0 < o'.rc.toInt ∧ o'.rc.toInt ≤ o.rc.toInt ∧
        o'.rc.toNat + nonPersistRefs (freedObjs σ_mid.objs σ'.objs) o.addr = o.rc.toNat)) := by
    intro o' ho'
    obtain ⟨hwf', hne', o, hom, hoa, hcs, hot, htg, _, _, hcp, has, hsl, hfd, hsd, hlm, hrc⟩ :=
      hall' o' ho'
    have ho : o ∈ σ.objs := hm_eq_ne o hom (hoa ▸ hne')
    refine ⟨o, ho, objDataEq_of_decCold hoa hwf' hcs hot htg hcp has hsl hfd hsd hlm,
      hne', ?_⟩
    rcases hrc with ⟨h1, h2⟩ | ⟨hp1, hp2, hle⟩
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr ⟨hp1, hp2, hle, ?_⟩
      have hex := (hdrop o hom hp1).1 o' ho' hoa.symm
      rwa [ite_eq_right (hoa ▸ hne'), Nat.zero_add] at hex
  have hheap' : HeapClean rt σ' := by
    have hbn' : HInv rt σ' := by
      change BigNumRtWf rt σ'.st σ'.scr σ'.scrLimbs
      rw [hscr_s, hlim_s]
      exact bigNumRtWf_of_preservesMeta hinv.1.1.1 hpm_s
    refine ⟨⟨hbn', fun o' ho' => (hall' o' ho').1, hcl', ?_, ?_⟩, hnodup'⟩
    · have hlen := map_sum_le_of_addr_nodup (fun _ => 1) σ'.objs σ_mid.objs hnodup'
        (fun o' ho' => let ⟨_, _, o, hom, hoa, _⟩ := hall' o' ho'; ⟨o, hom, hoa, rfl⟩)
      rw [← list_len_eq_map_ones_sum, ← list_len_eq_map_ones_sum] at hlen
      have hlen_m : σ_mid.objs.length = σ.objs.length := by rw [hmid_eq]; simp
      have hwc : σ'.st.workCap = σ.st.workCap := by simp [RtC0State.workCap, hpm_s.2.2.2.2.2.1]
      have := hinv.1.1.2.2.2.1; omega
    · intro o' ho'
      obtain ⟨o, ho, _, _, hrc⟩ := horig_of_keep o' ho'
      have hbd := hinv.1.1.2.2.2.2 o ho
      rcases hrc with ⟨_, h2⟩ | ⟨_, hp2, hle, _⟩
      · simp [h2]
      · have : o'.rc.toNat ≤ o.rc.toNat := by
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at hle
          split at hle <;> split at hle <;> omega
        omega
  have hsound' : HandlesRcSound (frameHandles rf') σ'.objs := by
    refine ⟨hpers', fun y' hy' hy'pos => ?_⟩
    obtain ⟨y, hy, hdeq, hne, hrc⟩ := horig_of_keep y' hy'
    rcases hrc with ⟨_, h2⟩ | ⟨hypos, _, _, hex⟩
    · simp [h2] at hy'pos
    · have hnp_le := dec_cold_nonPersistRefs_le hndm hnodup' hrel_sub y'.addr
      rw [hmid_np] at hnp_le
      have hcnt_y : (frameHandles rf').count y'.addr = (frameHandles rf).count y'.addr := by
        have := hcnt_f y'.addr; rw [ite_eq_right hne] at this; omega
      have hs := hsound.2 y hy hypos
      rw [hdeq.1] at hnp_le hcnt_y ⊢
      omega
  have hkeep_u : ∀ u ∈ ctx1.vars, u.isLive = true → ¬u.ty.isScalar = true →
      ∀ bvu, rf'.envH u.id = some (u.ty, .i64 bvu) → bvu &&& 1#64 = 0#64 →
        ∃ q' ∈ σ'.objs, q'.addr = bvu := by
    intro u hu hul hns bvu henvu hevu
    obtain ⟨_, _, _, hhu, _, hnon⟩ := hvars1 u hu hul
    obtain ⟨bvu0, hwu0, hno_u, hpers_u, _, hbor_u⟩ := hnon hns
    have hbv_eq : bvu = bvu0 := by have := henvu.symm.trans (hwu0 ▸ hhu); cases this; rfl
    subst hbv_eq
    by_cases hno_t : u.noRc = true
    · exact absurd hevu (hno_u hno_t)
    have hno_f : u.noRc = false := Bool.eq_false_iff.mpr hno_t
    by_cases hp_t : u.persistent = true
    · obtain ⟨q, hq, hqa, hq0⟩ := hpers_u hp_t hevu
      obtain ⟨qm, hqm, hqma, hqm0⟩ := horig_m q hq hq0
      obtain ⟨q', hq', hq'a, _⟩ := hzero' qm hqm hqm0
      exact ⟨q', hq', hq'a.trans (hqma.trans hqa)⟩
    have hp_f : u.persistent = false := Bool.eq_false_iff.mpr hp_t
    by_cases hbor_t : u.borrowed = true
    · exact (dec_cold_backed hnodup_objs hndm hcl' hrel_sub hm_orig horig_m hzero'
        hkeep_fh_roots (hbor_u hno_f hp_f hbor_t hevu).1).2
    have hbor_f' : u.borrowed = false := Bool.eq_false_iff.mpr hbor_t
    have hu_own : 0 < u.owned := by
      have := hul
      simp [RcVar.isLive, hno_f, hp_f, hbor_f', (hclean1 u hu).2.2.2.2] at this
      exact this
    have hu_rt := (hclean1 u hu).2.2.2.2
    have hvh : 1 ≤ (varHandles rf'.envH u).count bvu := by
      simp [varHandles, hno_f, hp_f, hu_rt, beq_false_of_ne (by omega : u.owned ≠ 0),
        henvu, Word.i64, Word.toBV64?, beq_iff_eq.mpr hevu]
      exact hu_own
    have hlh : 1 ≤ (frameHandles rf').count bvu := by
      dsimp only [frameHandles, localHandles, rf']
      simp only [List.count_append]
      have hsub : (varHandles rf.envH u).Sublist ((ctx1.vars.map (varHandles rf.envH)).flatten) :=
        List.sublist_flatten_of_mem (List.mem_map.mpr ⟨u, hu, rfl⟩)
      have := hsub.count_le bvu
      change 1 ≤ (varHandles rf.envH u).count bvu at hvh
      omega
    exact hkeep_fh bvu hlh
  have hvars' : ∀ u ∈ ctx1.vars, VarInv u rf' σ'.objs := by
    intro u hu hul
    obtain ⟨pu, wu, hp, hh, hrep, hnon⟩ := hvars1 u hu hul
    have hrep' : ValRep u.ty pu wu σ'.objs := by
      refine valRep_mono_pred (P := fun a => ∃ q' ∈ σ'.objs, q'.addr = a)
        (fun o ho _ ⟨q', hq', hq'a⟩ => by
          obtain ⟨o0, ho0, hdeq, _⟩ := horig_of_keep q' hq'
          have hoe := obj_eq_of_addr_nodup hnodup_objs ho0 ho (hdeq.1.symm.trans hq'a)
          exact ⟨q', hq', hoe ▸ hdeq⟩)
        (fun o ho _ ⟨q', hq', hq'a⟩ f hcf hevf => by
          obtain ⟨o0, ho0, hdeq, _⟩ := horig_of_keep q' hq'
          have hoe := obj_eq_of_addr_nodup hnodup_objs ho0 ho (hdeq.1.symm.trans hq'a)
          rw [← hoe, ← objDataEq_childFields hdeq] at hcf
          exact hcl' q' hq' f hcf hevf)
        hrep
        (fun hns bvu hwu hevu => hkeep_u u hu hul hns bvu (hwu ▸ hh) hevu)
    refine ⟨pu, wu, hp, hh, hrep', fun hns => ?_⟩
    obtain ⟨bvu, hwu, hno_u, hpers_u, hex_u, hbor_u⟩ := hnon hns
    refine ⟨bvu, hwu, hno_u, fun hp' hev' => ?_, fun hex' => ?_, fun hn0' hp0' hb0' hevu => ?_⟩
    · obtain ⟨q, hq, hqa, hq0⟩ := hpers_u hp' hev'
      obtain ⟨qm, hqm, hqma, hqm0⟩ := horig_m q hq hq0
      obtain ⟨q', hq', hq'a, hq'0⟩ := hzero' qm hqm hqm0
      exact ⟨q', hq', hq'a.trans (hqma.trans hqa), hq'0⟩
    · obtain ⟨hx1, hx2, hx3, hxo⟩ := hex_u hex'
      refine ⟨hx1, hx2, hx3, fun hevu => ?_⟩
      obtain ⟨o_u, ho_u, ho_ua, ho_urc⟩ := hxo hevu
      obtain ⟨o', ho', ho'a⟩ := hkeep_u u hu hul hns bvu (hwu ▸ hh) hevu
      obtain ⟨ou0, hou0, hdeq, _, hrc⟩ := horig_of_keep o' ho'
      have hoe := obj_eq_of_addr_nodup hnodup_objs hou0 ho_u
        (hdeq.1.symm.trans (ho'a.trans ho_ua.symm))
      subst hoe
      have ho_pos : 0 < ou0.rc.toInt := by rw [ho_urc]; decide
      have ho_np0 : nonPersistRefs σ.objs ou0.addr = 0 := by
        have hhu' : rf'.envH u.id = some (u.ty, .i64 bvu) := hwu ▸ hh
        have hvh : 1 ≤ (varHandles rf'.envH u).count bvu := by
          simp [varHandles, hx1, hx2, (hclean1 u hu).2.2.2.2,
            hhu', Word.i64, Word.toBV64?, beq_iff_eq.mpr hevu, hx3]
        have hlh : 1 ≤ (frameHandles rf').count ou0.addr := by
          rw [ho_ua]
          dsimp only [frameHandles, localHandles, rf']
          simp only [List.count_append]
          have hsub : (varHandles rf.envH u).Sublist
              ((ctx1.vars.map (varHandles rf.envH)).flatten) :=
            List.sublist_flatten_of_mem (List.mem_map.mpr ⟨u, hu, rfl⟩)
          have := hsub.count_le bvu
          change 1 ≤ (varHandles rf.envH u).count bvu at hvh
          omega
        have hcnt_f_u : (frameHandles rf').count ou0.addr ≤ (frameHandles rf).count ou0.addr := by
          have := hcnt_f ou0.addr
          change ((frameHandles rf').count ou0.addr + if ou0.addr = bv then n else 0) =
            (frameHandles rf).count ou0.addr at this
          split at this <;> omega
        have hs := hsound.2 ou0 ho_u ho_pos
        rw [ho_urc] at hs; simp at hs; omega
      have hnp_m0 : nonPersistRefs (freedObjs σ_mid.objs σ'.objs) ou0.addr = 0 := by
        have := dec_cold_nonPersistRefs_le hndm hnodup' hrel_sub ou0.addr
        rw [hmid_np, ho_np0] at this; omega
      rcases hrc with ⟨h1, _⟩ | ⟨_, _, _, hex⟩
      · rw [ho_urc] at h1; cases h1
      · rw [hnp_m0, Nat.add_zero, ho_urc] at hex
        have ho'_1 : o'.rc = 1#32 := BitVec.eq_of_toNat_eq (by simpa using hex)
        exact ⟨o', ho', ho'a, ho'_1⟩
    · obtain ⟨hbk1, hbk2⟩ := hbor_u hn0' hp0' hb0' hevu
      have hbk1' := (dec_cold_backed hnodup_objs hndm hcl' hrel_sub hm_orig horig_m hzero'
        hkeep_fh_roots hbk1).1
      cases hpar : u.parent? with
      | none =>
        rw [hpar] at hbk2
        dsimp only at hbk2 ⊢
        have hbk_r : ∀ r ∈ rf'.extH ++ rf'.ghostH,
            (∃ o ∈ σ.objs, o.addr = r ∧ o.rc ≠ 0#32) → ∃ r' ∈ σ'.objs, r'.addr = r :=
          fun r hr _ => hkeep_fh r
            (by
              dsimp only [rf'] at hr
              have hcp := List.count_pos_iff.mpr hr
              dsimp only [frameHandles]
              simp only [List.count_append] at hcp ⊢
              omega)
        exact ⟨hbk1', (dec_cold_backed hnodup_objs hndm hcl' hrel_sub hm_orig horig_m hzero'
          hbk_r hbk2).1⟩
      | some p =>
        rw [hpar] at hbk2
        dsimp only at hbk2 ⊢
        obtain ⟨pv, hpvm, hpvid, hp1, hp2, hp3, hp_bk⟩ := hbk2
        obtain ⟨pvc, hpvc_m, hpvc_id, hpvc1, hpvc2, hpvc3, _⟩ := hpo1 u hu p hpar
        obtain ⟨_, wpc, _, hhpc, _, hnon_pc⟩ := hvars1 pvc hpvc_m (by simp [RcVar.isLive, hpvc3])
        have hns_pc : ¬pvc.ty.isScalar = true := fun hs => by
          have := (hclean1 pvc hpvc_m).1.2 hs; rw [hpvc1] at this; cases this
        obtain ⟨bpc, hwpc, _⟩ := hnon_pc hns_pc
        have hpc_keep : ∀ r ∈ (match rf'.envH p with
            | some (_, w) => match w.toBV64? with | some bp => [bp] | none => []
            | none => []) ++ (rf'.extH ++ rf'.ghostH),
            (∃ o ∈ σ.objs, o.addr = r ∧ o.rc ≠ 0#32) → ∃ r' ∈ σ'.objs, r'.addr = r := by
          intro r hr ⟨or0, hor0, hor0a, _⟩
          dsimp only [rf'] at hr
          rcases List.mem_append.mp hr with hrp | hre
          · rw [← hpvc_id, hhpc, hwpc] at hrp
            simp only [Word.i64, Word.toBV64?, List.mem_singleton] at hrp
            rw [hrp] at hor0a ⊢
            have hev_p : bpc &&& 1#64 = 0#64 :=
              bv64_and1_zero_of_mod8_val (hor0a ▸ (hwf_all or0 hor0).2.1)
            exact hkeep_u pvc hpvc_m (by simp [RcVar.isLive, hpvc3]) hns_pc bpc
              (hwpc ▸ hhpc) hev_p
          · exact hkeep_fh r
              (by
                have hcp := List.count_pos_iff.mpr hre
                dsimp only [frameHandles]
                simp only [List.count_append] at hcp ⊢
                omega)
        exact ⟨hbk1', pv, hpvm, hpvid, hp1, hp2, hp3,
          (dec_cold_backed hnodup_objs hndm hcl' hrel_sub hm_orig horig_m hzero'
            hpc_keep hp_bk).1⟩
  exact ⟨hheap', hsound', hvars', hkeep_u⟩

private theorem dec_cold_aux_invs {rt : BitVec 64} {rf rf0 : RcFrame} {σ σ0 σ_mid σ' : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr : Nat}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hnorc : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf)
    (hepres : EntryPres rf0 σ0 rf σ) (hsbp : SharedBoolPreds rf.ctx) (hexcl : ExclCtorHeap rf)
    (hshdP : ShadowOk sm rf.ctx ρP rf.envP) (hres : ResStateInv σ rem wr rcr)
    {x n : Nat} (hn : 0 < n) {v : RcVar} (hget : rf.ctx.get? x = some v)
    (hno : v.noRc = false) (hpers : v.persistent = false)
    {bv : BitVec 64} {idx : Nat} (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    (hrc_eq : σ.objs[idx].rc.toNat = n) (hown_eq : v.owned = n)
    {ctx1 : RcCtx} (hcons : rf.ctx.consumeVar x n = .ok ctx1)
    (hbor_f : v.borrowed = false)
    (hsh_guard : ∀ p ∈ rf.ctx.sharedPreds, ∀ vb vt,
      rf.ctx.get? p.1 = some vb → rf.ctx.get? p.2 = some vt →
      (!vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 || p.2 == x || vt.excl) = true)
    (hmid_eq : σ_mid =
      { σ with objs := σ.objs.set idx (σ.objs[idx].withRc 1#32) })
    (hpm : σ'.st.PreservesMeta σ_mid.st) (hrem : σ'.st.rem = σ_mid.st.rem)
    (hscr : σ'.scr = σ_mid.scr) (hlim : σ'.scrLimbs = σ_mid.scrLimbs)
    (hnodup' : (σ'.objs.map LcnfObj.addr).Nodup)
    (hcold : DecColdRel bv σ_mid.objs σ'.objs)
    (hperm_ex : ∀ s ≠ x, (localHandlesExcept rf.ctx rf.envH s).Perm
      (localHandlesExcept ctx1 rf.envH s ++ consumeVarHandles rf x n))
    (hnd1 : (ctx1.vars.map RcVar.id).Nodup) (hclean1 : CleanVars ctx1) (hpo1 : ParentsOwned ctx1)
    (hvars1 : ∀ u ∈ ctx1.vars, VarInv u { rf with ctx := ctx1 } σ.objs)
    (hmid_np : ∀ a, nonPersistRefs σ_mid.objs a = nonPersistRefs σ.objs a)
    (hkeep_fh : ∀ a, 0 < (frameHandles { rf with ctx := ctx1 }).count a →
      ∃ q' ∈ σ'.objs, q'.addr = a)
    (hkeep_u : ∀ u ∈ ctx1.vars, u.isLive = true → ¬u.ty.isScalar = true →
      ∀ bvu, ({ rf with ctx := ctx1 } : RcFrame).envH u.id = some (u.ty, .i64 bvu) →
        bvu &&& 1#64 = 0#64 → ∃ q' ∈ σ'.objs, q'.addr = bvu) :
    let rf' : RcFrame := { rf with ctx := ctx1 }
    SharedPredInv rf' σ'.objs ∧ NoRcCorrect rf'.ctx ∧
    ParentChildBacked rf' σ'.objs ∧ SharedTargetsHeap rf' ∧
    HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs ∧ EntryPres rf0 σ0 rf' σ' ∧
    SharedBoolVars rf'.ctx ∧ SharedBoolPreds rf'.ctx ∧ ExclCtorHeap rf' ∧
    ShadowOk sm rf'.ctx ρP rf'.envP ∧ ResStateInv σ' rem wr rcr := by
  intro rf'
  have hnodup := hinv.2.1
  have hwf_all := hinv.1.1.2.1
  have hnodup_objs := hinv.1.2
  have _ := hpo
  have hpm_s : σ'.st.PreservesMeta σ.st := (by subst hmid_eq; rfl : σ_mid.st = σ.st) ▸ hpm
  have hrem_s : σ'.st.rem = σ.st.rem := hrem.trans (by subst hmid_eq; rfl)
  have hscr_s : σ'.scr = σ.scr := hscr.trans (by subst hmid_eq; rfl)
  have hlim_s : σ'.scrLimbs = σ.scrLimbs := hlim.trans (by subst hmid_eq; rfl)
  have hndm : (σ_mid.objs.map LcnfObj.addr).Nodup := by
    rw [hmid_eq]; dsimp only
    rw [list_map_addr_set_eq hidx (rfl : (σ.objs[idx].withRc 1#32).addr = σ.objs[idx].addr)]
    exact hnodup_objs
  have hm_orig : ∀ q ∈ σ_mid.objs, ∃ q0 ∈ σ.objs, q0.addr = q.addr ∧
      q0.tag = q.tag ∧ q0.fields = q.fields ∧ (q0.rc = 0#32 ↔ q.rc = 0#32) := by
    intro q hqm
    rw [hmid_eq] at hqm; dsimp only at hqm
    rw [list_mem_set_iff hidx] at hqm
    rcases hqm with rfl | ⟨j, hj, _, rfl⟩
    · refine ⟨σ.objs[idx], List.getElem_mem hidx, rfl, rfl, rfl, ?_⟩
      simp only [LcnfObj.withRc]
      constructor
      · intro h0; rw [h0] at hrc_eq; simp at hrc_eq; omega
      · intro h0; cases h0
    · exact ⟨σ.objs[j], List.getElem_mem hj, rfl, rfl, rfl, Iff.rfl⟩
  have hm_eq_ne : ∀ q ∈ σ_mid.objs, q.addr ≠ bv → q ∈ σ.objs := by
    intro q hqm hne
    rw [hmid_eq] at hqm; dsimp only at hqm
    rw [list_mem_set_iff hidx] at hqm
    rcases hqm with rfl | ⟨j, hj, _, rfl⟩
    · exact absurd haddr hne
    · exact List.getElem_mem hj
  have horig_m : ∀ q0 ∈ σ.objs, q0.rc = 0#32 →
      ∃ q ∈ σ_mid.objs, q.addr = q0.addr ∧ q.rc = 0#32 := by
    intro q0 hq0 hq0z
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq0
    have hij : j ≠ idx := fun h => by
      subst h; rw [hq0z] at hrc_eq; simp at hrc_eq; omega
    exact ⟨σ.objs[j], by
      rw [hmid_eq]; dsimp only
      exact (list_mem_set_iff hidx).mpr (Or.inr ⟨j, hj, hij, rfl⟩), rfl, hq0z⟩
  rcases hcold with ⟨_, _, _, hcl', hall', _, _, hzero', hdrop⟩
  have hrel_sub : ∀ o' ∈ σ'.objs, ∃ o ∈ σ_mid.objs, o.addr = o'.addr ∧ o'.tag = o.tag ∧
      o'.fields = o.fields ∧
      ((o.rc = 0#32 ∧ o'.rc = 0#32) ∨ (0 < o.rc.toInt ∧ 0 < o'.rc.toInt)) := by
    intro o' ho'
    obtain ⟨_, _, o, ho, hoa, _, _, htg, _, _, _, _, _, hfd, _, _, hrc⟩ := hall' o' ho'
    refine ⟨o, ho, hoa, htg, hfd, ?_⟩
    rcases hrc with h1 | ⟨hp1, hp2, _⟩
    · exact Or.inl h1
    · exact Or.inr ⟨hp1, hp2⟩
  have horig_of_keep : ∀ o' ∈ σ'.objs, ∃ o ∈ σ.objs, ObjDataEq o o' ∧ o'.addr ≠ bv ∧
      ((o.rc = 0#32 ∧ o'.rc = 0#32) ∨
       (0 < o.rc.toInt ∧ 0 < o'.rc.toInt ∧ o'.rc.toInt ≤ o.rc.toInt ∧
        o'.rc.toNat + nonPersistRefs (freedObjs σ_mid.objs σ'.objs) o.addr = o.rc.toNat)) := by
    intro o' ho'
    obtain ⟨hwf', hne', o, hom, hoa, hcs, hot, htg, _, _, hcp, has, hsl, hfd, hsd, hlm, hrc⟩ :=
      hall' o' ho'
    have ho : o ∈ σ.objs := hm_eq_ne o hom (hoa ▸ hne')
    refine ⟨o, ho, objDataEq_of_decCold hoa hwf' hcs hot htg hcp has hsl hfd hsd hlm,
      hne', ?_⟩
    rcases hrc with ⟨h1, h2⟩ | ⟨hp1, hp2, hle⟩
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr ⟨hp1, hp2, hle, ?_⟩
      have hex := (hdrop o hom hp1).1 o' ho' hoa.symm
      rwa [ite_eq_right (hoa ▸ hne'), Nat.zero_add] at hex
  have hsp' : SharedPredInv rf' σ'.objs := by
    intro p hp vb1 vs1 hgb1 hgs1 _ hsno hspers
    have hpx : p.2 ≠ x := consumeVar_cold_sharedPreds_ne hget hno hpers hn hown_eq hbor_f hcons p hp
    obtain ⟨hp0, vb0, vs0, bvs, hgb0, hgs0, hvb0_live, hvs0_no, hvs0_ps, hvs0_ty, henvs0, hevs⟩ :=
      dec_sp_target_info hinv hsth hsbp hcons hp hgs1 hsno hspers
    have henvs : rf'.envH p.2 = some (vs1.ty, .i64 bvs) := hvs0_ty ▸ henvs0
    have hsp_orig := hinv.2.2.2.2 p hp0 vb0 vs0 hgb0 hgs0 hvb0_live hvs0_no hvs0_ps
    have hvs_guard := hsh_guard p hp0 vb0 vs0 hgb0 hgs0
    have hpx_b : (p.2 == x) = false := beq_false_of_ne hpx
    simp only [hvb0_live, Bool.not_true, hvs0_no, hvs0_ps, hpx_b, Bool.false_or, Bool.or_false,
      Bool.or_eq_true] at hvs_guard
    refine ⟨fun htag => ⟨bvs, henvs, hevs, fun hspos => ?_⟩, fun htag hspos => ?_⟩
    · have hvb1_l : vs0.owned ≠ 0 := by
        obtain ⟨w0, hw0, _, _, _, _, hle_w, _, _⟩ :=
          consumeVar_get?_live_back hnodup hclean hcons p.2 hgs1 (by simp [RcVar.isLive, hspos])
        rw [hgs0] at hw0; cases hw0; omega
      have hexcl_vs0 : vs0.excl = true := by
        rcases hvs_guard with h0 | hx_t
        · exact absurd (beq_iff_eq.mp h0) hvb1_l
        · exact hx_t
      have hvs0_ns : ¬vs0.ty.isScalar = true := fun hs => by
        have := (hclean vs0 (RcCtx.get?_mem hgs0).1).1.2 hs; rw [hvs0_no] at this; cases this
      obtain ⟨_, wu_s, _, hhu_s, _, hnon_s⟩ := hinv.2.2.2.1 vs0 (RcCtx.get?_mem hgs0).1
        (by simp [RcVar.isLive, Nat.pos_of_ne_zero hvb1_l])
      obtain ⟨bvs_u, hwu_s, _, _, hex_s, _⟩ := hnon_s hvs0_ns
      obtain ⟨_, _, hvs0_own1, hxs_o⟩ := hex_s hexcl_vs0
      have hvs1_own1 : vs1.owned = 1 := by
        obtain ⟨w0, hw0, _, _, _, _, hle_w, _, _⟩ :=
          consumeVar_get?_live_back hnodup hclean hcons p.2 hgs1 (by simp [RcVar.isLive, hspos])
        rw [hgs0] at hw0; cases hw0; omega
      obtain ⟨bvs0, henvs_orig, _, hsp_o⟩ := hsp_orig.1 htag
      obtain ⟨hnp_zero, o_s, ho_s, ho_sa, ho_src⟩ := hsp_o (Nat.pos_of_ne_zero hvb1_l)
      have hb0_eq : bvs0 = bvs := by have h := henvs_orig.symm.trans henvs0; cases h; rfl
      rw [hb0_eq] at hnp_zero
      have hc0 : (localHandlesExcept rf.ctx rf.envH p.2 ++ rf.extH ++ rf.ghostH).count bvs = 0 := by
        omega
      have hnp0_bv : nonPersistRefs σ.objs bvs = 0 := by omega
      have hnp_le : nonPersistRefs σ'.objs bvs +
          (localHandlesExcept ctx1 rf'.envH p.2 ++ rf'.extH ++ rf'.ghostH).count bvs = 0 := by
        have hpex := (hperm_ex p.2 hpx).count_eq bvs
        have hnp_sub := dec_cold_nonPersistRefs_le hndm hnodup' hrel_sub bvs
        rw [hmid_np] at hnp_sub
        dsimp only [rf'] at *
        simp only [List.count_append] at hc0 hpex ⊢
        omega
      have ho_s' : ∃ o' ∈ σ'.objs, o'.addr = bvs ∧ o'.rc.toNat = vs1.owned := by
        have hvs_mem := (RcCtx.get?_mem hgs1).1
        have hvh_s : 1 ≤ (varHandles rf'.envH vs1).count bvs := by
          simp [varHandles, hsno, hspers, (hclean1 vs1 hvs_mem).2.2.2.2,
            beq_false_of_ne (by omega : vs1.owned ≠ 0),
            (RcCtx.get?_mem hgs1).2 ▸ henvs, Word.i64, Word.toBV64?, beq_iff_eq.mpr hevs]
          omega
        have hlh_s : 1 ≤ (frameHandles rf').count bvs := by
          dsimp only [frameHandles, localHandles, rf']
          simp only [List.count_append]
          have hsub : (varHandles rf.envH vs1).Sublist
              ((ctx1.vars.map (varHandles rf.envH)).flatten) :=
            List.sublist_flatten_of_mem (List.mem_map.mpr ⟨vs1, hvs_mem, rfl⟩)
          have := hsub.count_le bvs
          change 1 ≤ (varHandles rf.envH vs1).count bvs at hvh_s
          omega
        obtain ⟨o', ho', ho'a⟩ := hkeep_fh bvs hlh_s
        obtain ⟨ox, hox, hdeq, _, hrc⟩ := horig_of_keep o' ho'
        have hoe := obj_eq_of_addr_nodup hnodup_objs hox ho_s
          (hdeq.1.symm.trans (ho'a.trans (ho_sa.trans hb0_eq).symm))
        subst ox
        have hnp_fr0 : nonPersistRefs (freedObjs σ_mid.objs σ'.objs) o_s.addr = 0 := by
          have := dec_cold_nonPersistRefs_le hndm hnodup' hrel_sub o_s.addr
          have hnp0 : nonPersistRefs σ.objs o_s.addr = 0 := by rw [ho_sa, hb0_eq]; exact hnp0_bv
          rw [hmid_np, hnp0] at this; omega
        rcases hrc with ⟨h0, _⟩ | ⟨_, _, _, hex⟩
        · rw [h0] at ho_src; simp at ho_src; omega
        · rw [hnp_fr0, Nat.add_zero, ho_src, hvs0_own1] at hex
          exact ⟨o', ho', ho'a, hex.trans hvs1_own1.symm⟩
      exact ⟨hnp_le, ho_s'⟩
    · exfalso
      have hvb1_l : vs0.owned ≠ 0 := by
        obtain ⟨w0, hw0, _, _, _, _, hle_w, _, _⟩ :=
          consumeVar_get?_live_back hnodup hclean hcons p.2 hgs1 (by simp [RcVar.isLive, hspos])
        rw [hgs0] at hw0; cases hw0; omega
      have hexcl_vs0 : vs0.excl = true := by
        rcases hvs_guard with h0 | hx_t
        · exact absurd (beq_iff_eq.mp h0) hvb1_l
        · exact hx_t
      have hvs0_ns : ¬vs0.ty.isScalar = true := fun hs => by
        have := (hclean vs0 (RcCtx.get?_mem hgs0).1).1.2 hs; rw [hvs0_no] at this; cases this
      obtain ⟨_, wu_s, _, hhu_s, _, hnon_s⟩ := hinv.2.2.2.1 vs0 (RcCtx.get?_mem hgs0).1
        (by simp [RcVar.isLive, Nat.pos_of_ne_zero hvb1_l])
      obtain ⟨bvs_u, hwu_s, _, _, hex_s, _⟩ := hnon_s hvs0_ns
      obtain ⟨_, _, hvs0_own1, hxs_o⟩ := hex_s hexcl_vs0
      have hb_eq : bvs_u = bvs := by
        have h1 := ((RcCtx.get?_mem hgs0).2 ▸ hhu_s).symm.trans henvs0
        rw [hwu_s] at h1; cases h1; rfl
      have hev_u : bvs_u &&& 1#64 = 0#64 := hb_eq ▸ hevs
      obtain ⟨o_ex, ho_ex, ho_exa, ho_exrc⟩ := hxs_o hev_u
      obtain ⟨bvs', henvs', _, o_s, ho_s, ho_sa, horc⟩ :=
        hsp_orig.2 htag (Nat.pos_of_ne_zero hvb1_l)
      have hbe2 : bvs' = bvs := by have h := henvs'.symm.trans henvs0; cases h; rfl
      have hoe := obj_eq_of_addr_nodup hnodup_objs ho_ex ho_s
        (ho_exa.trans (hb_eq.trans (ho_sa.trans hbe2).symm))
      rw [← hoe, ho_exrc] at horc
      rcases horc with h0 | hlt
      · cases h0
      · simp at hlt; omega
  have hnorc1 := noRcCorrect_consumeVar hnodup hnorc hcons
  have hpcb0 := parentChildBacked_consumeVar hnodup hclean hcons hpcb
  have hpcb1 : ParentChildBacked rf' σ'.objs := by
    intro u hu hul huno hupers hubor q hpar bvu henvu hevu
    rcases hpcb0 u hu hul huno hupers hubor q hpar bvu henvu hevu with hext | hch
    · have hbk_r : ∀ r ∈ rf'.extH ++ rf'.ghostH,
          (∃ o ∈ σ.objs, o.addr = r ∧ o.rc ≠ 0#32) → ∃ r' ∈ σ'.objs, r'.addr = r :=
        fun r hr _ => hkeep_fh r (by
          dsimp only [rf'] at hr
          have hcp := List.count_pos_iff.mpr hr
          dsimp only [frameHandles]; simp only [List.count_append] at hcp ⊢; omega)
      exact Or.inl (dec_cold_backed hnodup_objs hndm hcl' hrel_sub hm_orig horig_m hzero'
        hbk_r hext).1
    · obtain ⟨wp, o_q, hwp, hqa, ho_q, o_mid, ho_mid, hreach_mid, hcf⟩ := hch
      obtain ⟨pvc, hpvc_m, hpvc_id, hpvc1, hpvc2, hpvc3, _⟩ := hpo1 u hu q hpar
      obtain ⟨_, wpc, _, hhpc, _, hnon_pc⟩ := hvars1 pvc hpvc_m (by simp [RcVar.isLive, hpvc3])
      have hns_pc : ¬pvc.ty.isScalar = true := fun hs => by
        have := (hclean1 pvc hpvc_m).1.2 hs; rw [hpvc1] at this; cases this
      obtain ⟨bpc, hwpc, _⟩ := hnon_pc hns_pc
      have hbp_eq : bpc = o_q.addr := by
        have h1 := ((hpvc_id ▸ hhpc).symm.trans hwp)
        rw [hwpc] at h1; cases h1
        simpa [Word.i64, Word.toBV64?] using hqa
      have hq_keep : ∃ o_q' ∈ σ'.objs, o_q'.addr = o_q.addr := by
        rw [← hbp_eq]
        exact hkeep_u pvc hpvc_m (by simp [RcVar.isLive, hpvc3]) hns_pc bpc
          (hwpc ▸ hhpc) (hbp_eq ▸ bv64_and1_zero_of_mod8_val (hwf_all o_q ho_q).2.1)
      obtain ⟨o_q', ho_q', hq'a⟩ := hq_keep
      obtain ⟨hreach', o_mid', ho_mid', hm'a⟩ :=
        dec_cold_nonPersistReach hnodup_objs hndm hcl' hrel_sub hm_orig ⟨o_q', ho_q', hq'a⟩
          hreach_mid
      obtain ⟨om0, hom0, hdeq_m, _⟩ := horig_of_keep o_mid' ho_mid'
      have hoe := obj_eq_of_addr_nodup hnodup_objs hom0 ho_mid (hdeq_m.1.symm.trans hm'a)
      have hcf' : bvu ∈ o_mid'.childFields := by rw [objDataEq_childFields hdeq_m, hoe]; exact hcf
      exact Or.inr ⟨wp, o_q', hwp, hqa.trans (congrArg some hq'a.symm), ho_q', o_mid', ho_mid',
        hq'a ▸ hm'a ▸ hreach', hcf'⟩
  have hsth1 := sharedTargetsHeap_consumeVar hnodup hsth hcons
  have hhih1 : HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs := fun a ha =>
    hkeep_fh a (by
      dsimp only [rf'] at ha
      have hca := List.count_pos_iff.mpr ha
      dsimp only [frameHandles]; simp only [List.count_append] at hca ⊢; omega)
  have hepres1 : EntryPres rf0 σ0 rf' σ' := by
    have ⟨hhs0, hiso0, hext0, hgh0, hgc0⟩ := hepres
    have hhs_step : HeapStepRel (rf0.extH ++ rf0.ghostH) σ σ' := by
      have hext_keep : ∀ r ∈ rf0.extH ++ rf0.ghostH,
          (∃ o ∈ σ.objs, o.addr = r ∧ o.rc ≠ 0#32) → ∃ r' ∈ σ'.objs, r'.addr = r := by
        intro r hr _
        apply hkeep_fh r
        dsimp only [frameHandles]; simp only [List.count_append]
        rcases List.mem_append.mp hr with hr1 | hr2
        · have : r ∈ rf.extH := by rw [hext0]; exact hr1
          have := List.count_pos_iff.mpr this; omega
        · have : r ∈ rf.ghostH := hgh0 r hr2
          have := List.count_pos_iff.mpr this; omega
      refine ⟨hpm_s.toCallMeta, hscr_s, hlim_s, fun q hq _ hbk => ?_, fun a ha =>
        (dec_cold_backed hnodup_objs hndm hcl' hrel_sub hm_orig horig_m hzero'
          hext_keep ha).1⟩
      obtain ⟨_, q', hq', hq'a⟩ :=
        dec_cold_backed hnodup_objs hndm hcl' hrel_sub hm_orig horig_m hzero' hext_keep hbk
      obtain ⟨q0, hq0, hdeq, _, hrc⟩ := horig_of_keep q' hq'
      have hoe := obj_eq_of_addr_nodup hnodup_objs hq0 hq (hdeq.1.symm.trans hq'a)
      subst hoe
      refine ⟨q', hq', hdeq, fun h0 => ?_, fun hp => ?_⟩
      · rcases hrc with ⟨_, h2⟩ | ⟨hp0, _, _⟩
        · exact h2
        · rw [h0] at hp0; cases hp0
      · rcases hrc with ⟨h0, _⟩ | ⟨_, hp2, _⟩
        · rw [h0] at hp; cases hp
        · exact hp2
    refine ⟨heapStepRel_trans hhs0 hhs_step, fun a ha hiso_a0 => ?_, hext0, hgh0, hgc0⟩
    obtain ⟨⟨hiso_live, hiso_np, o_a, ho_a, ho_awf, ho_aa, ho_arc1⟩, ha_rc1⟩ := hiso0 a ha hiso_a0
    have ha_fh : 1 ≤ (frameHandles rf').count a := by
      dsimp only [frameHandles, rf']; simp only [List.count_append]
      rcases List.mem_append.mp ha with ha1 | ha2
      · have : a ∈ rf.extH := by rw [hext0]; exact ha1
        have := List.count_pos_iff.mpr this; omega
      · have : a ∈ rf.ghostH := hgh0 a ha2
        have := List.count_pos_iff.mpr this; omega
    obtain ⟨oa', hoa', hoa'a⟩ := hkeep_fh a ha_fh
    obtain ⟨oa0, hoa0, hdeq_a, _, hrc_a⟩ := horig_of_keep oa' hoa'
    have hoe := obj_eq_of_addr_nodup hnodup_objs hoa0 ho_a
      (hdeq_a.1.symm.trans (hoa'a.trans ho_aa.symm))
    subst hoe
    have hnp_fr0 : nonPersistRefs (freedObjs σ_mid.objs σ'.objs) oa0.addr = 0 := by
      have := dec_cold_nonPersistRefs_le hndm hnodup' hrel_sub oa0.addr
      have hnp0 : nonPersistRefs σ.objs oa0.addr = 0 := by rw [ho_aa]; exact hiso_np
      rw [hmid_np, hnp0] at this; omega
    have hoa'_rc1 : oa'.rc = 1#32 := by
      rcases hrc_a with ⟨h0, _⟩ | ⟨_, _, _, hex⟩
      · rw [ho_arc1] at h0; cases h0
      · rw [hnp_fr0, Nat.add_zero, ho_arc1] at hex
        exact BitVec.eq_of_toNat_eq (by simpa using hex)
    have hlive_a : ∀ u ∈ ctx1.vars, u.isLive = true → !u.ty.isScalar = true →
        ∀ w, rf'.envH u.id = some (u.ty, w) → w.toBV64? ≠ some a := by
      intro u hu hul hns w hw
      obtain ⟨w0, hw0, w0_l, _, _, _⟩ :=
        consumeVar_get?_live_back hnodup hclean hcons u.id (rcCtx_get?_of_mem hnd1 hu) hul
      have hw0_ty := (consumeVar_preserves_flags hnodup hcons u.id).symm
      rw [rcCtx_get?_of_mem hnd1 hu, hw0] at hw0_ty
      have hty : w0.ty = u.ty := by simpa using congrArg (Option.map (·.2.2)) hw0_ty
      exact hiso_live w0 (RcCtx.get?_mem hw0).1 w0_l (hty ▸ hns) w
        ((RcCtx.get?_mem hw0).2 ▸ hty ▸ hw)
    have hnp_a' : nonPersistRefs σ'.objs a = 0 := by
      have := dec_cold_nonPersistRefs_le hndm hnodup' hrel_sub a
      rw [hmid_np, hiso_np] at this; omega
    refine ⟨⟨hlive_a, hnp_a', oa', hoa', hdeq_a.2.1, hoa'a, hoa'_rc1⟩, ?_⟩
    intro q0 hq0 hqa0
    obtain ⟨q, hq, hdeq_q, _⟩ := ha_rc1 q0 hq0 hqa0
    have hq_eq := obj_eq_of_addr_nodup hnodup_objs hq ho_a (hdeq_q.1.trans (hqa0.trans ho_aa.symm))
    subst hq_eq
    exact ⟨oa', hoa', objDataEq_trans hdeq_q hdeq_a, hoa'_rc1⟩
  have hsbp1 := sharedBoolPreds_consumeVar hnodup hsbp hcons
  have hsbv1 := sharedBoolPreds_vars hsbp1
  have hexcl1 := exclCtorHeap_consumeVar hnodup hclean hcons hexcl
  have hshd1 := shadowOk_consumeVar hnodup hclean hcons hshdP
  have hres1 : ResStateInv σ' rem wr rcr := by
    have hwc : σ'.st.workCap = σ.st.workCap := by simp [RtC0State.workCap, hpm_s.2.2.2.2.2.1]
    have hlen : σ'.objs.length ≤ σ.objs.length := by
      have h1 := map_sum_le_of_addr_nodup (fun _ => 1) σ'.objs σ_mid.objs hnodup'
        (fun o' ho' => let ⟨_, _, o, hom, hoa, _⟩ := hall' o' ho'; ⟨o, hom, hoa, rfl⟩)
      rw [← list_len_eq_map_ones_sum, ← list_len_eq_map_ones_sum] at h1
      have hlen_m : σ_mid.objs.length = σ.objs.length := by rw [hmid_eq]; simp
      omega
    have hm : maxObjRc σ'.objs ≤ maxObjRc σ.objs := by
      apply maxObjRc_le_of_all
      intro o' ho'
      obtain ⟨o, ho, _, _, hrc⟩ := horig_of_keep o' ho'
      have hle_m := le_maxObjRc_of_mem ho
      rcases hrc with ⟨_, h2⟩ | ⟨_, _, hle, _⟩
      · simp [h2]
      · have : o'.rc.toNat ≤ o.rc.toNat := by
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at hle
          split at hle <;> split at hle <;> omega
        omega
    have hmax_le : Nat.max 1 (maxObjRc σ'.objs) ≤ Nat.max 1 (maxObjRc σ.objs) :=
      Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hm (Nat.le_max_right _ _)⟩
    exact ⟨hrem_s ▸ hres.1, by have := hres.2.1; omega, by have := hres.2.2; omega⟩
  exact ⟨hsp', hnorc1, hpcb1, hsth1, hhih1, hepres1, hsbv1, hsbp1, hexcl1, hshd1, hres1⟩

private theorem HDecN_cold_run {bv : BitVec 64} {ty : LcTy} {chk : Bool}
    {rf : RcFrame} {σ : HState} {idx n : Nat} {K : HState → Prop}
    (hne : ty.needsRc = true) (hev : bv &&& 1#64 = 0#64)
    (hn_pos : 0 < n) (hnodup : (σ.objs.map LcnfObj.addr).Nodup)
    (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    (hwf : ∀ o ∈ σ.objs, o.Wf) (hcap : σ.objs.length ≤ σ.st.workCap)
    (hcl : lcnfHeapClosed σ.objs) (hbd : σ.objs[idx].rc.toNat < 2 ^ 31 - 1)
    (hrc_eq : σ.objs[idx].rc.toNat = n) (hnpre0 : nonPersistRefs σ.objs bv = 0)
    (hsound : HandlesRcSound (frameHandles rf) σ.objs)
    (hK : ∀ (σ' : HState),
      let σ_mid := { σ with objs := σ.objs.set idx (σ.objs[idx].withRc 1#32) }
      σ'.st.PreservesMeta σ_mid.st → σ'.st.rem = σ_mid.st.rem →
      σ'.scr = σ_mid.scr → σ'.scrLimbs = σ_mid.scrLimbs →
      (σ'.objs.map LcnfObj.addr).Nodup → DecColdRel bv σ_mid.objs σ'.objs → K σ') :
    HDecN bv ty chk n K σ := by
  rw [show n = (n - 1) + 1 from by omega]
  refine HDecN_split_last (n - 1) σ ?_
  refine HDecN_nonCold_run hne hev (n - 1) σ hnodup hidx haddr hwf hbd (by omega) ?_
  have hrc1 : σ.objs[idx].rc - BitVec.ofNat 32 (n - 1) = 1#32 := by
    apply BitVec.eq_of_toNat_eq
    have hlt32 : n - 1 < 2 ^ 32 := by omega
    have hle1 : (BitVec.ofNat 32 (n - 1) : BitVec 32) ≤ σ.objs[idx].rc := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]; omega
    rw [BitVec.toNat_sub_of_le hle1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]
    have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
    rw [hrc_eq, h1n]; omega
  rw [hrc1]
  let σ_mid : HState := { σ with objs := σ.objs.set idx (σ.objs[idx].withRc 1#32) }
  change HDec1Pre bv ty chk σ_mid ∧ ∀ σ', HDec1Rel bv ty σ_mid σ' → K σ'
  have hidx_m : idx < σ_mid.objs.length := by simp [σ_mid, hidx]
  have hwf_idx' : (σ.objs[idx].withRc 1#32).Wf :=
    lcnfObj_wf_withRc (hwf _ (List.getElem_mem hidx)) (by decide)
  have hwf_m : ∀ o ∈ σ_mid.objs, o.Wf := fun o ho => by
    rw [list_mem_set_iff hidx] at ho
    rcases ho with rfl | ⟨j, hj, _, rfl⟩
    · exact hwf_idx'
    · exact hwf _ (List.getElem_mem hj)
  have hnd_m : (σ_mid.objs.map LcnfObj.addr).Nodup := by
    dsimp only [σ_mid]
    rw [list_map_addr_set_eq hidx (rfl : (σ.objs[idx].withRc 1#32).addr = σ.objs[idx].addr)]
    exact hnodup
  have hcl_m : lcnfHeapClosed σ_mid.objs := by
    intro q hq f hf hevf
    rw [list_mem_set_iff hidx] at hq
    rcases hq with rfl | ⟨j, hj, _, rfl⟩
    · have hcf : (σ.objs[idx].withRc 1#32).childFields = σ.objs[idx].childFields := rfl
      rw [hcf] at hf
      obtain ⟨o', ho', ho'a⟩ := hcl _ (List.getElem_mem hidx) f hf hevf
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ho'
      by_cases hki : k = idx
      · subst hki; exact ⟨_, List.getElem_mem hidx_m, by simp [σ_mid, LcnfObj.withRc, ho'a]⟩
      · exact ⟨_, (list_mem_set_iff hidx).mpr (Or.inr ⟨k, hk, hki, rfl⟩), ho'a⟩
    · obtain ⟨o', ho', ho'a⟩ := hcl _ (List.getElem_mem hj) f hf hevf
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ho'
      by_cases hki : k = idx
      · subst hki; exact ⟨_, List.getElem_mem hidx_m, by simp [σ_mid, LcnfObj.withRc, ho'a]⟩
      · exact ⟨_, (list_mem_set_iff hidx).mpr (Or.inr ⟨k, hk, hki, rfl⟩), ho'a⟩
  have hnp_m : ∀ a, nonPersistRefs σ_mid.objs a = nonPersistRefs σ.objs a := fun a => by
    dsimp only [σ_mid]
    exact _root_.LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon.nonPersistRefs_set_same_nz
      σ.objs hidx (fun h => by rw [h] at hrc_eq; simp at hrc_eq; omega) (by decide) a
  have hrcs_m : RcSound bv σ_mid.objs := by
    refine ⟨fun p hp hp0 f hf hevf => ?_, fun y hy hypos => ?_⟩
    · rw [list_mem_set_iff hidx] at hp
      rcases hp with rfl | ⟨j, hj, _, rfl⟩
      · simp [LcnfObj.withRc] at hp0
      · obtain ⟨q, hq, hqa, hq0⟩ := hsound.1 _ (List.getElem_mem hj) hp0 f hf hevf
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
        have hki : k ≠ idx := fun h => by
          subst h; rw [hq0] at hrc_eq; simp at hrc_eq; omega
        exact ⟨_, (list_mem_set_iff hidx).mpr (Or.inr ⟨k, hk, hki, rfl⟩), hqa, hq0⟩
    · rw [list_mem_set_iff hidx] at hy
      rcases hy with rfl | ⟨j, hj, hji, rfl⟩
      · dsimp only [LcnfObj.withRc] at hypos ⊢
        rw [hnp_m]
        simp only [haddr, hnpre0, ↓reduceIte]; decide
      · have hjne : σ.objs[j].addr ≠ bv := fun h =>
          hji (nodup_map_getElem_inj hnodup hj hidx (h.trans haddr.symm))
        have hs := hsound.2 _ (List.getElem_mem hj) hypos
        rw [hnp_m, ite_eq_right hjne]
        omega
  refine ⟨?_, fun σ' hrel => ?_⟩
  · simp only [HDec1Pre, hne, Bool.not_true, Bool.false_eq_true, ite_false, hev, ne_eq,
      not_true_eq_false]
    exact ⟨σ_mid.objs[idx], List.getElem_mem hidx_m, by simp [σ_mid, LcnfObj.withRc, haddr],
      by simp [σ_mid, hwf_idx'], fun _ => ⟨by simp [σ_mid, hcap], hwf_m, hcl_m, hrcs_m⟩⟩
  · simp only [HDec1Rel, hne, Bool.not_true, Bool.false_eq_true, ite_false, hev, ne_eq,
      not_true_eq_false] at hrel
    rcases hrel with ⟨o0, ho0, h0a, h0rc, _⟩ | ⟨j, hj, hja, hgt, _⟩ |
        ⟨hpm, hrem, hscr, hlim, hnd', hcold⟩
    · exfalso
      have hoe := obj_eq_of_addr_nodup hnd_m ho0 (List.getElem_mem hidx_m)
        (h0a.trans (by simp [σ_mid, LcnfObj.withRc, haddr]))
      rw [hoe] at h0rc
      simp [σ_mid, LcnfObj.withRc] at h0rc
    · exfalso
      have hje : j = idx := nodup_map_getElem_inj hnd_m hj hidx_m
        (hja.trans (by simp [σ_mid, LcnfObj.withRc, haddr]))
      subst hje
      simp [σ_mid, LcnfObj.withRc] at hgt
    · exact hK σ' hpm hrem hscr hlim hnd' hcold

/-- Stepwise simulation for `LcCode.dec` exposing `extH` and `consumeVar` post-context. -/
public theorem dec_step_ctx {m : LcModule} {env : RcModEnv} {retTy : LcTy} {Δr : PResEnv}
    {Δh : HEnv} {rt : BitVec 64} {J : HJEnv} {Jp : PResJEnv}
    {Q : PResPost} {Xp : PResXPost} {Qh : HPost} {Xh : HXPost}
    {jps : List RcJpInfo} {rf rf0 : RcFrame} {σ σ0 : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr : Nat}
    {x n : Nat} {chk : Bool} {k : LcCode}
    (hwf : perceusCodeWf env retTy jps rf.ctx sm (LcCode.dec x n chk k) = true)
    (hpr : PRWp m env retTy Δr jps rf.ctx Jp ρP rem wr rcr Q Xp (LcCode.dec x n chk k))
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hnorc : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hepres : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx)
    (hsbp : SharedBoolPreds rf.ctx) (hexcl : ExclCtorHeap rf)
    (hsm : ShadowSmWf sm) (hshd : ShadowOk sm rf.ctx ρP rf.envP)
    (hres : ResStateInv σ rem wr rcr)
    (hk : ∀ {rf' : RcFrame} {σ' : HState},
      perceusCodeWf env retTy jps rf'.ctx sm k = true →
      PRWp m env retTy Δr jps rf'.ctx Jp ρP rem wr rcr Q Xp k →
      RcInv rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx → NoRcCorrect rf'.ctx →
      ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → SharedBoolPreds rf'.ctx → ExclCtorHeap rf' →
      ShadowSmWf sm → ShadowOk sm rf'.ctx ρP rf'.envP → ResStateInv σ' rem wr rcr →
      rf'.envH = rf.envH ∧ rf'.envP = rf.envP ∧ rf'.extH = rf.extH ∧
        rf.ctx.consumeVar x n = .ok rf'.ctx →
      HWp Δh rt retTy J rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy J rf.envH Qh Xh (LcCode.dec x n chk k) σ := by
  rw [perceusCodeWf.eq_16] at hwf
  rw [PRWp.eq_12] at hpr
  rw [HWp.eq_12]
  cases hget : rf.ctx.get? x with
  | none => simp [hget] at hwf
  | some v =>
    simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨⟨⟨⟨hlive, hw64⟩, hchk⟩, hsh_guard⟩, hwf_rest⟩
    cases hcons : rf.ctx.consumeVar x n with
    | error _ => simp [hcons] at hpr
    | ok ctx1 =>
      simp only [hcons] at hwf_rest hpr
      rcases hpr with ⟨hsafe, hpr_k⟩
      have hnodup := hinv.2.1
      have hnodup_objs := hinv.1.2
      obtain ⟨bv, henvh, htbv⟩ := getTypedBV64?_of_varInv hinv.2.2.2.1
        (RcCtx.get?_mem hget).1 hlive (by simpa using hw64)
      have htbv_x : rf.envH.getTypedBV64? x = some (v.ty, bv) :=
        (RcCtx.get?_mem hget).2 ▸ htbv
      have henvh_x : rf.envH x = some (v.ty, .i64 bv) :=
        (RcCtx.get?_mem hget).2 ▸ henvh
      rw [htbv_x]
      have hskip_ctx : v.noRc = true ∨ v.persistent = true →
          ctx1 = rf.ctx ∧ (¬v.ty.needsRc = true ∨
            (bv &&& 1#64 ≠ 0#64 ∧ chk = true ∧ v.ty = .tobject) ∨
            (bv &&& 1#64 = 0#64 ∧ ∃ o ∈ σ.objs, o.addr = bv ∧ o.rc = 0#32)) := by
        intro hs
        have hce : ctx1 = rf.ctx := by
          unfold RcCtx.consumeVar at hcons; rw [hget] at hcons
          rcases hs with h1 | h2
          · simp [h1, pure, Except.pure] at hcons; exact hcons.symm
          · simp [h2, pure, Except.pure] at hcons; exact hcons.symm
        refine ⟨hce, ?_⟩
        by_cases hnr : v.ty.needsRc = true
        · have hnonsc : ¬v.ty.isScalar = true := by
            cases hty : v.ty <;> simp_all [LcTy.needsRc, LcTy.isScalar]
          obtain ⟨_, _, _, hhu, _, hnon⟩ := hinv.2.2.2.1 v (RcCtx.get?_mem hget).1 hlive
          obtain ⟨bv0, hw0, hno_r, hpers_r, _⟩ := hnon hnonsc
          have heq_bv : bv = bv0 := by
            have := henvh.symm.trans (hw0 ▸ hhu); cases this; rfl
          rcases hs with h1 | h2
          · right; left
            have hodd : bv &&& 1#64 ≠ 0#64 := heq_bv ▸ hno_r h1
            have htb := tobject_of_ne_even_dec hinv hget hlive hnr henvh_x hodd
            exact ⟨hodd, hchk (by rw [htb]; rfl), htb⟩
          · by_cases hev : bv &&& 1#64 = 0#64
            · right; right
              obtain ⟨oz, hoz, hoza, hozr⟩ := hpers_r h2 (heq_bv ▸ hev)
              exact ⟨hev, oz, hoz, hoza.trans heq_bv.symm, hozr⟩
            · right; left
              have htb := tobject_of_ne_even_dec hinv hget hlive hnr henvh_x hev
              exact ⟨hev, hchk (by rw [htb]; rfl), htb⟩
        · exact Or.inl hnr
      by_cases hn0 : n = 0
      · subst hn0
        have hce : ctx1 = rf.ctx := by
          unfold RcCtx.consumeVar at hcons; rw [hget] at hcons
          cases h : (v.noRc || v.persistent)
          · simp [h, pure, Except.pure] at hcons; exact hcons.symm
          · simp [h, pure, Except.pure] at hcons; exact hcons.symm
        subst hce
        exact hk hwf_rest hpr_k hinv hclean hpo hnorc hpcb hsth hhih hepres hsbv hsbp
          hexcl hsm hshd hres ⟨rfl, rfl, rfl, hcons⟩
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      by_cases hskip_v : v.noRc = true ∨ v.persistent = true
      · obtain ⟨hce, hcond⟩ := hskip_ctx hskip_v
        subst hce
        exact HDecN_skip hnodup_objs hinv.1.1.2.1 hcond n
          (hk hwf_rest hpr_k hinv hclean hpo hnorc hpcb hsth hhih hepres hsbv hsbp
            hexcl hsm hshd hres ⟨rfl, rfl, rfl, hcons⟩)
      have hno : v.noRc = false := by cases h : v.noRc <;> simp_all
      have hpers : v.persistent = false := by cases h : v.persistent <;> simp_all
      by_cases hnr : v.ty.needsRc = true
      · have hsame_heap : (bv &&& 1#64 = 0#64 → ∃ o ∈ σ.objs, o.addr = bv ∧ o.rc = 0#32) →
            HDecN bv v.ty chk n
              (HWp Δh rt retTy J { rf with ctx := ctx1 }.envH Qh Xh k) σ := by
          intro hzero
          obtain ⟨hperm_lh, hperm_ex, hheap1, hnd1, hsound1, hvars1, hclean1, hpo1, _⟩ :=
            rcInv_consumeVar_no_sp hinv hclean hpo hcons
          have hsp1 := dec_sharedPredInv_same_heap hinv hclean hsth hsbp hn_pos hget hno hpers
            henvh_x hzero hcons hclean1 hnd1 hperm_lh hperm_ex
          have hinv1 : RcInv rt { rf with ctx := ctx1 } σ := ⟨hheap1, hnd1, hsound1, hvars1, hsp1⟩
          have hnorc1 := noRcCorrect_consumeVar hnodup hnorc hcons
          have hpcb1 := parentChildBacked_consumeVar hnodup hclean hcons hpcb
          have hsth1 := sharedTargetsHeap_consumeVar hnodup hsth hcons
          have hepres1 := entryPres_consumeVar hnodup hclean hcons hepres
          have hsbp1 := sharedBoolPreds_consumeVar hnodup hsbp hcons
          have hsbv1 := sharedBoolPreds_vars hsbp1
          have hexcl1 := exclCtorHeap_consumeVar hnodup hclean hcons hexcl
          have hshd1 := shadowOk_consumeVar hnodup hclean hcons hshd
          have hcond : (bv &&& 1#64 ≠ 0#64 ∧ chk = true ∧ v.ty = .tobject) ∨
              (bv &&& 1#64 = 0#64 ∧ ∃ o ∈ σ.objs, o.addr = bv ∧ o.rc = 0#32) := by
            by_cases hev : bv &&& 1#64 = 0#64
            · exact Or.inr ⟨hev, hzero hev⟩
            · have htb := tobject_of_ne_even_dec hinv hget hlive hnr henvh_x hev
              exact Or.inl ⟨hev, hchk (by rw [htb]; rfl), htb⟩
          refine HDecN_skip hnodup_objs hinv.1.1.2.1 (Or.inr hcond) n ?_
          exact hk hwf_rest hpr_k hinv1 hclean1 hpo1 hnorc1 hpcb1 hsth1 hhih hepres1
            hsbv1 hsbp1 hexcl1 hsm hshd1 hres ⟨rfl, rfl, rfl, hcons⟩
        by_cases hev : bv &&& 1#64 = 0#64
        · have hnonsc : ¬v.ty.isScalar = true := by
            cases hty : v.ty <;> simp_all [LcTy.needsRc, LcTy.isScalar]
          obtain ⟨_, wu, hE, hhu, hrep, hnon⟩ := hinv.2.2.2.1 v (RcCtx.get?_mem hget).1 hlive
          obtain ⟨bv0, hw0, _, _, _⟩ := hnon hnonsc
          have heq_bv : bv = bv0 := by
            have := henvh.symm.trans (hw0 ▸ hhu); cases this; rfl
          have hv_own_le : ¬v.owned < n := by
            intro hlt
            unfold RcCtx.consumeVar at hcons
            simp [hget, hno, hpers, beq_false_of_ne hn0, hlt] at hcons
          have hsh_dec : n < v.owned ∨ ∀ p ∈ rf.ctx.sharedPreds, ∀ vb vt,
              rf.ctx.get? p.1 = some vb → rf.ctx.get? p.2 = some vt →
              (!vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 ||
                p.2 == x || vt.excl) = true := by
            simp only [hno, hpers, beq_false_of_ne hn0, Bool.false_or, Bool.or_eq_true,
              decide_eq_true_eq, List.all_eq_true, Prod.forall] at hsh_guard
            rcases hsh_guard with hlt | hall
            · exact Or.inl hlt
            · exact Or.inr fun p hp vb vt hgp1 hgp2 => by
                simpa [hgp1, hgp2] using hall p.1 p.2 hp
          have hstep_dec :
              (∃ o ∈ σ.objs, o.addr = bv ∧ o.rc = 0#32) ∨
              (∃ idx : Nat, ∃ _ : idx < σ.objs.length,
                σ.objs[idx].addr = bv ∧ n < σ.objs[idx].rc.toNat) ∨
              (∃ idx : Nat, ∃ _ : idx < σ.objs.length,
                σ.objs[idx].addr = bv ∧ σ.objs[idx].rc.toNat = n ∧
                v.owned = n ∧ v.borrowed = false) := by
            simp only [safeNonColdDec, hget] at hsafe
            cases hρx : ρP x with
            | none => simp [hρx] at hsafe
            | some pv =>
              simp only [hρx] at hsafe
              rcases hsafe with h1 | h2 | htag | hnlt_own | ⟨b, hbx, hbtag⟩ | ⟨hbor_f, hnle_own⟩
              · rw [h1] at hno; cases hno
              · rw [h2] at hpers; cases hpers
              · exfalso
                obtain ⟨pv', hE', htag'⟩ := shadow_isTaggedPVal hshd (RcCtx.get?_mem hget).1
                  hlive ((RcCtx.get?_mem hget).2 ▸ hρx) htag
                rw [hE] at hE'; cases hE'
                exact absurd (heq_bv ▸ hev) (isTaggedPVal_odd hnonsc htag' (hw0 ▸ hrep))
              · obtain ⟨o, ho, hoa⟩ := valRep_even_mem (hw0 ▸ hrep) hnonsc (heq_bv ▸ hev)
                obtain ⟨idx, hidx, hget_idx⟩ := obj_mem_idx ho
                have haddr : σ.objs[idx].addr = bv := hget_idx ▸ hoa.trans heq_bv.symm
                by_cases hrc0 : σ.objs[idx].rc = 0#32
                · exact Or.inl ⟨σ.objs[idx], List.getElem_mem hidx, haddr, hrc0⟩
                · have hrc_pos : 0 < σ.objs[idx].rc.toInt :=
                    rc_toInt_pos_of_ne_zero (hinv.1.1.2.1 _ (List.getElem_mem hidx)).2.2.1 hrc0
                  have hrt_v := (hclean v (RcCtx.get?_mem hget).1).2.2.2.2
                  have hbev : (bv &&& 1#64 == 0#64) = true := beq_iff_eq.mpr hev
                  have hvh_v : (varHandles rf.envH v).count bv = v.owned := by
                    simp [varHandles, hno, hpers, hrt_v, beq_false_of_ne (by omega : v.owned ≠ 0),
                      henvh, Word.i64, Word.toBV64?, hbev]
                  have hle_lh := localHandles_count_eq_add hnodup rf.envH
                    (RcCtx.get?_mem hget).1 bv
                  rw [(RcCtx.get?_mem hget).2, hvh_v] at hle_lh
                  have hs := hinv.2.2.1.2 _ (List.getElem_mem hidx) hrc_pos
                  simp only [frameHandles, List.count_append, haddr] at hs
                  exact Or.inr (Or.inl ⟨idx, hidx, haddr, by omega⟩)
              · obtain ⟨vb, hgb, hvb_no⟩ := hsbp (b, x) hbx
                have hvb_live : vb.isLive = true := by simp [RcVar.isLive, hvb_no]
                have hid_b : vb.id = b := (RcCtx.get?_mem hgb).2
                have htag_b : (rf.envP b).bind PVal.tag? = some 1 := by
                  rw [← hid_b, ← shadow_tag?_eq hshd (RcCtx.get?_mem hgb).1 hvb_live, hid_b]
                  exact hbtag
                obtain ⟨bvs, henvs, _, o_s, ho_s, ho_sa, horc⟩ :=
                  (hinv.2.2.2.2 (b, x) hbx vb v hgb hget hvb_live hno hpers).2 htag_b
                    (by omega)
                have hb_eq : bvs = bv := by
                  have h := henvs.symm.trans henvh_x; cases h; rfl
                rcases horc with hrc0 | hlt
                · exact Or.inl ⟨o_s, ho_s, ho_sa.trans hb_eq, hrc0⟩
                · obtain ⟨idx, hidx, hget_idx⟩ := obj_mem_idx ho_s
                  exact Or.inr (Or.inl ⟨idx, hidx, hget_idx ▸ ho_sa.trans hb_eq,
                    by rw [hget_idx]; omega⟩)
              · obtain ⟨o, ho, hoa⟩ := valRep_even_mem (hw0 ▸ hrep) hnonsc (heq_bv ▸ hev)
                obtain ⟨idx, hidx, hget_idx⟩ := obj_mem_idx ho
                have haddr : σ.objs[idx].addr = bv := hget_idx ▸ hoa.trans heq_bv.symm
                by_cases hrc0 : σ.objs[idx].rc = 0#32
                · exact Or.inl ⟨σ.objs[idx], List.getElem_mem hidx, haddr, hrc0⟩
                · have hrc_pos : 0 < σ.objs[idx].rc.toInt :=
                    rc_toInt_pos_of_ne_zero (hinv.1.1.2.1 _ (List.getElem_mem hidx)).2.2.1 hrc0
                  have hrt_v := (hclean v (RcCtx.get?_mem hget).1).2.2.2.2
                  have hbev : (bv &&& 1#64 == 0#64) = true := beq_iff_eq.mpr hev
                  have hvh_v : (varHandles rf.envH v).count bv = v.owned := by
                    simp [varHandles, hno, hpers, hrt_v, beq_false_of_ne (by omega : v.owned ≠ 0),
                      henvh, Word.i64, Word.toBV64?, hbev]
                  have hle_lh := localHandles_count_eq_add hnodup rf.envH
                    (RcCtx.get?_mem hget).1 bv
                  rw [(RcCtx.get?_mem hget).2, hvh_v] at hle_lh
                  have hs := hinv.2.2.1.2 _ (List.getElem_mem hidx) hrc_pos
                  simp only [frameHandles, List.count_append, haddr] at hs
                  by_cases hnlt : n < σ.objs[idx].rc.toNat
                  · exact Or.inr (Or.inl ⟨idx, hidx, haddr, hnlt⟩)
                  · exact Or.inr (Or.inr ⟨idx, hidx, haddr, by omega, by omega, hbor_f⟩)
          rcases hstep_dec with ⟨o, ho, hoa, hrc0⟩ | ⟨idx, hidx, haddr, hnlt⟩ |
              ⟨idx, hidx, haddr, hrc_eq, hown_eq, hbor_f⟩
          · exact hsame_heap (fun _ => ⟨o, ho, hoa, hrc0⟩)
          · obtain ⟨hperm_lh, hperm_ex, _, hnd1, _, hvars1, hclean1, hpo1, hown_x⟩ :=
              rcInv_consumeVar_no_sp hinv hclean hpo hcons
            obtain ⟨hheap', hsound', hvars', hmap, hnpre, hcnt_f⟩ :=
              dec_heap_sound_vars hinv hclean hn_pos hget hno hpers henvh_x hev hidx haddr hnlt
                hcons hperm_lh hclean1 hnd1 hpo1 hvars1
            have hsp' := dec_sharedPredInv hinv hclean hsth hsbp hn_pos hget hno hpers henvh_x hev
              hidx haddr hnlt hcons hsh_dec hclean1 hnd1 hperm_ex hown_x hnpre hcnt_f hmap
            obtain ⟨hnorc', hpcb', hsth', hhih', hepres', hsbv', hsbp', hexcl', hshd', hres'⟩ :=
              dec_aux_invs hinv hclean hpo hnorc hpcb hsth hhih hepres hsbp hexcl hshd hres
                hn_pos hget hno hpers henvh_x hev hidx haddr hnlt hcons hmap hheap'.2
            refine HDecN_nonCold_run hnr hev n σ hnodup_objs hidx haddr hinv.1.1.2.1
              (hinv.1.1.2.2.2.2 _ (List.getElem_mem hidx)) hnlt ?_
            exact hk (rf' := { rf with ctx := ctx1 }) hwf_rest hpr_k
              ⟨hheap', hnd1, hsound', hvars', hsp'⟩ hclean1 hpo1
              hnorc' hpcb' hsth' hhih' hepres' hsbv' hsbp' hexcl' hsm hshd' hres'
              ⟨rfl, rfl, rfl, hcons⟩
          · have hsh_cold : ∀ p ∈ rf.ctx.sharedPreds, ∀ vb vt,
                rf.ctx.get? p.1 = some vb → rf.ctx.get? p.2 = some vt →
                (!vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 ||
                  p.2 == x || vt.excl) = true := by
              rcases hsh_dec with hlt | hall
              · omega
              · exact hall
            have hrt_v := (hclean v (RcCtx.get?_mem hget).1).2.2.2.2
            have hbev : (bv &&& 1#64 == 0#64) = true := beq_iff_eq.mpr hev
            have hvh_v : (varHandles rf.envH v).count bv = v.owned := by
              simp [varHandles, hno, hpers, hrt_v, beq_false_of_ne (by omega : v.owned ≠ 0),
                henvh, Word.i64, Word.toBV64?, hbev]
            have hle_lh := localHandles_count_eq_add hnodup rf.envH
              (RcCtx.get?_mem hget).1 bv
            rw [(RcCtx.get?_mem hget).2, hvh_v] at hle_lh
            have hrc_pos : 0 < σ.objs[idx].rc.toInt :=
              rc_toInt_pos_of_ne_zero (hinv.1.1.2.1 _ (List.getElem_mem hidx)).2.2.1
                (fun h => by rw [h] at hrc_eq; simp at hrc_eq; omega)
            have hs := hinv.2.2.1.2 _ (List.getElem_mem hidx) hrc_pos
            simp only [frameHandles, List.count_append, haddr] at hs
            have hnpre0 : nonPersistRefs σ.objs bv = 0 := by omega
            obtain ⟨hperm_lh, hperm_ex, _, hnd1, _, hvars1, hclean1, hpo1, _⟩ :=
              rcInv_consumeVar_no_sp hinv hclean hpo hcons
            refine HDecN_cold_run hnr hev hn_pos hnodup_objs hidx haddr hinv.1.1.2.1
              hinv.1.1.2.2.2.1 hinv.1.1.2.2.1 (hinv.1.1.2.2.2.2 _ (List.getElem_mem hidx))
              hrc_eq hnpre0 hinv.2.2.1 fun σ' hpm hrem hscr hlim hnodup' hcold => ?_
            obtain ⟨hcnt_f, _, hmid_np, hkeep_fh⟩ :=
              dec_cold_keep_fh_fn hinv hclean hhih hn_pos hget hno hpers henvh_x hev hidx haddr
                hrc_eq hown_eq hcons hclean1 hvars1 hperm_lh rfl hnodup' hcold
            obtain ⟨hheap', hsound', hvars', hkeep_u⟩ :=
              dec_cold_heap_vars hinv hpo hn_pos hget hidx haddr hrc_eq hclean1 hpo1 hvars1 rfl
                hpm hscr hlim hnodup' hcold hcnt_f hmid_np hkeep_fh
            obtain ⟨hsp', hnorc', hpcb', hsth', hhih', hepres',
                hsbv', hsbp', hexcl', hshd', hres'⟩ :=
              dec_cold_aux_invs hinv hclean hpo hnorc hpcb hsth hepres hsbp hexcl hshd hres
                hn_pos hget hno hpers hidx haddr hrc_eq hown_eq hcons hbor_f hsh_cold rfl hpm
                hrem hscr hlim hnodup' hcold hperm_ex hnd1 hclean1 hpo1 hvars1 hmid_np
                hkeep_fh hkeep_u
            exact hk (rf' := { rf with ctx := ctx1 }) hwf_rest hpr_k
              ⟨hheap', hnd1, hsound', hvars', hsp'⟩ hclean1 hpo1
              hnorc' hpcb' hsth' hhih' hepres' hsbv' hsbp' hexcl' hsm hshd' hres'
              ⟨rfl, rfl, rfl, hcons⟩
        · exact hsame_heap (fun h => absurd h hev)
      · exact absurd (hnorc v (RcCtx.get?_mem hget).1 hno) hnr

/-- Stepwise simulation for `LcCode.dec`: advances `HWp`, `RcInv`, and all auxiliary
    invariants without hitting `DecColdRel`. -/
public theorem dec_step {m : LcModule} {env : RcModEnv} {retTy : LcTy} {Δr : PResEnv}
    {Δh : HEnv} {rt : BitVec 64} {J : HJEnv} {Jp : PResJEnv}
    {Q : PResPost} {Xp : PResXPost} {Qh : HPost} {Xh : HXPost}
    {jps : List RcJpInfo} {rf rf0 : RcFrame} {σ σ0 : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr : Nat}
    {x n : Nat} {chk : Bool} {k : LcCode}
    (hwf : perceusCodeWf env retTy jps rf.ctx sm (LcCode.dec x n chk k) = true)
    (hpr : PRWp m env retTy Δr jps rf.ctx Jp ρP rem wr rcr Q Xp (LcCode.dec x n chk k))
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hnorc : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hepres : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx)
    (hsbp : SharedBoolPreds rf.ctx) (hexcl : ExclCtorHeap rf)
    (hsm : ShadowSmWf sm) (hshd : ShadowOk sm rf.ctx ρP rf.envP)
    (hres : ResStateInv σ rem wr rcr)
    (hk : ∀ {rf' : RcFrame} {σ' : HState},
      perceusCodeWf env retTy jps rf'.ctx sm k = true →
      PRWp m env retTy Δr jps rf'.ctx Jp ρP rem wr rcr Q Xp k →
      RcInv rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx → NoRcCorrect rf'.ctx →
      ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → SharedBoolPreds rf'.ctx → ExclCtorHeap rf' →
      ShadowSmWf sm → ShadowOk sm rf'.ctx ρP rf'.envP → ResStateInv σ' rem wr rcr →
      rf'.envH = rf.envH ∧ rf'.envP = rf.envP →
      HWp Δh rt retTy J rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy J rf.envH Qh Xh (LcCode.dec x n chk k) σ :=
  dec_step_ctx hwf hpr hinv hclean hpo hnorc hpcb hsth hhih hepres hsbv hsbp hexcl hsm hshd hres
    fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 he =>
      hk h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ⟨he.1, he.2.1⟩

end DecStep

end LeanQbe.T.LeanLCNF.Sem