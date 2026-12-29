module

public import LeanQbe.T.LeanLCNF.Sem.PerceusInc
public import LeanQbe.T.LeanLCNF.Sem.PerceusMut1
public import LeanQbe.T.LeanLCNF.Sem.PerceusPrims1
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

/-! ## 0. Pure Arithmetic, `BitVec 32`, and Accessor Helpers -/

private theorem bv32_toInt_eq_toNat_of_lt {x : BitVec 32} (h : x.toNat < 2 ^ 31) :
    x.toInt = (x.toNat : Int) := by
  have h2 : 2 * x.toNat < 2 ^ 32 := Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2)
  rw [BitVec.toInt_eq_toNat_cond, ite_eq_left h2]

private theorem bv32_toInt_nonneg_of_lt {x : BitVec 32} (h : x.toNat < 2 ^ 31) :
    0 ≤ x.toInt := by
  rw [bv32_toInt_eq_toNat_of_lt h]; exact Int.natCast_nonneg _

private theorem bv32_toInt_pos_of_pos {x : BitVec 32} (hp : 0 < x.toNat) (h : x.toNat < 2 ^ 31) :
    0 < x.toInt := by
  rw [bv32_toInt_eq_toNat_of_lt h]; exact Int.ofNat_lt.mpr hp

private theorem bv32_toNat_lt_2p31_of_nonneg {x : BitVec 32} (h : 0 ≤ x.toInt) :
    x.toNat < 2 ^ 31 := by
  rw [BitVec.toInt_eq_toNat_cond] at h
  by_cases h2 : 2 * x.toNat < 2 ^ 32
  · exact Nat.lt_of_mul_lt_mul_left (a := 2) h2
  · rw [ite_eq_right h2] at h
    have hlt : (x.toNat : Int) < (2 ^ 32 : Nat) := Int.ofNat_lt.mpr x.isLt
    have hle : ((2 ^ 32 : Nat) : Int) ≤ x.toNat := by
      have h1 := Int.add_le_add_right h ((2 ^ 32 : Nat) : Int)
      rw [Int.sub_add_cancel, Int.zero_add] at h1
      exact h1
    exact absurd hlt (Int.not_lt.mpr hle)

private theorem bv32_toNat_le_of_toInt_le {x y : BitVec 32} (hx : 0 ≤ x.toInt)
    (hy : y.toNat < 2 ^ 31) (hle : x.toInt ≤ y.toInt) : x.toNat ≤ y.toNat := by
  rw [bv32_toInt_eq_toNat_of_lt (bv32_toNat_lt_2p31_of_nonneg hx),
    bv32_toInt_eq_toNat_of_lt hy] at hle
  exact Int.ofNat_le.mp hle

private theorem bv32_ne_zero_of_toNat_pos {x : BitVec 32} (h : 0 < x.toNat) : x ≠ 0#32 :=
  fun hz => Nat.ne_of_gt h (congrArg BitVec.toNat hz)

private theorem bv32_ne_zero_of_toInt_pos {x : BitVec 32} (h : 0 < x.toInt) : x ≠ 0#32 :=
  fun hz => by rw [hz] at h; exact absurd h (by decide)

private theorem word_i64_toBV64? (bv : BitVec 64) : (Word.i64 bv).toBV64? = some bv := rfl

private theorem word_i64_inj {a b : BitVec 64} (h : Word.i64 a = Word.i64 b) : a = b :=
  Option.some.inj (congrArg Word.toBV64? h)

private theorem rcVar_isLive_of_pos {v : RcVar} (h : 0 < v.owned) : v.isLive = true := by
  unfold RcVar.isLive
  rw [decide_eq_true h, Bool.or_true, Bool.true_or, Bool.true_or]

private theorem rcVar_owned_pos_of_live {v : RcVar} (hl : v.isLive = true)
    (hno : v.noRc = false) (hps : v.persistent = false)
    (hbor : v.borrowed = false) (hrt : v.resetTok = false) : 0 < v.owned := by
  unfold RcVar.isLive at hl
  rw [hno, hps, hbor, hrt, Bool.false_or, Bool.false_or, Bool.or_false, Bool.or_false] at hl
  exact of_decide_eq_true hl

private theorem not_isScalar_of_noRc_false {ctx : RcCtx} (hclean : CleanVars ctx)
    {v : RcVar} (hv : v ∈ ctx.vars) (hno : v.noRc = false) : ¬v.ty.isScalar = true :=
  fun hs => by have h := (hclean v hv).1.2 hs; rw [hno] at h; cases h

private theorem obj_rc_pos_of_ne_zero_nat {o : LcnfObj} (hwf : o.Wf) (h : 0 < o.rc.toNat) :
    0 < o.rc.toInt :=
  rc_toInt_pos_of_ne_zero hwf.2.2.1 (bv32_ne_zero_of_toNat_pos h)

private theorem frameHandles_count_eq (rf : RcFrame) (a : BitVec 64) :
    (frameHandles rf).count a =
      (localHandles rf.ctx rf.envH).count a + rf.extH.count a + rf.ghostH.count a := by
  unfold frameHandles
  rw [List.count_append, List.count_append]

private theorem frameHandles_count_pos_of_ext {rf : RcFrame} {a : BitVec 64}
    (h : a ∈ rf.extH ++ rf.ghostH) : 0 < (frameHandles rf).count a := by
  rw [frameHandles_count_eq, Nat.add_assoc, ← List.count_append]
  exact Nat.lt_of_lt_of_le (List.count_pos_iff.mpr h) (Nat.le_add_left _ _)

private theorem add_eq_zero_left {a b : Nat} (h : a + b = 0) : a = 0 :=
  (Nat.add_eq_zero_iff.mp h).1

private theorem add_eq_zero_right {a b : Nat} (h : a + b = 0) : b = 0 :=
  (Nat.add_eq_zero_iff.mp h).2

private theorem bv32_sub_step {rc : BitVec 32} (_hbd : rc.toNat < 2 ^ 31 - 1)
    {k : Nat} (hk : k + 1 < rc.toNat) :
    (rc - 1#32) - BitVec.ofNat 32 k = rc - BitVec.ofNat 32 (k + 1) := by
  have hrcLt : rc.toNat < 2 ^ 32 := rc.isLt
  have hkLt : k < 2 ^ 32 := Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self k) hk) hrcLt
  have hk1Lt : k + 1 < 2 ^ 32 := Nat.lt_trans hk hrcLt
  have h1Le : (1#32 : BitVec 32) ≤ rc :=
    BitVec.le_def.mpr (Nat.le_trans (Nat.le_add_left 1 k) (Nat.le_of_lt hk))
  have hrc1ToNat : (rc - 1#32).toNat = rc.toNat - 1 := BitVec.toNat_sub_of_le h1Le
  have hkLe1 : BitVec.ofNat 32 k ≤ rc - 1#32 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt, hrc1ToNat]
    exact Nat.le_sub_of_add_le (Nat.le_of_lt hk)
  have hk1Le : BitVec.ofNat 32 (k + 1) ≤ rc := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk1Lt]
    exact Nat.le_of_lt hk
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hkLe1, BitVec.toNat_sub_of_le hk1Le, hrc1ToNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt, Nat.mod_eq_of_lt hk1Lt,
    Nat.sub_sub, Nat.add_comm 1 k]

private theorem consumeVar_owned_ge {ctx ctx1 : RcCtx} {x n : Nat} {v : RcVar}
    (hget : ctx.get? x = some v) (hno : v.noRc = false) (hpers : v.persistent = false)
    (hn : 0 < n) (hcons : ctx.consumeVar x n = .ok ctx1) : n ≤ v.owned := by
  apply Nat.le_of_not_lt
  intro hlt
  unfold RcCtx.consumeVar at hcons
  rw [hget] at hcons
  dsimp only at hcons
  rw [hno, hpers, Bool.or_false, beq_false_of_ne (Nat.ne_of_gt hn), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left hlt] at hcons
  cases hcons

/-! ## 1. Public Tag / Shadow Helpers -/

/-- Any `isTaggedPVal` non-scalar `ValRep` evaluates to an odd `BitVec 64` word. -/
public theorem isTaggedPVal_odd {ty : LcTy} {pv : PVal} {bv : BitVec 64} {objs : List LcnfObj}
    (hns : ¬ty.isScalar = true) (htag : isTaggedPVal pv = true)
    (hrep : ValRep ty pv (.i64 bv) objs) : bv &&& 1#64 ≠ 0#64 := by
  unfold ValRep at hrep
  rw [ite_eq_right hns] at hrep
  obtain ⟨bv0, hw, hobj, _⟩ := hrep
  cases hw
  cases pv with
  | erased =>
    dsimp only [ObjRep] at hobj; rw [hobj]; decide
  | bits w v =>
    have hwlt : w < 64 := of_decide_eq_true htag
    dsimp only [ObjRep] at hobj
    rcases hobj with ⟨_, hbv⟩ | ⟨hw64, _⟩
    · rw [hbv]
      intro h0
      have hbit := congrArg (·.getLsbD 0) h0
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero,
        show (1#64 : BitVec 64).getLsbD 0 = true by decide, Bool.or_true, Bool.and_true] at hbit
      cases hbit
    · exact absurd hw64 (Nat.ne_of_lt hwlt)
  | nat n =>
    have hnlt : n < 2 ^ 63 := of_decide_eq_true htag
    dsimp only [ObjRep] at hobj
    rw [(natRep_small hnlt).mp hobj]
    intro h0
    have h1 := boxNat_and1_eq_one n
    rw [h0] at h1; cases h1
  | ctor cidx fs sc =>
    have hc : fs = [] ∧ sc = [] ∧ cidx < 2 ^ 63 := by
      cases fs with
      | nil =>
        cases sc with
        | nil => exact ⟨rfl, rfl, of_decide_eq_true htag⟩
        | cons _ _ => change false = true at htag; cases htag
      | cons _ _ => change false = true at htag; cases htag
    obtain ⟨rfl, rfl, _⟩ := hc
    dsimp only [ObjRep] at hobj
    rcases hobj with ⟨_, _, _, hbv⟩ | ⟨hne, _⟩
    · rw [hbv]
      intro h0
      have h1 := boxNat_and1_eq_one cidx
      rw [h0] at h1; cases h1
    · exact absurd ⟨rfl, rfl⟩ hne
  | str _ | arr _ | barr _ | int _ | clo _ _ _ =>
    change false = true at htag; cases htag

/-- `ShadowOk` agrees on `PVal.tag?` for every live variable in `ctx`. -/
public theorem shadow_tag?_eq {sm : List (Nat × Nat × List Bool)} {ctx : RcCtx}
    {ρP envP : PValEnv} (hshd : ShadowOk sm ctx ρP envP)
    {v : RcVar} (hv : v ∈ ctx.vars) (hlive : v.isLive = true) :
    (ρP v.id).bind PVal.tag? = (envP v.id).bind PVal.tag? := by
  have hs := hshd v hv hlive
  cases hi : isVarScalarInit sm v.id
  · rw [hi, ite_eq_right (by decide)] at hs
    obtain ⟨_, _, _, cidx, fs, pscal, hscal, hρ, hE, _⟩ := hs
    rw [hρ, hE]; rfl
  · rw [hi, ite_eq_left rfl] at hs
    rw [hs]

/-- `ShadowOk` preserves `isTaggedPVal` between `ρP` and `envP`. -/
public theorem shadow_isTaggedPVal {sm : List (Nat × Nat × List Bool)} {ctx : RcCtx}
    {ρP envP : PValEnv} (hshd : ShadowOk sm ctx ρP envP)
    {v : RcVar} (hv : v ∈ ctx.vars) (hlive : v.isLive = true)
    {pv : PVal} (hρ : ρP v.id = some pv) (htag : isTaggedPVal pv = true) :
    ∃ pv', envP v.id = some pv' ∧ isTaggedPVal pv' = true := by
  have hs := hshd v hv hlive
  cases hi : isVarScalarInit sm v.id
  · rw [hi, ite_eq_right (by decide)] at hs
    obtain ⟨_, _, _, cidx, fs, pscal, hscal, hρ0, hE0, hpl, hhl, _⟩ := hs
    rw [hρ] at hρ0; cases hρ0
    have hfp : fs = [] ∧ pscal = [] := by
      cases fs with
      | nil =>
        cases pscal with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ => change false = true at htag; cases htag
      | cons _ _ => change false = true at htag; cases htag
    obtain ⟨rfl, rfl⟩ := hfp
    have hhs0 : hscal = [] := List.length_eq_zero_iff.mp (hhl.trans hpl.symm)
    subst hhs0
    exact ⟨.ctor cidx [] [], hE0, htag⟩
  · rw [hi, ite_eq_left rfl] at hs
    exact ⟨pv, hs.symm.trans hρ, htag⟩

/-! ## 2. Context Consumption & `HDecN` Skip / Non-Cold Runners -/

private theorem consumeVar_vars_eq_of_vars_eq {ctxA ctxB ctxA' : RcCtx} {x n : Nat}
    (hvars : ctxA.vars = ctxB.vars) (hcons : ctxA.consumeVar x n = .ok ctxA') :
    ∃ ctxB', ctxB.consumeVar x n = .ok ctxB' ∧ ctxB'.vars = ctxA'.vars := by
  have hget : ctxB.get? x = ctxA.get? x := by unfold RcCtx.get?; rw [hvars]
  unfold RcCtx.consumeVar at hcons ⊢
  rw [hget]
  cases hga : ctxA.get? x with
  | none => rw [hga] at hcons; cases hcons
  | some v =>
    rw [hga] at hcons; dsimp only at hcons ⊢
    cases h1 : (v.noRc || v.persistent)
    · rw [h1] at hcons
      rw [ite_eq_right (by decide)] at hcons ⊢
      cases h2 : (n == 0)
      · rw [h2] at hcons
        rw [ite_eq_right (by decide)] at hcons ⊢
        by_cases hlt : v.owned < n
        · rw [ite_eq_left hlt] at hcons; cases hcons
        · rw [ite_eq_right hlt] at hcons ⊢
          have hput_vars : ∀ w : RcVar, (ctxB.put w).vars = (ctxA.put w).vars :=
            fun w => by unfold RcCtx.put; dsimp only; rw [hvars]
          cases hiz : ((v.owned - n == 0) && !v.borrowed)
          · rw [hiz] at hcons
            rw [ite_eq_right (by decide)] at hcons ⊢
            cases hcons
            exact ⟨_, rfl, hput_vars _⟩
          · rw [hiz] at hcons
            rw [ite_eq_left rfl] at hcons ⊢
            cases hcons
            exact ⟨_, rfl, by unfold RcCtx.invalidateChildren; dsimp only; rw [hput_vars _]⟩
      · rw [h2] at hcons
        rw [ite_eq_left rfl] at hcons ⊢
        cases hcons; exact ⟨ctxB, rfl, hvars.symm⟩
    · rw [h1] at hcons
      rw [ite_eq_left rfl] at hcons ⊢
      cases hcons; exact ⟨ctxB, rfl, hvars.symm⟩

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
  obtain ⟨hpl, hpex, hinv0', hclean', hpo', hown⟩ :=
    rcInv_consumeVar_step hinv0 hclean hpo hcons0 (fun _ hp => by cases hp)
  have hlh_eq : localHandles ctx1 rf.envH = localHandles ctx0' rf.envH := by
    unfold localHandles; rw [hveq]
  have hlhex_eq : ∀ s, localHandlesExcept ctx1 rf.envH s = localHandlesExcept ctx0' rf.envH s :=
    fun s => by unfold localHandlesExcept; rw [hveq]
  have hcv_eq : consumeVarHandles rf x n = consumeVarHandles rf0 x n := rfl
  have hget0' : ∀ z, ctx1.get? z = ctx0'.get? z := fun z => by unfold RcCtx.get?; rw [hveq]
  have hclean1 : CleanVars ctx1 := fun u hu => hclean' u (hveq ▸ hu)
  have hpo1 : ParentsOwned ctx1 := fun u hu p hpu => by
    obtain ⟨pv, hpvm, hpvid, hp1, hp2, hp3, hp4⟩ := hpo' u (hveq ▸ hu) p hpu
    exact ⟨pv, hveq ▸ hpvm, hpvid, hp1, hp2, hp3, hp4⟩
  have hsound1 : HandlesRcSound (frameHandles { rf with ctx := ctx1 }) σ.objs := by
    unfold frameHandles; rw [hlh_eq]; exact hinv0'.2.2.1
  have hvars1 : ∀ v ∈ ctx1.vars, VarInv v { rf with ctx := ctx1 } σ.objs := by
    intro v hv hvl
    simpa only [frameHandles, hlh_eq, hveq] using hinv0'.2.2.2.1 v (hveq ▸ hv) hvl
  refine ⟨?_, ?_, hinv0'.1, hveq.symm ▸ hinv0'.2.1, hsound1, hvars1, hclean1, hpo1, ?_⟩
  · rw [hlh_eq, hcv_eq]; exact hpl
  · intro s hs; rw [hlhex_eq s, hcv_eq]; exact hpex s hs
  · intro v hgx vx' hgx'; exact hown v hgx vx' (hget0' x ▸ hgx')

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
    · have hnr' : (!ty.needsRc) = true := by rw [Bool.eq_false_iff.mpr hnr]; rfl
      refine ⟨by unfold HDec1Pre; rw [ite_eq_left hnr']; trivial, fun σ' hrel => ?_⟩
      unfold HDec1Rel at hrel; rw [ite_eq_left hnr'] at hrel; exact hrel ▸ ih
    · have hnf : (!LcTy.tobject.needsRc) = false := rfl
      refine ⟨by unfold HDec1Pre; rw [ite_eq_right (by rw [hnf]; decide), ite_eq_left hodd]
                 exact ⟨rfl, rfl⟩,
        fun σ' hrel => ?_⟩
      unfold HDec1Rel at hrel
      rw [ite_eq_right (by rw [hnf]; decide), ite_eq_left hodd] at hrel
      exact hrel ▸ ih
    · by_cases hnr : ty.needsRc = true
      · have hnf : (!ty.needsRc) = false := by rw [hnr]; rfl
        refine ⟨?_, fun σ' hrel => ?_⟩
        · unfold HDec1Pre
          rw [ite_eq_right (by rw [hnf]; decide), ite_eq_right (fun h => h hev)]
          exact ⟨o, ho, hoa, hwf o ho, fun h1 => by rw [horc0] at h1; cases h1⟩
        · unfold HDec1Rel at hrel
          rw [ite_eq_right (by rw [hnf]; decide), ite_eq_right (fun h => h hev)] at hrel
          rcases hrel with ⟨_, _, _, _, rfl⟩ | ⟨idx, hidx, haddr, hgt, _⟩ | hcold
          · exact ih
          · exfalso
            have hoe := obj_eq_of_addr_nodup hnodup (List.getElem_mem hidx) ho
              (haddr.trans hoa.symm)
            rw [hoe, horc0] at hgt; exact absurd hgt (by decide)
          · exfalso
            obtain ⟨obj, hobj, hobja, hobj1⟩ := hcold.2.2.2.2.2.1
            have hoe := obj_eq_of_addr_nodup hnodup hobj ho (hobja.trans hoa.symm)
            rw [hoe, horc0] at hobj1; cases hobj1
      · have hnr' : (!ty.needsRc) = true := by rw [Bool.eq_false_iff.mpr hnr]; rfl
        refine ⟨by unfold HDec1Pre; rw [ite_eq_left hnr']; trivial, fun σ' hrel => ?_⟩
        unfold HDec1Rel at hrel; rw [ite_eq_left hnr'] at hrel; exact hrel ▸ ih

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
      cases σ.objs[idx]; unfold LcnfObj.withRc; rw [BitVec.sub_zero]
    rw [hrc0, List.set_getElem_self] at hK
    exact hK
  | succ k ih =>
    intro σ hnodup hidx haddr hwf hbd hlt hK
    have hbd31 : σ.objs[idx].rc.toNat < 2 ^ 31 := Nat.lt_trans hbd (by decide)
    have hgt1_nat : 1 < σ.objs[idx].rc.toNat := Nat.lt_of_le_of_lt (Nat.le_add_left 1 k) hlt
    have hgt1 : 1 < σ.objs[idx].rc.toInt := by
      rw [bv32_toInt_eq_toNat_of_lt hbd31]; exact Int.ofNat_lt.mpr hgt1_nat
    have hne1 : σ.objs[idx].rc ≠ 1#32 := fun h => by
      rw [h] at hgt1_nat; exact absurd hgt1_nat (by decide)
    have hnf : (!ty.needsRc) = false := by rw [hne]; rfl
    refine ⟨?_, fun σ' hrel => ?_⟩
    · unfold HDec1Pre
      rw [ite_eq_right (by rw [hnf]; decide), ite_eq_right (fun h => h hev)]
      exact ⟨σ.objs[idx], List.getElem_mem hidx, haddr, hwf _ (List.getElem_mem hidx),
        fun h => absurd h hne1⟩
    · unfold HDec1Rel at hrel
      rw [ite_eq_right (by rw [hnf]; decide), ite_eq_right (fun h => h hev)] at hrel
      rcases hrel with ⟨o0, ho0, h0a, h0rc, _⟩ | ⟨j, hj, hja, _, rfl⟩ | hcold
      · exfalso
        have hoe := obj_eq_of_addr_nodup hnodup ho0 (List.getElem_mem hidx) (h0a.trans haddr.symm)
        rw [hoe] at h0rc; rw [h0rc] at hgt1_nat; exact absurd hgt1_nat (by decide)
      · have hj_eq : j = idx := nodup_map_getElem_inj hnodup hj hidx (hja.trans haddr.symm)
        subst j
        have hidx' : idx < (σ.objs.set idx
            (σ.objs[idx].withRc (σ.objs[idx].rc - 1#32))).length :=
          (List.length_set ..).symm ▸ hidx
        have hnodup' : ((σ.objs.set idx
            (σ.objs[idx].withRc (σ.objs[idx].rc - 1#32))).map LcnfObj.addr).Nodup := by
          rw [list_map_addr_set_eq hidx
            (rfl : (σ.objs[idx].withRc (σ.objs[idx].rc - 1#32)).addr = σ.objs[idx].addr)]
          exact hnodup
        have hrc_sub := rc_sub_nat_eq hbd hgt1
        have hwf' : ∀ o ∈ σ.objs.set idx (σ.objs[idx].withRc (σ.objs[idx].rc - 1#32)), o.Wf := by
          intro o ho; rw [list_mem_set_iff hidx] at ho
          rcases ho with rfl | ⟨j, hj, _, rfl⟩
          · exact lcnfObj_wf_withRc (hwf _ (List.getElem_mem hidx)) (Int.le_of_lt hrc_sub.2.1)
          · exact hwf _ (List.getElem_mem hj)
        have hsub_step := bv32_sub_step hbd hlt
        refine ih _ hnodup' hidx' (by rw [List.getElem_set_self]; exact haddr) hwf' ?_ ?_ ?_
        · rw [List.getElem_set_self]; exact hrc_sub.2.2
        · rw [List.getElem_set_self]; change k < (σ.objs[idx].rc - 1#32).toNat
          rw [hrc_sub.1]; exact Nat.lt_sub_of_add_lt hlt
        · dsimp only at hK ⊢
          rw [List.set_set, List.getElem_set_self]
          change K { σ with
            objs := σ.objs.set idx
              (σ.objs[idx].withRc ((σ.objs[idx].rc - 1#32) - BitVec.ofNat 32 k)) }
          rw [hsub_step]; exact hK
      · exfalso
        obtain ⟨o1, ho1, h1a, h1rc⟩ := hcold.2.2.2.2.2.1
        have hoe := obj_eq_of_addr_nodup hnodup ho1 (List.getElem_mem hidx) (h1a.trans haddr.symm)
        rw [hoe] at h1rc; exact hne1 h1rc

/-! ## 3. Handle Accounting & Non-Cold Invariant Preservation -/

private theorem varHandles_count_of_owned {envH : HValEnv} {v : RcVar} {ty : LcTy}
    (hno : v.noRc = false) (hps : v.persistent = false) (hrt : v.resetTok = false)
    {bv : BitVec 64} (hh : envH v.id = some (ty, .i64 bv)) (hev : bv &&& 1#64 = 0#64) :
    (varHandles envH v).count bv = v.owned := by
  by_cases hz : v.owned = 0
  · unfold varHandles
    rw [hz, beq_self_eq_true, Bool.or_true, ite_eq_left rfl, List.count_nil]
  · unfold varHandles
    rw [hno, hps, hrt, beq_false_of_ne hz, Bool.or_false, Bool.or_false, Bool.or_false,
      ite_eq_right (by decide), hh]
    dsimp only
    rw [word_i64_toBV64?]
    dsimp only
    rw [ite_eq_left (beq_iff_eq.mpr hev), List.count_replicate_self]

private theorem frameHandles_count_pos_of_owned {rf : RcFrame} {u : RcVar}
    (hu : u ∈ rf.ctx.vars) (hno : u.noRc = false) (hps : u.persistent = false)
    (hrt : u.resetTok = false) (hown : 0 < u.owned)
    {bv : BitVec 64} (hh : rf.envH u.id = some (u.ty, .i64 bv)) (hev : bv &&& 1#64 = 0#64) :
    1 ≤ (frameHandles rf).count bv :=
  List.count_pos_iff.mpr (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
    (localHandles_mem_of_owned hu hno hps hrt hown hh hev)))))

private theorem consumeVarHandles_eq_replicate {rf : RcFrame} {x n : Nat}
    (hn : 0 < n) {v : RcVar} (hget : rf.ctx.get? x = some v)
    (hno : v.noRc = false) (hpers : v.persistent = false)
    {bv : BitVec 64} (henvh : rf.envH x = some (v.ty, .i64 bv)) (hev : bv &&& 1#64 = 0#64) :
    consumeVarHandles rf x n = List.replicate n bv := by
  unfold consumeVarHandles
  rw [hget]
  dsimp only
  rw [hno, hpers, beq_false_of_ne (Nat.ne_of_gt hn), Bool.or_false, Bool.or_false,
    ite_eq_right (by decide), henvh]
  dsimp only
  rw [word_i64_toBV64?]
  dsimp only
  rw [ite_eq_left (beq_iff_eq.mpr hev)]

private theorem consumeVar_frameHandles_count {rf : RcFrame} {ctx1 : RcCtx} {x n : Nat}
    (hn : 0 < n) {v : RcVar} (hget : rf.ctx.get? x = some v)
    (hno : v.noRc = false) (hpers : v.persistent = false)
    {bv : BitVec 64} (henvh : rf.envH x = some (v.ty, .i64 bv)) (hev : bv &&& 1#64 = 0#64)
    (hperm_lh : (localHandles rf.ctx rf.envH).Perm
      (localHandles ctx1 rf.envH ++ consumeVarHandles rf x n)) (a : BitVec 64) :
    (frameHandles { rf with ctx := ctx1 }).count a + (if a = bv then n else 0) =
      (frameHandles rf).count a := by
  have hp := hperm_lh.count_eq a
  rw [List.count_append, consumeVarHandles_eq_replicate hn hget hno hpers henvh hev] at hp
  rw [frameHandles_count_eq, frameHandles_count_eq]
  dsimp only
  by_cases hab : a = bv
  · subst hab
    rw [List.count_replicate_self] at hp
    rw [ite_eq_left rfl, hp]
    ac_rfl
  · have hrc0 : (List.replicate n bv).count a = 0 :=
      List.count_eq_zero.mpr fun hm => hab (List.eq_of_mem_replicate hm)
    rw [hrc0, Nat.add_zero] at hp
    rw [ite_eq_right hab, Nat.add_zero, hp]

private theorem dec_rc'_facts {rc : BitVec 32} {n : Nat} (hn : 0 < n) (hnlt : n < rc.toNat)
    (hbd : rc.toNat < 2 ^ 31 - 1) :
    let rc' := rc - BitVec.ofNat 32 n
    BitVec.ofNat 32 n ≤ rc ∧ rc'.toNat = rc.toNat - n ∧ rc'.toNat < 2 ^ 31 - 1 ∧
      0 < rc'.toInt ∧ rc ≠ 0#32 ∧ rc' ≠ 0#32 := by
  intro rc'
  have hnLt32 : n < 2 ^ 32 := Nat.lt_trans hnlt rc.isLt
  have hle : BitVec.ofNat 32 n ≤ rc := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt32]
    exact Nat.le_of_lt hnlt
  have hnat : rc'.toNat = rc.toNat - n := by
    change (rc - BitVec.ofNat 32 n).toNat = rc.toNat - n
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt32]
  have hlt' : rc'.toNat < 2 ^ 31 - 1 := Nat.lt_of_le_of_lt (hnat ▸ Nat.sub_le _ _) hbd
  have hpos_nat : 0 < rc'.toNat := hnat ▸ Nat.sub_pos_of_lt hnlt
  have hpos' : 0 < rc'.toInt := bv32_toInt_pos_of_pos hpos_nat (Nat.lt_trans hlt' (by decide))
  exact ⟨hle, hnat, hlt', hpos',
    bv32_ne_zero_of_toNat_pos (Nat.lt_trans hn hnlt), bv32_ne_zero_of_toNat_pos hpos_nat⟩

private theorem dec_noncold_hsound {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) {bv : BitVec 64} {idx n : Nat}
    (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    (hrc_pos : 0 < σ.objs[idx].rc.toInt)
    {rc' : BitVec 32} (hrc'_nat : rc'.toNat = σ.objs[idx].rc.toNat - n)
    (hrc'_pos : 0 < rc'.toInt) {ctx1 : RcCtx}
    (hmap : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ (σ.objs.set idx (σ.objs[idx].withRc rc')),
      ObjDataEq q q' ∧ (q.rc = 0#32 → q'.rc = 0#32) ∧
      (0 < q.rc.toInt → 0 < q'.rc.toInt) ∧ (q'.rc = 0#32 → q.rc = 0#32))
    (hnpre : ∀ a, nonPersistRefs (σ.objs.set idx (σ.objs[idx].withRc rc')) a =
      nonPersistRefs σ.objs a)
    (hcnt_f : ∀ a, (frameHandles { rf with ctx := ctx1 }).count a + (if a = bv then n else 0) =
      (frameHandles rf).count a) :
    HandlesRcSound (frameHandles { rf with ctx := ctx1 })
      (σ.objs.set idx (σ.objs[idx].withRc rc')) := by
  have hwf_all := hinv.1.1.2.1
  have hnodup_objs := hinv.1.2
  have hsound := hinv.2.2.1
  refine ⟨?_, ?_⟩
  · intro p hp hp0 f hf hevf
    rw [list_mem_set_iff hidx] at hp
    rcases hp with rfl | ⟨j, hj, _, rfl⟩
    · exact absurd hp0 (bv32_ne_zero_of_toInt_pos hrc'_pos)
    · obtain ⟨q, hq, hqa, hq0⟩ := hsound.1 _ (List.getElem_mem hj) hp0 f hf hevf
      obtain ⟨q', hq', hdeq, h0, _⟩ := hmap q hq (hwf_all q hq)
      exact ⟨q', hq', hdeq.1.trans hqa, h0 hq0⟩
  · intro q hq hqpos
    rw [list_mem_set_iff hidx] at hq
    rcases hq with rfl | ⟨j, hj, hji, rfl⟩
    · change nonPersistRefs _ σ.objs[idx].addr +
          (frameHandles { rf with ctx := ctx1 }).count σ.objs[idx].addr ≤ rc'.toNat
      have hb := hsound.2 _ (List.getElem_mem hidx) hrc_pos
      have hc_a := hcnt_f bv
      rw [ite_eq_left rfl] at hc_a
      rw [hnpre, haddr, hrc'_nat]
      rw [haddr] at hb
      apply Nat.le_sub_of_add_le
      rw [Nat.add_assoc, hc_a]
      exact hb
    · have hjne : σ.objs[j].addr ≠ bv := fun h =>
        hji (nodup_map_getElem_inj hnodup_objs hj hidx (h.trans haddr.symm))
      have hb := hsound.2 _ (List.getElem_mem hj) hqpos
      have hc_a := hcnt_f σ.objs[j].addr
      rw [ite_eq_right hjne, Nat.add_zero] at hc_a
      rw [hnpre, hc_a]
      exact hb

private theorem dec_noncold_hvars {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx)
    {x n : Nat} (hn : 0 < n) {v : RcVar} (hget : rf.ctx.get? x = some v)
    (hno : v.noRc = false) (hpers : v.persistent = false)
    {bv : BitVec 64} (henvh : rf.envH x = some (v.ty, .i64 bv)) (hev : bv &&& 1#64 = 0#64)
    {idx : Nat} (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    {rc' : BitVec 32} {ctx1 : RcCtx} (hcons : rf.ctx.consumeVar x n = .ok ctx1)
    (hclean1 : CleanVars ctx1) (hnd1 : (ctx1.vars.map RcVar.id).Nodup)
    (hpo1 : ParentsOwned ctx1)
    (hvars1 : ∀ u ∈ ctx1.vars, VarInv u { rf with ctx := ctx1 } σ.objs)
    (hwf' : ∀ o ∈ σ.objs.set idx (σ.objs[idx].withRc rc'), o.Wf)
    (hmap : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ (σ.objs.set idx (σ.objs[idx].withRc rc')),
      ObjDataEq q q' ∧ (q.rc = 0#32 → q'.rc = 0#32) ∧
      (0 < q.rc.toInt → 0 < q'.rc.toInt) ∧ (q'.rc = 0#32 → q.rc = 0#32)) :
    let objs' := σ.objs.set idx (σ.objs[idx].withRc rc')
    let rf' : RcFrame := { rf with ctx := ctx1 }
    ∀ u ∈ ctx1.vars, VarInv u rf' objs' := by
  intro objs' rf' u hu hul
  have hnodup := hinv.2.1
  have hwf_all := hinv.1.1.2.1
  have hsound := hinv.2.2.1
  have hmap_rc : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ objs',
      q'.addr = q.addr ∧ q'.childFields = q.childFields ∧
      (q.rc = 0#32 → q'.rc = 0#32) ∧ (0 < q.rc.toInt → q'.rc ≠ 0#32) := fun q hq hqwf => by
    obtain ⟨q', hq', hdeq, h0, hpos, _⟩ := hmap q hq hqwf
    exact ⟨q', hq', hdeq.1, objDataEq_childFields hdeq, h0,
      fun hp => bv32_ne_zero_of_toInt_pos (hpos hp)⟩
  have howned' : ∀ pv ∈ ctx1.vars, pv.noRc = false → pv.persistent = false →
      pv.resetTok = false → 0 < pv.owned → ∃ ty w, rf'.envH pv.id = some (ty, w) :=
    fun pv hpvm _ _ _ hppos => by
      obtain ⟨_, wu, _, hwu, _⟩ := hvars1 pv hpvm (rcVar_isLive_of_pos hppos)
      exact ⟨pv.ty, wu, hwu⟩
  have hv_own_ge : n ≤ v.owned := consumeVar_owned_ge hget hno hpers hn hcons
  obtain ⟨pu, wu, hp, hh, hrep, hnon⟩ := hvars1 u hu hul
  have hrep' : ValRep u.ty pu wu objs' :=
    valRep_mono_pred (P := fun _ => True)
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
    have hgu := rcCtx_get?_of_mem hnd1 hu
    obtain ⟨w0, hw0, _, hw0_no, hw0_ps, _, hw0_le, _, hw0_ex⟩ :=
      consumeVar_get?_live_back hnodup hclean hcons u.id hgu hul
    have hu_ne : u.id ≠ x := fun hux => by
      have hweq : w0 = v := Option.some.inj (hw0.symm.trans (hux ▸ hget))
      rcases (hw0_ex hex').2 hux with h0 | hsum
      · exact Nat.ne_of_gt hn h0
      · obtain ⟨_, _, _, _, _, hnon_w0⟩ := hinv.2.2.2.1 v (RcCtx.get?_mem hget).1
          (rcVar_isLive_of_pos (Nat.lt_of_lt_of_le hn hv_own_ge))
        have hns_v := not_isScalar_of_noRc_false hclean (RcCtx.get?_mem hget).1 hno
        obtain ⟨_, _, _, _, hex_v, _⟩ := hnon_w0 hns_v
        have hv_own1 := (hex_v (hweq ▸ (hw0_ex hex').1)).2.2.1
        rw [hweq, hv_own1, hx3] at hsum
        exact Nat.not_lt_of_ge (Nat.le_of_eq hsum) (Nat.lt_add_of_pos_right hn)
    have hbne : bvu ≠ bv := fun heqb => by
      have hvh_v := varHandles_count_of_owned hno hpers
        (hclean v (RcCtx.get?_mem hget).1).2.2.2.2 ((RcCtx.get?_mem hget).2 ▸ henvh) hev
      have ⟨hw0_mem, hw0_id⟩ := RcCtx.get?_mem hw0
      have hw0_vh : 1 ≤ (varHandles rf.envH w0).count bv := by
        rw [varHandles_count_of_owned (hx1 ▸ hw0_no) (hx2 ▸ hw0_ps)
          (hclean w0 hw0_mem).2.2.2.2 (by rw [hw0_id, hh, hwu, heqb]) hev]
        exact hx3 ▸ hw0_le
      have hsub_w0 : (varHandles rf.envH w0).Sublist (localHandlesExcept rf.ctx rf.envH v.id) := by
        unfold localHandlesExcept
        exact List.sublist_flatten_of_mem (List.mem_map.mpr
          ⟨w0, List.mem_filter.mpr ⟨hw0_mem, bne_iff_ne.mpr
            (by rw [hw0_id, (RcCtx.get?_mem hget).2]; exact hu_ne)⟩, rfl⟩)
      have hlh := localHandles_count_eq_add hnodup rf.envH (RcCtx.get?_mem hget).1 bv
      have hs := hsound.2 o_u ho_u (by rw [ho_urc]; decide)
      rw [ho_urc, frameHandles_count_eq, ho_ua, heqb] at hs
      have hcle := hsub_w0.count_le bv
      rw [(RcCtx.get?_mem hget).2, hvh_v] at hlh
      rw [(RcCtx.get?_mem hget).2] at hcle
      have hge2 : 2 ≤ (localHandles rf.ctx rf.envH).count bv := by
        rw [hlh]
        exact Nat.add_le_add (Nat.le_trans hn hv_own_ge) (Nat.le_trans hw0_vh hcle)
      have hle1 : (localHandles rf.ctx rf.envH).count bv ≤ 1 :=
        Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_left _ _) hs))
      exact Nat.not_lt_of_ge hle1 hge2
    exact ⟨o_u, obj_set_mem_of_ne hidx _ ho_u (by rw [ho_ua, haddr]; exact hbne), ho_ua, ho_urc⟩
  · obtain ⟨_, hbk2⟩ := hbor_u hn0' hp0' hb0' hevu
    have hbk2' : Backed objs' ((match u.parent? with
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
    refine ⟨varInv_backed_parent hwf' howned' hclean1 hpo1 hu hbk2', ?_⟩
    cases hpar : u.parent? with
    | none =>
      rw [hpar] at hbk2; dsimp only at hbk2 ⊢
      exact backed_mono_rc_pos hmap_rc hwf_all (fun _ hr => hr) hbk2
    | some p =>
      rw [hpar] at hbk2; dsimp only at hbk2 ⊢
      obtain ⟨pv, hpvm, hpvid, hp1, hp2, hp3, hp_bk⟩ := hbk2
      exact ⟨pv, hpvm, hpvid, hp1, hp2, hp3,
        backed_mono_rc_pos hmap_rc hwf_all (fun _ hr => hr) hp_bk⟩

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
  have hvb0_live : vb0.isLive = true := rcVar_isLive_of_noRc hvb0_no
  have hflg_s := consumeVar_preserves_flags hnodup hcons p.2
  cases hg0 : rf.ctx.get? p.2 with
  | none => rw [hg0, hgs1] at hflg_s; cases hflg_s
  | some w0 =>
    rw [hg0, hgs1] at hflg_s
    have hfl := Option.some.inj hflg_s
    have hno0 : w0.noRc = false := (congrArg Prod.fst hfl).symm.trans hsno
    have hps0 : w0.persistent = false := (congrArg (fun t => t.2.1) hfl).symm.trans hspers
    have hty0 : w0.ty = vs1.ty := (congrArg (fun t => t.2.2) hfl).symm
    obtain ⟨bvs, henvs0, hevs⟩ := hsth p hp0 w0 hg0 hno0
    exact ⟨hp0, vb0, w0, bvs, hgb0, rfl, hvb0_live, hno0, hps0, hty0, henvs0, hevs⟩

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
  obtain ⟨w0, hw0, _, _, _, _, hw0_le, _⟩ :=
    consumeVar_get?_live_back hinv.2.1 hclean hcons p.2 hgs1 (rcVar_isLive_of_pos hspos)
  have hweq : w0 = vs0 := Option.some.inj (hw0.symm.trans hgs0)
  subst w0
  obtain ⟨bvs', henvs', _, hrest⟩ :=
    (hinv.2.2.2.2 p hp0 vb0 vs0 hgb0 hgs0 hvb0_live hvs0_no hvs0_ps).1 htag
  have hbeq : bvs' = bvs := by
    have h := Option.some.inj (henvs'.symm.trans henvs0)
    have h2 := congrArg Prod.snd h
    exact word_i64_inj h2
  subst bvs'
  exact ⟨hw0_le, hrest (Nat.lt_of_lt_of_le hspos hw0_le)⟩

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
  obtain ⟨w0, hw0, _, _, _, _, hw0_le, _⟩ :=
    consumeVar_get?_live_back hinv.2.1 hclean hcons p.2 hgs1 (rcVar_isLive_of_pos hspos)
  have hweq : w0 = vs0 := Option.some.inj (hw0.symm.trans hgs0)
  subst w0
  obtain ⟨bvs', henvs', _, o_s, ho_s, ho_sa', horc⟩ :=
    (hinv.2.2.2.2 p hp0 vb0 vs0 hgb0 hgs0 hvb0_live hvs0_no hvs0_ps).2 htag
      (Nat.lt_of_lt_of_le hspos hw0_le)
  have hbeq : bvs' = bvs :=
    word_i64_inj (congrArg Prod.snd (Option.some.inj (henvs'.symm.trans henvs0)))
  exact ⟨hw0_le, o_s, ho_s, ho_sa'.trans hbeq, horc⟩

private theorem dec_sp_ne_owned_eq {rf : RcFrame} {ctx1 : RcCtx}
    (hnodup : (rf.ctx.vars.map RcVar.id).Nodup) (hclean : CleanVars rf.ctx)
    (hnd1 : (ctx1.vars.map RcVar.id).Nodup) (hclean1 : CleanVars ctx1)
    {p2 : Nat} {vs0 vs1 : RcVar} {bvs : BitVec 64}
    (hgs0 : rf.ctx.get? p2 = some vs0) (hgs1 : ctx1.get? p2 = some vs1)
    (hvs0_no : vs0.noRc = false) (hvs0_ps : vs0.persistent = false)
    (hsno : vs1.noRc = false) (hspers : vs1.persistent = false)
    (henvs0 : rf.envH p2 = some (vs0.ty, .i64 bvs))
    (hevs : bvs &&& 1#64 = 0#64)
    (hlhc : (localHandles rf.ctx rf.envH).count bvs = (localHandles ctx1 rf.envH).count bvs)
    (hpex : (localHandlesExcept rf.ctx rf.envH p2).count bvs =
      (localHandlesExcept ctx1 rf.envH p2).count bvs) :
    vs1.owned = vs0.owned := by
  have hlh0 := localHandles_count_eq_add hnodup rf.envH (RcCtx.get?_mem hgs0).1 bvs
  have hlh1 := localHandles_count_eq_add hnd1 rf.envH (RcCtx.get?_mem hgs1).1 bvs
  rw [(RcCtx.get?_mem hgs0).2, varHandles_count_of_owned hvs0_no hvs0_ps
    (hclean vs0 (RcCtx.get?_mem hgs0).1).2.2.2.2 ((RcCtx.get?_mem hgs0).2 ▸ henvs0) hevs] at hlh0
  rw [(RcCtx.get?_mem hgs1).2, varHandles_count_of_owned hsno hspers
    (hclean1 vs1 (RcCtx.get?_mem hgs1).1).2.2.2.2 ((RcCtx.get?_mem hgs1).2 ▸ henvs0) hevs] at hlh1
  rw [hlh0, hlh1, hpex] at hlhc
  exact (Nat.add_right_cancel hlhc).symm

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
  have ⟨hheap, hnodup, hsound, hvars, _⟩ := hinv
  have hwf_all := hheap.1.2.1
  have hnodup_objs := hheap.2
  have hnodup_objs' : (σ'.objs.map LcnfObj.addr).Nodup := by
    dsimp only [σ']
    rw [list_map_addr_set_eq hidx (rfl : (σ.objs[idx].withRc rc').addr = σ.objs[idx].addr)]
    exact hnodup_objs
  have hrc_bd := hheap.1.2.2.2.2 _ (List.getElem_mem hidx)
  obtain ⟨_, hrc'_nat, _, _, _, _⟩ := dec_rc'_facts hn hnlt hrc_bd
  change rc'.toNat = σ.objs[idx].rc.toNat - n at hrc'_nat
  have hn0_b : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
  have hv_own_ge : n ≤ v.owned := consumeVar_owned_ge hget hno hpers hn hcons
  obtain ⟨hp0, vb0, vs0, bvs, hgb0, hgs0, hvb0_live, hvs0_no, hvs0_ps, hvs0_ty, henvs0, hevs⟩ :=
    dec_sp_target_info hinv hsth hsbp hcons hp hgs1 hsno hspers
  have henvs : rf.envH p.2 = some (vs1.ty, .i64 bvs) := hvs0_ty ▸ henvs0
  have hcons_h := consumeVarHandles_eq_replicate hn hget hno hpers henvh hev
  have hvh_v : (varHandles rf.envH v).count bv = v.owned :=
    varHandles_count_of_owned hno hpers (hclean v (RcCtx.get?_mem hget).1).2.2.2.2
      ((RcCtx.get?_mem hget).2 ▸ henvh) hev
  have h_sub_v_ex : p.2 ≠ x →
      (varHandles rf.envH v).Sublist (localHandlesExcept rf.ctx rf.envH p.2) := fun hpx => by
    unfold localHandlesExcept
    exact List.sublist_flatten_of_mem (List.mem_map.mpr ⟨v, List.mem_filter.mpr
      ⟨(RcCtx.get?_mem hget).1,
        bne_iff_ne.mpr (by rw [(RcCtx.get?_mem hget).2]; exact Ne.symm hpx)⟩, rfl⟩)
  have h_px_eq : p.2 = x → vs0 = v ∧ bvs = bv := fun hpx =>
    ⟨Option.some.inj (hgs0.symm.trans (hpx ▸ hget)),
      word_i64_inj (congrArg Prod.snd (Option.some.inj (henvs0.symm.trans (hpx ▸ henvh))))⟩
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
        rw [hno, hpers, hn0_b, Bool.or_false, Bool.or_false, ite_eq_right (by decide)] at h1
        exact h1
      have hlh0 := localHandles_count_eq_add hnodup rf.envH (RcCtx.get?_mem hgs0).1 bvs
      have hlh1 := localHandles_count_eq_add hnd1 rf.envH (RcCtx.get?_mem hgs1).1 bvs
      have hvs1_vh := varHandles_count_of_owned hsno hspers
        (hclean1 vs1 (RcCtx.get?_mem hgs1).1).2.2.2.2 ((RcCtx.get?_mem hgs1).2 ▸ henvs) hevs
      have hvh_s0 : (varHandles rf.envH vs0).count bvs = vs0.owned := by
        rw [hvs0_eq, hb_eq]; exact hvh_v
      have hc_bvs := hcnt_f bvs
      rw [frameHandles_count_eq, frameHandles_count_eq, ite_eq_left hb_eq] at hc_bvs
      dsimp only at hc_bvs
      rw [(RcCtx.get?_mem hgs0).2, hvh_s0] at hlh0
      rw [(RcCtx.get?_mem hgs1).2, hvs1_vh] at hlh1
      rw [List.count_append, List.count_append] at hc0 ⊢
      have hnp0 : nonPersistRefs σ.objs bvs = 0 := add_eq_zero_left hc0
      have hex_g0 := add_eq_zero_right hc0
      have hex_ex0 : (localHandlesExcept rf.ctx rf.envH p.2).count bvs = 0 :=
        add_eq_zero_left (add_eq_zero_left hex_g0)
      have hext0 : rf.extH.count bvs = 0 := add_eq_zero_right (add_eq_zero_left hex_g0)
      have hgh0 : rf.ghostH.count bvs = 0 := add_eq_zero_right hex_g0
      rw [hlh1, hlh0, hex_ex0, hext0, hgh0, hvs0_eq, hown1, Nat.add_zero, Nat.add_zero,
        Nat.add_right_comm, Nat.sub_add_cancel hv_own_ge] at hc_bvs
      have hex1_0 : (localHandlesExcept ctx1 rf.envH p.2).count bvs = 0 :=
        Nat.add_left_cancel (hc_bvs.trans (Nat.add_zero _).symm)
      refine ⟨by rw [hnpre bvs, hnp0, hex1_0, hext0, hgh0], σ.objs[idx].withRc rc',
        (list_mem_set_iff hidx).mpr (Or.inl rfl), haddr.trans hb_eq.symm, ?_⟩
      change rc'.toNat = vs1.owned
      rw [hrc'_nat, ho_src, hvs0_eq, hown1]
    · have hne_bv : bvs ≠ bv := fun heq => by
        have hle := (h_sub_v_ex hpx).count_le bv
        rw [heq, List.count_append, List.count_append] at hc0
        have h0 := add_eq_zero_left (add_eq_zero_left (add_eq_zero_right hc0))
        rw [hvh_v, h0] at hle
        exact Nat.not_lt_of_ge hle (Nat.lt_of_lt_of_le hn hv_own_ge)
      have hpex := (hperm_ex p.2 hpx).count_eq bvs
      have hcr : (List.replicate n bv).count bvs = 0 :=
        List.count_eq_zero.mpr fun hm => hne_bv (List.eq_of_mem_replicate hm)
      rw [List.count_append, hcons_h, hcr, Nat.add_zero] at hpex
      have hc_bvs := hcnt_f bvs
      rw [frameHandles_count_eq, frameHandles_count_eq, ite_eq_right hne_bv, Nat.add_zero] at hc_bvs
      dsimp only at hc_bvs
      have hlhc : (localHandles rf.ctx rf.envH).count bvs =
          (localHandles ctx1 rf.envH).count bvs :=
        (Nat.add_right_cancel (Nat.add_right_cancel hc_bvs)).symm
      have hown_eq := dec_sp_ne_owned_eq hnodup hclean hnd1 hclean1 hgs0 hgs1 hvs0_no hvs0_ps
        hsno hspers henvs0 hevs hlhc hpex
      rw [List.count_append, List.count_append] at hc0 ⊢
      refine ⟨by rw [hnpre bvs, ← hpex]; exact hc0, o_s,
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
        rw [hno, hpers, hn0_b, Bool.or_false, Bool.or_false, ite_eq_right (by decide)] at h1
        exact h1
      refine ⟨σ.objs[idx].withRc rc', (list_mem_set_iff hidx).mpr (Or.inl rfl),
        haddr.trans hb_eq.symm, ?_⟩
      rcases horc with h0 | hlt
      · exact absurd h0 (bv32_ne_zero_of_toNat_pos (Nat.lt_trans hn hnlt))
      · right; change vs1.owned < rc'.toNat
        rw [hrc'_nat, hown1]; rw [hvs0_eq] at hlt
        exact Nat.sub_lt_sub_right hv_own_ge hlt
    · by_cases heqb : bvs = bv
      · have ho_seq : o_s = σ.objs[idx] :=
          obj_eq_of_addr_nodup hnodup_objs ho_s (List.getElem_mem hidx)
            (ho_sa.trans (heqb ▸ haddr.symm))
        rw [ho_seq] at horc
        rcases horc with h0 | hlt
        · exact absurd h0 (bv32_ne_zero_of_toNat_pos (Nat.lt_trans hn hnlt))
        · have hvh0 := varHandles_count_of_owned hvs0_no hvs0_ps
            (hclean vs0 (RcCtx.get?_mem hgs0).1).2.2.2.2 ((RcCtx.get?_mem hgs0).2 ▸ henvs0) hevs
          have hlh0 := localHandles_count_eq_add hnodup rf.envH (RcCtx.get?_mem hgs0).1 bvs
          rw [(RcCtx.get?_mem hgs0).2, hvh0] at hlh0
          have hs := hsound.2 _ (List.getElem_mem hidx)
            (obj_rc_pos_of_ne_zero_nat (hwf_all _ (List.getElem_mem hidx)) (Nat.lt_trans hn hnlt))
          rw [frameHandles_count_eq, haddr, ← heqb] at hs
          have hle := (h_sub_v_ex hpx).count_le bvs
          have hvh_v_bvs : (varHandles rf.envH v).count bvs = v.owned := by rw [heqb]; exact hvh_v
          have hsum_le : vs0.owned + v.owned ≤ σ.objs[idx].rc.toNat := by
            have h1 : vs0.owned + v.owned ≤ (localHandles rf.ctx rf.envH).count bvs := by
              rw [hlh0]; exact Nat.add_le_add_left (hvh_v_bvs ▸ hle) _
            exact Nat.le_trans h1
              (Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_left _ _) hs)))
          rcases hsh_dec with hnv | hall
          · refine ⟨σ.objs[idx].withRc rc', (list_mem_set_iff hidx).mpr (Or.inl rfl),
              haddr.trans heqb.symm, Or.inr ?_⟩
            change vs1.owned < rc'.toNat
            rw [hrc'_nat]
            exact Nat.lt_of_le_of_lt hw0_le
              (Nat.lt_sub_of_add_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hnv _) hsum_le))
          · exfalso
            have hp_ok := hall p hp0 vb0 vs0 hgb0 hgs0
            have hvs0_pos : 0 < vs0.owned := Nat.lt_of_lt_of_le hspos hw0_le
            rw [hvb0_live, Bool.not_true, hvs0_no, hvs0_ps,
              beq_false_of_ne (Nat.ne_of_gt hvs0_pos), beq_false_of_ne hpx,
              Bool.false_or, Bool.false_or, Bool.false_or, Bool.false_or, Bool.false_or] at hp_ok
            obtain ⟨_, _, _, hhu_s, _, hnon_s⟩ :=
              hvars vs0 (RcCtx.get?_mem hgs0).1 (rcVar_isLive_of_pos hvs0_pos)
            have hns_s := not_isScalar_of_noRc_false hclean (RcCtx.get?_mem hgs0).1 hvs0_no
            obtain ⟨bvx, hwx, _, _, hex_s, _⟩ := hnon_s hns_s
            have hbx : bvx = bvs :=
              (word_i64_inj (congrArg Prod.snd (Option.some.inj
                (((RcCtx.get?_mem hgs0).2 ▸ henvs0).symm.trans (hwx ▸ hhu_s))))).symm
            obtain ⟨_, _, _, hox⟩ := hex_s hp_ok
            obtain ⟨ox, hox_m, hox_a, hox_rc⟩ := hox (hbx ▸ hevs)
            have hoeq := obj_eq_of_addr_nodup hnodup_objs hox_m (List.getElem_mem hidx)
              (hox_a.trans (hbx.trans (heqb.trans haddr.symm)))
            rw [← hoeq, hox_rc] at hsum_le
            exact Nat.not_lt_of_ge hsum_le
              (Nat.add_le_add hvs0_pos (Nat.lt_of_lt_of_le hn hv_own_ge))
      · obtain ⟨o_s', ho_s', hdeq, h0, _, _⟩ := hmap o_s ho_s (hwf_all o_s ho_s)
        refine ⟨o_s', ho_s', hdeq.1.trans ho_sa, ?_⟩
        rcases horc with h0eq | hlt
        · exact Or.inl (h0 h0eq)
        · right
          have ho_s_eq : o_s' = o_s := obj_eq_of_addr_nodup hnodup_objs' ho_s'
            (obj_set_mem_of_ne hidx _ ho_s (by rw [ho_sa, haddr]; exact heqb)) hdeq.1
          rw [ho_s_eq]; exact Nat.lt_of_le_of_lt hw0_le hlt

private theorem dec_sharedPredInv_same_heap {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx)
    (hsth : SharedTargetsHeap rf) (hsbp : SharedBoolPreds rf.ctx)
    {x n : Nat} (hn : 0 < n) {v : RcVar} (hget : rf.ctx.get? x = some v)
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
  have hn0_b : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
  obtain ⟨hp0, vb0, vs0, bvs, hgb0, hgs0, hvb0_live, hvs0_no, hvs0_ps, hvs0_ty, henvs0, hevs⟩ :=
    dec_sp_target_info hinv hsth hsbp hcons hp hgs1 hsno hspers
  have henvs : rf.envH p.2 = some (vs1.ty, .i64 bvs) := hvs0_ty ▸ henvs0
  have hzero_case : (∃ o ∈ σ.objs, o.addr = bvs ∧ o.rc = 0#32) →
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
    obtain ⟨hw0_le, _, o_s, ho_s, ho_sa, ho_src⟩ :=
      dec_sp_tag0_back hinv hclean hcons hp0 hgb0 hgs0 hvb0_live hvs0_no hvs0_ps hgs1 hspos
        henvs0 htag
    have hoe := obj_eq_of_addr_nodup hheap.2 ho_s hoz (ho_sa.trans hoza.symm)
    rw [hoe, hoz0] at ho_src
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hspos hw0_le) ho_src.symm
  by_cases hpx : p.2 = x
  · have hb_eq : bvs = bv :=
      word_i64_inj (congrArg Prod.snd (Option.some.inj (henvs0.symm.trans (hpx ▸ henvh))))
    obtain ⟨o, ho, hoa, horc⟩ := hzero (hb_eq ▸ hevs)
    exact hzero_case ⟨o, ho, hb_eq ▸ hoa, horc⟩
  · by_cases heqb : bvs = bv
    · obtain ⟨o, ho, hoa, horc⟩ := hzero (heqb ▸ hevs)
      exact hzero_case ⟨o, ho, heqb ▸ hoa, horc⟩
    · have hcons_cnt : (consumeVarHandles rf x n).count bvs = 0 := by
        by_cases hev : bv &&& 1#64 = 0#64
        · rw [consumeVarHandles_eq_replicate hn hget hno hpers henvh hev, List.count_eq_zero]
          exact fun hm => heqb (List.eq_of_mem_replicate hm)
        · unfold consumeVarHandles
          rw [hget]; dsimp only
          rw [hno, hpers, hn0_b, Bool.or_false, Bool.or_false, ite_eq_right (by decide), henvh]
          dsimp only
          rw [word_i64_toBV64?]
          dsimp only
          rw [ite_eq_right (by rw [beq_false_of_ne hev]; decide), List.count_nil]
      have hlhc := hperm_lh.count_eq bvs
      have hpex := (hperm_ex p.2 hpx).count_eq bvs
      rw [List.count_append, hcons_cnt, Nat.add_zero] at hlhc hpex
      refine ⟨fun htag => ⟨bvs, henvs, hevs, fun hspos => ?_⟩, fun htag hspos => ?_⟩
      · obtain ⟨hw0_le, hc0, o_s, ho_s, ho_sa, ho_src⟩ :=
          dec_sp_tag0_back hinv hclean hcons hp0 hgb0 hgs0 hvb0_live hvs0_no hvs0_ps
            hgs1 hspos henvs0 htag
        have hown_eq := dec_sp_ne_owned_eq hnodup hclean hnd1 hclean1 hgs0 hgs1 hvs0_no hvs0_ps
          hsno hspers henvs0 hevs hlhc hpex
        rw [List.count_append, List.count_append] at hc0 ⊢
        rw [← hpex]
        exact ⟨hc0, o_s, ho_s, ho_sa, ho_src.trans hown_eq.symm⟩
      · obtain ⟨hw0_le, o_s, ho_s, ho_sa, horc⟩ :=
          dec_sp_tag1_back hinv hclean hcons hp0 hgb0 hgs0 hvb0_live hvs0_no hvs0_ps
            hgs1 hspos henvs0 htag
        refine ⟨bvs, henvs, hevs, o_s, ho_s, ho_sa, ?_⟩
        rcases horc with h0 | hlt
        · exact Or.inl h0
        · exact Or.inr (Nat.lt_of_le_of_lt hw0_le hlt)

private theorem dec_noncold_hpcb {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    {x n idx : Nat} (hidx : idx < σ.objs.length) {rc' : BitVec 32} {ctx1 : RcCtx}
    (hcons : rf.ctx.consumeVar x n = .ok ctx1)
    (hmap : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ (σ.objs.set idx (σ.objs[idx].withRc rc')),
      ObjDataEq q q' ∧ (q.rc = 0#32 → q'.rc = 0#32) ∧
      (0 < q.rc.toInt → 0 < q'.rc.toInt) ∧ (q'.rc = 0#32 → q.rc = 0#32)) :
    ParentChildBacked { rf with ctx := ctx1 } (σ.objs.set idx (σ.objs[idx].withRc rc')) := by
  have hwf_all := hinv.1.1.2.1
  have hmap_rc : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ (σ.objs.set idx (σ.objs[idx].withRc rc')),
      q'.addr = q.addr ∧ q'.childFields = q.childFields ∧
      (q.rc = 0#32 → q'.rc = 0#32) ∧ (0 < q.rc.toInt → q'.rc ≠ 0#32) := fun q hq hqwf => by
    obtain ⟨q', hq', hdeq, h0, hpos, _⟩ := hmap q hq hqwf
    exact ⟨q', hq', hdeq.1, objDataEq_childFields hdeq, h0,
      fun hp => bv32_ne_zero_of_toInt_pos (hpos hp)⟩
  have hpcb0 := parentChildBacked_consumeVar hinv.2.1 hclean hcons hpcb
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

private theorem dec_noncold_hepres {rt : BitVec 64} {rf rf0 : RcFrame} {σ σ0 : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx) (hepres : EntryPres rf0 σ0 rf σ)
    {x n : Nat} (hn : 0 < n) {v : RcVar} (hget : rf.ctx.get? x = some v)
    (hno : v.noRc = false) (hpers : v.persistent = false)
    {bv : BitVec 64} (henvh : rf.envH x = some (v.ty, .i64 bv))
    {idx : Nat} (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    {rc' : BitVec 32} (hrc_nz : σ.objs[idx].rc ≠ 0#32) (hrc'_nz : rc' ≠ 0#32)
    {ctx1 : RcCtx} (hcons : rf.ctx.consumeVar x n = .ok ctx1)
    (hmap : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ (σ.objs.set idx (σ.objs[idx].withRc rc')),
      ObjDataEq q q' ∧ (q.rc = 0#32 → q'.rc = 0#32) ∧
      (0 < q.rc.toInt → 0 < q'.rc.toInt) ∧ (q'.rc = 0#32 → q.rc = 0#32)) :
    EntryPres rf0 σ0 { rf with ctx := ctx1 }
      { σ with objs := σ.objs.set idx (σ.objs[idx].withRc rc') } := by
  have hnodup := hinv.2.1
  have hwf_all := hinv.1.1.2.1
  have hmap_rc : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ (σ.objs.set idx (σ.objs[idx].withRc rc')),
      q'.addr = q.addr ∧ q'.childFields = q.childFields ∧
      (q.rc = 0#32 → q'.rc = 0#32) ∧ (0 < q.rc.toInt → q'.rc ≠ 0#32) := fun q hq hqwf => by
    obtain ⟨q', hq', hdeq, h0, hpos, _⟩ := hmap q hq hqwf
    exact ⟨q', hq', hdeq.1, objDataEq_childFields hdeq, h0,
      fun hp => bv32_ne_zero_of_toInt_pos (hpos hp)⟩
  have hown_ge := consumeVar_owned_ge hget hno hpers hn hcons
  have hhs_step : HeapStepRel (rf0.extH ++ rf0.ghostH) σ
      { σ with objs := σ.objs.set idx (σ.objs[idx].withRc rc') } := by
    refine ⟨RtC0State.PreservesCallMeta.refl σ.st, rfl, rfl, fun q hq hqwf _ => ?_,
      fun a hb => backed_mono_rc_pos hmap_rc hwf_all (fun _ hr => hr) hb⟩
    obtain ⟨q', hq', hdeq, h0, hpos, _⟩ := hmap q hq hqwf
    exact ⟨q', hq', hdeq, h0, hpos⟩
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
      have hty : w0.ty = u.ty := congrArg (fun t => t.2.2) (Option.some.inj hw0_ty)
      exact hiso.1 w0 (RcCtx.get?_mem hw0).1 w0_l (hty ▸ hns) w
        ((RcCtx.get?_mem hw0).2 ▸ hty ▸ hw))
    (fun a hiso heq => hiso.1 v (RcCtx.get?_mem hget).1
      (rcVar_isLive_of_pos (Nat.lt_of_lt_of_le hn hown_ge))
      (by rw [Bool.eq_false_iff.mpr
        (not_isScalar_of_check (hclean v (RcCtx.get?_mem hget).1) hno)]; rfl)
      (.i64 bv) ((RcCtx.get?_mem hget).2 ▸ henvh) (by subst heq; rfl))

private theorem dec_noncold_hres {σ : HState} {rem wr rcr idx n : Nat}
    (hres : ResStateInv σ rem wr rcr) (hidx : idx < σ.objs.length)
    {rc' : BitVec 32} (hrc'_nat : rc'.toNat = σ.objs[idx].rc.toNat - n) :
    ResStateInv { σ with objs := σ.objs.set idx (σ.objs[idx].withRc rc') } rem wr rcr := by
  refine ⟨hres.1, by rw [List.length_set]; exact hres.2.1, ?_⟩
  have hm : maxObjRc (σ.objs.set idx (σ.objs[idx].withRc rc')) ≤ maxObjRc σ.objs := by
    apply maxObjRc_set_le
    intro _
    exact hrc'_nat.symm ▸ Nat.sub_le _ _
  have hmax_le : Nat.max 1 (maxObjRc (σ.objs.set idx (σ.objs[idx].withRc rc'))) ≤
      Nat.max 1 (maxObjRc σ.objs) :=
    Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hm (Nat.le_max_right _ _)⟩
  exact Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_right hmax_le rcr)) hres.2.2

/-! ## 4. Cold-`dec` Helpers (`DecColdRel` cascade) -/

private theorem HDecN_split_last {bv : BitVec 64} {ty : LcTy} {chk : Bool}
    {K : HState → Prop} :
    ∀ (m : Nat) (σ : HState),
      HDecN bv ty chk m (HDecN bv ty chk 1 K) σ → HDecN bv ty chk (m + 1) K σ
  | 0, _, h => h
  | m + 1, σ, h => by
    dsimp only [HDecN] at h ⊢
    exact ⟨h.1, fun σ' hrel => HDecN_split_last m σ' (h.2 σ' hrel)⟩

private theorem nonPersistRefs_eq_map_sum (objs : List LcnfObj) (a : BitVec 64) :
    nonPersistRefs objs a =
      (objs.map (fun p => if p.rc = 0#32 then 0 else p.childFields.count a)).sum := by
  have aux : ∀ (l : List LcnfObj) (acc : Nat),
      l.foldl (fun k p => if p.rc = 0#32 then k else k + p.childFields.count a) acc =
        acc + (l.map (fun p => if p.rc = 0#32 then 0 else p.childFields.count a)).sum := by
    intro l
    induction l with
    | nil => intro acc; rw [List.foldl_nil, List.map_nil, List.sum_nil, Nat.add_zero]
    | cons p ps ih =>
      intro acc
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases hrc : p.rc = 0#32
      · rw [ite_eq_left hrc, ite_eq_left hrc, ih, Nat.zero_add]
      · rw [ite_eq_right hrc, ite_eq_right hrc, ih, Nat.add_assoc]
  unfold nonPersistRefs
  rw [aux objs 0, Nat.zero_add]

private theorem map_sum_filter_split (l : List LcnfObj) (pred : LcnfObj → Bool)
    (g : LcnfObj → Nat) :
    ((l.filter pred).map g).sum + ((l.filter (fun p => !pred p)).map g).sum =
      (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rw [List.filter_cons, List.filter_cons, List.map_cons, List.sum_cons]
    cases pred p
    · rw [ite_eq_right (by decide), ite_eq_left (by decide), List.map_cons, List.sum_cons,
        Nat.add_left_comm, ih]
    · rw [ite_eq_left rfl, ite_eq_right (by decide), List.map_cons, List.sum_cons,
        Nat.add_assoc, ih]

private theorem map_sum_le_of_addr_nodup (g : LcnfObj → Nat) :
    ∀ (l1 l2 : List LcnfObj),
      (l1.map LcnfObj.addr).Nodup →
      (∀ x ∈ l1, ∃ y ∈ l2, y.addr = x.addr ∧ g y = g x) →
      (l1.map g).sum ≤ (l2.map g).sum
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l2, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨y, hy, hya, hgy⟩ := hmem x List.mem_cons_self
    obtain ⟨l2a, l2b, rfl⟩ := List.mem_iff_append.mp hy
    have ih := map_sum_le_of_addr_nodup g xs (l2a ++ l2b) hnd.2 fun z hz => by
      obtain ⟨w, hw, hwa, hgw⟩ := hmem z (List.mem_cons_of_mem _ hz)
      have hne : w.addr ≠ y.addr := fun h =>
        hnd.1 (List.mem_map.mpr ⟨z, hz, hwa.symm.trans (h.trans hya)⟩)
      rcases List.mem_append.mp hw with hw | hw
      · exact ⟨w, List.mem_append_left _ hw, hwa, hgw⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact absurd rfl hne
        · exact ⟨w, List.mem_append_right _ hw, hwa, hgw⟩
    rw [List.map_append, List.sum_append] at ih
    rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    rw [List.map_cons, List.sum_cons, ← hgy, ← Nat.add_left_comm]
    exact Nat.add_le_add_left ih (g y)

private theorem list_len_eq_map_ones_sum (l : List LcnfObj) :
    l.length = (l.map (fun _ => 1)).sum := by
  induction l with
  | nil => rfl
  | cons _ xs ih => rw [List.length_cons, List.map_cons, List.sum_cons, Nat.add_comm, ih]

private theorem objDataEq_of_decCold {o o' : LcnfObj}
    (hoa : o.addr = o'.addr)
    (hwf : o'.Wf) (hcs : o'.csSz = o.csSz) (hot : o'.other = o.other)
    (htg : o'.tag = o.tag) (hfun : o'.funId = o.funId) (har : o'.arity = o.arity)
    (hcp : o'.cap = o.cap)
    (has : o'.arrSize = o.arrSize) (hsl : o'.strLen = o.strLen)
    (hfd : o'.fields = o.fields) (hsd : o'.scalarData = o.scalarData)
    (hlm : o'.limbs = o.limbs) :
    ObjDataEq o o' :=
  ⟨hoa.symm, hwf, htg, hfd, hsd, has, hsl, hlm, hcp, hot, hcs, hfun, har⟩

private theorem dec_cold_nonPersistRefs_le {objs_m objs' : List LcnfObj}
    (hnd' : (objs'.map LcnfObj.addr).Nodup)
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
    · rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right (bv32_ne_zero_of_toInt_pos h1),
        ite_eq_right (bv32_ne_zero_of_toInt_pos h2), hcf]
  have hsp := map_sum_filter_split objs_m pred
    (fun p => if p.rc = 0#32 then 0 else p.childFields.count a)
  exact hsp ▸ Nat.add_le_add_right hle _

private theorem dec_cold_nonPersistReach {objs objs_m objs' : List LcnfObj}
    (hnd : (objs.map LcnfObj.addr).Nodup)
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
    have hr'_nz : r'.rc ≠ 0#32 :=
      hrc.elim (fun h => absurd h.1 hrm_nz) (fun h => bv32_ne_zero_of_toInt_pos h.2)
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
    have hv'_nz : v'.rc ≠ 0#32 :=
      hrc_v.elim (fun h => absurd h.1 hvm_nz) (fun h => bv32_ne_zero_of_toInt_pos h.2)
    exact ⟨NonPersistReach.step hreach' ⟨q', hq', hq'a, hcf'⟩ hevf ⟨v', hv', hv'a, hv'_nz⟩,
      v', hv', hv'a⟩

private theorem dec_cold_backed {objs objs_m objs' : List LcnfObj}
    (hnd : (objs.map LcnfObj.addr).Nodup) (hcl' : lcnfHeapClosed objs')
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
      dec_cold_nonPersistReach hnd hcl' hrel hm_orig (hroots r hr hnz) hreach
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
  rw [hget] at hcons; dsimp only at hcons
  rw [hno, hpers, Bool.or_false, beq_false_of_ne (Nat.ne_of_gt hn), ite_eq_right (by decide),
    ite_eq_right (by decide), hown, ite_eq_right (Nat.lt_irrefl n), Nat.sub_self, beq_self_eq_true,
    hbor, Bool.not_false, Bool.and_self, ite_eq_left rfl] at hcons
  cases hcons
  exact bne_iff_ne.mp (List.mem_filter.mp hp).2

private theorem dec_cold_hm_orig {objs : List LcnfObj} {idx n : Nat}
    (hn : 0 < n) (hidx : idx < objs.length) (hrc_eq : objs[idx].rc.toNat = n) :
    ∀ q ∈ objs.set idx (objs[idx].withRc 1#32), ∃ q0 ∈ objs, q0.addr = q.addr ∧
      q0.tag = q.tag ∧ q0.fields = q.fields ∧ (q0.rc = 0#32 ↔ q.rc = 0#32) := by
  intro q hqm
  rw [list_mem_set_iff hidx] at hqm
  rcases hqm with rfl | ⟨j, hj, _, rfl⟩
  · exact ⟨objs[idx], List.getElem_mem hidx, rfl, rfl, rfl,
      ⟨fun h0 => absurd h0 (bv32_ne_zero_of_toNat_pos (hrc_eq.symm ▸ hn)),
        fun h0 => by cases h0⟩⟩
  · exact ⟨objs[j], List.getElem_mem hj, rfl, rfl, rfl, Iff.rfl⟩

private theorem dec_cold_horig_m {objs : List LcnfObj} {idx n : Nat}
    (hn : 0 < n) (hidx : idx < objs.length) (hrc_eq : objs[idx].rc.toNat = n) :
    ∀ q0 ∈ objs, q0.rc = 0#32 →
      ∃ q ∈ objs.set idx (objs[idx].withRc 1#32), q.addr = q0.addr ∧ q.rc = 0#32 := by
  intro q0 hq0 hq0z
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq0
  refine ⟨objs[j], (list_mem_set_iff hidx).mpr (Or.inr ⟨j, hj, fun h => ?_, rfl⟩), rfl, hq0z⟩
  subst h; exact bv32_ne_zero_of_toNat_pos (hrc_eq.symm ▸ hn) hq0z

private theorem dec_cold_hrel_sub {objs_m objs' : List LcnfObj} {bv : BitVec 64}
    (hcold : DecColdRel bv objs_m objs') :
    ∀ o' ∈ objs', ∃ o ∈ objs_m, o.addr = o'.addr ∧ o'.tag = o.tag ∧
      o'.fields = o.fields ∧
      ((o.rc = 0#32 ∧ o'.rc = 0#32) ∨ (0 < o.rc.toInt ∧ 0 < o'.rc.toInt)) := by
  intro o' ho'
  obtain ⟨_, _, o, ho, hoa, _, _, htg, _, _, _, _, _, hfd, _, _, hrc⟩ := hcold.2.2.2.2.1 o' ho'
  exact ⟨o, ho, hoa, htg, hfd, hrc.elim Or.inl fun ⟨hp1, hp2, _⟩ => Or.inr ⟨hp1, hp2⟩⟩

private theorem dec_cold_horig_of_keep {objs objs' : List LcnfObj} {bv : BitVec 64} {idx : Nat}
    (hidx : idx < objs.length) (haddr : objs[idx].addr = bv)
    (hcold : DecColdRel bv (objs.set idx (objs[idx].withRc 1#32)) objs') :
    ∀ o' ∈ objs', ∃ o ∈ objs, ObjDataEq o o' ∧ o'.addr ≠ bv ∧
      ((o.rc = 0#32 ∧ o'.rc = 0#32) ∨
       (0 < o.rc.toInt ∧ 0 < o'.rc.toInt ∧ o'.rc.toInt ≤ o.rc.toInt ∧
        o'.rc.toNat + nonPersistRefs (freedObjs (objs.set idx (objs[idx].withRc 1#32)) objs')
          o.addr = o.rc.toNat)) := by
  intro o' ho'
  obtain ⟨hwf', hne', o, hom, hoa, hcs, hot, htg, hfun, har, hcp, has, hsl, hfd, hsd, hlm, hrc⟩ :=
    hcold.2.2.2.2.1 o' ho'
  have ho_orig : o ∈ objs := by
    rw [list_mem_set_iff hidx] at hom
    rcases hom with rfl | ⟨j, hj, _, rfl⟩
    · exact absurd haddr (hoa ▸ hne')
    · exact List.getElem_mem hj
  refine ⟨o, ho_orig,
    objDataEq_of_decCold hoa hwf' hcs hot htg hfun har hcp has hsl hfd hsd hlm, hne', ?_⟩
  rcases hrc with ⟨h1, h2⟩ | ⟨hp1, hp2, hle⟩
  · exact Or.inl ⟨h1, h2⟩
  · have hex := (hcold.2.2.2.2.2.2.2.2 o hom hp1).1 o' ho' hoa.symm
    rw [ite_eq_right (hoa ▸ hne'), Nat.zero_add] at hex
    exact Or.inr ⟨hp1, hp2, hle, hex⟩

private theorem dec_cold_len_le {objs objs' : List LcnfObj} {bv : BitVec 64} {idx : Nat}
    (hidx : idx < objs.length) (hnodup' : (objs'.map LcnfObj.addr).Nodup)
    (hcold : DecColdRel bv (objs.set idx (objs[idx].withRc 1#32)) objs') :
    objs'.length ≤ objs.length := by
  have h1 := map_sum_le_of_addr_nodup (fun _ => 1) objs' (objs.set idx (objs[idx].withRc 1#32))
    hnodup' (fun o' ho' => let ⟨_, _, o, hom, hoa, _⟩ := hcold.2.2.2.2.1 o' ho'; ⟨o, hom, hoa, rfl⟩)
  rw [← list_len_eq_map_ones_sum, ← list_len_eq_map_ones_sum, List.length_set] at h1
  exact h1

private theorem dec_cold_keep_fh {rt : BitVec 64} {rf : RcFrame} {σ σ' : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx)
    (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    {x n : Nat} (hn : 0 < n) {v : RcVar} (hget : rf.ctx.get? x = some v)
    (hno : v.noRc = false) (hpers : v.persistent = false)
    {bv : BitVec 64} (henvh : rf.envH x = some (v.ty, .i64 bv)) (hev : bv &&& 1#64 = 0#64)
    {idx : Nat} (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    (hrc_eq : σ.objs[idx].rc.toNat = n) (hown_eq : v.owned = n)
    {ctx1 : RcCtx} (hclean1 : CleanVars ctx1)
    (hvars1 : ∀ u ∈ ctx1.vars, VarInv u { rf with ctx := ctx1 } σ.objs)
    (hperm_lh : (localHandles rf.ctx rf.envH).Perm
      (localHandles ctx1 rf.envH ++ consumeVarHandles rf x n))
    (hnodup' : (σ'.objs.map LcnfObj.addr).Nodup)
    (hcold : DecColdRel bv (σ.objs.set idx (σ.objs[idx].withRc 1#32)) σ'.objs) :
    let rf' : RcFrame := { rf with ctx := ctx1 }
    ∀ a, 0 < (frameHandles rf').count a → ∃ q' ∈ σ'.objs, q'.addr = a := by
  intro rf' a hpos
  by_cases ha_in : (σ'.objs.map LcnfObj.addr).contains a
  · obtain ⟨q', hq'm, hq'a⟩ := List.mem_map.mp (List.contains_iff_mem.mp ha_in)
    exact ⟨q', hq'm, hq'a⟩
  · exfalso
    have hnodup := hinv.2.1
    have hwf_all := hinv.1.1.2.1
    have hsound := hinv.2.2.1
    have hcnt_f := consumeVar_frameHandles_count hn hget hno hpers henvh hev hperm_lh
    have hvh_v : (varHandles rf.envH v).count bv = n :=
      (varHandles_count_of_owned hno hpers (hclean v (RcCtx.get?_mem hget).1).2.2.2.2
        ((RcCtx.get?_mem hget).2 ▸ henvh) hev).trans hown_eq
    have hle_lh := localHandles_count_eq_add hnodup rf.envH (RcCtx.get?_mem hget).1 bv
    rw [(RcCtx.get?_mem hget).2, hvh_v] at hle_lh
    have hbd_idx := hsound.2 _ (List.getElem_mem hidx)
      (obj_rc_pos_of_ne_zero_nat (hwf_all _ (List.getElem_mem hidx)) (hrc_eq.symm ▸ hn))
    rw [haddr, hrc_eq] at hbd_idx
    have hne_bv : a ≠ bv := fun heq => by
      have hcb := hcnt_f bv; rw [ite_eq_left rfl] at hcb
      have hle_n : (frameHandles rf).count bv ≤ n := Nat.le_trans (Nat.le_add_left _ _) hbd_idx
      rw [← hcb] at hle_n
      exact Nat.not_lt_of_ge hle_n (Nat.lt_add_of_pos_left (heq ▸ hpos))
    have ha_orig : ∃ q ∈ σ.objs, q.addr = a := by
      by_cases hh_ex : 0 < (rf'.extH ++ rf'.ghostH).count a
      · exact hhih a (List.count_pos_iff.mp hh_ex)
      · have hlh_pos : 0 < (localHandles ctx1 rf'.envH).count a := by
          rw [frameHandles_count_eq, Nat.add_assoc, ← List.count_append] at hpos
          rw [Nat.eq_zero_of_not_pos hh_ex, Nat.add_zero] at hpos
          exact hpos
        obtain ⟨hs, hhm, hinh⟩ := List.mem_flatten.mp (List.count_pos_iff.mp hlh_pos)
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hhm
        have hu_pos : 0 < (varHandles rf'.envH u).count a := List.count_pos_iff.mpr hinh
        have hu_nl :
            u.noRc = false ∧ u.persistent = false ∧ u.resetTok = false ∧ u.owned ≠ 0 := by
          unfold varHandles at hu_pos
          by_cases hcond : (u.noRc || u.persistent || u.resetTok || u.owned == 0) = true
          · rw [ite_eq_left hcond, List.count_nil] at hu_pos; cases hu_pos
          · have ⟨h123, h4⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hcond)
            have ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp h123
            have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
            exact ⟨h1, h2, h3, fun hz => by rw [hz] at h4; cases h4⟩
        have hu_live := rcVar_isLive_of_pos (Nat.pos_of_ne_zero hu_nl.2.2.2)
        obtain ⟨_, wu, _, hhu, hrep, hnon⟩ := hvars1 u hu hu_live
        have hns := not_isScalar_of_noRc_false hclean1 hu hu_nl.1
        obtain ⟨bvu, hwu, _, _, _, _⟩ := hnon hns
        have hbv_a : bvu = a ∧ bvu &&& 1#64 = 0#64 := by
          unfold varHandles at hu_pos
          dsimp only [rf'] at hu_pos
          rw [hu_nl.1, hu_nl.2.1, hu_nl.2.2.1, beq_false_of_ne hu_nl.2.2.2,
            Bool.or_false, Bool.or_false, Bool.or_false, ite_eq_right (by decide), hhu, hwu]
            at hu_pos
          dsimp only at hu_pos
          rw [word_i64_toBV64?] at hu_pos
          dsimp only at hu_pos
          by_cases hevb : (bvu &&& 1#64 == 0#64) = true
          · rw [ite_eq_left hevb] at hu_pos
            exact ⟨(List.eq_of_mem_replicate (List.count_pos_iff.mp hu_pos)).symm,
              beq_iff_eq.mp hevb⟩
          · rw [ite_eq_right hevb, List.count_nil] at hu_pos; cases hu_pos
        obtain ⟨q, hq, hqa⟩ := valRep_even_mem (hwu ▸ hrep) hns hbv_a.2
        exact ⟨q, hq, hqa.trans hbv_a.1⟩
    obtain ⟨q, hq, hqa⟩ := ha_orig
    have hqm : q ∈ σ.objs.set idx (σ.objs[idx].withRc 1#32) := by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      exact (list_mem_set_iff hidx).mpr (Or.inr ⟨j, hj, fun h =>
        hne_bv (hqa.symm.trans (h ▸ haddr)), rfl⟩)
    have hq_fr : q ∈ freedObjs (σ.objs.set idx (σ.objs[idx].withRc 1#32)) σ'.objs :=
      List.mem_filter.mpr ⟨hqm, by
        rw [hqa, Bool.not_eq_true']; exact Bool.eq_false_of_ne_true ha_in⟩
    have hq_pos : 0 < q.rc.toInt := by
      by_cases hrc0 : q.rc = 0#32
      · obtain ⟨q', hq', hq'a, _⟩ := hcold.2.2.2.2.2.2.2.1 q hqm hrc0
        exact absurd (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q', hq', hq'a.trans hqa⟩))
          ha_in
      · exact rc_toInt_pos_of_ne_zero (hwf_all q hq).2.2.1 hrc0
    have hrc_d := ((hcold.2.2.2.2.2.2.2.2 q hqm hq_pos).2 hq_fr).1
    rw [ite_eq_right (hqa ▸ hne_bv), Nat.zero_add] at hrc_d
    have hmid_np := _root_.LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon.nonPersistRefs_set_same_nz
      σ.objs hidx (bv32_ne_zero_of_toNat_pos (hrc_eq.symm ▸ hn))
      (by decide : (1#32 : BitVec 32) ≠ 0#32) q.addr
    have hle_np : nonPersistRefs (freedObjs (σ.objs.set idx (σ.objs[idx].withRc 1#32)) σ'.objs)
        q.addr ≤ nonPersistRefs σ.objs q.addr :=
      Nat.le_trans (Nat.le_add_left _ _)
        (hmid_np ▸ dec_cold_nonPersistRefs_le hnodup' (dec_cold_hrel_sub hcold) q.addr)
    have hs := hsound.2 q hq hq_pos
    have hcnt_a : (frameHandles rf').count q.addr = (frameHandles rf).count q.addr := by
      have h := hcnt_f q.addr; rw [ite_eq_right (hqa ▸ hne_bv), Nat.add_zero] at h; exact h
    rw [← hcnt_a, hqa] at hs
    rw [hqa] at hrc_d hle_np
    have hlt : q.rc.toNat < nonPersistRefs σ.objs a + (frameHandles rf').count a := by
      rw [hrc_d]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) (Nat.add_le_add_right hle_np _)
    exact Nat.not_lt_of_ge hs hlt

private theorem dec_cold_hheap {rt : BitVec 64} {σ σ' : HState} {bv : BitVec 64} {idx : Nat}
    (hheap : HeapClean rt σ) (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    (hpm : σ'.st.PreservesMeta σ.st) (hscr : σ'.scr = σ.scr) (hlim : σ'.scrLimbs = σ.scrLimbs)
    (hnodup' : (σ'.objs.map LcnfObj.addr).Nodup)
    (hcold : DecColdRel bv (σ.objs.set idx (σ.objs[idx].withRc 1#32)) σ'.objs) :
    HeapClean rt σ' := by
  have horig := dec_cold_horig_of_keep hidx haddr hcold
  have hbn' : HInv rt σ' := by
    change BigNumRtWf rt σ'.st σ'.scr σ'.scrLimbs
    rw [hscr, hlim]; exact bigNumRtWf_of_preservesMeta hheap.1.1 hpm
  refine ⟨⟨hbn', fun o' ho' => (hcold.2.2.2.2.1 o' ho').1, hcold.2.2.2.1, ?_, ?_⟩, hnodup'⟩
  · have hwc : σ'.st.workCap = σ.st.workCap := congrArg BitVec.toNat hpm.2.2.2.2.2.1.symm
    rw [hwc]; exact Nat.le_trans (dec_cold_len_le hidx hnodup' hcold) hheap.1.2.2.2.1
  · intro o' ho'
    obtain ⟨o, ho, _, _, hrc⟩ := horig o' ho'
    have hbd := hheap.1.2.2.2.2 o ho
    rcases hrc with ⟨_, h2⟩ | ⟨_, hp2, hle, _⟩
    · rw [h2]; decide
    · exact Nat.lt_of_le_of_lt
        (bv32_toNat_le_of_toInt_le (Int.le_of_lt hp2) (Nat.lt_trans hbd (by decide)) hle) hbd

private theorem dec_cold_hsound {rt : BitVec 64} {rf : RcFrame} {σ σ' : HState}
    (hinv : RcInv rt rf σ) {bv : BitVec 64} {idx n : Nat} (hn : 0 < n)
    (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    (hrc_eq : σ.objs[idx].rc.toNat = n) {ctx1 : RcCtx}
    (hnodup' : (σ'.objs.map LcnfObj.addr).Nodup)
    (hcold : DecColdRel bv (σ.objs.set idx (σ.objs[idx].withRc 1#32)) σ'.objs)
    (hcnt_f : ∀ a, (frameHandles { rf with ctx := ctx1 }).count a +
      (if a = bv then n else 0) = (frameHandles rf).count a) :
    HandlesRcSound (frameHandles { rf with ctx := ctx1 }) σ'.objs := by
  have horig := dec_cold_horig_of_keep hidx haddr hcold
  have hrel_sub := dec_cold_hrel_sub hcold
  refine ⟨hcold.2.2.2.2.2.1, fun y' hy' hy'pos => ?_⟩
  obtain ⟨y, hy, hdeq, hne, hrc⟩ := horig y' hy'
  rcases hrc with ⟨_, h2⟩ | ⟨hypos, _, _, hex⟩
  · exact absurd h2 (bv32_ne_zero_of_toInt_pos hy'pos)
  · have hnp_le := dec_cold_nonPersistRefs_le hnodup' hrel_sub y'.addr
    have hmid_np := _root_.LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon.nonPersistRefs_set_same_nz
      σ.objs hidx (bv32_ne_zero_of_toNat_pos (hrc_eq.symm ▸ hn))
      (by decide : (1#32 : BitVec 32) ≠ 0#32) y'.addr
    rw [hmid_np] at hnp_le
    have hcnt_y := hcnt_f y'.addr
    rw [ite_eq_right hne, Nat.add_zero] at hcnt_y
    have hs := hinv.2.2.1.2 y hy hypos
    rw [hdeq.1] at hnp_le hcnt_y ⊢
    rw [← hcnt_y] at hs
    have hsum := Nat.add_le_add_right hnp_le ((frameHandles { rf with ctx := ctx1 }).count y.addr)
    rw [Nat.add_right_comm] at hsum
    exact Nat.le_of_add_le_add_right (Nat.le_trans hsum (hex ▸ hs))

private theorem dec_cold_keep_u {rt : BitVec 64} {rf : RcFrame} {σ σ' : HState}
    (hinv : RcInv rt rf σ) {bv : BitVec 64} {idx n : Nat} (hn : 0 < n)
    (hidx : idx < σ.objs.length) (hrc_eq : σ.objs[idx].rc.toNat = n)
    {ctx1 : RcCtx} (hclean1 : CleanVars ctx1)
    (hvars1 : ∀ u ∈ ctx1.vars, VarInv u { rf with ctx := ctx1 } σ.objs)
    (hcold : DecColdRel bv (σ.objs.set idx (σ.objs[idx].withRc 1#32)) σ'.objs)
    (hkeep_fh : ∀ a, 0 < (frameHandles { rf with ctx := ctx1 }).count a →
      ∃ q' ∈ σ'.objs, q'.addr = a) :
    let rf' : RcFrame := { rf with ctx := ctx1 }
    ∀ u ∈ ctx1.vars, u.isLive = true → ¬u.ty.isScalar = true →
      ∀ bvu, rf'.envH u.id = some (u.ty, .i64 bvu) → bvu &&& 1#64 = 0#64 →
        ∃ q' ∈ σ'.objs, q'.addr = bvu := by
  intro rf' u hu hul hns bvu henvu hevu
  have hrel_sub := dec_cold_hrel_sub hcold
  have hm_orig := dec_cold_hm_orig hn hidx hrc_eq
  have horig_m := dec_cold_horig_m hn hidx hrc_eq
  obtain ⟨_, _, _, hhu, _, hnon⟩ := hvars1 u hu hul
  obtain ⟨bvu0, hwu0, hno_u, hpers_u, _, hbor_u⟩ := hnon hns
  have hbv_eq : bvu = bvu0 :=
    word_i64_inj (congrArg Prod.snd (Option.some.inj (henvu.symm.trans (hwu0 ▸ hhu))))
  subst hbv_eq
  by_cases hno_t : u.noRc = true
  · exact absurd hevu (hno_u hno_t)
  have hno_f : u.noRc = false := Bool.eq_false_iff.mpr hno_t
  by_cases hp_t : u.persistent = true
  · obtain ⟨q, hq, hqa, hq0⟩ := hpers_u hp_t hevu
    obtain ⟨qm, hqm, hqma, hqm0⟩ := horig_m q hq hq0
    obtain ⟨q', hq', hq'a, _⟩ := hcold.2.2.2.2.2.2.2.1 qm hqm hqm0
    exact ⟨q', hq', hq'a.trans (hqma.trans hqa)⟩
  have hp_f : u.persistent = false := Bool.eq_false_iff.mpr hp_t
  by_cases hbor_t : u.borrowed = true
  · exact (dec_cold_backed hinv.1.2 hcold.2.2.2.1 hrel_sub hm_orig horig_m hcold.2.2.2.2.2.2.2.1
      (fun r hr _ => hkeep_fh r (List.count_pos_iff.mpr hr))
      (hbor_u hno_f hp_f hbor_t hevu).1).2
  have hbor_f' : u.borrowed = false := Bool.eq_false_iff.mpr hbor_t
  have hu_own := rcVar_owned_pos_of_live hul hno_f hp_f hbor_f' (hclean1 u hu).2.2.2.2
  exact hkeep_fh bvu (frameHandles_count_pos_of_owned hu hno_f hp_f
    (hclean1 u hu).2.2.2.2 hu_own henvu hevu)

private theorem dec_cold_hvars {rt : BitVec 64} {rf : RcFrame} {σ σ' : HState}
    (hinv : RcInv rt rf σ) {bv : BitVec 64} {idx n : Nat} (hn : 0 < n)
    (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    (hrc_eq : σ.objs[idx].rc.toNat = n)
    {ctx1 : RcCtx} (hclean1 : CleanVars ctx1) (hpo1 : ParentsOwned ctx1)
    (hvars1 : ∀ u ∈ ctx1.vars, VarInv u { rf with ctx := ctx1 } σ.objs)
    (hnodup' : (σ'.objs.map LcnfObj.addr).Nodup)
    (hcold : DecColdRel bv (σ.objs.set idx (σ.objs[idx].withRc 1#32)) σ'.objs)
    (hcnt_f : ∀ a, (frameHandles { rf with ctx := ctx1 }).count a +
      (if a = bv then n else 0) = (frameHandles rf).count a)
    (hkeep_fh : ∀ a, 0 < (frameHandles { rf with ctx := ctx1 }).count a →
      ∃ q' ∈ σ'.objs, q'.addr = a)
    (hkeep_u : ∀ u ∈ ctx1.vars, u.isLive = true → ¬u.ty.isScalar = true →
      ∀ bvu, ({ rf with ctx := ctx1 } : RcFrame).envH u.id = some (u.ty, .i64 bvu) →
        bvu &&& 1#64 = 0#64 → ∃ q' ∈ σ'.objs, q'.addr = bvu) :
    ∀ u ∈ ctx1.vars, VarInv u { rf with ctx := ctx1 } σ'.objs := by
  intro u hu hul
  let rf' : RcFrame := { rf with ctx := ctx1 }
  have hwf_all := hinv.1.1.2.1
  have hnodup_objs := hinv.1.2
  have hrel_sub := dec_cold_hrel_sub hcold
  have hm_orig := dec_cold_hm_orig hn hidx hrc_eq
  have horig_m := dec_cold_horig_m hn hidx hrc_eq
  have horig_of_keep := dec_cold_horig_of_keep hidx haddr hcold
  have hcl' := hcold.2.2.2.1
  have hzero' := hcold.2.2.2.2.2.2.2.1
  have hkeep_fh_roots : ∀ r ∈ frameHandles rf',
      (∃ o ∈ σ.objs, o.addr = r ∧ o.rc ≠ 0#32) → ∃ r' ∈ σ'.objs, r'.addr = r :=
    fun r hr _ => hkeep_fh r (List.count_pos_iff.mpr hr)
  obtain ⟨pu, wu, hp, hh, hrep, hnon⟩ := hvars1 u hu hul
  have hrep' : ValRep u.ty pu wu σ'.objs :=
    valRep_mono_pred (P := fun a => ∃ q' ∈ σ'.objs, q'.addr = a)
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
    have ho_np0 : nonPersistRefs σ.objs ou0.addr = 0 := by
      have hlh : 1 ≤ (frameHandles rf').count ou0.addr :=
        ho_ua ▸ frameHandles_count_pos_of_owned hu hx1 hx2 (hclean1 u hu).2.2.2.2
          (hx3 ▸ Nat.one_pos) (hwu ▸ hh) hevu
      have hcnt_f_u : (frameHandles rf').count ou0.addr ≤ (frameHandles rf).count ou0.addr :=
        hcnt_f ou0.addr ▸ Nat.le_add_right _ _
      have hs := hinv.2.2.1.2 ou0 ho_u (by rw [ho_urc]; decide)
      rw [ho_urc] at hs
      exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_right (b := 1)
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hlh hcnt_f_u) _) hs))
    have hmid_np := _root_.LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon.nonPersistRefs_set_same_nz
      σ.objs hidx (bv32_ne_zero_of_toNat_pos (hrc_eq.symm ▸ hn))
      (by decide : (1#32 : BitVec 32) ≠ 0#32) ou0.addr
    have hnp_m0 : nonPersistRefs (freedObjs (σ.objs.set idx (σ.objs[idx].withRc 1#32)) σ'.objs)
        ou0.addr = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _)
        (ho_np0 ▸ hmid_np ▸ dec_cold_nonPersistRefs_le hnodup' hrel_sub ou0.addr))
    rcases hrc with ⟨h1, _⟩ | ⟨_, _, _, hex⟩
    · rw [ho_urc] at h1; cases h1
    · rw [hnp_m0, Nat.add_zero, ho_urc] at hex
      exact ⟨o', ho', ho'a, BitVec.eq_of_toNat_eq hex⟩
  · obtain ⟨hbk1, hbk2⟩ := hbor_u hn0' hp0' hb0' hevu
    have hbk1' := (dec_cold_backed hnodup_objs hcl' hrel_sub hm_orig horig_m hzero'
      hkeep_fh_roots hbk1).1
    cases hpar : u.parent? with
    | none =>
      rw [hpar] at hbk2; dsimp only at hbk2 ⊢
      exact ⟨hbk1', (dec_cold_backed hnodup_objs hcl' hrel_sub hm_orig horig_m hzero'
        (fun r hr _ => hkeep_fh r (frameHandles_count_pos_of_ext hr)) hbk2).1⟩
    | some p =>
      rw [hpar] at hbk2; dsimp only at hbk2 ⊢
      obtain ⟨pv, hpvm, hpvid, hp1, hp2, hp3, hp_bk⟩ := hbk2
      obtain ⟨pvc, hpvc_m, hpvc_id, hpvc1, _, hpvc3, _⟩ := hpo1 u hu p hpar
      obtain ⟨_, wpc, _, hhpc, _, hnon_pc⟩ := hvars1 pvc hpvc_m (rcVar_isLive_of_pos hpvc3)
      have hns_pc := not_isScalar_of_noRc_false hclean1 hpvc_m hpvc1
      obtain ⟨bpc, hwpc, _⟩ := hnon_pc hns_pc
      have hpc_keep : ∀ r ∈ (match rf'.envH p with
          | some (_, w) => match w.toBV64? with | some bp => [bp] | none => []
          | none => []) ++ (rf'.extH ++ rf'.ghostH),
          (∃ o ∈ σ.objs, o.addr = r ∧ o.rc ≠ 0#32) → ∃ r' ∈ σ'.objs, r'.addr = r := by
        intro r hr ⟨or0, hor0, hor0a, _⟩
        rcases List.mem_append.mp hr with hrp | hre
        · dsimp only [rf'] at hrp
          rw [← hpvc_id, hhpc, hwpc] at hrp
          have hreq : r = bpc := List.mem_singleton.mp hrp
          rw [hreq] at hor0a ⊢
          exact hkeep_u pvc hpvc_m (rcVar_isLive_of_pos hpvc3) hns_pc bpc
            (hwpc ▸ hhpc) (bv64_and1_zero_of_mod8_val (hor0a ▸ (hwf_all or0 hor0).2.1))
        · exact hkeep_fh r (frameHandles_count_pos_of_ext hre)
      exact ⟨hbk1', pv, hpvm, hpvid, hp1, hp2, hp3,
        (dec_cold_backed hnodup_objs hcl' hrel_sub hm_orig horig_m hzero' hpc_keep hp_bk).1⟩

private theorem dec_cold_hsp {rt : BitVec 64} {rf : RcFrame} {σ σ' : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx)
    (hsth : SharedTargetsHeap rf) (hsbp : SharedBoolPreds rf.ctx)
    {x n : Nat} (hn : 0 < n) {v : RcVar} (hget : rf.ctx.get? x = some v)
    (hno : v.noRc = false) (hpers : v.persistent = false)
    {bv : BitVec 64} {idx : Nat} (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    (hrc_eq : σ.objs[idx].rc.toNat = n) (hown_eq : v.owned = n)
    {ctx1 : RcCtx} (hcons : rf.ctx.consumeVar x n = .ok ctx1)
    (hbor_f : v.borrowed = false)
    (hsh_guard : ∀ p ∈ rf.ctx.sharedPreds, ∀ vb vt,
      rf.ctx.get? p.1 = some vb → rf.ctx.get? p.2 = some vt →
      (!vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 || p.2 == x || vt.excl) = true)
    (hnodup' : (σ'.objs.map LcnfObj.addr).Nodup)
    (hcold : DecColdRel bv (σ.objs.set idx (σ.objs[idx].withRc 1#32)) σ'.objs)
    (hperm_ex : ∀ s ≠ x, (localHandlesExcept rf.ctx rf.envH s).Perm
      (localHandlesExcept ctx1 rf.envH s ++ consumeVarHandles rf x n))
    (hclean1 : CleanVars ctx1)
    (hkeep_fh : ∀ a, 0 < (frameHandles { rf with ctx := ctx1 }).count a →
      ∃ q' ∈ σ'.objs, q'.addr = a) :
    SharedPredInv { rf with ctx := ctx1 } σ'.objs := by
  intro p hp vb1 vs1 hgb1 hgs1 _ hsno hspers
  let rf' : RcFrame := { rf with ctx := ctx1 }
  have hnodup := hinv.2.1
  have hnodup_objs := hinv.1.2
  have hrel_sub := dec_cold_hrel_sub hcold
  have horig_of_keep := dec_cold_horig_of_keep hidx haddr hcold
  have hpx : p.2 ≠ x := consumeVar_cold_sharedPreds_ne hget hno hpers hn hown_eq hbor_f hcons p hp
  obtain ⟨hp0, vb0, vs0, bvs, hgb0, hgs0, hvb0_live, hvs0_no, hvs0_ps, hvs0_ty, henvs0, hevs⟩ :=
    dec_sp_target_info hinv hsth hsbp hcons hp hgs1 hsno hspers
  have henvs : rf'.envH p.2 = some (vs1.ty, .i64 bvs) := hvs0_ty ▸ henvs0
  have hsp_orig := hinv.2.2.2.2 p hp0 vb0 vs0 hgb0 hgs0 hvb0_live hvs0_no hvs0_ps
  have hvs_guard := hsh_guard p hp0 vb0 vs0 hgb0 hgs0
  rw [hvb0_live, Bool.not_true, hvs0_no, hvs0_ps, beq_false_of_ne hpx,
    Bool.false_or, Bool.false_or, Bool.false_or, Bool.or_false] at hvs_guard
  have hvs_excl : 0 < vs1.owned →
      0 < vs0.owned ∧ vs0.owned = 1 ∧ vs1.owned = 1 ∧
      (∃ o_ex ∈ σ.objs, o_ex.addr = bvs ∧ o_ex.rc = 1#32) := fun hspos => by
    obtain ⟨w0, hw0, _, _, _, _, hle_w, _, _⟩ :=
      consumeVar_get?_live_back hnodup hclean hcons p.2 hgs1 (rcVar_isLive_of_pos hspos)
    rw [hgs0] at hw0; cases hw0
    have hvs0_pos : 0 < vs0.owned := Nat.lt_of_lt_of_le hspos hle_w
    have hexcl_vs0 : vs0.excl = true := by
      rw [beq_false_of_ne (Nat.ne_of_gt hvs0_pos), Bool.false_or] at hvs_guard
      exact hvs_guard
    have hvs0_ns := not_isScalar_of_noRc_false hclean (RcCtx.get?_mem hgs0).1 hvs0_no
    obtain ⟨_, _, _, hhu_s, _, hnon_s⟩ := hinv.2.2.2.1 vs0 (RcCtx.get?_mem hgs0).1
      (rcVar_isLive_of_pos hvs0_pos)
    obtain ⟨bvs_u, hwu_s, _, _, hex_s, _⟩ := hnon_s hvs0_ns
    obtain ⟨_, _, hvs0_own1, hxs_o⟩ := hex_s hexcl_vs0
    have hb_eq : bvs_u = bvs :=
      word_i64_inj (congrArg Prod.snd (Option.some.inj
        ((hwu_s ▸ ((RcCtx.get?_mem hgs0).2 ▸ hhu_s)).symm.trans henvs0)))
    obtain ⟨o_ex, ho_ex, ho_exa, ho_exrc⟩ := hxs_o (hb_eq ▸ hevs)
    exact ⟨hvs0_pos, hvs0_own1, Nat.le_antisymm (hvs0_own1 ▸ hle_w) hspos,
      o_ex, ho_ex, ho_exa.trans hb_eq, ho_exrc⟩
  refine ⟨fun htag => ⟨bvs, henvs, hevs, fun hspos => ?_⟩, fun htag hspos => ?_⟩
  · obtain ⟨hvs0_pos, hvs0_own1, hvs1_own1, _⟩ := hvs_excl hspos
    obtain ⟨bvs0, henvs_orig, _, hsp_o⟩ := hsp_orig.1 htag
    obtain ⟨hnp_zero, o_s, ho_s, ho_sa, ho_src⟩ := hsp_o hvs0_pos
    have hb0_eq : bvs0 = bvs :=
      word_i64_inj (congrArg Prod.snd (Option.some.inj (henvs_orig.symm.trans henvs0)))
    rw [hb0_eq, List.count_append, List.count_append] at hnp_zero
    have hmid_np := _root_.LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon.nonPersistRefs_set_same_nz
      σ.objs hidx (bv32_ne_zero_of_toNat_pos (hrc_eq.symm ▸ hn))
      (by decide : (1#32 : BitVec 32) ≠ 0#32) bvs
    have hnp_sub := dec_cold_nonPersistRefs_le hnodup' hrel_sub bvs
    rw [hmid_np] at hnp_sub
    have hnp0 : nonPersistRefs σ.objs bvs = 0 := add_eq_zero_left hnp_zero
    have hex_g0 := add_eq_zero_right hnp_zero
    have hex_ex0 : (localHandlesExcept rf.ctx rf.envH p.2).count bvs = 0 :=
      add_eq_zero_left (add_eq_zero_left hex_g0)
    have hext0 : rf.extH.count bvs = 0 := add_eq_zero_right (add_eq_zero_left hex_g0)
    have hgh0 : rf.ghostH.count bvs = 0 := add_eq_zero_right hex_g0
    have hpex := (hperm_ex p.2 hpx).count_eq bvs
    rw [List.count_append, hex_ex0] at hpex
    have hex1_0 : (localHandlesExcept ctx1 rf.envH p.2).count bvs = 0 :=
      add_eq_zero_left hpex.symm
    have hnp'_0 : nonPersistRefs σ'.objs bvs = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (hnp0 ▸ hnp_sub))
    have hnp_fr0 : nonPersistRefs (freedObjs (σ.objs.set idx (σ.objs[idx].withRc 1#32)) σ'.objs)
        bvs = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (hnp0 ▸ hnp_sub))
    have hnp_le : nonPersistRefs σ'.objs bvs +
        (localHandlesExcept ctx1 rf'.envH p.2 ++ rf'.extH ++ rf'.ghostH).count bvs = 0 := by
      rw [List.count_append, List.count_append]; dsimp only [rf']
      rw [hnp'_0, hex1_0, hext0, hgh0]
    have hvs_mem := (RcCtx.get?_mem hgs1).1
    obtain ⟨o', ho', ho'a⟩ := hkeep_fh bvs
      (frameHandles_count_pos_of_owned (rf := rf') hvs_mem hsno hspers
        (hclean1 vs1 hvs_mem).2.2.2.2 hspos ((RcCtx.get?_mem hgs1).2 ▸ henvs) hevs)
    obtain ⟨ox, hox, hdeq, _, hrc⟩ := horig_of_keep o' ho'
    have hoe := obj_eq_of_addr_nodup hnodup_objs hox ho_s
      (hdeq.1.symm.trans (ho'a.trans (ho_sa.trans hb0_eq).symm))
    subst ox
    rcases hrc with ⟨h0, _⟩ | ⟨_, _, _, hex⟩
    · exact absurd h0 (bv32_ne_zero_of_toNat_pos (ho_src.symm ▸ hvs0_pos))
    · rw [ho_sa, hb0_eq, hnp_fr0, Nat.add_zero] at hex
      exact ⟨hnp_le, o', ho', ho'a, (hex.trans (ho_src.trans hvs0_own1)).trans hvs1_own1.symm⟩
  · exfalso
    obtain ⟨hvs0_pos, hvs0_own1, _, o_ex, ho_ex, ho_exa, ho_exrc⟩ := hvs_excl hspos
    obtain ⟨bvs', henvs', _, o_s, ho_s, ho_sa, horc⟩ := hsp_orig.2 htag hvs0_pos
    have hbe2 : bvs' = bvs :=
      word_i64_inj (congrArg Prod.snd (Option.some.inj (henvs'.symm.trans henvs0)))
    have hoe := obj_eq_of_addr_nodup hnodup_objs ho_ex ho_s
      (ho_exa.trans (ho_sa.trans hbe2).symm)
    rw [← hoe, ho_exrc] at horc
    rcases horc with h0 | hlt
    · cases h0
    · rw [hvs0_own1] at hlt; exact absurd hlt (by decide)

private theorem dec_cold_hpcb {rt : BitVec 64} {rf : RcFrame} {σ σ' : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    {x n idx : Nat} (hn : 0 < n) {bv : BitVec 64}
    (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    (hrc_eq : σ.objs[idx].rc.toNat = n) {ctx1 : RcCtx}
    (hcons : rf.ctx.consumeVar x n = .ok ctx1)
    (hclean1 : CleanVars ctx1) (hpo1 : ParentsOwned ctx1)
    (hvars1 : ∀ u ∈ ctx1.vars, VarInv u { rf with ctx := ctx1 } σ.objs)
    (hcold : DecColdRel bv (σ.objs.set idx (σ.objs[idx].withRc 1#32)) σ'.objs)
    (hkeep_fh : ∀ a, 0 < (frameHandles { rf with ctx := ctx1 }).count a →
      ∃ q' ∈ σ'.objs, q'.addr = a)
    (hkeep_u : ∀ u ∈ ctx1.vars, u.isLive = true → ¬u.ty.isScalar = true →
      ∀ bvu, ({ rf with ctx := ctx1 } : RcFrame).envH u.id = some (u.ty, .i64 bvu) →
        bvu &&& 1#64 = 0#64 → ∃ q' ∈ σ'.objs, q'.addr = bvu) :
    ParentChildBacked { rf with ctx := ctx1 } σ'.objs := by
  have hwf_all := hinv.1.1.2.1
  have hnodup_objs := hinv.1.2
  have hrel_sub := dec_cold_hrel_sub hcold
  have hm_orig := dec_cold_hm_orig hn hidx hrc_eq
  have horig_m := dec_cold_horig_m hn hidx hrc_eq
  have horig_of_keep := dec_cold_horig_of_keep hidx haddr hcold
  have hpcb0 := parentChildBacked_consumeVar hinv.2.1 hclean hcons hpcb
  intro u hu hul huno hupers hubor q hpar bvu henvu hevu
  rcases hpcb0 u hu hul huno hupers hubor q hpar bvu henvu hevu with hext | hch
  · exact Or.inl (dec_cold_backed hnodup_objs hcold.2.2.2.1 hrel_sub hm_orig horig_m
      hcold.2.2.2.2.2.2.2.1
      (fun r hr _ => hkeep_fh r (frameHandles_count_pos_of_ext hr)) hext).1
  · obtain ⟨wp, o_q, hwp, hqa, ho_q, o_mid, ho_mid, hreach_mid, hcf⟩ := hch
    obtain ⟨pvc, hpvc_m, hpvc_id, hpvc1, _, hpvc3, _⟩ := hpo1 u hu q hpar
    obtain ⟨_, wpc, _, hhpc, _, hnon_pc⟩ := hvars1 pvc hpvc_m (rcVar_isLive_of_pos hpvc3)
    have hns_pc := not_isScalar_of_noRc_false hclean1 hpvc_m hpvc1
    obtain ⟨bpc, hwpc, _⟩ := hnon_pc hns_pc
    have hbp_eq : bpc = o_q.addr := by
      have h1 := Option.some.inj ((hpvc_id ▸ hhpc).symm.trans hwp)
      have h2 := congrArg Prod.snd h1
      rw [hwpc] at h2
      rw [← h2] at hqa
      exact Option.some.inj hqa
    obtain ⟨o_q', ho_q', hq'a⟩ : ∃ o_q' ∈ σ'.objs, o_q'.addr = o_q.addr := by
      rw [← hbp_eq]
      exact hkeep_u pvc hpvc_m (rcVar_isLive_of_pos hpvc3) hns_pc bpc
        (hwpc ▸ hhpc) (hbp_eq ▸ bv64_and1_zero_of_mod8_val (hwf_all o_q ho_q).2.1)
    obtain ⟨hreach', o_mid', ho_mid', hm'a⟩ :=
      dec_cold_nonPersistReach hnodup_objs hcold.2.2.2.1 hrel_sub hm_orig ⟨o_q', ho_q', hq'a⟩
        hreach_mid
    obtain ⟨om0, hom0, hdeq_m, _⟩ := horig_of_keep o_mid' ho_mid'
    have hoe := obj_eq_of_addr_nodup hnodup_objs hom0 ho_mid (hdeq_m.1.symm.trans hm'a)
    have hcf' : bvu ∈ o_mid'.childFields := by rw [objDataEq_childFields hdeq_m, hoe]; exact hcf
    exact Or.inr ⟨wp, o_q', hwp, hqa.trans (congrArg some hq'a.symm), ho_q', o_mid', ho_mid',
      hq'a ▸ hm'a ▸ hreach', hcf'⟩

private theorem dec_cold_hepres {rt : BitVec 64} {rf rf0 : RcFrame} {σ σ0 σ' : HState}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx) (hepres : EntryPres rf0 σ0 rf σ)
    {x n idx : Nat} (hn : 0 < n) {bv : BitVec 64}
    (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    (hrc_eq : σ.objs[idx].rc.toNat = n) {ctx1 : RcCtx}
    (hcons : rf.ctx.consumeVar x n = .ok ctx1)
    (hnd1 : (ctx1.vars.map RcVar.id).Nodup)
    (hpm : σ'.st.PreservesMeta σ.st) (hscr : σ'.scr = σ.scr) (hlim : σ'.scrLimbs = σ.scrLimbs)
    (hnodup' : (σ'.objs.map LcnfObj.addr).Nodup)
    (hcold : DecColdRel bv (σ.objs.set idx (σ.objs[idx].withRc 1#32)) σ'.objs)
    (hkeep_fh : ∀ a, 0 < (frameHandles { rf with ctx := ctx1 }).count a →
      ∃ q' ∈ σ'.objs, q'.addr = a) :
    EntryPres rf0 σ0 { rf with ctx := ctx1 } σ' := by
  have ⟨hhs0, hiso0, hext0, hgh0, hgc0⟩ := hepres
  have hnodup := hinv.2.1
  have hnodup_objs := hinv.1.2
  have hrel_sub := dec_cold_hrel_sub hcold
  have hm_orig := dec_cold_hm_orig hn hidx hrc_eq
  have horig_m := dec_cold_horig_m hn hidx hrc_eq
  have horig_of_keep := dec_cold_horig_of_keep hidx haddr hcold
  have hext_fh : ∀ r ∈ rf0.extH ++ rf0.ghostH,
      0 < (frameHandles { rf with ctx := ctx1 }).count r := fun r hr => by
    apply frameHandles_count_pos_of_ext
    rcases List.mem_append.mp hr with hr1 | hr2
    · exact List.mem_append_left _ (hext0.symm ▸ hr1)
    · exact List.mem_append_right _ (hgh0 r hr2)
  have hext_keep : ∀ r ∈ rf0.extH ++ rf0.ghostH,
      (∃ o ∈ σ.objs, o.addr = r ∧ o.rc ≠ 0#32) → ∃ r' ∈ σ'.objs, r'.addr = r :=
    fun r hr _ => hkeep_fh r (hext_fh r hr)
  have hhs_step : HeapStepRel (rf0.extH ++ rf0.ghostH) σ σ' := by
    refine ⟨hpm.toCallMeta, hscr, hlim, fun q hq _ hbk => ?_, fun a ha =>
      (dec_cold_backed hnodup_objs hcold.2.2.2.1 hrel_sub hm_orig horig_m
        hcold.2.2.2.2.2.2.2.1 hext_keep ha).1⟩
    obtain ⟨_, q', hq', hq'a⟩ :=
      dec_cold_backed hnodup_objs hcold.2.2.2.1 hrel_sub hm_orig horig_m
        hcold.2.2.2.2.2.2.2.1 hext_keep hbk
    obtain ⟨q0, hq0, hdeq, _, hrc⟩ := horig_of_keep q' hq'
    have hoe := obj_eq_of_addr_nodup hnodup_objs hq0 hq (hdeq.1.symm.trans hq'a)
    subst hoe
    refine ⟨q', hq', hdeq, fun h0 => ?_, fun hp => ?_⟩
    · rcases hrc with ⟨_, h2⟩ | ⟨hp0, _, _⟩
      · exact h2
      · exact absurd h0 (bv32_ne_zero_of_toInt_pos hp0)
    · rcases hrc with ⟨h0, _⟩ | ⟨_, hp2, _⟩
      · exact absurd h0 (bv32_ne_zero_of_toInt_pos hp)
      · exact hp2
  refine ⟨heapStepRel_trans hhs0 hhs_step, fun a ha hiso_a0 => ?_, hext0, hgh0, hgc0⟩
  obtain ⟨⟨hiso_live, hiso_np, o_a, ho_a, _, ho_aa, ho_arc1⟩, ha_rc1⟩ := hiso0 a ha hiso_a0
  obtain ⟨oa', hoa', hoa'a⟩ := hkeep_fh a (hext_fh a ha)
  obtain ⟨oa0, hoa0, hdeq_a, _, hrc_a⟩ := horig_of_keep oa' hoa'
  have hoe := obj_eq_of_addr_nodup hnodup_objs hoa0 ho_a
    (hdeq_a.1.symm.trans (hoa'a.trans ho_aa.symm))
  subst hoe
  have hmid_np := _root_.LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon.nonPersistRefs_set_same_nz
    σ.objs hidx (bv32_ne_zero_of_toNat_pos (hrc_eq.symm ▸ hn))
    (by decide : (1#32 : BitVec 32) ≠ 0#32) oa0.addr
  have hnp_le := dec_cold_nonPersistRefs_le hnodup' hrel_sub oa0.addr
  rw [hmid_np, ho_aa, hiso_np] at hnp_le
  have hnp_fr0 : nonPersistRefs (freedObjs (σ.objs.set idx (σ.objs[idx].withRc 1#32)) σ'.objs)
      oa0.addr = 0 := by
    rw [ho_aa]; exact Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) hnp_le)
  have hnp_a' : nonPersistRefs σ'.objs a = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) hnp_le)
  have hoa'_rc1 : oa'.rc = 1#32 := by
    rcases hrc_a with ⟨h0, _⟩ | ⟨_, _, _, hex⟩
    · rw [ho_arc1] at h0; cases h0
    · rw [hnp_fr0, Nat.add_zero, ho_arc1] at hex
      exact BitVec.eq_of_toNat_eq hex
  have hlive_a : ∀ u ∈ ctx1.vars, u.isLive = true → !u.ty.isScalar = true →
      ∀ w, rf.envH u.id = some (u.ty, w) → w.toBV64? ≠ some a := by
    intro u hu hul hns w hw
    obtain ⟨w0, hw0, w0_l, _, _, _⟩ :=
      consumeVar_get?_live_back hnodup hclean hcons u.id (rcCtx_get?_of_mem hnd1 hu) hul
    have hw0_ty := (consumeVar_preserves_flags hnodup hcons u.id).symm
    rw [rcCtx_get?_of_mem hnd1 hu, hw0] at hw0_ty
    have hty : w0.ty = u.ty := congrArg (fun t => t.2.2) (Option.some.inj hw0_ty)
    exact hiso_live w0 (RcCtx.get?_mem hw0).1 w0_l (hty ▸ hns) w
      ((RcCtx.get?_mem hw0).2 ▸ hty ▸ hw)
  refine ⟨⟨hlive_a, hnp_a', oa', hoa', hdeq_a.2.1, hoa'a, hoa'_rc1⟩, fun q0 hq0 hqa0 => ?_⟩
  obtain ⟨q, hq, hdeq_q, _⟩ := ha_rc1 q0 hq0 hqa0
  have hq_eq := obj_eq_of_addr_nodup hnodup_objs hq ho_a (hdeq_q.1.trans (hqa0.trans ho_aa.symm))
  subst hq_eq
  exact ⟨oa', hoa', objDataEq_trans hdeq_q hdeq_a, hoa'_rc1⟩

private theorem dec_cold_hres {σ σ' : HState} {bv : BitVec 64} {idx rem wr rcr : Nat}
    (hres : ResStateInv σ rem wr rcr) (hbd_all : ∀ o ∈ σ.objs, o.rc.toNat < 2 ^ 31 - 1)
    (hidx : idx < σ.objs.length) (haddr : σ.objs[idx].addr = bv)
    (hpm : σ'.st.PreservesMeta σ.st) (hrem : σ'.st.rem = σ.st.rem)
    (hnodup' : (σ'.objs.map LcnfObj.addr).Nodup)
    (hcold : DecColdRel bv (σ.objs.set idx (σ.objs[idx].withRc 1#32)) σ'.objs) :
    ResStateInv σ' rem wr rcr := by
  have horig := dec_cold_horig_of_keep hidx haddr hcold
  have hm : maxObjRc σ'.objs ≤ maxObjRc σ.objs := by
    apply maxObjRc_le_of_all
    intro o' ho'
    obtain ⟨o, ho, _, _, hrc⟩ := horig o' ho'
    have hle_m := le_maxObjRc_of_mem ho
    rcases hrc with ⟨_, h2⟩ | ⟨_, hp2, hle, _⟩
    · rw [h2]; exact Nat.zero_le _
    · exact Nat.le_trans
        (bv32_toNat_le_of_toInt_le (Int.le_of_lt hp2) (Nat.lt_trans (hbd_all o ho) (by decide)) hle)
        hle_m
  have hmax_le : Nat.max 1 (maxObjRc σ'.objs) ≤ Nat.max 1 (maxObjRc σ.objs) :=
    Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hm (Nat.le_max_right _ _)⟩
  have hwc : σ'.st.workCap = σ.st.workCap := congrArg BitVec.toNat hpm.2.2.2.2.2.1.symm
  exact ⟨hrem ▸ hres.1,
    hwc ▸ Nat.le_trans (Nat.add_le_add_right (dec_cold_len_le hidx hnodup' hcold) wr) hres.2.1,
    Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_right hmax_le rcr)) hres.2.2⟩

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
      σ'.st.PreservesMeta σ.st → σ'.st.rem = σ.st.rem →
      σ'.scr = σ.scr → σ'.scrLimbs = σ.scrLimbs →
      (σ'.objs.map LcnfObj.addr).Nodup →
      DecColdRel bv (σ.objs.set idx (σ.objs[idx].withRc 1#32)) σ'.objs → K σ') :
    HDecN bv ty chk n K σ := by
  rw [← Nat.sub_add_cancel hn_pos]
  refine HDecN_split_last (n - 1) σ ?_
  have hsubLt : n - 1 < σ.objs[idx].rc.toNat := hrc_eq.symm ▸ Nat.sub_lt hn_pos Nat.one_pos
  refine HDecN_nonCold_run hne hev (n - 1) σ hnodup hidx haddr hwf hbd hsubLt ?_
  have hrc1 : σ.objs[idx].rc - BitVec.ofNat 32 (n - 1) = 1#32 := by
    apply BitVec.eq_of_toNat_eq
    have hlt32 : n - 1 < 2 ^ 32 := Nat.lt_trans hsubLt σ.objs[idx].rc.isLt
    have hle1 : BitVec.ofNat 32 (n - 1) ≤ σ.objs[idx].rc := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]
      exact Nat.le_of_lt hsubLt
    rw [BitVec.toNat_sub_of_le hle1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, hrc_eq]
    exact Nat.sub_sub_self hn_pos
  rw [hrc1]
  let σ_mid : HState := { σ with objs := σ.objs.set idx (σ.objs[idx].withRc 1#32) }
  change HDec1Pre bv ty chk σ_mid ∧ ∀ σ', HDec1Rel bv ty σ_mid σ' → K σ'
  have hidx_m : idx < σ_mid.objs.length := (List.length_set ..).symm ▸ hidx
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
  have hcl_m : lcnfHeapClosed σ_mid.objs :=
    _root_.LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon.lcnfHeapClosed_set_withRc hcl hidx 1#32
  have hnp_m : ∀ a, nonPersistRefs σ_mid.objs a = nonPersistRefs σ.objs a := fun a =>
    _root_.LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon.nonPersistRefs_set_same_nz
      σ.objs hidx (bv32_ne_zero_of_toNat_pos (hrc_eq.symm ▸ hn_pos)) (by decide) a
  have hrcs_m : RcSound bv σ_mid.objs := by
    refine ⟨fun p hp hp0 f hf hevf => ?_, fun y hy hypos => ?_⟩
    · rw [list_mem_set_iff hidx] at hp
      rcases hp with rfl | ⟨j, hj, _, rfl⟩
      · cases hp0
      · obtain ⟨q, hq, hqa, hq0⟩ := hsound.1 _ (List.getElem_mem hj) hp0 f hf hevf
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
        have hki : k ≠ idx := fun h =>
          bv32_ne_zero_of_toNat_pos (hrc_eq.symm ▸ hn_pos) (h ▸ hq0)
        exact ⟨_, (list_mem_set_iff hidx).mpr (Or.inr ⟨k, hk, hki, rfl⟩), hqa, hq0⟩
    · rw [list_mem_set_iff hidx] at hy
      rcases hy with rfl | ⟨j, hj, hji, rfl⟩
      · change nonPersistRefs σ_mid.objs σ.objs[idx].addr +
          (if σ.objs[idx].addr = bv then 1 else 0) ≤ (1#32 : BitVec 32).toNat
        rw [hnp_m, haddr, hnpre0, ite_eq_left rfl]; exact Nat.le_refl 1
      · have hjne : σ.objs[j].addr ≠ bv := fun h =>
          hji (nodup_map_getElem_inj hnodup hj hidx (h.trans haddr.symm))
        have hs := hsound.2 _ (List.getElem_mem hj) hypos
        rw [hnp_m, ite_eq_right hjne, Nat.add_zero]
        exact Nat.le_trans (Nat.le_add_right _ _) hs
  have hnf : (!ty.needsRc) = false := by rw [hne]; rfl
  have hget_m : σ_mid.objs[idx]'hidx_m = σ.objs[idx].withRc 1#32 := List.getElem_set_self hidx_m
  have hmid_a : σ_mid.objs[idx].addr = bv := by rw [hget_m]; exact haddr
  refine ⟨?_, fun σ' hrel => ?_⟩
  · unfold HDec1Pre
    rw [ite_eq_right (by rw [hnf]; decide), ite_eq_right (fun h => h hev)]
    exact ⟨σ_mid.objs[idx], List.getElem_mem hidx_m, hmid_a,
      by rw [hget_m]; exact hwf_idx',
      fun _ => ⟨(List.length_set ..).symm ▸ hcap, hwf_m, hcl_m, hrcs_m⟩⟩
  · unfold HDec1Rel at hrel
    rw [ite_eq_right (by rw [hnf]; decide), ite_eq_right (fun h => h hev)] at hrel
    rcases hrel with ⟨o0, ho0, h0a, h0rc, _⟩ | ⟨j, hj, hja, hgt, _⟩ |
        ⟨hpm, hrem, hscr, hlim, hnd', hcold⟩
    · exfalso
      have hoe := obj_eq_of_addr_nodup hnd_m ho0 (List.getElem_mem hidx_m)
        (h0a.trans hmid_a.symm)
      rw [hoe, hget_m] at h0rc; cases h0rc
    · exfalso
      have hje : j = idx := nodup_map_getElem_inj hnd_m hj hidx_m (hja.trans hmid_a.symm)
      subst hje; rw [hget_m] at hgt
      change (1 : Int) < (1#32 : BitVec 32).toInt at hgt
      exact absurd hgt (by decide)
    · exact hK σ' hpm hrem hscr hlim hnd' hcold

/-! ## 5. Factored Dispatch Helpers & Main Theorem (`dec_step_ctx`) -/

private theorem dec_skip_ctx {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    (hinv : RcInv rt rf σ) {x n : Nat} {chk : Bool} {v : RcVar} {bv : BitVec 64}
    (hget : rf.ctx.get? x = some v) (hlive : v.isLive = true)
    (hchk : v.ty = .tobject → chk = true) (henvh : rf.envH v.id = some (v.ty, .i64 bv))
    {ctx1 : RcCtx} (hcons : rf.ctx.consumeVar x n = .ok ctx1)
    (hs : v.noRc = true ∨ v.persistent = true) :
    ctx1 = rf.ctx ∧ (¬v.ty.needsRc = true ∨
      (bv &&& 1#64 ≠ 0#64 ∧ chk = true ∧ v.ty = .tobject) ∨
      (bv &&& 1#64 = 0#64 ∧ ∃ o ∈ σ.objs, o.addr = bv ∧ o.rc = 0#32)) := by
  have hce : ctx1 = rf.ctx := by
    unfold RcCtx.consumeVar at hcons; rw [hget] at hcons; dsimp only at hcons
    rcases hs with h1 | h2
    · rw [h1, Bool.true_or, ite_eq_left rfl] at hcons; exact (Except.ok.inj hcons).symm
    · rw [h2, Bool.or_true, ite_eq_left rfl] at hcons; exact (Except.ok.inj hcons).symm
  refine ⟨hce, ?_⟩
  by_cases hnr : v.ty.needsRc = true
  · have hnonsc : ¬v.ty.isScalar = true := by rw [lcTy_isScalar_false_of_needsRc hnr]; decide
    obtain ⟨_, _, _, hhu, _, hnon⟩ := hinv.2.2.2.1 v (RcCtx.get?_mem hget).1 hlive
    obtain ⟨bv0, hw0, hno_r, hpers_r, _⟩ := hnon hnonsc
    have heq_bv : bv = bv0 :=
      word_i64_inj (congrArg Prod.snd (Option.some.inj (henvh.symm.trans (hw0 ▸ hhu))))
    have henvh_x : rf.envH x = some (v.ty, .i64 bv) := (RcCtx.get?_mem hget).2 ▸ henvh
    rcases hs with h1 | h2
    · right; left
      have hodd : bv &&& 1#64 ≠ 0#64 := heq_bv ▸ hno_r h1
      have htb := tobject_of_ne_even hinv hget hlive hnr henvh_x hodd
      exact ⟨hodd, hchk htb, htb⟩
    · by_cases hev : bv &&& 1#64 = 0#64
      · right; right
        obtain ⟨oz, hoz, hoza, hozr⟩ := hpers_r h2 (heq_bv ▸ hev)
        exact ⟨hev, oz, hoz, hoza.trans heq_bv.symm, hozr⟩
      · right; left
        have htb := tobject_of_ne_even hinv hget hlive hnr henvh_x hev
        exact ⟨hev, hchk htb, htb⟩
  · exact Or.inl hnr

private theorem dec_classify_safe {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv}
    (hinv : RcInv rt rf σ) (hclean : CleanVars rf.ctx)
    (hsbp : SharedBoolPreds rf.ctx) (hshd : ShadowOk sm rf.ctx ρP rf.envP)
    {x n : Nat} (hn : 0 < n) {v : RcVar} (hget : rf.ctx.get? x = some v)
    (hlive : v.isLive = true) (hno : v.noRc = false) (hpers : v.persistent = false)
    (hnr : v.ty.needsRc = true) {bv : BitVec 64}
    (henvh : rf.envH v.id = some (v.ty, .i64 bv)) (hev : bv &&& 1#64 = 0#64)
    (hv_own_ge : n ≤ v.owned) (hsafe : safeNonColdDec rf.ctx ρP x n) :
    (∃ o ∈ σ.objs, o.addr = bv ∧ o.rc = 0#32) ∨
    (∃ idx : Nat, ∃ _ : idx < σ.objs.length,
      σ.objs[idx].addr = bv ∧ n < σ.objs[idx].rc.toNat) ∨
    (∃ idx : Nat, ∃ _ : idx < σ.objs.length,
      σ.objs[idx].addr = bv ∧ σ.objs[idx].rc.toNat = n ∧
      v.owned = n ∧ v.borrowed = false) := by
  have hnonsc : ¬v.ty.isScalar = true := by rw [lcTy_isScalar_false_of_needsRc hnr]; decide
  obtain ⟨_, wu, hE, hhu, hrep, hnon⟩ := hinv.2.2.2.1 v (RcCtx.get?_mem hget).1 hlive
  obtain ⟨bv0, hw0, _, _, _⟩ := hnon hnonsc
  have heq_bv : bv = bv0 :=
    word_i64_inj (congrArg Prod.snd (Option.some.inj (henvh.symm.trans (hw0 ▸ hhu))))
  have henvh_x : rf.envH x = some (v.ty, .i64 bv) := (RcCtx.get?_mem hget).2 ▸ henvh
  have hvh_v := varHandles_count_of_owned hno hpers
    (hclean v (RcCtx.get?_mem hget).1).2.2.2.2 henvh hev
  have hle_lh := localHandles_count_eq_add hinv.2.1 rf.envH (RcCtx.get?_mem hget).1 bv
  rw [(RcCtx.get?_mem hget).2, hvh_v] at hle_lh
  obtain ⟨o, ho, hoa⟩ := valRep_even_mem (hw0 ▸ hrep) hnonsc (heq_bv ▸ hev)
  obtain ⟨idx0, hidx0, hget_idx0⟩ := obj_mem_idx ho
  have haddr0 : σ.objs[idx0].addr = bv := hget_idx0 ▸ hoa.trans heq_bv.symm
  unfold safeNonColdDec at hsafe; rw [hget] at hsafe
  cases hρx : ρP x with
  | none => rw [hρx] at hsafe; cases hsafe
  | some pv =>
    rw [hρx] at hsafe
    have hrc_bound : σ.objs[idx0].rc ≠ 0#32 →
        nonPersistRefs σ.objs bv + v.owned ≤ σ.objs[idx0].rc.toNat := fun hrc0 => by
      have hs := hinv.2.2.1.2 _ (List.getElem_mem hidx0)
        (rc_toInt_pos_of_ne_zero (hinv.1.1.2.1 _ (List.getElem_mem hidx0)).2.2.1 hrc0)
      rw [frameHandles_count_eq, haddr0, hle_lh] at hs
      exact Nat.le_trans (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) _) hs
    rcases hsafe with h1 | h2 | htag | hnlt_own | ⟨b, hbx, hbtag⟩ | ⟨hbor_f, hnle_own⟩
    · rw [h1] at hno; cases hno
    · rw [h2] at hpers; cases hpers
    · exfalso
      obtain ⟨pv', hE', htag'⟩ := shadow_isTaggedPVal hshd (RcCtx.get?_mem hget).1
        hlive ((RcCtx.get?_mem hget).2 ▸ hρx) htag
      rw [hE] at hE'; cases hE'
      exact absurd (heq_bv ▸ hev) (isTaggedPVal_odd hnonsc htag' (hw0 ▸ hrep))
    · by_cases hrc0 : σ.objs[idx0].rc = 0#32
      · exact Or.inl ⟨σ.objs[idx0], List.getElem_mem hidx0, haddr0, hrc0⟩
      · exact Or.inr (Or.inl ⟨idx0, hidx0, haddr0,
          Nat.lt_of_lt_of_le hnlt_own (Nat.le_trans (Nat.le_add_left _ _) (hrc_bound hrc0))⟩)
    · obtain ⟨vb, hgb, hvb_no⟩ := hsbp (b, x) hbx
      have hvb_live := rcVar_isLive_of_noRc hvb_no
      have hid_b : vb.id = b := (RcCtx.get?_mem hgb).2
      have htag_b : (rf.envP b).bind PVal.tag? = some 1 := by
        rw [← hid_b, ← shadow_tag?_eq hshd (RcCtx.get?_mem hgb).1 hvb_live, hid_b]
        exact hbtag
      obtain ⟨bvs, henvs, _, o_s, ho_s, ho_sa, horc⟩ :=
        (hinv.2.2.2.2 (b, x) hbx vb v hgb hget hvb_live hno hpers).2 htag_b
          (Nat.lt_of_lt_of_le hn hv_own_ge)
      have hb_eq : bvs = bv :=
        word_i64_inj (congrArg Prod.snd (Option.some.inj (henvs.symm.trans henvh_x)))
      rcases horc with hrc0 | hlt
      · exact Or.inl ⟨o_s, ho_s, ho_sa.trans hb_eq, hrc0⟩
      · obtain ⟨idx, hidx, hget_idx⟩ := obj_mem_idx ho_s
        exact Or.inr (Or.inl ⟨idx, hidx, hget_idx ▸ ho_sa.trans hb_eq,
          hget_idx ▸ Nat.lt_of_le_of_lt hv_own_ge hlt⟩)
    · by_cases hrc0 : σ.objs[idx0].rc = 0#32
      · exact Or.inl ⟨σ.objs[idx0], List.getElem_mem hidx0, haddr0, hrc0⟩
      · have hbd := hrc_bound hrc0
        by_cases hnlt : n < σ.objs[idx0].rc.toNat
        · exact Or.inr (Or.inl ⟨idx0, hidx0, haddr0, hnlt⟩)
        · have hle_rc : σ.objs[idx0].rc.toNat ≤ n := Nat.le_of_not_lt hnlt
          have hown_le_rc : v.owned ≤ σ.objs[idx0].rc.toNat :=
            Nat.le_trans (Nat.le_add_left _ _) hbd
          exact Or.inr (Or.inr ⟨idx0, hidx0, haddr0,
            Nat.le_antisymm hle_rc (Nat.le_trans hv_own_ge hown_le_rc),
            Nat.le_antisymm (Nat.le_trans hown_le_rc hle_rc) hv_own_ge, hbor_f⟩)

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
  dsimp only [perceusCodeWf] at hwf
  dsimp only [PRWp] at hpr
  dsimp only [HWp]
  cases hget : rf.ctx.get? x with
  | none => rw [hget] at hwf; cases hwf
  | some v =>
    rw [hget] at hwf; dsimp only at hwf
    have ⟨hw1, hwf_rest⟩ := Bool.and_eq_true_iff.mp hwf
    have ⟨hw2, hsh_guard⟩ := Bool.and_eq_true_iff.mp hw1
    have ⟨hw3, hchk_b⟩ := Bool.and_eq_true_iff.mp hw2
    have ⟨hlive, hw64_b⟩ := Bool.and_eq_true_iff.mp hw3
    have hw64 : v.ty.width = 64 := of_decide_eq_true hw64_b
    have hchk : v.ty = .tobject → chk = true := fun h =>
      of_decide_eq_true hchk_b (by rw [h]; rfl)
    cases hcons : rf.ctx.consumeVar x n with
    | error _ => rw [hcons] at hpr; exact hpr.elim
    | ok ctx1 =>
      rw [hcons] at hwf_rest hpr; dsimp only at hwf_rest hpr
      rcases hpr with ⟨hsafe, hpr_k⟩
      have hnodup := hinv.2.1
      have hnodup_objs := hinv.1.2
      obtain ⟨bv, henvh, htbv⟩ := getTypedBV64?_of_varInv hinv.2.2.2.1
        (RcCtx.get?_mem hget).1 hlive hw64
      have htbv_x : rf.envH.getTypedBV64? x = some (v.ty, bv) := (RcCtx.get?_mem hget).2 ▸ htbv
      have henvh_x : rf.envH x = some (v.ty, .i64 bv) := (RcCtx.get?_mem hget).2 ▸ henvh
      rw [htbv_x]
      by_cases hn0 : n = 0
      · subst hn0
        have hce : ctx1 = rf.ctx := by
          unfold RcCtx.consumeVar at hcons; rw [hget] at hcons; dsimp only at hcons
          cases h : (v.noRc || v.persistent)
          · rw [h, ite_eq_right (by decide), ite_eq_left (by decide)] at hcons
            exact (Except.ok.inj hcons).symm
          · rw [h, ite_eq_left rfl] at hcons; exact (Except.ok.inj hcons).symm
        subst hce
        exact hk hwf_rest hpr_k hinv hclean hpo hnorc hpcb hsth hhih hepres hsbv hsbp
          hexcl hsm hshd hres ⟨rfl, rfl, rfl, hcons⟩
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      by_cases hskip_v : v.noRc = true ∨ v.persistent = true
      · obtain ⟨hce, hcond⟩ := dec_skip_ctx hinv hget hlive hchk henvh hcons hskip_v
        subst hce
        exact HDecN_skip hnodup_objs hinv.1.1.2.1 hcond n
          (hk hwf_rest hpr_k hinv hclean hpo hnorc hpcb hsth hhih hepres hsbv hsbp
            hexcl hsm hshd hres ⟨rfl, rfl, rfl, hcons⟩)
      have hno : v.noRc = false := Bool.eq_false_iff.mpr fun h => hskip_v (Or.inl h)
      have hpers : v.persistent = false := Bool.eq_false_iff.mpr fun h => hskip_v (Or.inr h)
      by_cases hnr : v.ty.needsRc = true
      · have hnorc1 := noRcCorrect_consumeVar hnodup hnorc hcons
        have hsth1 := sharedTargetsHeap_consumeVar hnodup hsth hcons
        have hsbp1 := sharedBoolPreds_consumeVar hnodup hsbp hcons
        have hsbv1 := sharedBoolPreds_vars hsbp1
        have hexcl1 := exclCtorHeap_consumeVar hnodup hclean hcons hexcl
        have hshd1 := shadowOk_consumeVar hnodup hclean hcons hshd
        obtain ⟨hperm_lh, hperm_ex, hheap1, hnd1, hsound1, hvars1, hclean1, hpo1, hown_x⟩ :=
          rcInv_consumeVar_no_sp hinv hclean hpo hcons
        have hsame_heap : (bv &&& 1#64 = 0#64 → ∃ o ∈ σ.objs, o.addr = bv ∧ o.rc = 0#32) →
            HDecN bv v.ty chk n
              (HWp Δh rt retTy J { rf with ctx := ctx1 }.envH Qh Xh k) σ := fun hzero => by
          have hsp1 := dec_sharedPredInv_same_heap hinv hclean hsth hsbp hn_pos hget hno hpers
            henvh_x hzero hcons hclean1 hnd1 hperm_lh hperm_ex
          have hcond : (bv &&& 1#64 ≠ 0#64 ∧ chk = true ∧ v.ty = .tobject) ∨
              (bv &&& 1#64 = 0#64 ∧ ∃ o ∈ σ.objs, o.addr = bv ∧ o.rc = 0#32) := by
            by_cases hev : bv &&& 1#64 = 0#64
            · exact Or.inr ⟨hev, hzero hev⟩
            · have htb := tobject_of_ne_even hinv hget hlive hnr henvh_x hev
              exact Or.inl ⟨hev, hchk htb, htb⟩
          exact HDecN_skip hnodup_objs hinv.1.1.2.1 (Or.inr hcond) n
            (hk hwf_rest hpr_k ⟨hheap1, hnd1, hsound1, hvars1, hsp1⟩ hclean1 hpo1 hnorc1
              (parentChildBacked_consumeVar hnodup hclean hcons hpcb) hsth1 hhih
              (entryPres_consumeVar hnodup hclean hcons hepres)
              hsbv1 hsbp1 hexcl1 hsm hshd1 hres ⟨rfl, rfl, rfl, hcons⟩)
        by_cases hev : bv &&& 1#64 = 0#64
        · have hv_own_ge := consumeVar_owned_ge hget hno hpers hn_pos hcons
          have hsh_dec : n < v.owned ∨ ∀ p ∈ rf.ctx.sharedPreds, ∀ vb vt,
              rf.ctx.get? p.1 = some vb → rf.ctx.get? p.2 = some vt →
              (!vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 ||
                p.2 == x || vt.excl) = true := by
            rw [hno, hpers, beq_false_of_ne hn0, Bool.false_or, Bool.false_or, Bool.false_or]
              at hsh_guard
            rcases Bool.or_eq_true_iff.mp hsh_guard with hlt | hall
            · exact Or.inl (of_decide_eq_true hlt)
            · refine Or.inr fun p hp vb vt hgp1 hgp2 => ?_
              have h1 := List.all_eq_true.mp hall p hp
              rw [hgp1, hgp2] at h1; exact h1
          rcases dec_classify_safe hinv hclean hsbp hshd hn_pos hget hlive hno hpers hnr henvh hev
              hv_own_ge hsafe with
              ⟨o, ho, hoa, hrc0⟩ | ⟨idx, hidx, haddr, hnlt⟩ |
              ⟨idx, hidx, haddr, hrc_eq, hown_eq, hbor_f⟩
          · exact hsame_heap (fun _ => ⟨o, ho, hoa, hrc0⟩)
          · have hbd_idx := hinv.1.1.2.2.2.2 _ (List.getElem_mem hidx)
            have hrc_pos := obj_rc_pos_of_ne_zero_nat
              (hinv.1.1.2.1 _ (List.getElem_mem hidx)) (Nat.lt_trans hn_pos hnlt)
            obtain ⟨_, hrc'_nat, hrc'_lt, hrc'_pos, hrc_nz, hrc'_nz⟩ :=
              dec_rc'_facts hn_pos hnlt hbd_idx
            obtain ⟨hheap', hmap, hnpre⟩ := heapClean_set_withRc hinv.1 hidx
              (Int.le_of_lt hrc'_pos) hrc'_lt
              ⟨fun h => absurd h hrc_nz, fun h => absurd h hrc'_nz⟩ (fun _ => hrc'_pos)
            have hcnt_f := consumeVar_frameHandles_count hn_pos hget hno hpers henvh_x hev hperm_lh
            have hsound' := dec_noncold_hsound hinv hidx haddr hrc_pos hrc'_nat hrc'_pos
              hmap hnpre hcnt_f
            have hvars' := dec_noncold_hvars hinv hclean hn_pos hget hno hpers henvh_x hev hidx
              haddr hcons hclean1 hnd1 hpo1 hvars1 hheap'.1.2.1 hmap
            have hsp' := dec_sharedPredInv hinv hclean hsth hsbp hn_pos hget hno hpers henvh_x hev
              hidx haddr hnlt hcons hsh_dec hclean1 hnd1 hperm_ex hown_x hnpre hcnt_f hmap
            have hhih' : HandlesInHeap (rf.extH ++ rf.ghostH) _ := fun a ha => by
              obtain ⟨q, hq, hqa⟩ := hhih a ha
              obtain ⟨q', hq', hdeq, _⟩ := hmap q hq (hinv.1.1.2.1 q hq)
              exact ⟨q', hq', hdeq.1.trans hqa⟩
            refine HDecN_nonCold_run hnr hev n σ hnodup_objs hidx haddr hinv.1.1.2.1 hbd_idx hnlt ?_
            exact hk (rf' := { rf with ctx := ctx1 }) hwf_rest hpr_k
              ⟨hheap', hnd1, hsound', hvars', hsp'⟩ hclean1 hpo1 hnorc1
              (dec_noncold_hpcb hinv hclean hpcb hidx hcons hmap) hsth1 hhih'
              (dec_noncold_hepres hinv hclean hepres hn_pos hget hno hpers henvh_x hidx haddr
                hrc_nz hrc'_nz hcons hmap)
              hsbv1 hsbp1 hexcl1 hsm hshd1 (dec_noncold_hres hres hidx hrc'_nat)
              ⟨rfl, rfl, rfl, hcons⟩
          · have hsh_cold : ∀ p ∈ rf.ctx.sharedPreds, ∀ vb vt,
                rf.ctx.get? p.1 = some vb → rf.ctx.get? p.2 = some vt →
                (!vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 ||
                  p.2 == x || vt.excl) = true :=
              hsh_dec.elim (fun hlt => absurd (hown_eq ▸ hlt) (Nat.lt_irrefl _)) id
            have hnpre0 : nonPersistRefs σ.objs bv = 0 := by
              have hvh_v : (varHandles rf.envH v).count bv = n :=
                (varHandles_count_of_owned hno hpers (hclean v (RcCtx.get?_mem hget).1).2.2.2.2
                  henvh hev).trans hown_eq
              have hle_lh := localHandles_count_eq_add hnodup rf.envH (RcCtx.get?_mem hget).1 bv
              rw [(RcCtx.get?_mem hget).2, hvh_v] at hle_lh
              have hs := hinv.2.2.1.2 _ (List.getElem_mem hidx)
                (obj_rc_pos_of_ne_zero_nat (hinv.1.1.2.1 _ (List.getElem_mem hidx))
                  (hrc_eq.symm ▸ hn_pos))
              rw [frameHandles_count_eq, haddr, hrc_eq, hle_lh, Nat.add_assoc, Nat.add_assoc] at hs
              have h1 := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right n _) _) hs
              exact Nat.eq_zero_of_le_zero
                (Nat.le_of_add_le_add_right (b := n) (by rw [Nat.zero_add]; exact h1))
            have hcnt_f := consumeVar_frameHandles_count hn_pos hget hno hpers henvh_x hev hperm_lh
            refine HDecN_cold_run hnr hev hn_pos hnodup_objs hidx haddr hinv.1.1.2.1
              hinv.1.1.2.2.2.1 hinv.1.1.2.2.1 (hinv.1.1.2.2.2.2 _ (List.getElem_mem hidx))
              hrc_eq hnpre0 hinv.2.2.1 fun σ' hpm hrem hscr hlim hnodup' hcold => ?_
            have hkeep_fh := dec_cold_keep_fh hinv hclean hhih hn_pos hget hno hpers henvh_x hev
              hidx haddr hrc_eq hown_eq hclean1 hvars1 hperm_lh hnodup' hcold
            have hkeep_u := dec_cold_keep_u hinv hn_pos hidx hrc_eq hclean1 hvars1 hcold hkeep_fh
            have hheap' := dec_cold_hheap hinv.1 hidx haddr hpm hscr hlim hnodup' hcold
            have hsound' := dec_cold_hsound hinv hn_pos hidx haddr hrc_eq hnodup' hcold hcnt_f
            have hvars' := dec_cold_hvars hinv hn_pos hidx haddr hrc_eq hclean1 hpo1 hvars1
              hnodup' hcold hcnt_f hkeep_fh hkeep_u
            have hsp' := dec_cold_hsp hinv hclean hsth hsbp hn_pos hget hno hpers hidx haddr
              hrc_eq hown_eq hcons hbor_f hsh_cold hnodup' hcold hperm_ex hclean1 hkeep_fh
            exact hk (rf' := { rf with ctx := ctx1 }) hwf_rest hpr_k
              ⟨hheap', hnd1, hsound', hvars', hsp'⟩ hclean1 hpo1 hnorc1
              (dec_cold_hpcb hinv hclean hpcb hn_pos hidx haddr hrc_eq hcons hclean1 hpo1 hvars1
                hcold hkeep_fh hkeep_u)
              hsth1 (fun a ha => hkeep_fh a (frameHandles_count_pos_of_ext ha))
              (dec_cold_hepres hinv hclean hepres hn_pos hidx haddr hrc_eq hcons hnd1 hpm hscr hlim
                hnodup' hcold hkeep_fh)
              hsbv1 hsbp1 hexcl1 hsm hshd1
              (dec_cold_hres hres hinv.1.1.2.2.2.2 hidx haddr hpm hrem hnodup' hcold)
              ⟨rfl, rfl, rfl, hcons⟩
        · exact hsame_heap (fun h => absurd h hev)
      · exact absurd (hnorc v (RcCtx.get?_mem hget).1 hno) hnr

end DecStep

end LeanQbe.T.LeanLCNF.Sem
