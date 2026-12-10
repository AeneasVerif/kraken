module

public import LeanQbe.T.LeanLCNF.Sem.PerceusLetPrim
public import LeanQbe.T.LeanLCNF.Sem.Closures
import LeanQbe.T.LeanLCNF.Sem.ClosuresPrim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.Logic.ProofKit

/-!
# Perceus `let_` Simulation Dispatcher (`PerceusLet`)

Simulates pure, allocation, projection, `box`, `unbox`, `isShared`, and `.fap` `let_`
expressions using `PerceusLet2`, `PerceusLet3`, and `PerceusLetPrim`, exposing `letVal_step`
and `let_step`.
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
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

public section

/-! ### Step helpers -/

private structure LetStepInv (rt : BitVec 64) (rf0 : RcFrame) (σ0 : HState)
    (Jp : PResJEnv) (Jh : HJEnv) (jpsOk : List JpEntry)
    (jumps : List (Nat × RcCtx)) (sm : List (Nat × Nat × List Bool))
    (ρP : PValEnv) (rf : RcFrame) (σ : HState) (rem wr rcr : Nat) : Prop where
  resInv : PerceusResInv rt rf0 σ0 sm ρP rf σ rem wr rcr
  hjok : JpsOk rt rf0 σ0 Jp Jh jpsOk rf ρP jumps
  hjsc : JpsScopeIn (jpsOk.map JpEntry.info) rf.ctx

private abbrev LetCont (rt : BitVec 64) (rf0 : RcFrame) (σ0 : HState)
    (Jp : PResJEnv) (Jh : HJEnv) (jpsOk : List JpEntry)
    (jumps : List (Nat × RcCtx)) (rf : RcFrame) (ρP : PValEnv)
    (sm : List (Nat × Nat × List Bool))
    (x : Nat) (ty : LcTy) (ctx' : RcCtx) (K : PResPost) (Kh : HPost)
    (nextMask : List (Nat × Nat × List Bool) → List (Nat × Nat × List Bool)) : Prop :=
  ∀ {rf' : RcFrame} {σ' : HState} {sm' : List (Nat × Nat × List Bool)}
    {ρP' : PValEnv} {rem' wr' rcr' : Nat} {jpsOk' : List JpEntry} {pv : PVal} {rw : Word},
    K pv rem' wr' rcr' →
    rf'.ctx = ctx' → rf'.envH = rf.envH.set x ty rw → ρP' = ρP.set x pv →
    sm' = nextMask sm →
    RcInv rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx → NoRcCorrect rf'.ctx →
    ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
    HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
    SharedBoolVars rf'.ctx → SharedBoolPreds rf'.ctx → ExclCtorHeap rf' →
    ShadowSmWf sm' → ShadowOk sm' rf'.ctx ρP' rf'.envP →
    ResStateInv σ' rem' wr' rcr' →
    JpsScopeIn (jpsOk'.map JpEntry.info) rf'.ctx →
    JpsOk rt rf0 σ0 Jp Jh jpsOk' rf' ρP' jumps →
    jpsOk' = jpsOk.map (fun e => { e with mutVars := x :: e.mutVars }) →
    Kh rw σ'

private theorem let_nonPtrFlag_wrap {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x : Nat} {ty : LcTy} (excl : Bool)
    {pv : PVal} {w : Word} {jpsOk : List JpEntry} {Jp : PResJEnv} {Jh : HJEnv}
    {jumps : List (Nat × RcCtx)} {K : PResPost} {rem wr rcr : Nat} {Kh : HPost}
    (inv : LetStepInv rt rf0 σ0 Jp Jh jpsOk jumps sm ρP rf σ rem wr rcr)
    (hfr : binderFreshOwned rf.ctx x = true) (hvr : ValRep ty pv w σ.objs)
    (hodd : ¬ty.isScalar = true → ∃ bv, w = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64)
    (hexcl_pv : excl = true → ∀ c fs sc, pv ≠ PVal.ctor c fs sc)
    (hK : K pv rem wr rcr)
    (hcont : LetCont rt rf0 σ0 Jp Jh jpsOk jumps rf ρP sm x ty
      (rf.ctx.bindOwned x ty excl) K Kh (·.filter (·.1 != x))) :
    Kh w σ := by
  rcases inv with ⟨⟨⟨⟨hrc, hcl, hpo, hno, hpcb, hsth, hhih, hep⟩, hsbp, hex, hsmwf, hsh⟩,
    hres⟩, hjok, hjsc⟩
  have hsteps := bind_nonPtrFlag_step_invs excl hrc hcl hpo hno hpcb hsth hhih hep hsbp hex hsh
    hfr hvr hodd hexcl_pv
  rcases hsteps with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  let ctx' := rf.ctx.bindOwned x ty excl
  let rf' : RcFrame :=
    ⟨ctx', rf.envP.set x pv, rf.envH.set x ty w, rf.extH, rf.ghostH⟩
  have hjsc' : JpsScopeIn ((jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map
      JpEntry.info) ctx' := by
    simp; exact jpsScopeIn_put hrc.2.1 hjsc
  have hjok' := jpsOk_let_step (rf' := rf') (ρP' := ρP.set x pv) hjok
    (ctx_step_props_bindOwned hrc.2.1 hfr ty excl)
    (fun z hz => by simp [rf', PValEnv.set, HValEnv.set, hz]) rfl
  exact hcont (rf' := rf') (ρP' := ρP.set x pv) (pv := pv) (rw := w)
    hK rfl rfl rfl rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    (shadowSmWf_filter_ne hsmwf) h12 hres hjsc' hjok' rfl

private theorem let_nonPtr_wrap {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x : Nat} {ty : LcTy}
    {pv : PVal} {w : Word} {jpsOk : List JpEntry} {Jp : PResJEnv} {Jh : HJEnv}
    {jumps : List (Nat × RcCtx)} {K : PResPost} {rem wr rcr : Nat} {Kh : HPost}
    (inv : LetStepInv rt rf0 σ0 Jp Jh jpsOk jumps sm ρP rf σ rem wr rcr)
    (hfr : binderFreshOwned rf.ctx x = true) (hvr : ValRep ty pv w σ.objs)
    (hodd : ¬ty.isScalar = true → ∃ bv, w = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64)
    (hK : K pv rem wr rcr)
    (hcont : LetCont rt rf0 σ0 Jp Jh jpsOk jumps rf ρP sm x ty
      (rf.ctx.bindOwned x ty) K Kh (·.filter (·.1 != x))) :
    Kh w σ :=
  let_nonPtrFlag_wrap false inv hfr hvr hodd (fun h => by cases h) hK hcont

private theorem onceCell_cont_wrap {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x : Nat} {ty : LcTy}
    {pv : PVal} {p : BitVec 64} {st' : RtC0State} {objs' : List LcnfObj}
    {jpsOk : List JpEntry} {Jp : PResJEnv} {Jh : HJEnv}
    {jumps : List (Nat × RcCtx)} {K : PResPost} {rem wr rcr rem' wr' : Nat} {Kh : HPost}
    (inv : LetStepInv rt rf0 σ0 Jp Jh jpsOk jumps sm ρP rf σ rem wr rcr)
    (hfr : binderFreshOwned rf.ctx x = true)
    (hsteps :
      let rf' : RcFrame :=
        ⟨rf.ctx.bindOwned x ty false true false, rf.envP.set x pv,
          rf.envH.set x ty (Word.i64 p), rf.extH, rf.ghostH⟩
      let σ' : HState := ⟨st', objs', σ.scr, σ.scrLimbs⟩
      RcInv rt rf' σ' ∧ CleanVars rf'.ctx ∧ ParentsOwned rf'.ctx ∧ NoRcCorrect rf'.ctx ∧
        ParentChildBacked rf' σ'.objs ∧ SharedTargetsHeap rf' ∧
        HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs ∧ EntryPres rf0 σ0 rf' σ' ∧
        SharedBoolVars rf'.ctx ∧ SharedBoolPreds rf'.ctx ∧ ExclCtorHeap rf' ∧
        ShadowOk (sm.filter (·.1 != x)) rf'.ctx (ρP.set x pv) rf'.envP ∧
        ResStateInv σ' rem' wr' rcr)
    (hK : K pv rem' wr' rcr)
    (hcont : LetCont rt rf0 σ0 Jp Jh jpsOk jumps rf ρP sm x ty
      (rf.ctx.bindOwned x ty false true false) K Kh (·.filter (·.1 != x))) :
    Kh (Word.i64 p) ⟨st', objs', σ.scr, σ.scrLimbs⟩ := by
  rcases hsteps with ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13⟩
  let rf' : RcFrame :=
    ⟨rf.ctx.bindOwned x ty false true false, rf.envP.set x pv,
      rf.envH.set x ty (Word.i64 p), rf.extH, rf.ghostH⟩
  have hjsc' : JpsScopeIn ((jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map
      JpEntry.info) rf'.ctx := by
    simp only [List.map_map, Function.comp_def, rf']
    exact jpsScopeIn_put inv.resInv.inv.core.rcInv.2.1 inv.hjsc
  have hjok' := jpsOk_let_step (rf' := rf') (ρP' := ρP.set x pv) inv.hjok
    (ctx_step_props_bindOwned inv.resInv.inv.core.rcInv.2.1 hfr ty false true false)
    (fun z hz => by simp [rf', PValEnv.set, HValEnv.set, hz]) rfl
  exact hcont (rf' := rf') (ρP' := ρP.set x pv) (pv := pv) (rw := Word.i64 p)
    hK rfl rfl rfl rfl hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11
    (shadowSmWf_filter_ne inv.resInv.inv.smWf) hc12 hc13 hjsc' hjok' rfl

private theorem scalarProj_core {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x n off y cidx : Nat} {ty : LcTy}
    {vy : RcVar} {fs : List PVal} {pscal : List UInt8}
    {jpsOk : List JpEntry} {Jp : PResJEnv} {Jh : HJEnv}
    {jumps : List (Nat × RcCtx)} {rem wr rcr : Nat} {K : PResPost} {Kh : HPost}
    (inv : LetStepInv rt rf0 σ0 Jp Jh jpsOk jumps sm ρP rf σ rem wr rcr)
    (hsv : scalarSlotReady sm y n off ty.toTTy.bytes = true)
    (hgety : rf.ctx.get? y = some vy) (hns_y : vy.ty.isScalar = false)
    (hlive_y : vy.isLive = true) (hsc : ty.isScalar = true)
    (hfr : binderFreshOwned rf.ctx x = true)
    (hrho : ρP y = some (.ctor cidx fs pscal))
    (hfl : fs.length ≤ n)
    (hbb : 8 * (n - fs.length) + off + ty.toTTy.bytes ≤ pscal.length)
    (hK : K (.bits ty.width (PVal.readBitsLE ty.width pscal (8 * (n - fs.length) + off)))
      rem wr rcr)
    (hcont : LetCont rt rf0 σ0 Jp Jh jpsOk jumps rf ρP sm x ty
      (rf.ctx.bindOwned x ty) K Kh (·.filter (·.1 != x))) :
    ∃ bv_y o_y, rf.envH.getBV64? y = some bv_y ∧ o_y ∈ σ.objs ∧ o_y.addr = bv_y ∧ o_y.Wf ∧
      o_y.tag ≤ 244 ∧ o_y.fields.length ≤ n ∧
      8 * (n - o_y.fields.length) + off + ty.toTTy.bytes ≤ o_y.scalarData.length ∧
      Kh ⟨ty.toTTy, readBitsLE ty.width o_y.scalarData
        (8 * (n - o_y.fields.length) + off)⟩ σ := by
  obtain ⟨hscal, henv_y, hlen_eq, hbytes⟩ :=
    shadowOk_ctor_bytes inv.resInv.inv.shadow hgety hlive_y hsv hrho hfl hbb
  obtain ⟨_, w_y, hev_py, hev_hy, hvr_y, _⟩ :=
    inv.resInv.inv.core.rcInv.2.2.2.1 vy (RcCtx.get?_mem hgety).1 hlive_y
  rw [(RcCtx.get?_mem hgety).2] at hev_py hev_hy
  rw [henv_y] at hev_py; cases hev_py
  unfold ValRep at hvr_y
  simp only [hns_y, Bool.false_eq_true, ↓reduceIte] at hvr_y
  rcases hvr_y with ⟨bv_y, rfl, hobj_y, _⟩
  unfold ObjRep at hobj_y
  rcases hobj_y with
    ⟨rfl, rfl, _, _⟩ | ⟨_, o_y, ho_y, ha_y, _, _, hle244, hsc_eq, hfrep⟩
  · rw [← hlen_eq, List.length_nil] at hbb
    have : 0 < ty.toTTy.bytes := by cases ty <;> simp [LcTy.toTTy, Ty.bytes, LcTy.width]
    omega
  · have hfl_eq : o_y.fields.length = fs.length := (objFieldsRep_length hfrep).symm
    have hi_o : o_y.fields.length ≤ n := by rw [hfl_eq]; exact hfl
    have hb_o : 8 * (n - o_y.fields.length) + off + ty.toTTy.bytes ≤ o_y.scalarData.length := by
      rw [hfl_eq, hsc_eq, hlen_eq]; exact hbb
    have hr_eq : PVal.readBitsLE ty.width pscal (8 * (n - fs.length) + off) =
        readBitsLE ty.width o_y.scalarData (8 * (n - o_y.fields.length) + off) := by
      rw [readBitsLE_p_eq, hfl_eq, hsc_eq]
      exact readBitsLE_congr fun d hd =>
        hbytes d (by simpa [LcTy.toTTy, Ty.bytes, Ty.size] using hd)
    have hvr_res : ValRep ty
        (.bits ty.width (PVal.readBitsLE ty.width pscal (8 * (n - fs.length) + off)))
        ⟨ty.toTTy, readBitsLE ty.width o_y.scalarData (8 * (n - o_y.fields.length) + off)⟩
        σ.objs := by
      simp only [ValRep, hsc, ↓reduceIte, ScalarRep, LcTy.toTTy]
      exact Or.inl ⟨PVal.readBitsLE ty.width pscal (8 * (n - fs.length) + off), rfl, by rw [hr_eq]⟩
    refine ⟨bv_y, o_y, getBV64_of_envH hev_hy, ho_y, ha_y,
      inv.resInv.inv.core.rcInv.1.1.2.1 o_y ho_y, hle244, hi_o, hb_o, ?_⟩
    exact let_nonPtr_wrap inv hfr hvr_res (fun h => absurd hsc (by simp [h])) hK hcont

private theorem uproj_step {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x i y : Nat} {ty : LcTy}
    {env : RcModEnv} {Δr : PResEnv} {jpsOk : List JpEntry} {Jp : PResJEnv} {Jh : HJEnv}
    {jumps : List (Nat × RcCtx)} {rem wr rcr : Nat} {K : PResPost} {Xp : PResXPost}
    {Δh : HEnv} {Kh : HPost} {Xh : HXPost} {ctx' : RcCtx}
    (hpvwf : perceusValWf env rf.ctx x ty (.uproj i y) = true)
    (hsv : valScalarWf sm ty (.uproj i y) = true)
    (hcv : checkVal env rf.ctx x ty (.uproj i y) = .ok ctx')
    (hpr : PRValWp env Δr ρP ty (.uproj i y) rem wr rcr K Xp)
    (inv : LetStepInv rt rf0 σ0 Jp Jh jpsOk jumps sm ρP rf σ rem wr rcr)
    (hcont : LetCont rt rf0 σ0 Jp Jh jpsOk jumps rf ρP sm x ty ctx' K Kh (·.filter (·.1 != x))) :
    HVal.wp Δh rt rf.envH ty (.uproj i y) Kh Xh σ := by
  unfold perceusValWf at hpvwf
  simp only [Bool.and_eq_true, beq_iff_eq] at hpvwf
  rcases hpvwf with ⟨hfr, ⟨⟨hsc, hw64⟩, hvy_m⟩⟩
  have hty64 : ty = .uint64 ∨ ty = .usize ∨ ty = .float := by
    revert hsc hw64; cases ty <;> decide
  cases hgety : rf.ctx.get? y with
  | none => simp [hgety] at hvy_m
  | some vy =>
    simp only [hgety, Bool.and_eq_true] at hvy_m
    have hns_y' : vy.ty.isScalar = false := by simpa using hvy_m.1
    obtain ⟨rfl, hlive_y⟩ := checkLive_bind_ok hgety (by unfold checkVal at hcv; exact hcv)
    unfold PRValWp at hpr
    cases hrho : ρP y with
    | none => simp [hrho] at hpr
    | some pv_y =>
      cases pv_y with
      | ctor cidx fs pscal =>
        simp only [hrho, Option.bind_some] at hpr
        cases hgu : PVal.getUsize? (.ctor cidx fs pscal) i with
        | none => rw [hgu] at hpr; cases hpr
        | some r =>
          rw [hgu] at hpr; dsimp only at hpr; dsimp only [PVal.getUsize?] at hgu
          by_cases hfl : fs.length ≤ i
          · simp only [hfl, ↓reduceIte] at hgu
            by_cases hbb : 8 * (i - fs.length) + 8 ≤ pscal.length
            · simp only [hbb, ↓reduceIte] at hgu; cases hgu
              have hK' : K (.bits ty.width
                  (PVal.readBitsLE ty.width pscal (8 * (i - fs.length) + 0))) rem wr rcr := by
                rcases hty64 with rfl | rfl | rfl <;> simpa [LcTy.width] using hpr
              have hbb' : 8 * (i - fs.length) + 0 + ty.toTTy.bytes ≤ pscal.length := by
                rcases hty64 with rfl | rfl | rfl <;> exact hbb
              have hsv' : scalarSlotReady sm y i 0 ty.toTTy.bytes = true := by
                unfold valScalarWf at hsv
                rcases hty64 with rfl | rfl | rfl <;>
                  simpa [LcTy.toTTy, Ty.bytes, Ty.size, LcTy.width] using hsv
              obtain ⟨bv_y, o_y, hbv, ho_y, ha_y, hwf_y, hle244, hi_o, hb_o, hKh⟩ :=
                scalarProj_core inv hsv' hgety hns_y' hlive_y hsc hfr hrho hfl hbb' hK' hcont
              dsimp only [HVal.wp]; simp only [hbv]
              refine ⟨o_y, ho_y, ha_y, hwf_y, hle244, hi_o, ?_, ?_⟩
              · rcases hty64 with rfl | rfl | rfl <;> exact hb_o
              · rcases hty64 with rfl | rfl | rfl <;>
                  simpa [LcTy.toTTy, LcTy.width, Word.i64] using hKh
            · simp [hbb] at hgu
          · simp [hfl] at hgu
      | _ => simp [hrho, PVal.getUsize?] at hpr

private theorem sproj_step {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x n off y : Nat} {ty : LcTy}
    {env : RcModEnv} {Δr : PResEnv} {jpsOk : List JpEntry} {Jp : PResJEnv} {Jh : HJEnv}
    {jumps : List (Nat × RcCtx)} {rem wr rcr : Nat} {K : PResPost} {Xp : PResXPost}
    {Δh : HEnv} {Kh : HPost} {Xh : HXPost} {ctx' : RcCtx}
    (hpvwf : perceusValWf env rf.ctx x ty (.sproj n off y) = true)
    (hsv : valScalarWf sm ty (.sproj n off y) = true)
    (hcv : checkVal env rf.ctx x ty (.sproj n off y) = .ok ctx')
    (hpr : PRValWp env Δr ρP ty (.sproj n off y) rem wr rcr K Xp)
    (inv : LetStepInv rt rf0 σ0 Jp Jh jpsOk jumps sm ρP rf σ rem wr rcr)
    (hcont : LetCont rt rf0 σ0 Jp Jh jpsOk jumps rf ρP sm x ty ctx' K Kh (·.filter (·.1 != x))) :
    HVal.wp Δh rt rf.envH ty (.sproj n off y) Kh Xh σ := by
  unfold perceusValWf at hpvwf
  simp only [Bool.and_eq_true] at hpvwf
  rcases hpvwf with ⟨hfr, ⟨hsc, hvy_m⟩⟩
  cases hgety : rf.ctx.get? y with
  | none => simp [hgety] at hvy_m
  | some vy =>
    simp only [hgety, Bool.and_eq_true] at hvy_m
    have hns_y' : vy.ty.isScalar = false := by simpa using hvy_m.1
    obtain ⟨rfl, hlive_y⟩ := checkLive_bind_ok hgety (by unfold checkVal at hcv; exact hcv)
    unfold PRValWp at hpr
    cases hrho : ρP y with
    | none => simp [hrho] at hpr
    | some pv_y =>
      cases pv_y with
      | ctor cidx fs pscal =>
        simp only [hrho, Option.bind_some] at hpr
        cases hgs : PVal.getScalar? (.ctor cidx fs pscal) n off ty with
        | none => rw [hgs] at hpr; cases hpr
        | some r =>
          rw [hgs] at hpr; dsimp only at hpr; dsimp only [PVal.getScalar?] at hgs
          by_cases hfl : fs.length ≤ n
          · simp only [hfl, ↓reduceIte] at hgs
            by_cases hbb : 8 * (n - fs.length) + off + ty.toTTy.bytes ≤ pscal.length
            · simp only [hbb, ↓reduceIte] at hgs; cases hgs
              obtain ⟨bv_y, o_y, hbv, ho_y, ha_y, hwf_y, hle244, hi_o, hb_o, hKh⟩ :=
                scalarProj_core inv (by simpa [valScalarWf] using hsv)
                  hgety hns_y' hlive_y hsc hfr hrho hfl hbb hpr hcont
              dsimp only [HVal.wp]; simp only [hbv]
              exact ⟨o_y, ho_y, ha_y, hwf_y, hle244, hi_o, hb_o, hKh⟩
            · simp [hbb] at hgs
          · simp [hfl] at hgs
      | _ => simp [hrho, PVal.getScalar?] at hpr

private theorem oproj_step {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x i y : Nat} {ty : LcTy}
    {env : RcModEnv} {Δr : PResEnv} {jpsOk : List JpEntry} {Jp : PResJEnv} {Jh : HJEnv}
    {jumps : List (Nat × RcCtx)} {rem wr rcr : Nat} {K : PResPost} {Xp : PResXPost}
    {Δh : HEnv} {Kh : HPost} {Xh : HXPost} {ctx' : RcCtx}
    (hpvwf : perceusValWf env rf.ctx x ty (.oproj i y) = true)
    (hcv : checkVal env rf.ctx x ty (.oproj i y) = .ok ctx')
    (hpr : PRValWp env Δr ρP ty (.oproj i y) rem wr rcr K Xp)
    (inv : LetStepInv rt rf0 σ0 Jp Jh jpsOk jumps sm ρP rf σ rem wr rcr)
    (hcont : LetCont rt rf0 σ0 Jp Jh jpsOk jumps rf ρP sm x ty ctx' K Kh (·.filter (·.1 != x))) :
    HVal.wp Δh rt rf.envH ty (.oproj i y) Kh Xh σ := by
  rcases inv with ⟨⟨⟨⟨hrc, hcl, hpo, hno, hpcb, hsth, hhih, hep⟩, hsbp, hex, hsmwf, hsh⟩,
    hres⟩, hjok, hjsc⟩
  unfold perceusValWf at hpvwf
  simp only [Bool.and_eq_true] at hpvwf
  rcases hpvwf with ⟨hfr, ⟨hty_o, hvy_m⟩⟩
  have hty_eq : ty = .tobject := (lcTy_beq_iff ty .tobject).mp hty_o
  subst hty_eq
  cases hgety : rf.ctx.get? y with
  | none => simp [hgety] at hvy_m
  | some vy =>
    simp only [hgety, Bool.and_eq_true] at hvy_m
    rcases hvy_m with ⟨hns_y, _⟩
    have hns_y' : vy.ty.isScalar = false := by simpa using hns_y
    cases hpb : rf.ctx.projBacking y with
    | error e =>
      unfold checkVal at hcv
      simp only [hpb, Bind.bind, Except.bind] at hcv
      cases hcv
    | ok bp =>
      rcases bp with ⟨p?, pers⟩
      have hctx'_eq : ctx' = rf.ctx.bindBorrowed x .tobject p? pers := by
        unfold checkVal at hcv
        simp only [hpb, Bind.bind, Except.bind, Pure.pure, Except.pure] at hcv
        cases hcv; rfl
      subst hctx'_eq
      have hlive_y : vy.isLive = true := by
        unfold RcCtx.projBacking at hpb
        simp only [hgety] at hpb
        split at hpb
        · simp at hpb
        · simp_all
      unfold PRValWp at hpr
      have hpr_env := hpr
      have hobj_eq := shadowOk_getObj?_eq (i := i) hsh hgety hlive_y
      change match (ρP y).bind fun x => x.getObj? i with
        | some r => K r rem wr rcr
        | none => False at hpr_env
      rw [hobj_eq] at hpr_env
      obtain ⟨pv_y, w_y, hev_py, hev_hy, hvr_y, _⟩ :=
        hrc.2.2.2.1 vy (RcCtx.get?_mem hgety).1 hlive_y
      rw [(RcCtx.get?_mem hgety).2] at hev_py hev_hy
      rw [hev_py] at hpr_env
      cases pv_y with
      | ctor cidx fs hscal =>
        simp only [Option.bind_some, PVal.getObj?] at hpr_env
        cases hget_fs : fs[i]? with
        | none => simp [hget_fs] at hpr_env
        | some pv_res =>
          simp only [hget_fs] at hpr_env
          have hi_fs : i < fs.length := (List.getElem?_eq_some_iff.mp hget_fs).1
          unfold ValRep at hvr_y
          simp only [hns_y', Bool.false_eq_true, ↓reduceIte] at hvr_y
          rcases hvr_y with ⟨bv_y, rfl, hobj_y, _⟩
          unfold ObjRep at hobj_y
          rcases hobj_y with ⟨rfl, rfl, _, _⟩ | ⟨_, o_y, ho_y, ha_y, _, _, hle244, _, hfrep⟩
          · simp at hget_fs
          · have hfl_eq : o_y.fields.length = fs.length := (objFieldsRep_length hfrep).symm
            have hi_o : i < o_y.fields.length := by rw [hfl_eq]; exact hi_fs
            have hmem_res : fs[i] = pv_res := (List.getElem?_eq_some_iff.mp hget_fs).2
            have hobj_res : ObjRep pv_res o_y.fields[i] σ.objs :=
              hmem_res ▸ objFieldsRep_getElem hfrep hi_fs hi_o
            have hvr_res : ValRep .tobject pv_res (Word.i64 o_y.fields[i]) σ.objs := by
              simp only [ValRep, LcTy.isScalar, Bool.false_eq_true, ↓reduceIte]
              exact ⟨o_y.fields[i], rfl, hobj_res, (fun h => by cases h), (fun h => by cases h)⟩
            have hchild : o_y.fields[i] &&& 1#64 = 0#64 → o_y.fields[i] ∈ o_y.childFields := by
              intro _; simp [LcnfObj.childFields, hle244, List.getElem_mem]
            have hsteps := bind_borrowed_step_invs hrc hcl hpo hno hpcb hsth hhih hep hsbp hex hsh
              hfr rfl hpb hgety (by simp [hns_y']) hev_hy ho_y ha_y hvr_res hchild
            rcases hsteps with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
            let ctx' := rf.ctx.bindBorrowed x .tobject p? pers
            let rf' : RcFrame :=
              ⟨ctx', rf.envP.set x pv_res, rf.envH.set x .tobject (Word.i64 o_y.fields[i]),
                rf.extH, rf.ghostH⟩
            have hjsc' : JpsScopeIn ((jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map
                JpEntry.info) ctx' := by
              simp; exact jpsScopeIn_put hrc.2.1 hjsc
            have hjok' := jpsOk_let_step (x := x) (rf' := rf') (ρP' := ρP.set x pv_res) hjok
              ⟨fun z hz => by
                dsimp only [rf', ctx', RcCtx.bindBorrowed]
                rw [get?_put_ne rf.ctx hrc.2.1 hz]
                exact ⟨rfl, fun h => h⟩,
                fun p hp _ => by
                  refine ⟨hp, ?_⟩
                  unfold binderFreshOwned at hfr
                  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hfr
                  exact (hfr.1.2 p hp).2⟩
              (fun z hz => by simp [rf', PValEnv.set, HValEnv.set, hz]) rfl
            dsimp only [HVal.wp]; simp only [getBV64_of_envH hev_hy]
            refine ⟨o_y, ho_y, ha_y, hle244, hi_o, ?_⟩
            exact hcont (rf' := rf') (ρP' := ρP.set x pv_res) (pv := pv_res)
              (rw := Word.i64 o_y.fields[i]) hpr_env rfl rfl rfl rfl
              h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (shadowSmWf_filter_ne hsmwf) h12 hres
              hjsc' hjok' rfl
      | _ => simp [PVal.getObj?] at hpr_env

private theorem isShared_step {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x y : Nat} {ty : LcTy}
    {env : RcModEnv} {Δr : PResEnv} {jpsOk : List JpEntry} {Jp : PResJEnv} {Jh : HJEnv}
    {jumps : List (Nat × RcCtx)} {rem wr rcr : Nat} {K : PResPost} {Xp : PResXPost}
    {Δh : HEnv} {Kh : HPost} {Xh : HXPost} {ctx' : RcCtx}
    (hpvwf : perceusValWf env rf.ctx x ty (.isShared y) = true)
    (hcv : checkVal env rf.ctx x ty (.isShared y) = .ok ctx')
    (hpr : PRValWp env Δr ρP ty (.isShared y) rem wr rcr K Xp)
    (inv : LetStepInv rt rf0 σ0 Jp Jh jpsOk jumps sm ρP rf σ rem wr rcr)
    (hcont : LetCont rt rf0 σ0 Jp Jh jpsOk jumps rf ρP sm x ty ctx' K Kh (·.filter (·.1 != x))) :
    HVal.wp Δh rt rf.envH ty (.isShared y) Kh Xh σ := by
  rcases inv with ⟨⟨⟨⟨hrc, hcl, hpo, hno, hpcb, hsth, hhih, hep⟩, hsbp, hex, hsmwf, hsh⟩,
    hres⟩, hjok, hjsc⟩
  unfold perceusValWf at hpvwf
  simp only [Bool.and_eq_true] at hpvwf
  rcases hpvwf with ⟨hfr, ⟨hty_u, hvy_m⟩⟩
  have hty_eq : ty = .uint8 := (lcTy_beq_iff ty .uint8).mp hty_u
  subst hty_eq
  cases hgety : rf.ctx.get? y with
  | none => simp [hgety] at hvy_m
  | some vy =>
    simp only [hgety, Bool.and_eq_true, decide_eq_true_eq] at hvy_m
    rcases hvy_m with ⟨⟨hns_y, _⟩, hoy⟩
    have hns_y' : vy.ty.isScalar = false := by simpa using hns_y
    have hctx'_eq : ctx' =
        { vars := (rf.ctx.bindOwned x .uint8).vars,
          sharedPreds := (x, y) :: (rf.ctx.bindOwned x .uint8).sharedPreds } ∧
        vy.isLive = true := by
      unfold checkVal at hcv
      exact checkLive_bind_ok hgety hcv
    rcases hctx'_eq with ⟨rfl, hlive_y⟩
    unfold PRValWp at hpr
    cases hrho : ρP y with
    | none => simp [hrho] at hpr
    | some pv_y =>
      simp only [hrho] at hpr
      rcases hpr with ⟨hnt, hK⟩
      obtain ⟨pvH, hev_py, hnt_H⟩ := shadowOk_isTaggedPVal_false hsh hgety hlive_y hrho hnt
      obtain ⟨pvH', w_y, hev_py', hev_hy, hvr_y, _⟩ :=
        hrc.2.2.2.1 vy (RcCtx.get?_mem hgety).1 hlive_y
      rw [(RcCtx.get?_mem hgety).2] at hev_py' hev_hy
      rw [hev_py] at hev_py'; cases hev_py'
      unfold ValRep at hvr_y
      simp only [hns_y', Bool.false_eq_true, ↓reduceIte] at hvr_y
      rcases hvr_y with ⟨bv_y, rfl, hobj_y, _⟩
      obtain ⟨o_y, ho_y, ha_y⟩ := objRep_not_tagged_mem hobj_y hnt_H
      have hsteps := bind_isShared_step_invs hrc hcl hpo hno hpcb hsth hhih hep hsbp hex hsh hfr
        hgety hlive_y hoy hev_hy ho_y ha_y
      rcases hsteps with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      let ctx1 := rf.ctx.bindOwned x .uint8
      let ctx' : RcCtx := { vars := ctx1.vars, sharedPreds := (x, y) :: ctx1.sharedPreds }
      let b := decide (o_y.rc ≠ 1#32)
      let rw := Word.i8 (if o_y.rc ≠ 1#32 then 1#8 else 0#8)
      let rf' : RcFrame :=
        ⟨ctx', rf.envP.set x (.bool b), rf.envH.set x .uint8 rw, rf.extH, rf.ghostH⟩
      have hjsc' : JpsScopeIn ((jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map
          JpEntry.info) ctx' := by
        simp only [List.map_map, Function.comp_def]
        have heq_j := jpsScopeIn_put hrc.2.1
          (v := ⟨x, .uint8, true, false, 0, false, none, false, false⟩) hjsc
        simpa [ctx', ctx1, RcCtx.bindOwned, LcTy.needsRc, JpsScopeIn, RcCtx.get?] using heq_j
      have hjok' := jpsOk_let_step (x := x) (rf' := rf') (ρP' := ρP.set x (.bool b)) hjok
        ⟨fun z hz => by
          change Option.map RcVar.ty (ctx1.get? z) = Option.map RcVar.ty (rf.ctx.get? z) ∧
            (Option.map RcVar.isLive (ctx1.get? z) = some true →
              Option.map RcVar.isLive (rf.ctx.get? z) = some true)
          dsimp only [ctx1, RcCtx.bindOwned]
          rw [get?_put_ne rf.ctx hrc.2.1 hz]
          exact ⟨rfl, fun h => h⟩,
        fun p hp hne => by
          rcases List.mem_cons.mp hp with hpeq | hp1
          · simp [hpeq] at hne
          · refine ⟨hp1, ?_⟩
            unfold binderFreshOwned at hfr
            simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hfr
            exact (hfr.1.2 p hp1).2⟩
        (fun z hz => by simp [rf', PValEnv.set, HValEnv.set, hz]) rfl
      dsimp only [HVal.wp]; simp only [getBV64_of_envH hev_hy]
      refine ⟨o_y, ho_y, ha_y, ?_⟩
      exact hcont (rf' := rf') (ρP' := ρP.set x (.bool b)) (pv := .bool b) (rw := rw)
        (hK b) rfl rfl rfl rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
        (shadowSmWf_filter_ne hsmwf) h12 hres hjsc' hjok' rfl

private theorem unbox_step {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x y : Nat} {ty : LcTy}
    {env : RcModEnv} {Δr : PResEnv} {jpsOk : List JpEntry} {Jp : PResJEnv} {Jh : HJEnv}
    {jumps : List (Nat × RcCtx)} {rem wr rcr : Nat} {K : PResPost} {Xp : PResXPost}
    {Δh : HEnv} {Kh : HPost} {Xh : HXPost} {ctx' : RcCtx}
    (hpvwf : perceusValWf env rf.ctx x ty (.unbox y) = true)
    (hsv : valScalarWf sm ty (.unbox y) = true)
    (hcv : checkVal env rf.ctx x ty (.unbox y) = .ok ctx')
    (hpr : PRValWp env Δr ρP ty (.unbox y) rem wr rcr K Xp)
    (inv : LetStepInv rt rf0 σ0 Jp Jh jpsOk jumps sm ρP rf σ rem wr rcr)
    (hcont : LetCont rt rf0 σ0 Jp Jh jpsOk jumps rf ρP sm x ty ctx' K Kh (·.filter (·.1 != x))) :
    HVal.wp Δh rt rf.envH ty (.unbox y) Kh Xh σ := by
  have hsh := inv.resInv.inv.shadow
  have hrc := inv.resInv.inv.core.rcInv
  unfold perceusValWf at hpvwf
  simp only [Bool.and_eq_true] at hpvwf
  rcases hpvwf with ⟨hfr, ⟨hsc, hvy_m⟩⟩
  cases hgety : rf.ctx.get? y with
  | none => simp [hgety] at hvy_m
  | some vy =>
    simp only [hgety] at hvy_m
    have hns_y : vy.ty.isScalar = false := by simpa using hvy_m
    have hctx'_eq : ctx' = rf.ctx.bindOwned x ty ∧ vy.isLive = true := by
      unfold checkVal at hcv
      exact checkLive_bind_ok hgety hcv
    rcases hctx'_eq with ⟨rfl, hlive_y⟩
    unfold valScalarWf at hsv
    unfold PRValWp at hpr
    cases hrho : ρP y with
    | none => simp [hrho] at hpr
    | some pv_y =>
      cases hub : pv_y.unbox ty with
      | none => simp [hrho, hub] at hpr
      | some pv_res =>
        simp only [hrho, Option.bind_some, hub] at hpr
        rcases hpr with ⟨hsafe, hK⟩
        have hpeq := shadowOk_isVarInit hsh hgety hlive_y hsv
        obtain ⟨pv_y', w_y, hev_py, hev_hy, hvr_y, _⟩ :=
          hrc.2.2.2.1 vy (RcCtx.get?_mem hgety).1 hlive_y
        rw [(RcCtx.get?_mem hgety).2] at hev_py hev_hy
        rw [← hpeq, hrho] at hev_py; cases hev_py
        unfold ValRep at hvr_y
        simp only [hns_y, Bool.false_eq_true, ↓reduceIte] at hvr_y
        rcases hvr_y with ⟨bv_y, rfl, hobj_y, _⟩
        dsimp only [HVal.wp]; simp only [getBV64_of_envH hev_hy]
        by_cases hbig : ty = .uint64 ∨ ty = .usize ∨ ty = .float
        · have hbig' : ∃ v : BitVec 64, pv_y = .bits 64 v := by
            rcases hbig with rfl | rfl | rfl <;> exact hsafe
          rcases hbig' with ⟨v, rfl⟩
          have hpv : pv_res = .bits 64 v := by
            rcases hbig with rfl | rfl | rfl <;>
              simpa [PVal.unbox, LcTy.width, BitVec.setWidth_eq] using hub.symm
          subst hpv
          unfold ObjRep at hobj_y
          rcases hobj_y with ⟨hw64, _⟩ | ⟨_, o_y, ho_y, ha_y, _, htag0, hf0, hsc_y⟩
          · omega
          · have hlen8 : 8 ≤ o_y.scalarData.length := by rw [hsc_y]; exact Nat.le_refl 8
            have hrd : readBitsLE 64 o_y.scalarData 0 = v := by
              rw [hsc_y]; exact readBitsLE_writeNatLE_64 v
            have hvr64 : ∀ (t0 : LcTy), t0.isScalar = true → t0.width = 64 →
                ValRep t0 (.bits 64 v) (Word.i64 (readBitsLE 64 o_y.scalarData 0)) σ.objs := by
              intro t0 hts htw
              cases t0 <;>
                first
                | (cases hts; done)
                | (cases htw; done)
                | (simp only [ValRep, LcTy.isScalar, ↓reduceIte, ScalarRep, LcTy.width];
                   exact Or.inl ⟨v, rfl, by rw [hrd, Word.i64]⟩)
            have hvr_res := hvr64 ty hsc (by rcases hbig with rfl | rfl | rfl <;> rfl)
            have hwrap := let_nonPtr_wrap inv hfr hvr_res (fun h => absurd hsc (by simp [h]))
              hK hcont
            rcases hbig with rfl | rfl | rfl <;>
              exact ⟨o_y, ho_y, ha_y, hrc.1.1.2.1 o_y ho_y, htag0, hf0, hlen8, hwrap⟩
        · have hne64 : ty ≠ .uint64 ∧ ty ≠ .usize ∧ ty ≠ .float :=
            ⟨fun h => hbig (Or.inl h), fun h => hbig (Or.inr (Or.inl h)),
              fun h => hbig (Or.inr (Or.inr h))⟩
          have hsm : ty = .uint8 ∨ ty = .uint16 ∨ ty = .uint32 := by
            cases ty <;> simp only [LcTy.isScalar] at hsc
            all_goals first
              | (cases hsc; done)
              | exact absurd rfl hne64.1
              | exact absurd rfl hne64.2.1
              | exact absurd rfl hne64.2.2
              | exact Or.inl rfl
              | exact Or.inr (Or.inl rfl)
              | exact Or.inr (Or.inr rfl)
          have hw32 := ty_width_le_32_of_not_64 hsc hne64.1 hne64.2.1 hne64.2.2
          have hw64 : ty.width < 64 := by omega
          let resBV := BitVec.setWidth ty.width (bv_y >>> 1)
          have hvr_res : ValRep ty pv_res ⟨ty.toTTy, resBV⟩ σ.objs := by
            simp only [ValRep, hsc, ↓reduceIte, ScalarRep, LcTy.toTTy]
            left
            cases pv_y with
            | bits w v =>
              have hwv : w < 64 := by
                rcases hsm with rfl | rfl | rfl <;> exact hsafe
              unfold ObjRep at hobj_y
              rcases hobj_y with ⟨_, rfl⟩ | ⟨_, _⟩
              · have hpv : pv_res = .bits ty.width (BitVec.setWidth ty.width v) := by
                  simpa [PVal.unbox] using hub.symm
                have hres_eq : resBV = BitVec.setWidth ty.width v := by
                  dsimp [resBV]
                  rw [bv_setWidth_shift1_or1_ushift1 hw64]
                  ext i hi
                  have hi64 : i < 64 := Nat.lt_of_lt_of_le hi (Nat.le_of_lt hw64)
                  simp [hi64]
                exact ⟨BitVec.setWidth ty.width v, hpv, by simp [resBV, hres_eq]⟩
              · omega
            | nat n =>
              have hn : n < 2 ^ 63 := by
                rcases hsm with rfl | rfl | rfl <;> exact hsafe
              unfold ObjRep natRep at hobj_y
              simp only [hn, ↓reduceIte] at hobj_y
              subst hobj_y
              have hpv : pv_res = .bits ty.width (BitVec.ofNat ty.width n) := by
                simpa [PVal.unbox] using hub.symm
              exact ⟨BitVec.ofNat ty.width n, hpv, by
                simp only [resBV, bv_setWidth_ofNat_2n1_ushift1 (Nat.le_of_lt hw64) hn]⟩
            | ctor c fs sc =>
              have hc : fs = [] ∧ sc = [] ∧ c < 2 ^ 63 := by
                cases fs with
                | cons _ _ => rcases hsm with rfl | rfl | rfl <;> exact False.elim hsafe
                | nil =>
                  cases sc with
                  | cons _ _ => rcases hsm with rfl | rfl | rfl <;> exact False.elim hsafe
                  | nil =>
                    refine ⟨rfl, rfl, ?_⟩
                    rcases hsm with rfl | rfl | rfl <;> exact hsafe
              rcases hc with ⟨rfl, rfl, hc⟩
              unfold ObjRep at hobj_y
              rcases hobj_y with ⟨_, _, _, rfl⟩ | ⟨hneg, _⟩
              · have hpv : pv_res = .bits ty.width (BitVec.ofNat ty.width c) := by
                  simpa [PVal.unbox] using hub.symm
                exact ⟨BitVec.ofNat ty.width c, hpv, by
                  simp only [resBV, bv_setWidth_ofNat_2n1_ushift1 (Nat.le_of_lt hw64) hc]⟩
              · exact absurd ⟨rfl, rfl⟩ hneg
            | erased =>
              unfold ObjRep at hobj_y
              subst hobj_y
              have hpv : pv_res = .bits ty.width 0#ty.width := by
                simpa [PVal.unbox] using hub.symm
              have hz : BitVec.setWidth ty.width (1#64 >>> 1) = 0#ty.width := by
                ext i; simp
              exact ⟨0#ty.width, hpv, by simp only [resBV, hz]⟩
            | str _ | arr _ | barr _ | int _ | clo _ _ _ =>
              simp [PVal.unbox] at hub
          have hwrap := let_nonPtr_wrap inv hfr hvr_res (fun h => absurd hsc (by simp [h]))
            hK hcont
          rcases hsm with rfl | rfl | rfl <;> exact hwrap

private theorem box_step {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x : Nat} {t : LcTy} {y : Nat} {ty : LcTy}
    {env : RcModEnv} {Δr : PResEnv} {jpsOk : List JpEntry} {Jp : PResJEnv} {Jh : HJEnv}
    {jumps : List (Nat × RcCtx)} {rem wr rcr : Nat} {K : PResPost} {Xp : PResXPost}
    {Δh : HEnv} {Kh : HPost} {Xh : HXPost} {ctx' : RcCtx}
    (hpvwf : perceusValWf env rf.ctx x ty (.box t y) = true)
    (hsv : valScalarWf sm ty (.box t y) = true)
    (hcv : checkVal env rf.ctx x ty (.box t y) = .ok ctx')
    (hpr : PRValWp env Δr ρP ty (.box t y) rem wr rcr K Xp)
    (inv : LetStepInv rt rf0 σ0 Jp Jh jpsOk jumps sm ρP rf σ rem wr rcr)
    (_hsbv : SharedBoolVars rf.ctx)
    (hcont : LetCont rt rf0 σ0 Jp Jh jpsOk jumps rf ρP sm x ty ctx' K Kh (·.filter (·.1 != x))) :
    HVal.wp Δh rt rf.envH ty (.box t y) Kh Xh σ := by
  have inv0 := inv
  rcases inv with ⟨⟨⟨⟨hrc, hcl, hpo, hno, hpcb, hsth, hhih, hep⟩, hsbp, hex, hsmwf, hsh⟩,
    hres⟩, hjok, hjsc⟩
  unfold perceusValWf at hpvwf
  simp only [Bool.and_eq_true] at hpvwf
  rcases hpvwf with ⟨hfr, ⟨htsc, hvy_m⟩⟩
  cases hgety : rf.ctx.get? y with
  | none => simp [hgety] at hvy_m
  | some vy =>
    simp only [hgety, Bool.and_eq_true, beq_iff_eq] at hvy_m
    rcases hvy_m with ⟨⟨⟨hysc, hyw⟩, htyns⟩, hty_chk⟩
    have hns_ty : ty.isScalar = false := by simpa using htyns
    have hctx'_eq : ctx' = rf.ctx.bindOwned x ty (t == .uint64 || t == .usize || t == .float) ∧
        vy.isLive = true := by
      unfold checkVal at hcv
      simp only [htsc, hns_ty, hgety, hysc, hyw, bne_self_eq_false, Bool.not_true,
        Bool.false_eq_true, Bool.or_self, ↓reduceIte,
        pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hcv
      cases hlive : vy.isLive
      · simp [hlive] at hcv
      · simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcv
        by_cases hbig0 : (t == .uint64 || t == .usize || t == .float) = true
        · simp only [hbig0, ↓reduceIte] at hty_chk
          simp [hbig0, hty_chk] at hcv
          exact ⟨hcv.symm.trans (by simp [hbig0]), rfl⟩
        · have hbig0_f : (t == .uint64 || t == .usize || t == .float) = false :=
            Bool.eq_false_iff.mpr hbig0
          simp only [hbig0_f, Bool.false_eq_true, ↓reduceIte] at hty_chk
          have hne_o : (ty == .object) = false := by
            cases h : ty == .object <;> simp_all
          simp [hbig0_f, hne_o] at hcv
          exact ⟨hcv.symm.trans (by simp [hbig0_f]), rfl⟩
    rcases hctx'_eq with ⟨hctx'_eq, hlive_y⟩
    unfold valScalarWf at hsv
    unfold PRValWp at hpr
    have hpeq := shadowOk_isVarInit hsh hgety hlive_y hsv
    obtain ⟨pv_y, w_y, hev_py, hev_hy, hvr_y, _⟩ :=
      hrc.2.2.2.1 vy (RcCtx.get?_mem hgety).1 hlive_y
    rw [(RcCtx.get?_mem hgety).2] at hev_py hev_hy
    rw [← hpeq] at hev_py
    unfold ValRep at hvr_y
    simp only [hysc, ↓reduceIte, hyw] at hvr_y
    obtain ⟨bv_y, rfl, hbox_eq⟩ := scalarRep_extract_box htsc hvr_y
    have hev_at : rf.envH.evalArgAt (.var y) t = some ⟨t.toTTy, bv_y⟩ := by
      simp [HValEnv.evalArgAt, hev_hy]
    simp only [hev_py, Option.bind_some, hbox_eq] at hpr
    dsimp only [HVal.wp]; simp only [hev_at]
    by_cases hbig : (t == .uint64 || t == .usize || t == .float) = true
    · have hctx'_true : ctx' = rf.ctx.bindOwned x ty true := hctx'_eq.trans (by simp [hbig])
      subst hctx'_true
      simp only [hbig, ↓reduceIte] at hpr hty_chk
      rcases hpr with ⟨h16, h1, hK⟩
      have hcan : canAllocBytes σ.st 16 := Or.inr (Nat.le_trans h16 hres.1)
      have hty_tag : ty ≠ .tagged := (ty_needsRc_ne_tagged hty_chk).1
      have hsub : ∀ (bv64 : BitVec 64) {p : BitVec 64} {st' : RtC0State},
          K (.bits 64 bv64) (rem - 16) (wr - 1) rcr →
          p ≠ 0#64 → p.toNat % 8 = 0 → (∀ o ∈ σ.objs, o.addr ≠ p) →
          st'.PreservesMeta σ.st → σ.st.rem - 16 ≤ st'.rem →
          let newObj : LcnfObj := {
            addr := p, rc := 1#32, csSz := 16, other := 0, tag := 0,
            scalarData := writeNatLE bv64.toNat 8 }
          let σ' : HState :=
            ⟨st', newObj :: σ.objs, σ.scr, σ.scrLimbs⟩
          Kh (Word.i64 p) σ' := by
        intro bv64 p st' hK64 hpne hpmod hpfresh hpmeta hprem newObj σ'
        have hsteps := box_fresh_alloc_step_invs hrc hcl hpo hno hpcb hsth hhih hep hsbp hex hsh
          hres h16 h1 hfr hty_chk hty_tag hpne hpmod hpfresh hpmeta hprem (bv := bv64)
        rcases hsteps with ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12', h13'⟩
        let ctx' := rf.ctx.bindOwned x ty true
        let rf' : RcFrame :=
          ⟨ctx', rf.envP.set x (.bits 64 bv64), rf.envH.set x ty (Word.i64 p), rf.extH, rf.ghostH⟩
        have hjsc' : JpsScopeIn ((jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map
            JpEntry.info) ctx' := by
          simp; exact jpsScopeIn_put hrc.2.1 hjsc
        have hjok' := jpsOk_let_step (rf' := rf') (ρP' := ρP.set x (.bits 64 bv64)) hjok
          (ctx_step_props_bindOwned hrc.2.1 hfr ty true)
          (fun z hz => by simp [rf', PValEnv.set, HValEnv.set, hz]) rfl
        exact hcont (rf' := rf') (σ' := σ') (ρP' := ρP.set x (.bits 64 bv64))
          (pv := .bits 64 bv64) (rw := Word.i64 p) hK64 rfl rfl rfl rfl
          h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' h11' (shadowSmWf_filter_ne hsmwf) h12' h13'
          hjsc' hjok' rfl
      simp only [Bool.or_eq_true, lcTy_beq_iff] at hbig
      rcases hbig with (rfl | rfl) | rfl <;>
        exact ⟨hcan, fun p st' hpne hpmod hpfresh hpmeta _ hprem =>
          hsub bv_y hK hpne hpmod hpfresh hpmeta hprem⟩
    · have hbig_f : (t == .uint64 || t == .usize || t == .float) = false :=
        Bool.eq_false_iff.mpr hbig
      have hctx'_false : ctx' = rf.ctx.bindOwned x ty := hctx'_eq.trans (by simp [hbig_f])
      subst hctx'_false
      have hne64 : t ≠ .uint64 ∧ t ≠ .usize ∧ t ≠ .float := by
        simp only [Bool.or_eq_true, lcTy_beq_iff, not_or] at hbig
        exact ⟨hbig.1.1, hbig.1.2, hbig.2⟩
      simp only [hbig, Bool.false_eq_true, ↓reduceIte] at hpr hty_chk ⊢
      have hne_obj : ty ≠ .object := fun h => by subst h; cases hty_chk
      have ht_small : t = .uint8 ∨ t = .uint16 ∨ t = .uint32 := by
        cases t <;>
          first
          | (cases htsc; done)
          | exact absurd rfl hne64.1
          | exact absurd rfl hne64.2.1
          | exact absurd rfl hne64.2.2
          | exact Or.inl rfl
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr rfl)
      have ht_lt64 : t.width < 64 := by
        rcases ht_small with rfl | rfl | rfl <;> decide
      let x64 := BitVec.setWidth 64 bv_y
      let bv_res := x64 <<< 1 ||| 1#64
      have hvr_res : ValRep ty (.bits t.width bv_y) (Word.i64 bv_res) σ.objs := by
        simp only [ValRep, hns_ty, Bool.false_eq_true, ↓reduceIte]
        refine ⟨bv_res, rfl, ?_, fun h => absurd h hne_obj, fun _ => bv_shift1_or1_and_one x64⟩
        exact Or.inl ⟨ht_lt64, rfl⟩
      have hwrap := let_nonPtr_wrap inv0 hfr hvr_res
        (fun _ => ⟨bv_res, rfl, bv_shift1_or1_and_one x64⟩) hpr hcont
      rcases ht_small with rfl | rfl | rfl <;>
        exact hwrap

private theorem ctor_step {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x : Nat} {ty : LcTy}
    {ci : LcCtor} {as : List LcArg}
    {env : RcModEnv} {Δr : PResEnv} {jpsOk : List JpEntry} {Jp : PResJEnv} {Jh : HJEnv}
    {jumps : List (Nat × RcCtx)} {rem wr rcr : Nat} {K : PResPost} {Xp : PResXPost}
    {Δh : HEnv} {Kh : HPost} {Xh : HXPost} {ctx' : RcCtx}
    (hpvwf : perceusValWf env rf.ctx x ty (.ctor ci as) = true)
    (hsv : valScalarWf sm ty (.ctor ci as) = true)
    (hcv : checkVal env rf.ctx x ty (.ctor ci as) = .ok ctx')
    (hpr : PRValWp env Δr ρP ty (.ctor ci as) rem wr rcr K Xp)
    (inv : LetStepInv rt rf0 σ0 Jp Jh jpsOk jumps sm ρP rf σ rem wr rcr)
    (hcont : LetCont rt rf0 σ0 Jp Jh jpsOk jumps rf ρP sm x ty ctx' K Kh (ctorBindMask x ci)) :
    HVal.wp Δh rt rf.envH ty (.ctor ci as) Kh Xh σ := by
  have inv0 := inv
  rcases inv with ⟨⟨⟨⟨hrc, hcl, hpo, hno, hpcb, hsth, hhih, hep⟩, hsbp, hex, hsmwf, hsh⟩,
    hres⟩, hjok, hjsc⟩
  unfold PRValWp at hpr
  cases hevp : ρP.evalArgs as with
  | none => simp [hevp] at hpr
  | some pvs =>
    simp only [hevp] at hpr
    by_cases hsc_ci : ci.isScalar = true
    · unfold perceusValWf at hpvwf
      simp only [Bool.and_eq_true, hsc_ci, ↓reduceIte] at hpvwf
      rcases hpvwf with ⟨hfr, hty_m⟩
      have hctx'_eq : ctx' = rf.ctx.bindOwned x ty := by
        unfold checkVal at hcv
        simp only [hsc_ci, ↓reduceIte] at hcv
        cases hcv; rfl
      subst hctx'_eq
      have hmask : ctorBindMask x ci sm = sm.filter (·.1 != x) := by
        simp [ctorBindMask, hsc_ci]
      simp only [PVal.mkCtor, hsc_ci, ↓reduceIte] at hpr
      dsimp only [HVal.wp]; simp only [hsc_ci, ↓reduceIte]
      by_cases hty_sc : ty.isScalar = true
      · simp only [hty_sc, ↓reduceIte] at hpr hty_m ⊢
        have hvr : ValRep ty (.bits ty.width (.ofNat ty.width ci.cidx))
            ⟨ty.toTTy, .ofNat ty.width ci.cidx⟩ σ.objs := by
          simp only [ValRep, hty_sc, ↓reduceIte, ScalarRep]
          exact Or.inl ⟨.ofNat ty.width ci.cidx, rfl, rfl⟩
        exact let_nonPtr_wrap inv0 hfr hvr (fun h => absurd hty_sc (by simp [h])) hpr
          (fun hk1 hctx1 henv1 hrho1 hsm1 => hcont hk1 hctx1 henv1 hrho1 (hsm1.trans hmask.symm))
      · have hty_f : ty.isScalar = false := Bool.eq_false_iff.mpr hty_sc
        have hw64 : ty.width = 64 := ty_width_of_not_scalar hty_f
        simp only [hty_f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          at hpr hty_m ⊢
        rcases hty_m with ⟨hlt, hne_obj⟩
        have hvr : ValRep ty (.ctor ci.cidx [] [])
            (Word.i64 (BitVec.ofNat 64 (2 * ci.cidx + 1))) σ.objs := by
          simp only [ValRep, hty_f, Bool.false_eq_true, ↓reduceIte]
          refine ⟨BitVec.ofNat 64 (2 * ci.cidx + 1), rfl, ?_,
            (fun h => by rw [h] at hne_obj; cases hne_obj),
            (fun _ => bv_odd_of_mul2_add1 ci.cidx)⟩
          exact Or.inl ⟨rfl, rfl, hlt, rfl⟩
        have hw_eq : (⟨ty.toTTy, BitVec.ofNat ty.width (2 * ci.cidx + 1)⟩ : Word) =
            Word.i64 (BitVec.ofNat 64 (2 * ci.cidx + 1)) := by
          simp only [LcTy.toTTy, Word.i64]; rw [hw64]
        rw [hw_eq]
        exact let_nonPtr_wrap inv0 hfr hvr (fun _ => ⟨_, rfl, bv_odd_of_mul2_add1 ci.cidx⟩) hpr
          (fun hk1 hctx1 henv1 hrho1 hsm1 => hcont hk1 hctx1 henv1 hrho1 (hsm1.trans hmask.symm))
    · have hns_ci : ci.isScalar = false := Bool.eq_false_iff.mpr hsc_ci
      unfold perceusValWf at hpvwf
      simp only [Bool.and_eq_true, hsc_ci, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq] at hpvwf
      rcases hpvwf with ⟨hfr, ⟨⟨⟨⟨⟨⟨htynrc, hcidx⟩, hsize⟩, hmin⟩, hmax⟩, hans⟩, hnost⟩⟩
      cases happ : rf.ctx.applyArgs as (List.replicate as.length false) with
      | error e =>
        unfold checkVal at hcv
        simp only [hsc_ci, Bool.false_eq_true, ↓reduceIte, happ, Bind.bind, Except.bind] at hcv
        cases hcv
      | ok ctx1 =>
        have hctx'_eq : ctx' = ctx1.bindOwned x ty true := by
          unfold checkVal at hcv
          simp only [hsc_ci, Bool.false_eq_true, ↓reduceIte, happ, Bind.bind, Except.bind,
            Pure.pure, Except.pure] at hcv
          cases hcv; rfl
        subst hctx'_eq
        cases hsz_eq : (pvs.length == ci.size) with
        | false => simp [PVal.mkCtor, hsc_ci, hsz_eq] at hpr
        | true =>
          simp only [PVal.mkCtor, hsc_ci, hsz_eq, Bool.false_eq_true, ↓reduceIte] at hpr
          rcases hpr with ⟨hbytes, h1wr, hK⟩
          have hpvs_len : pvs.length = ci.size := by simpa using hsz_eq
          have hlive := applyArgs_var_live hrc.2.1 hcl happ
          have hl_eval : ∀ a ∈ as, match a with
              | .erased => True
              | .var z => ∃ v, rf.ctx.get? z = some v ∧ v.isLive = true := by
            intro a ha
            rcases hlive a ha with rfl | ⟨z, v, rfl, hgz, hlv⟩
            · trivial
            · exact ⟨v, hgz, hlv⟩
          have hevp_rf : rf.envP.evalArgs as = some pvs := by
            rw [← shadowOk_evalArgs_init hsh (List.all_eq_true.mp hsv) hl_eval]; exact hevp
          obtain ⟨bvs, hev_obj, hfrep⟩ := evalObjArgs_sim hrc.2.2.2.1 hans hl_eval hevp_rf
          have hbvs_len : bvs.length = ci.size := (objFieldsRep_length hfrep).symm.trans hpvs_len
          have hcan : canAllocBytes σ.st ci.byteSize := Or.inr (Nat.le_trans hbytes hres.1)
          have hty_tag : ty ≠ .tagged := (ty_needsRc_ne_tagged htynrc).1
          dsimp only [HVal.wp]; simp only [hsc_ci, Bool.false_eq_true, ↓reduceIte, hev_obj]
          refine ⟨hbvs_len, hcidx, hsize, hmin, hmax, hcan, fun p st' scal hpne hpmod hpfresh
              hpmeta _ hprem hscal => ?_⟩
          have hsteps := ctor_fresh_alloc_step_invs hrc hcl hpo hno hpcb hsth hhih hep hsbp hex
            hsh hres hbytes h1wr hfr htynrc hty_tag (by simp [hns_ci]) hcidx hsize hmin hmax hans
            hnost happ hpvs_len hev_obj hfrep hpne hpmod hpfresh hpmeta hprem hscal
          rcases hsteps with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
          let ctx' := ctx1.bindOwned x ty true
          let pv_res := PVal.ctor ci.cidx pvs (List.replicate (8 * ci.usize + ci.ssize) 0)
          let newObj : LcnfObj := {
            addr := p, rc := 1#32, csSz := ci.byteSize, other := ci.size, tag := ci.cidx,
            fields := bvs, scalarData := scal }
          let σ' : HState :=
            ⟨st', newObj :: σ.objs, σ.scr, σ.scrLimbs⟩
          let rf' : RcFrame :=
            ⟨ctx', rf.envP.set x (PVal.ctor ci.cidx pvs scal), rf.envH.set x ty (Word.i64 p),
              rf.extH, rf.ghostH⟩
          have hjsc' : JpsScopeIn ((jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map
              JpEntry.info) ctx' := by
            simp; exact jpsScopeIn_put (applyArgs_nodup hrc.2.1 happ)
              (jpsScopeIn_applyArgs hrc.2.1 happ hjsc)
          have hjok' := jpsOk_let_step (rf' := rf') (ρP' := ρP.set x pv_res) hjok
            (ctx_step_props_applyArgs_bindOwned hrc.2.1 happ hfr ty true)
            (fun z hz => by simp [rf', PValEnv.set, HValEnv.set, hz]) rfl
          exact hcont (rf' := rf') (σ' := σ') (ρP' := ρP.set x pv_res) (pv := pv_res)
            (rw := Word.i64 p) hK rfl rfl rfl rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
            (shadowSmWf_ctorBindMask hsmwf x ci) h12 h13 hjsc' hjok' rfl

theorem letVal_step {m : LcModule} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState} {sm : List (Nat × Nat × List Bool)}
    {ρP : PValEnv} {rem wr rcr x : Nat} {ty : LcTy} {v : LcVal}
    {jpsOk : List JpEntry} {Jp : PResJEnv} {Jh : HJEnv} {jumps : List (Nat × RcCtx)}
    {ctx' : RcCtx} {K : PResPost} {Xp : PResXPost} {Kh : HPost} {Xh : HXPost}
    (hmwf : ∀ d ∈ m.decls, !isPrimName d.name = true ∧ (d.params.map LcParam.id).Nodup)
    (hcompat : PRCallCompat m Δr Δh)
    (hpvwf : perceusValWf (mkRcModEnv m) rf.ctx x ty v = true)
    (hsv : valScalarWf sm ty v = true)
    (hcv : checkVal (mkRcModEnv m) rf.ctx x ty v = .ok ctx')
    (hpr : PRValWp (mkRcModEnv m) Δr ρP ty v rem wr rcr K Xp)
    (hjok : JpsOk rt rf0 σ0 Jp Jh jpsOk rf ρP jumps)
    (hrc : RcInv rt rf σ) (hcl : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hep : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx) (hsbp : SharedBoolPreds rf.ctx)
    (hex : ExclCtorHeap rf) (hsh : ShadowOk sm rf.ctx ρP rf.envP) (hsmwf : ShadowSmWf sm)
    (hres : ResStateInv σ rem wr rcr) (hjsc : JpsScopeIn (jpsOk.map JpEntry.info) rf.ctx)
    (hcont : ∀ {rf' : RcFrame} {σ' : HState} {sm' : List (Nat × Nat × List Bool)}
      {ρP' : PValEnv} {rem' wr' rcr' : Nat} {jpsOk' : List JpEntry} {pv : PVal} {rw : Word},
      K pv rem' wr' rcr' →
      rf'.ctx = ctx' → rf'.envH = rf.envH.set x ty rw → ρP' = ρP.set x pv →
      sm' = letNextMask x v sm →
      RcInv rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx → NoRcCorrect rf'.ctx →
      ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → SharedBoolPreds rf'.ctx → ExclCtorHeap rf' →
      ShadowSmWf sm' → ShadowOk sm' rf'.ctx ρP' rf'.envP →
      ResStateInv σ' rem' wr' rcr' →
      JpsScopeIn (jpsOk'.map JpEntry.info) rf'.ctx →
      JpsOk rt rf0 σ0 Jp Jh jpsOk' rf' ρP' jumps →
      jpsOk' = jpsOk.map (fun e => { e with mutVars := x :: e.mutVars }) →
      Kh rw σ')
    (hx : ∀ {c rem' wr' rcr' : Nat} {σ' : HState},
      Xp c rem' wr' rcr' → Xh (BitVec.ofNat 64 c) σ') :
    HVal.wp Δh rt rf.envH ty v Kh Xh σ := by
  let inv : LetStepInv rt rf0 σ0 Jp Jh jpsOk jumps sm ρP rf σ rem wr rcr :=
    ⟨⟨⟨⟨hrc, hcl, hpo, hno, hpcb, hsth, hhih, hep⟩, hsbp, hex, hsmwf, hsh⟩, hres⟩, hjok, hjsc⟩
  cases v with
  | lit l =>
    cases l with
    | nat n =>
      unfold perceusValWf at hpvwf
      obtain ⟨hfr, hnat_ok⟩ := Bool.and_eq_true _ _ |>.mp hpvwf
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hnat_ok
      rcases hnat_ok with ⟨⟨hn_or, hns⟩, hnoobj⟩
      have hns_f : ty.isScalar = false := by simpa using hns
      by_cases hn : n < 2 ^ 63
      · have hctx'_eq : ctx' = rf.ctx.bindOwned x ty := by
          unfold checkVal at hcv
          by_cases hnrc : (!ty.needsRc) = true
          · simp only [hnrc, ↓reduceIte] at hcv; cases hcv; rfl
          · have hnrc_f : (!ty.needsRc) = false := Bool.eq_false_iff.mpr hnrc
            simp only [hnrc_f, Bool.false_eq_true, ↓reduceIte, hn] at hcv; cases hcv; rfl
        subst hctx'_eq
        simp only [PRValWp, hn, ↓reduceIte] at hpr
        have hvr : ValRep ty (PVal.nat n) (Word.i64 (BitVec.ofNat 64 (2 * n + 1))) σ.objs := by
          simp only [ValRep, hns_f, Bool.false_eq_true, ↓reduceIte]
          refine ⟨BitVec.ofNat 64 (2 * n + 1), rfl, ?_,
            (fun h => by rw [h] at hnoobj; cases hnoobj),
            (fun _ => bv_odd_of_mul2_add1 n)⟩
          simp [ObjRep, natRep, hn]
        dsimp only [HVal.wp]; simp only [hn, ↓reduceIte]
        exact let_nonPtr_wrap inv hfr hvr (fun _ => ⟨_, rfl, bv_odd_of_mul2_add1 n⟩) hpr hcont
      · have ⟨hlimbs, hty_tobj⟩ : (natToLimbs n).length ≤ mpzMaxLimbs ∧ ty = .tobject := by
          rcases hn_or with hlt | ⟨hl, hty⟩
          · exact absurd hlt hn
          · exact ⟨hl, by simpa [lcTy_beq_iff] using hty⟩
        have hctx'_eq : ctx' = rf.ctx.bindOwned x ty false true false := by
          unfold checkVal at hcv
          have hnr_f : (!ty.needsRc) = false := by rw [hty_tobj]; rfl
          simp only [hnr_f, Bool.false_eq_true, ↓reduceIte, hn] at hcv
          cases hcv; rfl
        subst hctx'_eq
        simp only [PRValWp, hn, ↓reduceIte] at hpr
        rcases hpr with ⟨_, hbytes_le, hwr_le, hprK⟩
        dsimp only [HVal.wp]; simp only [hn, ↓reduceIte]
        refine ⟨hlimbs, Or.inr (Nat.le_trans hbytes_le hres.1),
          Nat.le_trans (by omega) hres.2.1, hrc.1.1.2.1, hrc.1.1.2.2.1,
          fun p st' objs' hmeta hwc hle_rem hlb_rem hnatRep hp_obj hor => ?_⟩
        obtain ⟨rem', wr', h1, h2, h3, h4, hsteps⟩ := bind_onceCell_step_invs (ty := ty)
          (pv := .nat n) (bytes := 16 + 8 * max 1 (natToLimbs n).length)
          hrc hcl hpo hno hpcb hsth hhih hep hsbp hex hsh hres hbytes_le hwr_le hfr hns_f
          (by rw [hty_tobj]; decide) (by rw [hty_tobj]; rfl)
          hmeta hwc hle_rem hlb_rem hnatRep hp_obj hor
        exact onceCell_cont_wrap inv hfr hsteps (hprK rem' wr' h1 h2 h3 h4) hcont
    | scalar n =>
      unfold perceusValWf at hpvwf
      simp only [Bool.and_eq_true] at hpvwf
      rcases hpvwf with ⟨hfr, hsc⟩
      have hctx'_eq : ctx' = rf.ctx.bindOwned x ty := by
        unfold checkVal at hcv; cases hcv; rfl
      subst hctx'_eq
      unfold PRValWp at hpr
      have hvr : ValRep ty (.bits ty.width (.ofNat ty.width n))
          ⟨ty.toTTy, .ofNat ty.width n⟩ σ.objs := by
        simp only [ValRep, hsc, ↓reduceIte, ScalarRep]
        exact Or.inl ⟨.ofNat ty.width n, rfl, rfl⟩
      dsimp only [HVal.wp]
      exact let_nonPtr_wrap inv hfr hvr (fun h => absurd hsc (by simp [h])) hpr hcont
    | str s =>
      unfold perceusValWf at hpvwf
      obtain ⟨hfr, hstr_ok⟩ := Bool.and_eq_true _ _ |>.mp hpvwf
      simp only [Bool.and_eq_true, decide_eq_true_eq, lcTy_beq_iff] at hstr_ok
      rcases hstr_ok with ⟨⟨_, _⟩, hty_tobj⟩
      have hctx'_eq : ctx' = rf.ctx.bindOwned x ty false true false := by
        unfold checkVal at hcv; cases hcv; rfl
      subst hctx'_eq
      unfold PRValWp at hpr
      rcases hpr with ⟨hbs, hslen, hbytes_le, hwr_le, hprK⟩
      dsimp only [HVal.wp]
      refine ⟨hbs, hslen, Or.inr (Nat.le_trans hbytes_le hres.1),
        Nat.le_trans (by omega) hres.2.1, hrc.1.1.2.1, hrc.1.1.2.2.1,
        fun p st' objs' hmeta hwc hle_rem hlb_rem hstr_ex hor => ?_⟩
      obtain ⟨op, hop_m, hop_a, hop_wf, hop_can, hop_rc0, hop_pay, hop_len⟩ := hstr_ex
      have hstr_rep : ObjRep (.str s) p objs'
        := ⟨op, hop_m, hop_a, hop_wf, hop_can, hop_pay, hop_len⟩
      obtain ⟨rem', wr', h1, h2, h3, h4, hsteps⟩ := bind_onceCell_step_invs (ty := ty)
        (pv := .str s) (bytes := strAllocBytes (s.toUTF8.toList.length + 1))
        hrc hcl hpo hno hpcb hsth hhih hep hsbp hex hsh hres hbytes_le hwr_le hfr
        (by rw [hty_tobj]; rfl) (by rw [hty_tobj]; decide) (by rw [hty_tobj]; rfl)
        hmeta hwc hle_rem hlb_rem hstr_rep ⟨op, hop_m, hop_a, hop_wf, hop_rc0⟩ hor
      exact onceCell_cont_wrap inv hfr hsteps (hprK rem' wr' h1 h2 h3 h4) hcont
  | erased =>
    unfold perceusValWf at hpvwf
    simp only [Bool.and_eq_true] at hpvwf
    rcases hpvwf with ⟨hfr, ⟨hns, hnoobj⟩⟩
    have hns_f : ty.isScalar = false := by simpa using hns
    have hw64 : ty.width = 64 := ty_width_of_not_scalar hns_f
    have hctx'_eq : ctx' = rf.ctx.bindOwned x ty := by
      unfold checkVal at hcv; cases hcv; rfl
    subst hctx'_eq
    unfold PRValWp at hpr
    have hvr : ValRep ty .erased (Word.i64 1#64) σ.objs := by
      simp only [ValRep, hns_f, Bool.false_eq_true, ↓reduceIte]
      exact ⟨1#64, rfl, by simp [ObjRep], (fun h => by rw [h] at hnoobj; cases hnoobj),
        (fun _ => by decide)⟩
    have hw_eq : (⟨ty.toTTy, BitVec.ofNat ty.width (if ty.isScalar = true then 0 else 1)⟩ : Word) =
        Word.i64 1#64 := by
      simp only [LcTy.toTTy, Word.i64, hns_f, Bool.false_eq_true, ↓reduceIte]
      rw [hw64]
    dsimp only [HVal.wp]; simp only [hw_eq]
    exact let_nonPtr_wrap inv hfr hvr (fun _ => ⟨1#64, rfl, by decide⟩) hpr hcont
  | oproj i y => exact oproj_step hpvwf hcv hpr inv hcont
  | uproj i y => exact uproj_step hpvwf hsv hcv hpr inv hcont
  | sproj n off y => exact sproj_step hpvwf hsv hcv hpr inv hcont
  | isShared y => exact isShared_step hpvwf hcv hpr inv hcont
  | unbox y => exact unbox_step hpvwf hsv hcv hpr inv hcont
  | box t y => exact box_step hpvwf hsv hcv hpr inv hsbv hcont
  | ctor ci as => exact ctor_step hpvwf hsv hcv hpr inv hcont
  | fap f as =>
    have hinit : ∀ a ∈ as, argScalarInit sm a = true := by
      unfold valScalarWf at hsv
      exact List.all_eq_true.mp hsv
    cases hfind : (mkRcModEnv m).decls.find? (·.1 == f) with
    | some entry =>
      rcases entry with ⟨nm, borrows, pts, rty, isConst⟩
      exact fap_decl_step hmwf hcompat hfind hpvwf hinit hcv hpr hrc hcl hpo hno hpcb hsth hhih
        hep hsbv hsbp hex hsh hres
        (fun hK hctx1 hext1 henv1 hrho1 hother1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => by
          have hfr : binderFreshOwned rf.ctx x = true := by
            unfold perceusValWf at hpvwf; exact (Bool.and_eq_true _ _ |>.mp hpvwf).1
          have hhapp : ∃ ctx1, rf.ctx.applyArgs as borrows = .ok ctx1 ∧
              ctx' = ctx1.bindOwned x ty := by
            unfold checkVal at hcv
            have hncst : (isConst && as.isEmpty) = false := by
              unfold perceusValWf at hpvwf; simp [hfind] at hpvwf
              cases h : isConst && as.isEmpty <;> simp_all
            simp only [hfind, hncst, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
              Pure.pure, Except.pure] at hcv
            cases happ : rf.ctx.applyArgs as borrows with
            | error e => rw [happ] at hcv; cases hcv
            | ok ctx1 => rw [happ] at hcv; cases hcv; exact ⟨ctx1, rfl, rfl⟩
          rcases hhapp with ⟨ctx1, happ, hce⟩
          have hjsc' : JpsScopeIn ((jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map
              JpEntry.info) ctx' := by
            simp; rw [hce]
            exact jpsScopeIn_put (applyArgs_nodup hrc.2.1 happ)
              (jpsScopeIn_applyArgs hrc.2.1 happ hjsc)
          have hjok' := jpsOk_let_step hjok (by
            rw [hctx1, hce]
            exact ctx_step_props_applyArgs_bindOwned hrc.2.1 happ hfr ty) hother1 hext1
          exact hcont hK hctx1 henv1 hrho1 rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
            (shadowSmWf_filter_ne hsmwf) h12 h13 (by rw [hctx1]; exact hjsc') hjok' rfl) hx
    | none =>
      exact prim_step hfind hpvwf hinit hcv hpr hjok hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp
        hex hsh hsmwf hres hjsc hcont hx
  | pap _ _ | ap _ _ | reset _ _ | reuse _ _ _ _ =>
    exact False.elim (Bool.false_ne_true (Bool.and_eq_true _ _ |>.mp hpvwf).2)


theorem let_step {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {Jh : HJEnv} {Jp : PResJEnv} {Qp : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jpsOk : List JpEntry} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {rem wr rcr x : Nat}
    {ty : LcTy} {v : LcVal} {k : LcCode} {jumps : List (Nat × RcCtx)}
    (hmwf : ∀ d ∈ m.decls, !isPrimName d.name = true ∧ (d.params.map LcParam.id).Nodup)
    (hcompat : PRCallCompat m Δr Δh)
    (hcc : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx (.let_ x ty v k) =
      .ok jumps)
    (hpw : perceusCodeWf (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx sm
      (.let_ x ty v k) = true)
    (hpr : PRWp m (mkRcModEnv m) retTy Δr (jpsOk.map JpEntry.info) rf.ctx Jp ρP rem wr rcr
      Qp Xp (.let_ x ty v k))
    (hrc : RcInv rt rf σ) (hcl : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hep : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx) (hsbp : SharedBoolPreds rf.ctx)
    (hex : ExclCtorHeap rf) (hsmwf : ShadowSmWf sm) (hsh : ShadowOk sm rf.ctx ρP rf.envP)
    (hres : ResStateInv σ rem wr rcr) (hjsc : JpsScopeIn (jpsOk.map JpEntry.info) rf.ctx)
    (hjok : JpsOk rt rf0 σ0 Jp Jh jpsOk rf ρP jumps)
    (hjmut : ∀ e ∈ jpsOk, jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars
      (.let_ x ty v k) = true)
    (hpb : ∀ e ∈ jpsOk, ∀ pvs, e.PBody pvs)
    (hx : ∀ {c rem' wr' rcr' : Nat} {σ' : HState},
      Xp c rem' wr' rcr' → Xh (BitVec.ofNat 64 c) σ')
    (hk : ∀ {jpsOk' : List JpEntry} {rf' : RcFrame} {σ' : HState}
      {sm' : List (Nat × Nat × List Bool)} {ρP' : PValEnv} {rem' wr' rcr' : Nat},
      checkCode (mkRcModEnv m) retTy (jpsOk'.map JpEntry.info) rf'.ctx k = .ok jumps →
      perceusCodeWf (mkRcModEnv m) retTy (jpsOk'.map JpEntry.info) rf'.ctx sm' k = true →
      PRWp m (mkRcModEnv m) retTy Δr (jpsOk'.map JpEntry.info) rf'.ctx Jp ρP' rem' wr' rcr'
        Qp Xp k →
      RcInv rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx → NoRcCorrect rf'.ctx →
      ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → SharedBoolPreds rf'.ctx → ExclCtorHeap rf' →
      ShadowSmWf sm' → ShadowOk sm' rf'.ctx ρP' rf'.envP →
      ResStateInv σ' rem' wr' rcr' → JpsScopeIn (jpsOk'.map JpEntry.info) rf'.ctx →
      JpsOk rt rf0 σ0 Jp Jh jpsOk' rf' ρP' jumps →
      (∀ e ∈ jpsOk', jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true) →
      (∀ e ∈ jpsOk', ∀ pvs, e.PBody pvs) →
      HWp Δh rt retTy Jh rf'.envH Qh Xh k σ') :
    HWp Δh rt retTy Jh rf.envH Qh Xh (.let_ x ty v k) σ := by
  have hcc_eq : checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx (.let_ x ty v k) =
      (checkVal (mkRcModEnv m) rf.ctx x ty v).bind
        (fun ctx' => checkCode (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) ctx' k) := rfl
  rw [hcc_eq] at hcc
  cases hcv : checkVal (mkRcModEnv m) rf.ctx x ty v with
  | error e =>
    simp only [hcv, Except.bind] at hcc
    cases hcc
  | ok ctx' =>
    simp only [hcv, Except.bind] at hcc
    have hpw_eq : perceusCodeWf (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx sm
        (.let_ x ty v k) =
        (perceusValWf (mkRcModEnv m) rf.ctx x ty v && valScalarWf sm ty v &&
          match checkVal (mkRcModEnv m) rf.ctx x ty v with
          | .ok ctx1 => perceusCodeWf (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) ctx1
              (letNextMask x v sm) k
          | .error _ => false) := by
      cases v <;> rfl
    rw [hpw_eq, hcv, Bool.and_eq_true, Bool.and_eq_true] at hpw
    rcases hpw with ⟨⟨hpvwf, hsv⟩, hpw_k⟩
    have hpr_eq : PRWp m (mkRcModEnv m) retTy Δr (jpsOk.map JpEntry.info) rf.ctx Jp ρP rem wr rcr
        Qp Xp (.let_ x ty v k) =
        match checkVal (mkRcModEnv m) rf.ctx x ty v with
        | .ok ctx1 => PRValWp (mkRcModEnv m) Δr ρP ty v rem wr rcr
            (fun r rem' wr' rcr' =>
              PRWp m (mkRcModEnv m) retTy Δr (jpsOk.map JpEntry.info) ctx1 Jp (ρP.set x r)
                rem' wr' rcr' Qp Xp k) Xp
        | .error _ => False := rfl
    rw [hpr_eq, hcv] at hpr
    change HVal.wp Δh rt rf.envH ty v
      (fun r σ' => HWp Δh rt retTy Jh (rf.envH.set x ty r) Qh Xh k σ') Xh σ
    refine letVal_step hmwf hcompat hpvwf hsv hcv hpr hjok hrc hcl hpo hno hpcb hsth hhih hep
      hsbv hsbp hex hsh hsmwf hres hjsc (fun hK hctx1 henv1 hrho1 hsm1 h1 h2 h3 h4 h5 h6 h7 h8 h9
        h10 h11 h12 h13 h14 hjsc' hjok' hjmap => ?_) hx
    rw [← henv1]
    rw [← hsm1] at hpw_k
    have hjmut' : ∀ e ∈ jpsOk.map (fun e => { e with mutVars := x :: e.mutVars }),
        jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true := by
      intro e he
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      simpa [jpLiveNoMut, jpLiveNoMut._f] using hjmut e0 he0
    have hjmp : (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map JpEntry.info =
        jpsOk.map JpEntry.info := by simp
    have hpb' : ∀ e ∈ jpsOk.map (fun e => { e with mutVars := x :: e.mutVars }),
        ∀ pvs, e.PBody pvs := by
      intro e he pvs
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      exact hpb e0 he0 pvs
    rw [← hjmp] at hcc hpw_k hK
    subst hctx1; subst hrho1; subst hjmap
    exact hk hcc hpw_k hK h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hjsc' hjok' hjmut' hpb'

theorem lift_rcInvWith_mono {ct : CloTab} {rt : BitVec 64} {rf rf' : RcFrame}
    {σ σ' : HState} {x : Nat} {ty : LcTy} {pv_h : PVal} {rw : Word}
    (hrc : RcInvWith ct rt rf σ) (hcln' : HeapClean rt σ')
    (hpres : ∀ o ∈ σ.objs, o.Wf → ∃ o' ∈ σ'.objs, ObjDataEq o o')
    (hrc_e' : RcInv rt (eraseCloFrame rf') (eraseCloState σ'))
    (hstep_ctx : ∀ z, z ≠ x → (rf'.ctx.get? z).map (·.ty) = (rf.ctx.get? z).map (·.ty) ∧
      ((rf'.ctx.get? z).map RcVar.isLive = some true →
        (rf.ctx.get? z).map RcVar.isLive = some true))
    (henv_ne : ∀ z, z ≠ x → rf'.envP z = rf.envP z ∧ rf'.envH z = rf.envH z)
    (henv_x : rf'.envP x = some pv_h ∧ rf'.envH x = some (ty, rw) ∧
      (∀ vx ∈ rf'.ctx.vars, vx.id = x → vx.ty = ty)) (hvr_h : ValRepWith ct ty pv_h rw σ'.objs) :
    RcInvWith ct rt rf' σ' := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hnd' := hrc_e'.2.1
  refine rcInvWith_of_rcInv_erased hcln' hrc_e' fun u hu hlu => ?_
  by_cases hux : u.id = x
  · have hut : u.ty = ty := henv_x.2.2 u hu hux
    exact ⟨pv_h, rw, hux ▸ henv_x.1, hux ▸ hut ▸ henv_x.2.1, hut ▸ hvr_h⟩
  · have hgu' : rf'.ctx.get? u.id = some u := rcCtx_get?_of_mem (ctx := rf'.ctx) hnd' hu
    have hl0 := (hstep_ctx u.id hux).2 (by simp [hgu', hlu])
    cases hg0 : rf.ctx.get? u.id with
    | none => simp [hg0] at hl0
    | some u0 =>
      simp only [hg0, Option.map_some, Option.some.injEq] at hl0
      have hty_eq : u.ty = u0.ty := Option.some.inj (by
        have ht := (hstep_ctx u.id hux).1; rwa [hgu', hg0] at ht)
      obtain ⟨pu, wu, hPu, hHu, hvru, _⟩ :=
        (varInvWith_iff.mp (hrc_iff.2.2.2.1 u0 (RcCtx.get?_mem hg0).1)) hl0
      rw [(RcCtx.get?_mem hg0).2] at hPu hHu
      have hvru' : ValRepWith ct u.ty pu wu σ'.objs :=
        valRepWith_mono_pred
          (fun o ho howf _ => hpres o ho howf)
          (fun _ _ _ _ _ _ _ => trivial) (hty_eq ▸ hvru) (fun _ _ _ _ => trivial)
      exact ⟨pu, wu, (henv_ne u.id hux).1.trans hPu,
        (henv_ne u.id hux).2.trans (hty_eq ▸ hHu), hvru'⟩
theorem shadowOk_filter_set_same {sm : List (Nat × Nat × List Bool)} {ctx ctx' : RcCtx}
    {ρP envP : PValEnv} {x : Nat} {pv : PVal} (hnd' : (ctx'.vars.map RcVar.id).Nodup)
    (hsh : ShadowOk sm ctx ρP envP) (hstep_ctx : ∀ z, z ≠ x →
      ((ctx'.get? z).map RcVar.isLive = some true → (ctx.get? z).map RcVar.isLive = some true)) :
    ShadowOk (sm.filter (·.1 != x)) ctx' (ρP.set x pv) (envP.set x pv) := by
  intro u hu hlu
  by_cases hux : u.id = x
  · have his : isVarScalarInit (sm.filter (·.1 != x)) u.id = true := by
      rw [hux]; simp [isVarScalarInit]
    rw [his]; simp [PValEnv.set, hux]
  · have hgu' := rcCtx_get?_of_mem hnd' hu
    have hl0 := hstep_ctx u.id hux (by simp [hgu', hlu])
    cases hg0 : ctx.get? u.id with
    | none => simp [hg0] at hl0
    | some u0 =>
      simp only [hg0, Option.map_some, Option.some.injEq] at hl0
      have h0 := hsh u0 (RcCtx.get?_mem hg0).1 hl0
      rw [(RcCtx.get?_mem hg0).2] at h0
      have his : isVarScalarInit (sm.filter (·.1 != x)) u.id = isVarScalarInit sm u.id := by
        simp only [isVarScalarInit, List.all_filter]; congr 1; ext e
        by_cases hex : e.1 = x <;> simp [hex, Ne.symm hux]
      rw [his]; simp only [PValEnv.set, hux, ↓reduceIte]
      by_cases hisu : isVarScalarInit sm u.id = true
      · simp only [hisu, ↓reduceIte] at h0 ⊢; exact h0
      · simp only [hisu, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
        rw [find?_filter_ne sm hux]; exact h0
theorem checkVal_nondecl_binds_x {env : RcModEnv} {ctx ctx' : RcCtx} {x : Nat}
    {ty : LcTy} {v : LcVal} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hpvwf : perceusValWf env ctx x ty v = true) (hcv : checkVal env ctx x ty v = .ok ctx') :
    ∃ vx ∈ ctx'.vars, vx.id = x ∧ vx.ty = ty ∧ vx.isLive = true := by
  have hput_live : ∀ (c : RcCtx) (excl pers rtok : Bool), (c.vars.map RcVar.id).Nodup →
      ∃ vx ∈ (c.bindOwned x ty excl pers rtok).vars, vx.id = x ∧ vx.ty = ty ∧ vx.isLive = true := by
    intro c excl pers rtok hndc
    cases hn : ty.needsRc <;> cases pers <;> cases rtok <;>
      refine ⟨_, (RcCtx.put_mem_iff hndc).mpr (Or.inl rfl), rfl, rfl, ?_⟩ <;>
      simp [RcVar.isLive, hn]
  have hbor_live : ∀ (c : RcCtx) (p? : Option Nat) (pers : Bool), (c.vars.map RcVar.id).Nodup →
      ∃ vx ∈ (c.bindBorrowed x ty p? pers).vars, vx.id = x ∧ vx.ty = ty ∧ vx.isLive = true := by
    intro c p? pers hndc
    cases hn : ty.needsRc <;> cases pers <;>
      refine ⟨_, (RcCtx.put_mem_iff hndc).mpr (Or.inl rfl), rfl, rfl, ?_⟩ <;>
      simp [RcVar.isLive, hn]
  cases v with
  | lit l =>
    unfold checkVal at hcv
    cases l with
    | nat n =>
      by_cases h1 : (!ty.needsRc) = true
      · simp [h1, pure, Except.pure] at hcv; subst hcv; exact hput_live ctx false false false hnd
      · by_cases h2 : n < 2 ^ 63 <;> simp [h1, h2, pure, Except.pure] at hcv <;> subst hcv <;>
          exact hput_live ctx false _ false hnd
    | scalar _ => cases hcv; exact hput_live ctx false false false hnd
    | str _ => cases hcv; exact hput_live ctx false true false hnd
  | erased => unfold checkVal at hcv; cases hcv; exact hput_live ctx false false false hnd
  | ctor ci as =>
    unfold checkVal at hcv
    by_cases hsc : ci.isScalar = true
    · simp [hsc, pure, Except.pure] at hcv; subst hcv; exact hput_live ctx false false false hnd
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hcv
      cases ha : ctx.applyArgs as (List.replicate as.length false) with
      | error _ => rw [ha] at hcv; cases hcv
      | ok c1 =>
        rw [ha] at hcv; cases hcv
        exact hput_live c1 true false false (applyArgs_nodup hnd ha)
  | oproj _ obj =>
    unfold checkVal at hcv
    cases hp : ctx.projBacking obj with
    | error _ => simp [hp, bind, Except.bind] at hcv
    | ok bp =>
      rcases bp with ⟨p?, pers⟩
      simp [hp, bind, Except.bind, pure, Except.pure] at hcv; subst hcv
      exact hbor_live ctx p? pers hnd
  | uproj _ obj | sproj _ _ obj | unbox obj =>
    unfold checkVal at hcv
    cases hc : ctx.checkLive obj with
    | error _ => simp [hc, bind, Except.bind] at hcv
    | ok _ =>
      simp [hc, bind, Except.bind, pure, Except.pure] at hcv; subst hcv
      exact hput_live ctx false false false hnd
  | box t obj =>
    dsimp only [checkVal] at hcv
    by_cases ht_ns : (!t.isScalar) = true
    · rw [ite_eq_left ht_ns] at hcv; cases hcv
    · rw [ite_eq_right ht_ns] at hcv
      by_cases hty_sc : ty.isScalar = true
      · rw [ite_eq_left hty_sc] at hcv; cases hcv
      · rw [ite_eq_right hty_sc] at hcv
        cases hgy : ctx.get? obj with
        | none => rw [hgy] at hcv; cases hcv
        | some vy =>
          rw [hgy] at hcv; dsimp only at hcv
          by_cases hdead : (!vy.isLive) = true
          · rw [ite_eq_left hdead] at hcv; cases hcv
          · rw [ite_eq_right hdead] at hcv
            by_cases hmis : (!vy.ty.isScalar || vy.ty.width != t.width) = true
            · rw [ite_eq_left hmis] at hcv; cases hcv
            · rw [ite_eq_right hmis] at hcv
              by_cases hbig_nr :
                  ((t == .uint64 || t == .usize || t == .float) && !ty.needsRc) = true
              · rw [ite_eq_left hbig_nr] at hcv; cases hcv
              · rw [ite_eq_right hbig_nr] at hcv
                by_cases hsm_obj :
                    (!(t == .uint64 || t == .usize || t == .float) && ty == .object) = true
                · rw [ite_eq_left hsm_obj] at hcv; cases hcv
                · rw [ite_eq_right hsm_obj] at hcv
                  cases hcv
                  exact hput_live ctx (t == .uint64 || t == .usize || t == .float) false false hnd
  | isShared obj =>
    unfold checkVal at hcv
    cases hc : ctx.checkLive obj with
    | error _ => simp [hc, bind, Except.bind] at hcv
    | ok _ =>
      simp [hc, bind, Except.bind, pure, Except.pure] at hcv; subst hcv
      obtain ⟨vx, hvxm, hid, hty, hlv⟩ := hput_live ctx false false false hnd
      exact ⟨vx, hvxm, hid, hty, hlv⟩
  | fap f as =>
    unfold checkVal at hcv
    cases hfd : env.decls.find? (·.1 == f) with
    | some di =>
      rcases di with ⟨_, brs, _, _, isC⟩; simp only [hfd] at hcv
      by_cases hc : (isC && as.isEmpty) = true
      · simp [hc, pure, Except.pure] at hcv; subst hcv; exact hput_live ctx false true false hnd
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hcv
        cases ha : ctx.applyArgs as brs with
        | error _ => rw [ha] at hcv; cases hcv
        | ok c1 =>
          rw [ha] at hcv; cases hcv
          exact hput_live c1 false false false (applyArgs_nodup hnd ha)
    | none =>
      simp only [hfd] at hcv
      cases hsig : primRcSig f as.length with
      | none => simp [hsig] at hcv
      | some sr =>
        rcases sr with ⟨brs, rk⟩; simp only [hsig, bind, Except.bind] at hcv
        cases ha : ctx.applyArgs as brs with
        | error _ => rw [ha] at hcv; cases hcv
        | ok c1 =>
          rw [ha] at hcv; have hnd1 := applyArgs_nodup hnd ha
          cases rk with
          | owned =>
            simp [pure, Except.pure] at hcv; subst hcv
            exact hput_live c1 false false false hnd1
          | persistent =>
            simp [pure, Except.pure] at hcv; subst hcv
            exact hput_live c1 false true false hnd1
          | borrowed idx =>
            dsimp only at hcv
            cases hget : as[idx]? with
            | none =>
              rw [hget] at hcv; simp [pure, Except.pure] at hcv; subst hcv
              exact hbor_live c1 none false hnd1
            | some ai =>
              rw [hget] at hcv
              cases ai with
              | erased =>
                simp [pure, Except.pure] at hcv; subst hcv
                exact hbor_live c1 none false hnd1
              | var src =>
                dsimp only at hcv
                cases hp : c1.projBacking src with
                | error _ => rw [hp] at hcv; cases hcv
                | ok bp =>
                  rcases bp with ⟨p?, pers⟩; rw [hp] at hcv
                  simp [pure, Except.pure] at hcv; subst hcv; exact hbor_live c1 p? pers hnd1
  | pap _ _ | ap _ _ | reset _ _ | reuse _ _ _ _ =>
    exact False.elim (Bool.false_ne_true (Bool.and_eq_true _ _ |>.mp hpvwf).2)
theorem unerase_let_frame {ct : CloTab} {rt : BitVec 64} {rf0 rf rf'_e : RcFrame}
    {σ0 σ σ' : HState} {sm' : List (Nat × Nat × List Bool)} {ρP : PValEnv}
    {x : Nat} {ty : LcTy} {pv pv_h : PVal} {rw : Word} {rem' wr' rcr' : Nat}
    (hrc : RcInvWith ct rt rf σ) (hep : EntryPres rf0 σ0 rf σ)
    (hwf_σ' : ∀ o' ∈ σ'.objs, o'.Wf)
    (hpres : ∀ o ∈ σ.objs, o.Wf → ∃ o' ∈ σ'.objs, ObjDataEq o o')
    (hdeq_lift : ∀ q ∈ σ.objs, ∀ q' ∈ σ'.objs,
      ObjDataEq (eraseCloObj q) (eraseCloObj q') → ObjDataEq q q')
    (hstep_ctx : ∀ z, z ≠ x → (rf'_e.ctx.get? z).map (·.ty) = (rf.ctx.get? z).map (·.ty) ∧
      ((rf'_e.ctx.get? z).map RcVar.isLive = some true →
        (rf.ctx.get? z).map RcVar.isLive = some true))
    (hx_ty : ∀ vx ∈ rf'_e.ctx.vars, vx.id = x → vx.ty = ty)
    (henvH : rf'_e.envH = rf.envH.set x ty rw) (hrc_e' : RcInv rt rf'_e (eraseCloState σ'))
    (hpcb_e' : ParentChildBacked rf'_e (eraseCloState σ').objs)
    (hsth_e' : SharedTargetsHeap rf'_e)
    (hhih_e' : HandlesInHeap (rf'_e.extH ++ rf'_e.ghostH) (eraseCloState σ').objs)
    (hep_e' : EntryPres (eraseCloFrame rf) (eraseCloState σ) rf'_e (eraseCloState σ'))
    (hex_e' : ExclCtorHeap rf'_e)
    (hsh_e' : ShadowOk sm' rf'_e.ctx ((eraseCloEnvP ρP).set x (eraseCloPVal pv)) rf'_e.envP)
    (hres_e' : ResStateInv (eraseCloState σ') rem' wr' rcr')
    (hvr_h : ValRepWith ct ty pv_h rw σ'.objs)
    (hsh' : ShadowOk sm' rf'_e.ctx (ρP.set x pv) (rf.envP.set x pv_h)) :
    let rf' : RcFrame := { rf'_e with envP := rf.envP.set x pv_h }
    rf'.extH = rf.extH ∧
    RcInvWith ct rt rf' σ' ∧ ParentChildBacked rf' σ'.objs ∧ SharedTargetsHeap rf' ∧
    HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs ∧ EntryPres rf0 σ0 rf' σ' ∧
    ExclCtorHeap rf' ∧ ShadowOk sm' rf'.ctx (ρP.set x pv) rf'.envP ∧
    ResStateInv σ' rem' wr' rcr' := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hcln' : HeapClean rt σ' := heapClean_of_erased_wf hwf_σ' hrc_e'.1
  let rf' : RcFrame := { rf'_e with envP := rf.envP.set x pv_h }
  have htag_agree : ∀ u ∈ rf'_e.ctx.vars, u.isLive = true →
      (rf'_e.envP u.id).bind PVal.tag? = (rf'.envP u.id).bind PVal.tag? ∧
      (∀ cidx fs sc, rf'.envP u.id = some (.ctor cidx fs sc) →
        ∃ fs_e sc_e, rf'_e.envP u.id = some (.ctor cidx fs_e sc_e)) := by
    intro u hu hlu
    have hs1 := hsh_e' u hu hlu
    have hs2 := hsh' u hu hlu
    have hρ_eq : ((eraseCloEnvP ρP).set x (eraseCloPVal pv)) u.id =
        ((ρP.set x pv) u.id).map eraseCloPVal := by
      rw [← eraseCloEnvP_set]; rfl
    by_cases his : isVarScalarInit sm' u.id = true
    · simp only [his, ↓reduceIte] at hs1 hs2
      dsimp only [rf']; rw [← hs1, ← hs2, hρ_eq]
      refine ⟨?_, fun cidx fs sc hctor => ?_⟩
      · cases (ρP.set x pv) u.id with
        | none => rfl
        | some p0 => exact eraseCloPVal_tag? p0
      · rw [hctor]; exact ⟨eraseCloPVals fs, sc, rfl⟩
    · simp only [his, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
      rcases hs1 with ⟨_, _, _, c1, fs1, _, sc1, hρ1, he1, _⟩
      rcases hs2 with ⟨_, _, _, c2, fs2, _, sc2, hρ2, he2, _⟩
      rw [hρ_eq, hρ2] at hρ1
      dsimp only [Option.map, eraseCloPVal] at hρ1
      injection hρ1 with hc_eq; injection hc_eq with hc12 _ _
      subst hc12; dsimp only [rf']; rw [he1, he2]
      refine ⟨rfl, fun _ _ _ h => ?_⟩
      injection h with h; injection h with h _ _; subst h; exact ⟨fs1, sc1, rfl⟩
  have hspi_er : SharedPredInv (eraseCloFrame rf') (eraseCloState σ').objs := by
    intro pr hpr vb vt hgb hgt hbl hno_t hps_t
    have h0 := hrc_e'.2.2.2.2 pr hpr vb vt hgb hgt hbl hno_t hps_t
    have hvb_m := (RcCtx.get?_mem hgb).1
    have hvb_id := (RcCtx.get?_mem hgb).2
    have hteq : ((eraseCloFrame rf').envP pr.1).bind PVal.tag? =
        (rf'_e.envP pr.1).bind PVal.tag? := by
      have ha := (htag_agree vb hvb_m hbl).1
      rw [hvb_id] at ha
      rw [ha]; dsimp only [eraseCloFrame, eraseCloEnvP]
      cases rf'.envP pr.1 with
      | none => rfl
      | some p0 => exact eraseCloPVal_tag? p0
    dsimp only [rf'] at hteq ⊢
    rwa [hteq]
  have hrc_er' : RcInv rt (eraseCloFrame rf') (eraseCloState σ') := by
    refine ⟨hrc_e'.1, hrc_e'.2.1, hrc_e'.2.2.1, fun v hv hlv => ?_, hspi_er⟩
    obtain ⟨pv_v, w_v, _, hH_v, hvr_v, hnon_v⟩ := hrc_e'.2.2.2.1 v hv hlv
    by_cases hvx : v.id = x
    · have hvt : v.ty = ty := hx_ty v hv hvx
      have hw_eq : w_v = rw := by
        rw [henvH, hvx] at hH_v; simp [HValEnv.set] at hH_v; exact hH_v.2.symm
      rw [hw_eq] at hH_v hnon_v
      exact ⟨eraseCloPVal pv_h, rw,
        by dsimp only [eraseCloFrame, eraseCloEnvP, rf']; simp [hvx, PValEnv.set],
        hH_v, hvt ▸ valRep_eraseClo hvr_h, hnon_v⟩
    · have hgu' : rf'_e.ctx.get? v.id = some v := rcCtx_get?_of_mem hrc_e'.2.1 hv
      have hl0 := (hstep_ctx v.id hvx).2 (by simp [hgu', hlv])
      cases hg0 : rf.ctx.get? v.id with
      | none => simp [hg0] at hl0
      | some v0 =>
        simp only [hg0, Option.map_some, Option.some.injEq] at hl0
        have hty_eq : v.ty = v0.ty := Option.some.inj (by
          have ht := (hstep_ctx v.id hvx).1; rwa [hgu', hg0] at ht)
        obtain ⟨pv0, w0, hP0, hH0, hvr0, _⟩ :=
          (varInvWith_iff.mp (hrc_iff.2.2.2.1 v0 (RcCtx.get?_mem hg0).1)) hl0
        rw [(RcCtx.get?_mem hg0).2] at hP0 hH0
        have hw_eq : w_v = w0 := by
          have hh := hH_v
          rw [henvH] at hh; simp [HValEnv.set, hvx] at hh
          rw [hH0] at hh; injection hh with hp; exact (congrArg Prod.snd hp).symm
        rw [hw_eq] at hH_v hnon_v
        have hvr0' : ValRepWith ct v.ty pv0 w0 σ'.objs :=
          valRepWith_mono_pred
            (fun o ho howf _ => hpres o ho howf)
            (fun _ _ _ _ _ _ _ => trivial) (hty_eq ▸ hvr0) (fun _ _ _ _ => trivial)
        exact ⟨eraseCloPVal pv0, w0,
          by dsimp only [eraseCloFrame, eraseCloEnvP, rf']; simp [PValEnv.set, hvx, hP0],
          hH_v, valRep_eraseClo hvr0', hnon_v⟩
  have hrc' : RcInvWith ct rt rf' σ' :=
    lift_rcInvWith_mono hrc hcln' hpres hrc_er' hstep_ctx
      (fun z hz => ⟨by simp [rf', PValEnv.set, hz], by rw [henvH]; simp [HValEnv.set, hz]⟩)
      ⟨by simp [rf', PValEnv.set], by dsimp only [rf']; rw [henvH]; simp [HValEnv.set], hx_ty⟩
      hvr_h
  have hep_step_e : EntryPres (eraseCloFrame rf) (eraseCloState σ)
      (eraseCloFrame rf') (eraseCloState σ') :=
    ⟨hep_e'.1, hep_e'.2.1, hep_e'.2.2⟩
  have hep_step : EntryPres rf σ rf' σ' :=
    entryPres_of_erased_step hrc_iff.1.1.2.1 hwf_σ' hdeq_lift hep_step_e
  have hex' : ExclCtorHeap rf' := by
    intro u hu hlu hexu hnou hpsu cidx fs sc hPu
    obtain ⟨fs_e, sc_e, hPu_e⟩ := (htag_agree u hu hlu).2 cidx fs sc hPu
    exact hex_e' u hu hlu hexu hnou hpsu cidx fs_e sc_e hPu_e
  exact ⟨hep_e'.2.2.1, hrc',
    parentChildBacked_eraseClo_iff.mp (show ParentChildBacked (eraseCloFrame rf') _ from hpcb_e'),
    hsth_e', handlesInHeap_eraseCloObj_iff.mp hhih_e',
    entryPres_trans hrc_iff.1.1.2.1 hrc_iff.1.2 hep hep_step,
    hex', hsh', resStateInv_eraseCloState_iff.mp hres_e'⟩
theorem prValWp_nondecl_eraseClo {env : RcModEnv} {Δr : PResEnv} {ctx : RcCtx}
    {ρP : PValEnv} {x : Nat} {ty : LcTy} {v : LcVal} {rem wr rcr : Nat}
    {K : PResPost} {Xp : PResXPost} (hpvwf : perceusValWf env ctx x ty v = true)
    (hnondecl : ∀ f as, v = .fap f as →
      env.decls.find? (·.1 == f) = none ∧ f ≠ "outOfBounds._redArg")
    (hpr : PRValWp env Δr ρP ty v rem wr rcr K Xp) :
    PRValWp env PResEnv.bot (eraseCloEnvP ρP) ty v rem wr rcr
      (fun pv_e rem' wr' rcr' =>
        ∃ pv, eraseCloPVal pv = pv_e ∧ K pv rem' wr' rcr' ∧ nondeclValTag ρP ty v pv) Xp := by
  cases v with
  | lit l =>
    cases l with
    | nat n =>
      dsimp only [PRValWp] at hpr ⊢
      by_cases hn : n < 2 ^ 63
      · simp only [hn, ↓reduceIte] at hpr ⊢; exact ⟨.nat n, rfl, hpr, rfl⟩
      · simp only [hn, ↓reduceIte] at hpr ⊢
        exact ⟨hpr.1, hpr.2.1, hpr.2.2.1, fun r' w' a1 a2 a3 a4 =>
          ⟨.nat n, rfl, hpr.2.2.2 r' w' a1 a2 a3 a4, rfl⟩⟩
    | scalar n => exact ⟨.bits ty.width (BitVec.ofNat ty.width n), rfl, hpr, rfl⟩
    | str s =>
      dsimp only [PRValWp] at hpr ⊢
      exact ⟨hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, fun r' w' a1 a2 a3 a4 =>
        ⟨.str s, rfl, hpr.2.2.2.2 r' w' a1 a2 a3 a4, rfl⟩⟩
  | erased => exact ⟨.erased, rfl, hpr, rfl⟩
  | ctor ci as =>
    dsimp only [PRValWp] at hpr ⊢; rw [eraseCloEnvP_evalArgs]
    cases hevp : ρP.evalArgs as with
    | none => simp [hevp] at hpr
    | some pvs =>
      simp only [hevp, Option.map_some] at hpr ⊢
      by_cases hsc : ci.isScalar = true
      · simp only [PVal.mkCtor, hsc, ↓reduceIte] at hpr ⊢
        by_cases hts : ty.isScalar = true <;> simp only [hts, ↓reduceIte] at hpr ⊢
        · exact ⟨_, rfl, hpr, by simp [nondeclValTag, hsc, noCloRec]⟩
        · exact ⟨_, rfl, hpr, by simp [nondeclValTag, hsc, noCloRec]⟩
      · simp only [PVal.mkCtor, hsc, Bool.false_eq_true, ↓reduceIte, List.length_map] at hpr ⊢
        by_cases hsz : (pvs.length == ci.size) = true
        · simp only [hsz, ↓reduceIte] at hpr ⊢
          exact ⟨hpr.1, hpr.2.1, _, by simp [eraseCloPVal, eraseCloPVals_eq_map], hpr.2.2,
            by simp [nondeclValTag, hsc, hevp, beq_iff_eq.mp hsz]⟩
        · simp [hsz] at hpr
  | oproj i y =>
    dsimp only [PRValWp, eraseCloEnvP] at hpr ⊢
    cases hy : ρP y with
    | none => simp [hy] at hpr
    | some yv =>
      cases yv <;> simp [hy, PVal.getObj?] at hpr
      case ctor cidx fs sc =>
        cases hfi : fs[i]? with
        | none => simp [hfi] at hpr
        | some pv =>
          simp only [hfi] at hpr
          have hfi_e : (eraseCloPVals fs)[i]? = some (eraseCloPVal pv) := by
            rw [eraseCloPVals_eq_map, List.getElem?_map, hfi]; rfl
          simp [eraseCloPVal, PVal.getObj?, hfi_e]
          exact ⟨pv, rfl, hpr, by simp [nondeclValTag, hy, PVal.getObj?, hfi]⟩
  | uproj i y =>
    dsimp only [PRValWp, eraseCloEnvP] at hpr ⊢
    cases hy : ρP y with
    | none => simp [hy] at hpr
    | some yv =>
      cases yv <;> try (simp [hy, PVal.getUsize?] at hpr; done)
      case ctor cidx fs sc =>
        simp only [hy, Option.map_some, Option.bind_some, eraseCloPVal, PVal.getUsize?,
          eraseCloPVals_length] at hpr ⊢
        by_cases h1 : fs.length ≤ i <;> by_cases h2 : 8 * (i - fs.length) + 8 ≤ sc.length <;>
          simp only [h1, h2, ↓reduceIte] at hpr ⊢
        exact ⟨_, rfl, hpr, rfl⟩
  | sproj n off y =>
    dsimp only [PRValWp, eraseCloEnvP] at hpr ⊢
    cases hy : ρP y with
    | none => simp [hy] at hpr
    | some yv =>
      cases yv <;> try (simp [hy, PVal.getScalar?] at hpr; done)
      case ctor cidx fs sc =>
        simp only [hy, Option.map_some, Option.bind_some, eraseCloPVal, PVal.getScalar?,
          eraseCloPVals_length] at hpr ⊢
        by_cases h1 : fs.length ≤ n <;>
          by_cases h2 : 8 * (n - fs.length) + off + ty.toTTy.bytes ≤ sc.length <;>
          simp only [h1, h2, ↓reduceIte] at hpr ⊢
        exact ⟨_, rfl, hpr, rfl⟩
  | box t y =>
    have htsc : t.isScalar = true := by
      unfold perceusValWf at hpvwf; exact ((Bool.and_eq_true _ _).mp hpvwf).2 |>
        (Bool.and_eq_true _ _).mp |>.1
    dsimp only [PRValWp, eraseCloEnvP] at hpr ⊢
    cases hy : ρP y with
    | none => simp [hy] at hpr
    | some yv =>
      simp only [hy, Option.map_some, Option.bind_some] at hpr ⊢
      have hbox_eq : (eraseCloPVal yv).box t = yv.box t ∧
          ∀ r, yv.box t = some r → noCloRec r = true := by
        cases t <;> try (cases htsc; done)
        all_goals (
          cases yv with
          | ctor c fs sc =>
            cases fs with
            | nil => cases sc <;> simp [eraseCloPVal, eraseCloPVals, PVal.box, noCloRec]
            | cons _ _ => simp [eraseCloPVal, eraseCloPVals, PVal.box]
          | _ => simp [eraseCloPVal, PVal.box, noCloRec])
      rw [hbox_eq.1]
      cases hb : yv.box t with
      | none => simp [hb] at hpr
      | some r =>
        have hnc := hbox_eq.2 r hb
        simp only [hb] at hpr ⊢
        by_cases hbig : (t == .uint64 || t == .usize || t == .float) = true
        · simp only [hbig, ↓reduceIte] at hpr ⊢
          exact ⟨hpr.1, hpr.2.1, r, eraseCloPVal_of_noCloRec hnc, hpr.2.2, hnc⟩
        · simp only [hbig, Bool.false_eq_true, ↓reduceIte] at hpr ⊢
          exact ⟨r, eraseCloPVal_of_noCloRec hnc, hpr, hnc⟩
  | unbox y =>
    dsimp only [PRValWp, eraseCloEnvP] at hpr ⊢
    cases hy : ρP y with
    | none => simp [hy] at hpr
    | some yv =>
      cases hub : yv.unbox ty with
      | none => simp [hy, hub] at hpr
      | some r =>
        simp only [hy, Option.bind_some, hub] at hpr
        have hno_yv : noCloRec yv = true := by
          cases yv with
          | ctor c fs sc =>
            cases fs <;> cases sc <;> simp [PVal.unbox] at hub; rfl
          | str _ | arr _ | barr _ | int _ | clo _ _ _ => simp [PVal.unbox] at hub
          | _ => rfl
        have hno_r : noCloRec r = true := by
          cases yv <;> simp [PVal.unbox] at hub <;> try (subst hub; rfl)
          case ctor c fs sc =>
            cases fs <;> cases sc <;> simp at hub; subst hub; rfl
        simp only [Option.map_some, eraseCloPVal_of_noCloRec hno_yv, Option.bind_some, hub]
        exact ⟨hpr.1, r, eraseCloPVal_of_noCloRec hno_r, hpr.2, hno_r⟩
  | isShared y =>
    dsimp only [PRValWp, eraseCloEnvP] at hpr ⊢
    cases hy : ρP y with
    | none => simp [hy] at hpr
    | some yv =>
      simp only [hy, Option.map_some, isTaggedPVal_eraseCloPVal] at hpr ⊢
      exact ⟨hpr.1, fun b => ⟨.bool b, rfl, hpr.2 b, rfl⟩⟩
  | fap f as =>
    obtain ⟨hnone, hne_oob⟩ := hnondecl f as rfl
    dsimp only [PRValWp] at hpr ⊢; rw [eraseCloEnvP_evalArgs]
    cases hevp : ρP.evalArgs as with
    | none => simp [hevp] at hpr
    | some pvs =>
      have hfind_f : (env.decls.find? (·.1 == f)).isSome = false := by simp [hnone]
      have hoob_f : (f == "outOfBounds._redArg") = false := beq_false_of_ne hne_oob
      simp only [hevp, Option.map_some, hfind_f, hoob_f, Bool.false_eq_true, ↓reduceIte] at hpr ⊢
      rcases hpr with ⟨hpprim, hm⟩
      cases hpval : primP f pvs with
      | none => simp [hpval] at hm
      | some pv_res =>
        simp only [hpval] at hm
        have hpw : perceusPrimWf f as.length = true := by
          unfold perceusValWf at hpvwf; simp only [hnone, Bool.and_eq_true] at hpvwf
          exact hpvwf.2.1.1.1.1.1
        have hpvs_len : pvs.length = as.length := by
          have aux : ∀ (xs : List LcArg) (ys : List PVal),
              ρP.evalArgs xs = some ys → ys.length = xs.length := by
            intro xs; induction xs with
            | nil => intro ys h; simp [PValEnv.evalArgs] at h; subst h; rfl
            | cons u us ih =>
              intro ys h; simp only [PValEnv.evalArgs] at h
              cases h1 : ρP.evalArg u <;> cases h2 : ρP.evalArgs us <;> simp [h1, h2] at h
              subst h; simp [ih _ h2]
          exact aux as pvs hevp
        obtain ⟨hsafe_e, hpval_e, hnc⟩ := primP_eraseClo hpw hpvs_len hm.1 hpval
        rw [hpval_e]
        refine ⟨hpprim, hsafe_e, pv_res, rfl, hm.2, ?_⟩
        unfold nondeclValTag
        by_cases h1 : (f == "Array.get!InternalBorrowed") = true
        · simp [h1, hevp, hm.1, hpval]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (f == "Array.propagateMark" || f == "ByteArray.propagateMark" ||
              f == "String.propagateMark") = true
          · simp only [h2, ↓reduceIte]
            refine ⟨pvs, hevp, ?_⟩
            simp only [Bool.or_eq_true, beq_iff_eq] at h2
            rcases h2 with (rfl | rfl) | rfl
            · rcases pvs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨ys, _ | _⟩⟩⟩⟩ <;>
                try (rw [← hpvs_len] at hpw; cases hpw)
              change some ys = some pv_res at hpval; cases hpval; rfl
            · rcases pvs with _ | ⟨_, _ | ⟨ys, _ | _⟩⟩ <;>
                try (rw [← hpvs_len] at hpw; cases hpw)
              change some ys = some pv_res at hpval; cases hpval; rfl
            · rcases pvs with _ | ⟨_, _ | ⟨ys, _ | _⟩⟩ <;>
                try (rw [← hpvs_len] at hpw; cases hpw)
              change some ys = some pv_res at hpval; cases hpval; rfl
          · have h2f : (f == "Array.propagateMark" || f == "ByteArray.propagateMark" ||
                f == "String.propagateMark") = false := Bool.eq_false_iff.mpr h2
            simp only [h2f, Bool.false_eq_true, ↓reduceIte]
            exact hnc (fun heq => h1 (beq_iff_eq.mpr heq)) h2f
  | pap _ _ | ap _ _ | reset _ _ | reuse _ _ _ _ =>
    exact False.elim (Bool.false_ne_true (Bool.and_eq_true _ _ |>.mp hpvwf).2)
@[simp] private theorem lcTy_beq_eq {t1 t2 : LcTy} : (t1 == t2) = true ↔ t1 = t2 := by
  cases t1 <;> cases t2 <;> decide
theorem hval_wp_fap_prim_unerase {m : LcModule} {ct : CloTab} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {rf : RcFrame} {σ : HState} {sm : List (Nat × Nat × List Bool)}
    {ρP : PValEnv} {rem wr rcr x : Nat} {ty : LcTy} {f : String} {as : List LcArg} {ctx' : RcCtx}
    {K : PResPost} {Xp : PResXPost} {Kh_e Kh : HPost} {Xh : HXPost}
    (hfind : (mkRcModEnv m).decls.find? (·.1 == f) = none)
    (hne_oob : f ≠ "outOfBounds._redArg")
    (hpvwf : perceusValWf (mkRcModEnv m) rf.ctx x ty (.fap f as) = true)
    (hsv : valScalarWf sm ty (.fap f as) = true)
    (hcv : checkVal (mkRcModEnv m) rf.ctx x ty (.fap f as) = .ok ctx')
    (hpr : PRValWp (mkRcModEnv m) Δr ρP ty (.fap f as) rem wr rcr K Xp)
    (hrc : RcInvWith ct rt rf σ) (hcl : CleanVars rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hsbp : SharedBoolPreds rf.ctx)
    (hsh : ShadowOk sm rf.ctx ρP rf.envP) (hKe : ∀ rw σ'_e, Kh_e rw σ'_e → ∀ (σ' : HState),
        σ'_e = eraseCloState σ' → (∀ o ∈ σ.objs, o ∈ σ'.objs) →
        (∀ o' ∈ σ'.objs, o' ∈ σ.objs ∨ o'.tag ≠ closureTag) →
        (∀ pv, (∀ o_e ∈ (eraseCloState σ').objs, o_e.Wf) → nondeclValTag ρP ty (.fap f as) pv →
          (noCloRec pv = true ∧ ∀ ci args, (.fap f as : LcVal) = .ctor ci args →
            ci.isScalar = true) ∨ ∃ pv_h, ValRepWith ct ty pv_h rw σ'.objs ∧
            ShadowOk (letNextMask x (.fap f as) sm) ctx' (ρP.set x pv) (rf.envP.set x pv_h)) →
        Kh rw σ')
    (hwp : HVal.wp HEnv.bot rt rf.envH ty (.fap f as) Kh_e (fun c _ => Xh c σ) (eraseCloState σ)) :
    HVal.wp Δh rt rf.envH ty (.fap f as) Kh Xh σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hstep_ag := checkVal_step_agree hrc_iff.2.1 hcv hpvwf
  have hnd_ctx' : (ctx'.vars.map RcVar.id).Nodup :=
    (checkVal_static_invs (ctxStaticInv_of hrc_iff.2.1 hcl hno hsbp) hpvwf hcv).1.1
  have hpvwf0 := hpvwf
  unfold perceusValWf at hpvwf0; simp only [hfind, Bool.and_eq_true] at hpvwf0
  rcases hpvwf0 with ⟨_, ⟨⟨⟨⟨⟨hpw, hpretw⟩, hpaw⟩, hpm_ty⟩, _⟩, _⟩⟩
  have hlive : ∀ a ∈ as, a = .erased ∨
      ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true := by
    unfold checkVal at hcv; simp only [hfind] at hcv
    cases hsig : primRcSig f as.length with
    | none => simp [hsig] at hcv
    | some sr =>
      rcases sr with ⟨brs, rk⟩; simp only [hsig, Bind.bind, Except.bind] at hcv
      cases ha : rf.ctx.applyArgs as brs with
      | error _ => rw [ha] at hcv; cases hcv
      | ok c1 => exact applyArgs_var_live hrc_iff.2.1 hcl ha
  have hl_eval : ∀ a ∈ as, argIsLiveHo rf.ctx a := by
    intro a ha
    rcases hlive a ha with rfl | ⟨z, v, rfl, hgz, hlv⟩
    · trivial
    · exact ⟨v, hgz, hlv⟩
  dsimp only [PRValWp] at hpr
  cases hevp : ρP.evalArgs as with
  | none => simp [hevp] at hpr
  | some pvs =>
    have hevp_rf : rf.envP.evalArgs as = some pvs := by
      rw [← shadowOk_evalArgs_init hsh (List.all_eq_true.mp hsv) hl_eval]; exact hevp
    have hfind_f : ((mkRcModEnv m).decls.find? (·.1 == f)).isSome = false := by simp [hfind]
    simp only [hevp, hfind_f, Bool.false_eq_true, ↓reduceIte] at hpr
    dsimp only [HVal.wp] at hwp ⊢
    cases hws : rf.envH.evalArgsOwn as with
    | none => simp [hws] at hwp
    | some ws =>
      have hlen_p : pvs.length = as.length := evalArgs_len_eq hevp_rf
      have hlen_w : ws.length = as.length := evalArgsOwn_len_eq hws
      have his_prim : isPrimName f = true := by
        by_cases hoob : (f == "outOfBounds._redArg") = true
        · simp only [beq_iff_eq] at hoob; subst hoob; rfl
        · simp only [hoob, Bool.false_eq_true, ↓reduceIte] at hpr; exact hpr.1
      simp only [hws, his_prim, ↓reduceIte] at hwp ⊢
      by_cases hoob : (f == "outOfBounds._redArg") = true
      · exact absurd (beq_iff_eq.mp hoob) hne_oob
      · simp only [hoob, Bool.false_eq_true, ↓reduceIte] at hpr
        rcases hpr with ⟨_, hm_prim⟩
        cases hpval : primP f pvs with
        | none => simp [hpval] at hm_prim
        | some pv_res =>
          simp only [hpval] at hm_prim
          rcases hm_prim with ⟨hsafe, _⟩
          by_cases hf_get : (f == "Array.get!InternalBorrowed") = true
          · simp only [beq_iff_eq] at hf_get; subst hf_get
            have hty_eq : ty = .tobject := lcTy_beq_eq.mp hpretw
            subst hty_eq
            rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;>
              try (cases hpw; done)
            rcases pvs with _ | ⟨p0, _ | ⟨pdv, _ | ⟨pa, _ | ⟨pi, _ | _⟩⟩⟩⟩ <;> simp at hlen_p
            rcases ws with _ | ⟨w0, _ | ⟨wdv, _ | ⟨wa, _ | ⟨wi, _ | _⟩⟩⟩⟩ <;> simp at hlen_w
            cases pa with
            | arr xs =>
              cases pi with
              | nat idxNat =>
                change some (xs.getD idxNat pdv) = some pv_res at hpval; cases hpval
                change idxNat < 2 ^ 63 ∧ idxNat < xs.length at hsafe
                obtain ⟨_, _, hep2, hew2⟩ := evalArgs_getElem_pair hevp_rf hws (i := 2) (by simp)
                obtain ⟨_, _, hep3, hew3⟩ := evalArgs_getElem_pair hevp_rf hws (i := 3) (by simp)
                simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hep2 hew2 hep3 hew3
                have hans2 : argsNonScalar rf.ctx [a2] = true := by
                  have hpa : argsNonScalar rf.ctx [a0, a1, a2, a3] = true := hpaw
                  have h2 := (List.all_eq_true.mp hpa) a2 (by simp)
                  simp [argsNonScalar, h2]
                obtain ⟨arrBv, hwa_eq, harr_rep⟩ :=
                  evalArg_nonSc_objRepWith hrc (hlive a2 (by simp)) hans2 hep2 hew2
                subst hwa_eq
                have hwi_eq : wi = Word.i64 (BitVec.ofNat 64 (2 * idxNat + 1)) := by
                  rcases hlive a3 (by simp) with ha3_er | ⟨z3, vz3, rfl, hgz3, hlz3⟩
                  · rw [ha3_er] at hep3; simp [PValEnv.evalArg] at hep3
                  · obtain ⟨pv3, w3, hP3, hH3, hvr3, _⟩ :=
                      (varInvWith_iff.mp (hrc_iff.2.2.2.1 vz3 (RcCtx.get?_mem hgz3).1)) hlz3
                    rw [(RcCtx.get?_mem hgz3).2] at hP3 hH3
                    simp only [PValEnv.evalArg, hP3, Option.some.injEq] at hep3; subst pv3
                    simp only [HValEnv.evalArgOwn, hH3, Option.map_some, Option.some.injEq] at hew3
                    subst w3
                    have hvr3' := valRepWith_iff.mp hvr3
                    by_cases hsc3 : vz3.ty.isScalar = true
                    · simp only [hsc3, ↓reduceIte, ScalarRep] at hvr3'
                      rcases hvr3' with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩ <;> cases h1
                    · simp only [hsc3, Bool.false_eq_true, ↓reduceIte] at hvr3'
                      rcases hvr3' with ⟨bv3, rfl, hobj3, _⟩
                      dsimp only [ObjRepWith] at hobj3; rw [(natRep_small hsafe.1).mp hobj3]
                subst hwi_eq
                have hsp : splitDot "Array.get!InternalBorrowed" =
                    ["Array", "get!InternalBorrowed"] := rfl
                unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
                rcases hwp with hwp_a | hwp_ext
                · left
                  change (match wdv.toBV64?, some arrBv,
                      some (BitVec.ofNat 64 (2 * idxNat + 1)) with
                    | some dv, some arr, some idx =>
                      ∃ arrObj ∈ (eraseCloState σ).objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
                        (∀ o ∈ (eraseCloState σ).objs, o.Wf) ∧
                        let ret :=
                          if (idx &&& 1#64) ≠ 0#64 then
                            if h : (idx >>> 1).toNat < arrObj.fields.length then
                              arrObj.fields[(idx >>> 1).toNat]'h
                            else dv
                          else dv
                        Kh_e (Word.i64 ret) (eraseCloState σ)
                    | _, _, _ => False) at hwp_a
                  change (match wdv.toBV64?, some arrBv,
                      some (BitVec.ofNat 64 (2 * idxNat + 1)) with
                    | some dv, some arr, some idx =>
                      ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
                        (∀ o ∈ σ.objs, o.Wf) ∧
                        let ret :=
                          if (idx &&& 1#64) ≠ 0#64 then
                            if h : (idx >>> 1).toNat < arrObj.fields.length then
                              arrObj.fields[(idx >>> 1).toNat]'h
                            else dv
                          else dv
                        Kh (Word.i64 ret) σ
                    | _, _, _ => False)
                  cases hwdv : wdv.toBV64? with
                  | none => rw [hwdv] at hwp_a; exact False.elim hwp_a
                  | some dv =>
                    rw [hwdv] at hwp_a; dsimp only at hwp_a ⊢
                    rcases hwp_a with ⟨arrObj, hm_e, haddr, hcanon, _, hk_e⟩
                    have hev_arr : (arrBv &&& 1#64) = 0#64 :=
                      haddr ▸ obj_addr_and1_zero ((rcInv_erased_of_rcInvWith hrc).1.1.2.1 _ hm_e)
                    have hm_orig : arrObj ∈ σ.objs :=
                      obj_in_orig_of_erased_addr hrc harr_rep hev_arr
                        (fun _ _ _ h => by cases h) hm_e haddr
                    dsimp only [ObjRepWith] at harr_rep
                    rcases harr_rep with ⟨o1, ho1, hoa1, _, _, hfrep_xs⟩
                    have ho_eq := obj_eq_of_addr_nodup hrc_iff.1.2 hm_orig ho1
                      (haddr.trans hoa1.symm)
                    subst ho_eq
                    have hflen : arrObj.fields.length = xs.length :=
                      (objFieldsRepWith_length hfrep_xs).symm
                    have hidx_sh : (BitVec.ofNat 64 (2 * idxNat + 1) >>> 1).toNat = idxNat := by
                      have := hsafe.1
                      simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
                        Nat.shiftRight_eq_div_pow]; omega
                    have hlt_f : (BitVec.ofNat 64 (2 * idxNat + 1) >>> 1).toNat <
                        arrObj.fields.length := by
                      rw [hidx_sh, hflen]; exact hsafe.2
                    refine ⟨arrObj, hm_orig, haddr, hcanon, hrc_iff.1.1.2.1, ?_⟩
                    simp only [hlt_f, ↓reduceDIte] at hk_e ⊢
                    rw [ite_eq_left (boxNat_and1_ne_zero idxNat)] at hk_e ⊢
                    refine hKe _ _ hk_e σ rfl (fun _ h => h) (fun _ h => Or.inl h) ?_
                    intro pv _ htag
                    right
                    simp only [nondeclValTag, beq_self_eq_true, ↓reduceIte] at htag
                    rcases htag with ⟨pvs', hevp', _, hpval'⟩
                    rw [hevp] at hevp'; injection hevp' with hpvs_eq; subst hpvs_eq
                    change some (xs.getD idxNat pdv) = some pv at hpval'
                    injection hpval' with hpv_eq
                    have hgetd : xs.getD idxNat pdv = xs[idxNat]'hsafe.2 := by
                      simp [List.getD, List.getElem?_eq_getElem hsafe.2]
                    rw [← hpv_eq, hgetd]
                    have hf_rep := objFieldsRepWith_getElem hfrep_xs hsafe.2
                      (by rw [hflen]; exact hsafe.2)
                    have hidx_elem : arrObj.fields[(BitVec.ofNat 64 (2 * idxNat + 1) >>> 1).toNat] =
                        arrObj.fields[idxNat]'(by rw [hflen]; exact hsafe.2) := by
                      simp [hidx_sh]
                    rw [hidx_elem]
                    refine ⟨xs[idxNat]'hsafe.2, ?_,
                      shadowOk_filter_set_same hnd_ctx' hsh (fun z hz => (hstep_ag.1 z hz).2)⟩
                    rw [valRepWith_iff]
                    exact ⟨_, rfl, hf_rep, (fun h => by cases h), (fun h => by cases h)⟩
                · exact False.elim hwp_ext
              | _ => cases hpval
            | _ => cases hpval
          · by_cases hf_pm : (f == "Array.propagateMark" || f == "ByteArray.propagateMark" ||
                f == "String.propagateMark") = true
            · have hpm_vr : ∀ {a_l : LcArg} {pv_l : PVal} {w_l : Word},
                  a_l ∈ as → as.getLast? = some a_l →
                  rf.envP.evalArg a_l = some pv_l → rf.envH.evalArgOwn a_l = some w_l →
                  ValRepWith ct ty pv_l w_l σ.objs := by
                intro a_l pv_l w_l hmem_l hlast_l hep_l hew_l
                have hty_nrc : ty.needsRc = true := by
                  simp only [Bool.or_eq_true, beq_iff_eq] at hf_pm
                  rcases hf_pm with (rfl | rfl) | rfl <;> exact hpretw
                have hty_ns : ty.isScalar = false := by
                  cases ty <;> simp_all [LcTy.isScalar, LcTy.needsRc]
                have hty_nt : ty ≠ .tagged := (ty_needsRc_ne_tagged hty_nrc).1
                have hans_l : argsNonScalar rf.ctx [a_l] = true := by
                  simp only [Bool.or_eq_true, beq_iff_eq] at hf_pm
                  have hpa : argsNonScalar rf.ctx as = true := by
                    rcases hf_pm with (rfl | rfl) | rfl
                    · rcases as with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;>
                        first | exact hpaw | cases hpw
                    · rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> first | exact hpaw | cases hpw
                    · rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> first | exact hpaw | cases hpw
                  have := List.all_eq_true.mp hpa a_l hmem_l
                  simp [argsNonScalar, this]
                obtain ⟨bv_l, hwl_eq, hobj_l⟩ :=
                  evalArg_nonSc_objRepWith hrc (hlive a_l hmem_l) hans_l hep_l hew_l
                subst hwl_eq
                rw [valRepWith_iff]; simp only [hty_ns, Bool.false_eq_true, ↓reduceIte]
                refine ⟨bv_l, rfl, hobj_l, fun hty_obj => ?_, fun h => absurd h hty_nt⟩
                simp only [hf_pm, ↓reduceIte, hlast_l, hty_obj] at hpm_ty
                cases a_l with
                | erased => simp at hpm_ty
                | var y_l =>
                  simp only [Bool.or_eq_true, lcTy_beq_eq] at hpm_ty
                  rcases hpm_ty with h0 | hy_obj
                  · cases h0
                  · cases hgy_l : rf.ctx.get? y_l with
                    | none => simp [hgy_l] at hy_obj
                    | some vy_l =>
                      simp only [hgy_l, lcTy_beq_eq] at hy_obj
                      rcases hlive (.var y_l) hmem_l with h0 | ⟨_, vz_l, heq_z, hgz_l, hlz_l⟩
                      · cases h0
                      · cases heq_z; rw [hgy_l] at hgz_l; injection hgz_l with hveq; subst hveq
                        obtain ⟨_, w0_l, _, hH_l, hvr_l, _⟩ :=
                          (varInvWith_iff.mp (hrc_iff.2.2.2.1 vy_l (RcCtx.get?_mem hgy_l).1)) hlz_l
                        rw [(RcCtx.get?_mem hgy_l).2] at hH_l
                        simp only [HValEnv.evalArgOwn, hH_l, Option.map_some,
                          Option.some.injEq] at hew_l
                        subst w0_l
                        have hvr_l' := valRepWith_iff.mp (hy_obj ▸ hvr_l)
                        dsimp only [LcTy.isScalar, ↓reduceIte] at hvr_l'
                        rcases hvr_l' with ⟨bv0, hw0_eq, _, hev0, _⟩
                        cases hw0_eq; exact hev0 rfl
              have hf_get_f : (f == "Array.get!InternalBorrowed") = false :=
                Bool.eq_false_iff.mpr hf_get
              have hpm_all := hf_pm
              simp only [Bool.or_eq_true, beq_iff_eq] at hpm_all
              rcases hpm_all with (rfl | rfl) | rfl
              · rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;>
                  try (cases hpw; done)
                rcases pvs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩⟩ <;> simp at hlen_p
                rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hlen_w
                obtain ⟨_, _, hep3, hew3⟩ := evalArgs_getElem_pair hevp_rf hws (i := 3) (by simp)
                simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hep3 hew3
                rcases hwp with hwp_a | hwp_ext
                · left
                  refine ⟨hwp_a.1, hKe _ _ hwp_a.2 σ rfl (fun _ h => h) (fun _ h => Or.inl h) ?_⟩
                  intro pv _ htag; right
                  simp only [nondeclValTag, hf_get_f, hf_pm, Bool.false_eq_true, ↓reduceIte] at htag
                  rcases htag with ⟨pvs', hevp', hlast_p⟩
                  rw [hevp] at hevp'; injection hevp' with hp_eq; subst hp_eq
                  simp only [List.getLast?_cons_cons, List.getLast?_singleton,
                    Option.some.injEq] at hlast_p
                  subst hlast_p
                  exact ⟨p3, hpm_vr (by simp) rfl hep3 hew3,
                    shadowOk_filter_set_same hnd_ctx' hsh (fun z hz => (hstep_ag.1 z hz).2)⟩
                · exact False.elim hwp_ext
              · rcases as with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> try (cases hpw; done)
                rcases pvs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at hlen_p
                rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> simp at hlen_w
                obtain ⟨_, _, hep1, hew1⟩ := evalArgs_getElem_pair hevp_rf hws (i := 1) (by simp)
                simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hep1 hew1
                rcases hwp with hwp_a | hwp_ext
                · left
                  refine ⟨hwp_a.1, hKe _ _ hwp_a.2 σ rfl (fun _ h => h) (fun _ h => Or.inl h) ?_⟩
                  intro pv _ htag; right
                  simp only [nondeclValTag, hf_get_f, hf_pm, Bool.false_eq_true, ↓reduceIte] at htag
                  rcases htag with ⟨pvs', hevp', hlast_p⟩
                  rw [hevp] at hevp'; injection hevp' with hp_eq; subst hp_eq
                  simp only [List.getLast?_cons_cons, List.getLast?_singleton,
                    Option.some.injEq] at hlast_p
                  subst hlast_p
                  exact ⟨p1, hpm_vr (by simp) rfl hep1 hew1,
                    shadowOk_filter_set_same hnd_ctx' hsh (fun z hz => (hstep_ag.1 z hz).2)⟩
                · exact False.elim hwp_ext
              · rcases as with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> try (cases hpw; done)
                rcases pvs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at hlen_p
                rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> simp at hlen_w
                obtain ⟨_, _, hep1, hew1⟩ := evalArgs_getElem_pair hevp_rf hws (i := 1) (by simp)
                simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hep1 hew1
                rcases hwp with hwp_a | hwp_ext
                · left
                  refine ⟨hwp_a.1, hKe _ _ hwp_a.2 σ rfl (fun _ h => h) (fun _ h => Or.inl h) ?_⟩
                  intro pv _ htag; right
                  simp only [nondeclValTag, hf_get_f, hf_pm, Bool.false_eq_true, ↓reduceIte] at htag
                  rcases htag with ⟨pvs', hevp', hlast_p⟩
                  rw [hevp] at hevp'; injection hevp' with hp_eq; subst hp_eq
                  simp only [List.getLast?_cons_cons, List.getLast?_singleton,
                    Option.some.injEq] at hlast_p
                  subst hlast_p
                  exact ⟨p1, hpm_vr (by simp) rfl hep1 hew1,
                    shadowOk_filter_set_same hnd_ctx' hsh (fun z hz => (hstep_ag.1 z hz).2)⟩
                · exact False.elim hwp_ext
            · have hf_get_f : (f == "Array.get!InternalBorrowed") = false :=
                Bool.eq_false_iff.mpr hf_get
              have hf_pm_f : (f == "Array.propagateMark" || f == "ByteArray.propagateMark" ||
                  f == "String.propagateMark") = false := Bool.eq_false_iff.mpr hf_pm
              exact hprim_wp_unerase hrc hpw hpaw hlive hevp_rf hws hsafe hpval
                (fun rw hk_e => hKe rw _ hk_e σ rfl (fun _ h => h) (fun _ h => Or.inl h)
                  fun pv _ htag => Or.inl ⟨by
                    simpa [nondeclValTag, hf_get_f, hf_pm_f] using htag,
                    fun _ _ h => nomatch h⟩) hwp
theorem hval_wp_nondecl_unerase {m : LcModule} {ct : CloTab} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {rf : RcFrame} {σ : HState} {sm : List (Nat × Nat × List Bool)}
    {ρP : PValEnv} {rem wr rcr x : Nat} {ty : LcTy} {v : LcVal} {ctx' : RcCtx}
    {K : PResPost} {Xp : PResXPost} {Kh_e Kh : HPost} {Xh : HXPost}
    (hpvwf : perceusValWf (mkRcModEnv m) rf.ctx x ty v = true) (hsv : valScalarWf sm ty v = true)
    (hcv : checkVal (mkRcModEnv m) rf.ctx x ty v = .ok ctx')
    (hnondecl : ∀ f as, v = .fap f as →
      (mkRcModEnv m).decls.find? (·.1 == f) = none ∧ f ≠ "outOfBounds._redArg")
    (hpr : PRValWp (mkRcModEnv m) Δr ρP ty v rem wr rcr K Xp)
    (hrc : RcInvWith ct rt rf σ) (hcl : CleanVars rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hsbp : SharedBoolPreds rf.ctx)
    (hsh : ShadowOk sm rf.ctx ρP rf.envP) (hKe : ∀ rw σ'_e, Kh_e rw σ'_e → ∀ (σ' : HState),
        σ'_e = eraseCloState σ' → (∀ o ∈ σ.objs, o ∈ σ'.objs) →
        (∀ o' ∈ σ'.objs, o' ∈ σ.objs ∨ o'.tag ≠ closureTag) →
        (∀ pv, (∀ o_e ∈ (eraseCloState σ').objs, o_e.Wf) → nondeclValTag ρP ty v pv →
          (noCloRec pv = true ∧ ∀ ci as, v = .ctor ci as → ci.isScalar = true) ∨
          ∃ pv_h, ValRepWith ct ty pv_h rw σ'.objs ∧
            ShadowOk (letNextMask x v sm) ctx' (ρP.set x pv) (rf.envP.set x pv_h)) → Kh rw σ')
    (hwp : HVal.wp HEnv.bot rt rf.envH ty v Kh_e (fun c _ => Xh c σ) (eraseCloState σ)) :
    HVal.wp Δh rt rf.envH ty v Kh Xh σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hstep_ag := checkVal_step_agree hrc_iff.2.1 hcv hpvwf
  have hnd_ctx' : (ctx'.vars.map RcVar.id).Nodup :=
    (checkVal_static_invs (ctxStaticInv_of hrc_iff.2.1 hcl hno hsbp) hpvwf hcv).1.1
  cases v with
  | lit l => exact hval_wp_lit_unerase hrc hKe hwp
  | erased =>
    exact hKe _ _ hwp σ rfl (fun _ h => h) (fun _ h => Or.inl h)
      fun _ _ htag => Or.inl ⟨htag, fun _ _ h => nomatch h⟩
  | ctor ci as =>
    dsimp only [HVal.wp] at hwp ⊢
    by_cases hsc : ci.isScalar = true
    · simp only [hsc, ↓reduceIte] at hwp ⊢
      exact hKe _ _ hwp σ rfl (fun _ h => h) (fun _ h => Or.inl h)
        fun _ _ htag => Or.inl ⟨by simpa [nondeclValTag, hsc] using htag,
          fun ci' _ h => by injection h with h _; subst h; exact hsc⟩
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hwp ⊢
      cases hev_obj : rf.envH.evalObjArgs as with
      | none => simp [hev_obj] at hwp
      | some bvs =>
        simp only [hev_obj] at hwp ⊢
        rcases hwp with ⟨h1, h2, h3, h4, h5, h6, hk⟩
        refine ⟨h1, h2, h3, h4, h5, h6,
          fun p st' scal hpne hpmod hpfresh hpmeta hle hlb hscal => ?_⟩
        let newObj : LcnfObj := {
          addr := p, rc := 1#32, csSz := ci.byteSize, other := ci.size, tag := ci.cidx,
          fields := bvs, scalarData := scal }
        have hne_new : newObj.tag ≠ closureTag := by dsimp only [newObj]; unfold closureTag; omega
        have hfr_e : ∀ o_e ∈ (eraseCloState σ).objs, o_e.addr ≠ p := by
          intro o_e ho_e; obtain ⟨o0, ho0, rfl⟩ := List.mem_map.mp ho_e
          rw [eraseCloObj_addr]; exact hpfresh o0 ho0
        have hk_e := hk p st' scal hpne hpmod hfr_e hpmeta hle hlb hscal
        let σ' : HState := { σ with st := st', objs := newObj :: σ.objs }
        have her_σ' : ({
            eraseCloState σ with
            st := st'
            objs := newObj :: (eraseCloState σ).objs } : HState) = eraseCloState σ' := by
          simp [σ', eraseCloState, eraseCloObj_eq_self hne_new]
        rw [her_σ'] at hk_e
        refine hKe _ _ hk_e σ' rfl (fun o ho => List.mem_cons_of_mem newObj ho)
          (fun o' ho' => by
            rcases List.mem_cons.mp ho' with rfl | hold
            · exact Or.inr hne_new
            · exact Or.inl hold) ?_
        intro pv hwf_e' htag
        right
        simp only [nondeclValTag, hsc, Bool.false_eq_true, ↓reduceIte] at htag
        rcases htag with ⟨pvs, hevp, hpvs_len, rfl⟩
        unfold perceusValWf at hpvwf
        simp only [hsc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at hpvwf
        rcases hpvwf with ⟨_, ⟨⟨⟨⟨⟨⟨htynrc, _⟩, _⟩, hmin⟩, _⟩, hans⟩, _⟩⟩
        unfold checkVal at hcv
        simp only [hsc, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
          Pure.pure, Except.pure] at hcv
        cases happ : rf.ctx.applyArgs as (List.replicate as.length false) with
        | error _ => rw [happ] at hcv; cases hcv
        | ok ctx1 =>
          rw [happ, Except.ok.injEq] at hcv; subst hcv
          have hlive := applyArgs_var_live hrc_iff.2.1 hcl happ
          have hl_eval : ∀ a ∈ as, argIsLiveHo rf.ctx a := by
            intro a ha
            rcases hlive a ha with rfl | ⟨z, v0, rfl, hgz, hlv⟩
            · trivial
            · exact ⟨v0, hgz, hlv⟩
          have hevp_rf : rf.envP.evalArgs as = some pvs := by
            rw [← shadowOk_evalArgs_init hsh (List.all_eq_true.mp hsv) hl_eval]; exact hevp
          obtain ⟨bvs', hev_obj', _, hfrep⟩ :=
            evalObjArgs_sim_ho hrc_iff.2.2.2.1 hans hl_eval hevp_rf
          rw [hev_obj] at hev_obj'; injection hev_obj' with hb_eq; subst hb_eq
          have hfrep' : objFieldsRepWith ct pvs bvs σ'.objs :=
            objFieldsRepWith_mono_pred
              (fun o ho howf _ => ⟨o, List.mem_cons_of_mem newObj ho, objDataEq_refl o howf⟩)
              (fun _ _ _ _ _ _ _ => trivial) hfrep (fun _ _ _ => trivial)
          have hnew_wf : newObj.Wf :=
            hwf_e' newObj (by simp [σ', eraseCloState, eraseCloObj_eq_self hne_new])
          have hne_pair : ¬(pvs = [] ∧ scal = []) := by
            rintro ⟨hp_nil, hs_nil⟩
            have hsz0 : ci.size = 0 := by rw [← hpvs_len, hp_nil]; rfl
            have hsc0 : 8 * ci.usize + ci.ssize = 0 := by rw [← hscal, hs_nil]; rfl
            simp only [LcCtor.byteSize, hsz0, show 8 * ci.usize = 0 by omega,
              show ci.ssize = 0 by omega, rtMinObjBytes] at hmin
            omega
          have hty_ns : ty.isScalar = false := by
            cases ty <;> simp_all [LcTy.isScalar, LcTy.needsRc]
          have hty_nt : ty ≠ .tagged := (ty_needsRc_ne_tagged htynrc).1
          have hvr_h : ValRepWith ct ty (.ctor ci.cidx pvs scal) (Word.i64 p) σ'.objs := by
            rw [valRepWith_iff]; simp only [hty_ns, Bool.false_eq_true, ↓reduceIte]
            exact ⟨p, rfl, Or.inr ⟨hne_pair, newObj, List.mem_cons_self, rfl, hnew_wf,
              rfl, h2, rfl, hfrep'⟩,
              fun _ => bv64_and1_zero_of_mod8_val hpmod,
              fun h => absurd h hty_nt⟩
          have hsh1 := shadowOk_applyArgs hrc_iff.2.1 hsh happ
          have hsh' : ShadowOk (ctorBindMask x ci sm) (ctx1.bindOwned x ty true)
              (ρP.set x (.ctor ci.cidx pvs (List.replicate (8 * ci.usize + ci.ssize) 0)))
              (rf.envP.set x (.ctor ci.cidx pvs scal)) := by
            let vx : RcVar := {
              id := x, ty := ty, noRc := !ty.needsRc,
              persistent := if (!ty.needsRc) = true then false else false,
              owned := if (!ty.needsRc || false) = true then 0 else 1,
              excl := if (!ty.needsRc || false) = true then false else true,
              resetTok := if (!ty.needsRc || false) = true then false else false }
            have hput_eq : ctx1.bindOwned x ty true = ctx1.put vx := by
              simp [RcCtx.bindOwned, vx, htynrc]
            rw [hput_eq]
            exact shadowOk_bind_ctor (applyArgs_nodup hrc_iff.2.1 happ) hsh1 (vx := vx) rfl
              (by simp [hsc]) hpvs_len hscal
          exact ⟨.ctor ci.cidx pvs scal, hvr_h, hsh'⟩
  | oproj i y =>
    dsimp only [HVal.wp] at hwp ⊢
    cases hgy_bv : rf.envH.getBV64? y with
    | none => simp [hgy_bv] at hwp
    | some addr =>
      simp only [hgy_bv] at hwp ⊢
      rcases hwp with ⟨o_e, hm_e, hoa, hotle, hi, hk_e⟩
      have hm_orig : o_e ∈ σ.objs :=
        eraseCloObj_mem_of_tag_ne_array hm_e (by unfold arrayTag; omega)
      refine ⟨o_e, hm_orig, hoa, hotle, hi, ?_⟩
      refine hKe _ _ hk_e σ rfl (fun _ h => h) (fun _ h => Or.inl h) ?_
      intro pv _ htag
      right
      dsimp only [nondeclValTag] at htag; unfold perceusValWf at hpvwf
      simp only [Bool.and_eq_true, lcTy_beq_eq] at hpvwf
      rcases hpvwf with ⟨_, rfl, hvy_m⟩
      cases hgy : rf.ctx.get? y with
      | none => simp [hgy] at hvy_m
      | some vy =>
        simp only [hgy, Bool.and_eq_true, Bool.not_eq_true'] at hvy_m
        have hlive_y : vy.isLive = true := by
          unfold checkVal RcCtx.projBacking at hcv; simp only [hgy] at hcv
          cases hly : vy.isLive <;> simp [hly, Bind.bind, Except.bind] at hcv
          rfl
        cases hρy : ρP y with
        | none => simp [hρy] at htag
        | some yv =>
          cases yv <;> try (simp [hρy, PVal.getObj?] at htag; done)
          case ctor cidx fs pscal =>
            simp only [hρy, Option.bind_some, PVal.getObj?] at htag
            have hi_fs : i < fs.length ∧ fs[i]? = some pv := by
              cases hfi : fs[i]? with
              | none => rw [hfi] at htag; cases htag
              | some p0 =>
                rw [hfi] at htag; cases htag
                obtain ⟨hi', _⟩ := List.getElem?_eq_some_iff.mp hfi
                exact ⟨hi', rfl⟩
            have hsh_y := hsh vy (RcCtx.get?_mem hgy).1 hlive_y
            rw [(RcCtx.get?_mem hgy).2] at hsh_y
            have hey_fs : ∃ hscal, rf.envP y = some (.ctor cidx fs hscal) := by
              by_cases his_y : isVarScalarInit sm y = true
              · simp only [his_y, ↓reduceIte] at hsh_y
                exact ⟨pscal, hsh_y.symm.trans hρy⟩
              · simp only [his_y, Bool.false_eq_true, ↓reduceIte] at hsh_y
                rcases hsh_y with ⟨_, _, _, c1, fs1, ps1, hs1, hρ1, he1, _⟩
                rw [hρy] at hρ1; injection hρ1 with h1; injection h1 with h1 h2 _
                subst h1; subst h2; exact ⟨hs1, he1⟩
            obtain ⟨hscal, hEy⟩ := hey_fs
            obtain ⟨pv0, w0, hP0, hH0, hvr0, _⟩ :=
              (varInvWith_iff.mp (hrc_iff.2.2.2.1 vy (RcCtx.get?_mem hgy).1)) hlive_y
            rw [(RcCtx.get?_mem hgy).2] at hP0 hH0
            rw [hEy] at hP0; injection hP0 with hp0_eq; subst pv0
            have hw0_eq : w0 = Word.i64 addr := by
              have hvr0' := valRepWith_iff.mp hvr0
              simp only [hvy_m.1, Bool.false_eq_true, ↓reduceIte] at hvr0'
              rcases hvr0' with ⟨bv0, rfl, _⟩
              simp only [HValEnv.getBV64?, HValEnv.evalArgOwn, hH0, Option.map_some,
                Option.bind_some, Word.toBV64?, Word.i64, Option.some.injEq] at hgy_bv
              subst bv0; rfl
            subst hw0_eq
            have hvr0' := valRepWith_iff.mp hvr0
            simp only [hvy_m.1, Bool.false_eq_true, ↓reduceIte] at hvr0'
            rcases hvr0' with ⟨_, hw_inj, hobj_y, _⟩
            cases hw_inj
            have hev_addr : (addr &&& 1#64) = 0#64 :=
              hoa ▸ obj_addr_and1_zero (hrc_iff.1.1.2.1 o_e hm_orig)
            dsimp only [ObjRepWith] at hobj_y
            rcases hobj_y with ⟨_, _, _, hbox⟩ | ⟨_, o1, ho1, hoa1, _, _, _, _, hfrep_y⟩
            · rw [hbox] at hev_addr; exact absurd hev_addr (boxNat_and1_ne_zero _)
            · have ho_eq := obj_eq_of_addr_nodup hrc_iff.1.2 hm_orig ho1 (hoa.trans hoa1.symm)
              subst ho_eq
              have hrep_i := objFieldsRepWith_getElem hfrep_y hi_fs.1 hi
              have hfs_i : fs[i]'hi_fs.1 = pv := by
                have := hi_fs.2; rw [List.getElem?_eq_getElem hi_fs.1] at this
                exact Option.some.inj this
              rw [hfs_i] at hrep_i
              refine ⟨pv, ?_,
                shadowOk_filter_set_same hnd_ctx' hsh (fun z hz => (hstep_ag.1 z hz).2)⟩
              rw [valRepWith_iff]; dsimp only [LcTy.isScalar, ↓reduceIte]
              exact ⟨_, rfl, hrep_i, (fun h => by cases h), (fun h => by cases h)⟩
  | uproj i y =>
    dsimp only [HVal.wp] at hwp ⊢
    cases hgy : rf.envH.getBV64? y with
    | none => simp [hgy] at hwp
    | some addr =>
      simp only [hgy] at hwp ⊢
      rcases hwp with ⟨o_e, hm_e, hoa, howf, hotle, hfl, hsc, hk_e⟩
      exact ⟨o_e, eraseCloObj_mem_of_tag_ne_array hm_e (by unfold arrayTag; omega),
        hoa, howf, hotle, hfl, hsc,
        hKe _ _ hk_e σ rfl (fun _ h => h) (fun _ h => Or.inl h)
          fun _ _ htag => Or.inl ⟨htag, fun _ _ h => nomatch h⟩⟩
  | sproj n off y =>
    dsimp only [HVal.wp] at hwp ⊢
    cases hgy : rf.envH.getBV64? y with
    | none => simp [hgy] at hwp
    | some addr =>
      simp only [hgy] at hwp ⊢
      rcases hwp with ⟨o_e, hm_e, hoa, howf, hotle, hfl, hsc, hk_e⟩
      exact ⟨o_e, eraseCloObj_mem_of_tag_ne_array hm_e (by unfold arrayTag; omega),
        hoa, howf, hotle, hfl, hsc,
        hKe _ _ hk_e σ rfl (fun _ h => h) (fun _ h => Or.inl h)
          fun _ _ htag => Or.inl ⟨htag, fun _ _ h => nomatch h⟩⟩
  | box t y =>
    dsimp only [HVal.wp] at hwp ⊢
    cases hy : rf.envH.evalArgAt (.var y) t with
    | none => simp [hy] at hwp
    | some w =>
      simp only [hy] at hwp ⊢
      by_cases hbig : t = .uint64 ∨ t = .usize ∨ t = .float
      · have h64_run :
            (match w.toBV64? with
             | none => False
             | some v =>
               canAllocBytes (eraseCloState σ).st 16 ∧ ∀ (p : BitVec 64) (st' : RtC0State),
                 p ≠ 0#64 → p.toNat % 8 = 0 → (∀ o ∈ (eraseCloState σ).objs, o.addr ≠ p) →
                 st'.PreservesMeta (eraseCloState σ).st → st'.rem ≤ (eraseCloState σ).st.rem →
                 (eraseCloState σ).st.rem - 16 ≤ st'.rem →
                 let newObj : LcnfObj := {
                   addr := p, rc := 1#32, csSz := 16, other := 0, tag := 0,
                   scalarData := writeNatLE v.toNat 8 }; Kh_e (Word.i64 p) {
                   eraseCloState σ with
                   st := st', objs := newObj :: (eraseCloState σ).objs }) →
            (match w.toBV64? with
             | none => False
             | some v =>
               canAllocBytes σ.st 16 ∧ ∀ (p : BitVec 64) (st' : RtC0State),
                 p ≠ 0#64 → p.toNat % 8 = 0 → (∀ o ∈ σ.objs, o.addr ≠ p) →
                 st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → σ.st.rem - 16 ≤ st'.rem →
                 let newObj : LcnfObj := {
                   addr := p, rc := 1#32, csSz := 16, other := 0, tag := 0,
                   scalarData := writeNatLE v.toNat 8 }
                 Kh (Word.i64 p) { σ with st := st', objs := newObj :: σ.objs }) := by
          intro hwp0
          cases hbv : w.toBV64? with
          | none => simp [hbv] at hwp0
          | some bv =>
            simp only [hbv] at hwp0 ⊢
            rcases hwp0 with ⟨hcan, hk⟩
            refine ⟨hcan, fun p st' hpne hpmod hpfresh hpmeta hle hlb => ?_⟩
            let newObj : LcnfObj := {
              addr := p, rc := 1#32, csSz := 16, other := 0, tag := 0,
              scalarData := writeNatLE bv.toNat 8 }
            have hne_new : newObj.tag ≠ closureTag := by dsimp only [newObj]; decide
            have hfr_e : ∀ o_e ∈ (eraseCloState σ).objs, o_e.addr ≠ p := by
              intro o_e ho_e; obtain ⟨o0, ho0, rfl⟩ := List.mem_map.mp ho_e
              rw [eraseCloObj_addr]; exact hpfresh o0 ho0
            have hk_e := hk p st' hpne hpmod hfr_e hpmeta hle hlb
            let σ' : HState := { σ with st := st', objs := newObj :: σ.objs }
            have her_σ' : ({
                eraseCloState σ with
                st := st'
                objs := newObj :: (eraseCloState σ).objs } : HState) = eraseCloState σ' := by
              simp [σ', eraseCloState, eraseCloObj_eq_self hne_new]
            rw [her_σ'] at hk_e
            exact hKe _ _ hk_e σ' rfl (fun o ho => List.mem_cons_of_mem newObj ho)
              (fun o' ho' => by
                rcases List.mem_cons.mp ho' with rfl | hold
                · exact Or.inr hne_new
                · exact Or.inl hold)
              fun _ _ htag => Or.inl ⟨htag, fun _ _ h => nomatch h⟩
        rcases hbig with rfl | rfl | rfl <;> exact h64_run hwp
      · by_cases hsm : t = .uint8 ∨ t = .uint16 ∨ t = .uint32
        · rcases hsm with rfl | rfl | rfl <;> (
            dsimp only at hwp ⊢
            cases h64 : (w.toWidth 64).bind Word.toBV64? with
            | none => simp [h64] at hwp
            | some x64 =>
              simp only [h64] at hwp ⊢
              exact hKe _ _ hwp σ rfl (fun _ h => h) (fun _ h => Or.inl h)
                fun _ _ htag => Or.inl ⟨htag, fun _ _ h => nomatch h⟩)
        · cases t <;> try (exfalso; simp at hbig hsm; done)
          all_goals (
            dsimp only at hwp ⊢
            exact hKe _ _ hwp σ rfl (fun _ h => h) (fun _ h => Or.inl h)
              fun _ _ htag => Or.inl ⟨htag, fun _ _ h => nomatch h⟩)
  | unbox y =>
    dsimp only [HVal.wp] at hwp ⊢
    cases hgy : rf.envH.getBV64? y with
    | none => simp [hgy] at hwp
    | some addr =>
      simp only [hgy] at hwp ⊢
      cases ty <;> dsimp only at hwp ⊢ <;> try (
        exact hKe _ _ hwp σ rfl (fun _ h => h) (fun _ h => Or.inl h)
          fun _ _ htag => Or.inl ⟨htag, fun _ _ h => nomatch h⟩)
      all_goals (
        rcases hwp with ⟨o_e, hm_e, hoa, howf, htag0, hfl0, hsc0, hk_e⟩
        exact ⟨o_e, eraseCloObj_mem_of_tag_ne_array hm_e (by rw [htag0]; decide),
          hoa, howf, htag0, hfl0, hsc0,
          hKe _ _ hk_e σ rfl (fun _ h => h) (fun _ h => Or.inl h)
            fun _ _ htag => Or.inl ⟨htag, fun _ _ h => nomatch h⟩⟩)
  | isShared y =>
    dsimp only [HVal.wp] at hwp ⊢
    cases hgy : rf.envH.getBV64? y with
    | none => simp [hgy] at hwp
    | some addr =>
      simp only [hgy] at hwp ⊢
      rcases hwp with ⟨o_e, hm_e, hoa, hk_e⟩
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hm_e
      rw [eraseCloObj_addr] at hoa; rw [eraseCloObj_rc] at hk_e
      exact ⟨o, ho, hoa, hKe _ _ hk_e σ rfl (fun _ h => h) (fun _ h => Or.inl h)
        fun _ _ htag => Or.inl ⟨htag, fun _ _ h => nomatch h⟩⟩
  | fap f as =>
    exact hval_wp_fap_prim_unerase (hnondecl f as rfl).1 (hnondecl f as rfl).2 hpvwf hsv hcv hpr
      hrc hcl hno hsbp hsh hKe hwp
  | pap _ _ | ap _ _ | reset _ _ | reuse _ _ _ _ =>
    exact False.elim (Bool.false_ne_true (Bool.and_eq_true _ _ |>.mp hpvwf).2)
