module

public import LeanQbe.T.LeanLCNF.Sem.PerceusLetPrim
public import LeanQbe.T.LeanLCNF.Sem.Closures
import LeanQbe.T.LeanLCNF.Sem.ClosuresPrim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers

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

/-! ### Shared Pure Helpers & Step Wrappers -/

private theorem list_eq2 {α : Type _} {xs : List α} (h : xs.length = 2) :
    ∃ a0 a1, xs = [a0, a1] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> first | exact ⟨a0, a1, rfl⟩ | cases h

private theorem list_eq4 {α : Type _} {xs : List α} (h : xs.length = 4) :
    ∃ a0 a1 a2 a3, xs = [a0, a1, a2, a3] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;>
    first | exact ⟨a0, a1, a2, a3, rfl⟩ | cases h

private theorem bool_false_of_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> first | exact rfl | cases h

private theorem ty_toTTy_bytes_pos (ty : LcTy) : 0 < ty.toTTy.bytes := by
  cases ty <;> decide

private theorem ty_toTTy_bytes_eq_add7_div8 (ty : LcTy) :
    ty.toTTy.bytes = (ty.width + 7) / 8 := by
  cases ty <;> rfl

private theorem ty_toTTy_eq_bits {ty : LcTy} (hsc : ty.isScalar = true) :
    ty.toTTy = .bits ty.width := by
  cases ty <;> first | (cases hsc; done) | rfl

private theorem perceusPrimWf_arrGet_len {n : Nat}
    (h : perceusPrimWf "Array.get!InternalBorrowed" n = true) : n = 4 := by
  rcases n with _ | _ | _ | _ | _ | _ <;> first | exact rfl | cases h

private theorem perceusPrimWf_arrPm_len {n : Nat}
    (h : perceusPrimWf "Array.propagateMark" n = true) : n = 4 := by
  rcases n with _ | _ | _ | _ | _ | _ <;> first | exact rfl | cases h

private theorem perceusPrimWf_baPm_len {n : Nat}
    (h : perceusPrimWf "ByteArray.propagateMark" n = true) : n = 2 := by
  rcases n with _ | _ | _ | _ <;> first | exact rfl | cases h

private theorem perceusPrimWf_strPm_len {n : Nat}
    (h : perceusPrimWf "String.propagateMark" n = true) : n = 2 := by
  rcases n with _ | _ | _ | _ <;> first | exact rfl | cases h

private theorem unboxResSafe_small {ty : LcTy}
    (hsm : ty = .uint8 ∨ ty = .uint16 ∨ ty = .uint32) (pv : PVal) (h : unboxResSafe ty pv) :
    match pv with
    | .bits w _ => w < 64
    | .nat n => n < 2 ^ 63
    | .ctor c [] [] => c < 2 ^ 63
    | .erased => True
    | _ => False := by
  rcases hsm with rfl | rfl | rfl <;>
    (cases pv with
      | ctor _ fs sc => cases fs <;> cases sc <;> exact h
      | _ => exact h)

private theorem ty_big64_width {ty : LcTy} (h : ty = .uint64 ∨ ty = .usize ∨ ty = .float) :
    ty.width = 64 := by
  rcases h with rfl | rfl | rfl <;> rfl

private theorem ty_big64_toTTy {ty : LcTy} (h : ty = .uint64 ∨ ty = .usize ∨ ty = .float) :
    ty.toTTy = i64 := by
  rcases h with rfl | rfl | rfl <;> rfl

private theorem ty_big64_bytes {ty : LcTy} (h : ty = .uint64 ∨ ty = .usize ∨ ty = .float) :
    ty.toTTy.bytes = 8 := by
  rw [ty_big64_toTTy h]; rfl

private theorem ty_small_or_big {ty : LcTy} (hsc : ty.isScalar = true) :
    (ty = .uint64 ∨ ty = .usize ∨ ty = .float) ∨
    (ty = .uint8 ∨ ty = .uint16 ∨ ty = .uint32) := by
  cases ty <;> first | (cases hsc; done) | exact Or.inl (Or.inl rfl) |
    exact Or.inl (Or.inr (Or.inl rfl)) | exact Or.inl (Or.inr (Or.inr rfl)) |
    exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) |
    exact Or.inr (Or.inr (Or.inr rfl))

private theorem ty_big_iff_beq (t : LcTy) :
    (t == .uint64 || t == .usize || t == .float) = true ↔
      (t = .uint64 ∨ t = .usize ∨ t = .float) := by
  cases t <;> decide

private theorem ty_width_lt64_of_small {ty : LcTy} (h : ty = .uint8 ∨ ty = .uint16 ∨ ty = .uint32) :
    ty.width < 64 := by
  rcases h with rfl | rfl | rfl <;> decide

private theorem pval_box_of_isScalar {t : LcTy} (htsc : t.isScalar = true) (v : PVal) :
    v.box t = match v with
      | .bits _ bv => some (.bits t.width (bv.setWidth t.width))
      | .ctor cidx [] [] => some (.bits t.width (BitVec.ofNat t.width cidx))
      | .nat n => some (.bits t.width (BitVec.ofNat t.width n))
      | .erased => some (.bits t.width (BitVec.ofNat t.width 0))
      | _ => none := by
  cases t <;> first | exact rfl | cases htsc

private theorem boxNat_ushift1_toNat {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 (2 * n + 1) >>> 1).toNat = n := by
  have hlt : 2 * n + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_pred_of_lt hn)) 1)
      (by decide)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.mul_add_div (by decide : 0 < 2),
    show 1 / 2 = 0 from rfl, Nat.add_zero]

private theorem jps_map_info_mut (jpsOk : List JpEntry) (x : Nat) :
    (jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map JpEntry.info =
      jpsOk.map JpEntry.info := by
  rw [List.map_map]; rfl

private theorem pvalEnv_set_ne (ρP : PValEnv) {x z : Nat} (v : PVal) (hne : z ≠ x) :
    (ρP.set x v) z = ρP z := by
  unfold PValEnv.set; rw [ite_eq_right hne]

private theorem hvalEnv_set_ne (envH : HValEnv) {x z : Nat} (ty : LcTy) (w : Word) (hne : z ≠ x) :
    (envH.set x ty w) z = envH z := by
  unfold HValEnv.set; rw [ite_eq_right hne]

private theorem word_i64_toBV64? (bv : BitVec 64) : (Word.i64 bv).toBV64? = some bv := rfl

private abbrev LetStepInv (rt : BitVec 64) (rf0 : RcFrame) (σ0 : HState)
    (Jp : PResJEnv) (Jh : HJEnv) (jpsOk : List JpEntry)
    (jumps : List (Nat × RcCtx)) (sm : List (Nat × Nat × List Bool))
    (ρP : PValEnv) (rf : RcFrame) (σ : HState) (rem wr rcr : Nat) : Prop :=
  PerceusResInv rt rf0 σ0 sm ρP rf σ rem wr rcr ∧
  JpsOk rt rf0 σ0 Jp Jh jpsOk rf ρP jumps ∧
  JpsScopeIn (jpsOk.map JpEntry.info) rf.ctx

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
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    bind_nonPtrFlag_step_invs excl hrc hcl hpo hno hpcb hsth hhih hep hsbp hex hsh
      hfr hvr hodd hexcl_pv
  let ctx' := rf.ctx.bindOwned x ty excl
  let rf' : RcFrame :=
    ⟨ctx', rf.envP.set x pv, rf.envH.set x ty w, rf.extH, rf.ghostH⟩
  have hjsc' : JpsScopeIn ((jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map
      JpEntry.info) ctx' := by
    rw [jps_map_info_mut]; exact jpsScopeIn_put hrc.2.1 hjsc
  have hjok' := jpsOk_let_step (rf' := rf') (ρP' := ρP.set x pv) hjok
    (ctx_step_props_bindOwned hrc.2.1 hfr ty excl)
    (fun z hz => ⟨pvalEnv_set_ne _ _ hz, hvalEnv_set_ne _ _ _ hz, pvalEnv_set_ne _ _ hz⟩) rfl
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
    rw [jps_map_info_mut]; exact jpsScopeIn_put inv.1.inv.core.rcInv.2.1 inv.2.2
  have hjok' := jpsOk_let_step (rf' := rf') (ρP' := ρP.set x pv) inv.2.1
    (ctx_step_props_bindOwned inv.1.inv.core.rcInv.2.1 hfr ty false true false)
    (fun z hz => ⟨pvalEnv_set_ne _ _ hz, hvalEnv_set_ne _ _ _ hz, pvalEnv_set_ne _ _ hz⟩) rfl
  exact hcont (rf' := rf') (ρP' := ρP.set x pv) (pv := pv) (rw := Word.i64 p)
    hK rfl rfl rfl rfl hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11
    (shadowSmWf_filter_ne inv.1.inv.smWf) hc12 hc13 hjsc' hjok' rfl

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
    shadowOk_ctor_bytes inv.1.inv.shadow hgety hlive_y hsv hrho hfl hbb
  obtain ⟨_, w_y, hev_py, hev_hy, hvr_y, _⟩ :=
    inv.1.inv.core.rcInv.2.2.2.1 vy (RcCtx.get?_mem hgety).1 hlive_y
  rw [(RcCtx.get?_mem hgety).2] at hev_py hev_hy
  rw [henv_y] at hev_py; cases hev_py
  unfold ValRep at hvr_y
  rw [hns_y, ite_eq_right (by decide)] at hvr_y
  rcases hvr_y with ⟨bv_y, rfl, hobj_y, _⟩
  unfold ObjRep at hobj_y
  rcases hobj_y with
    ⟨rfl, rfl, _, _⟩ | ⟨_, o_y, ho_y, ha_y, _, _, hle244, hsc_eq, hfrep⟩
  · rw [← hlen_eq, List.length_nil] at hbb
    exact absurd (Nat.lt_of_lt_of_le (ty_toTTy_bytes_pos ty)
      (Nat.le_trans (Nat.le_add_left _ _) hbb)) (Nat.not_lt_zero _)
  · have hfl_eq : o_y.fields.length = fs.length := (objFieldsRep_length hfrep).symm
    have hi_o : o_y.fields.length ≤ n := hfl_eq ▸ hfl
    have hb_o : 8 * (n - o_y.fields.length) + off + ty.toTTy.bytes ≤ o_y.scalarData.length := by
      rw [hfl_eq, hsc_eq, hlen_eq]; exact hbb
    have hr_eq : PVal.readBitsLE ty.width pscal (8 * (n - fs.length) + off) =
        readBitsLE ty.width o_y.scalarData (8 * (n - o_y.fields.length) + off) := by
      rw [readBitsLE_p_eq, hfl_eq, hsc_eq]
      exact readBitsLE_congr fun d hd => hbytes d (ty_toTTy_bytes_eq_add7_div8 ty ▸ hd)
    have hvr_res : ValRep ty
        (.bits ty.width (PVal.readBitsLE ty.width pscal (8 * (n - fs.length) + off)))
        ⟨ty.toTTy, readBitsLE ty.width o_y.scalarData (8 * (n - o_y.fields.length) + off)⟩
        σ.objs := by
      unfold ValRep; rw [ite_eq_left hsc]
      exact Or.inl ⟨PVal.readBitsLE ty.width pscal (8 * (n - fs.length) + off), rfl,
        by dsimp only [LcTy.toTTy]; rw [hr_eq]⟩
    refine ⟨bv_y, o_y, getBV64_of_envH hev_hy, ho_y, ha_y,
      inv.1.inv.core.rcInv.1.1.2.1 o_y ho_y, hle244, hi_o, hb_o, ?_⟩
    exact let_nonPtr_wrap inv hfr hvr_res (fun h => absurd hsc h) hK hcont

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
  dsimp only [perceusValWf] at hpvwf
  have ⟨hfr, hp1⟩ := Bool.and_eq_true_iff.mp hpvwf
  have ⟨hp2, hvy_m⟩ := Bool.and_eq_true_iff.mp hp1
  have ⟨hsc, hw64_b⟩ := Bool.and_eq_true_iff.mp hp2
  have hw64 : ty.width = 64 := beq_iff_eq.mp hw64_b
  have hty64 : ty = .uint64 ∨ ty = .usize ∨ ty = .float := by
    rcases ty_small_or_big hsc with hb | hs
    · exact hb
    · exact absurd hw64 (Nat.ne_of_lt (ty_width_lt64_of_small hs))
  cases hgety : rf.ctx.get? y with
  | none => rw [hgety] at hvy_m; cases hvy_m
  | some vy =>
    rw [hgety] at hvy_m; dsimp only at hvy_m
    have hns_y' : vy.ty.isScalar = false :=
      bool_false_of_not_true (Bool.and_eq_true_iff.mp hvy_m).1
    obtain ⟨rfl, hlive_y⟩ := checkLive_bind_ok hgety (by unfold checkVal at hcv; exact hcv)
    dsimp only [PRValWp] at hpr
    cases hrho : ρP y with
    | none => rw [hrho] at hpr; cases hpr
    | some pv_y =>
      cases pv_y with
      | ctor cidx fs pscal =>
        rw [hrho] at hpr; dsimp only [Option.bind] at hpr
        cases hgu : PVal.getUsize? (.ctor cidx fs pscal) i with
        | none => rw [hgu] at hpr; cases hpr
        | some r =>
          rw [hgu] at hpr; dsimp only at hpr; dsimp only [PVal.getUsize?] at hgu
          by_cases hfl : fs.length ≤ i
          · rw [ite_eq_left hfl] at hgu
            by_cases hbb : 8 * (i - fs.length) + 8 ≤ pscal.length
            · rw [ite_eq_left hbb] at hgu; cases hgu
              have hbytes8 := ty_big64_bytes hty64
              have hK' : K (.bits ty.width
                  (PVal.readBitsLE ty.width pscal (8 * (i - fs.length) + 0))) rem wr rcr := by
                rw [hw64, Nat.add_zero]; exact hpr
              have hbb' : 8 * (i - fs.length) + 0 + ty.toTTy.bytes ≤ pscal.length := by
                rw [Nat.add_zero, hbytes8]; exact hbb
              have hsv' : scalarSlotReady sm y i 0 ty.toTTy.bytes = true := by
                rw [hbytes8]; exact hsv
              obtain ⟨bv_y, o_y, hbv, ho_y, ha_y, hwf_y, hle244, hi_o, hb_o, hKh⟩ :=
                scalarProj_core inv hsv' hgety hns_y' hlive_y hsc hfr hrho hfl hbb' hK' hcont
              dsimp only [HVal.wp]; rw [hbv]; dsimp only
              refine ⟨o_y, ho_y, ha_y, hwf_y, hle244, hi_o, ?_, ?_⟩
              · rw [Nat.add_zero, hbytes8] at hb_o; exact hb_o
              · have hword : (⟨ty.toTTy, readBitsLE ty.width o_y.scalarData
                    (8 * (i - o_y.fields.length) + 0)⟩ : Word) =
                    Word.i64 (readBitsLE 64 o_y.scalarData (8 * (i - o_y.fields.length))) := by
                  rcases hty64 with rfl | rfl | rfl <;> rfl
                rw [hword] at hKh; exact hKh
            · rw [ite_eq_right hbb] at hgu; cases hgu
          · rw [ite_eq_right hfl] at hgu; cases hgu
      | _ => rw [hrho] at hpr; cases hpr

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
  dsimp only [perceusValWf] at hpvwf
  have ⟨hfr, hp1⟩ := Bool.and_eq_true_iff.mp hpvwf
  have ⟨hsc, hvy_m⟩ := Bool.and_eq_true_iff.mp hp1
  cases hgety : rf.ctx.get? y with
  | none => rw [hgety] at hvy_m; cases hvy_m
  | some vy =>
    rw [hgety] at hvy_m; dsimp only at hvy_m
    have hns_y' : vy.ty.isScalar = false :=
      bool_false_of_not_true (Bool.and_eq_true_iff.mp hvy_m).1
    obtain ⟨rfl, hlive_y⟩ := checkLive_bind_ok hgety (by unfold checkVal at hcv; exact hcv)
    dsimp only [PRValWp] at hpr
    cases hrho : ρP y with
    | none => rw [hrho] at hpr; cases hpr
    | some pv_y =>
      cases pv_y with
      | ctor cidx fs pscal =>
        rw [hrho] at hpr; dsimp only [Option.bind] at hpr
        cases hgs : PVal.getScalar? (.ctor cidx fs pscal) n off ty with
        | none => rw [hgs] at hpr; cases hpr
        | some r =>
          rw [hgs] at hpr; dsimp only at hpr; dsimp only [PVal.getScalar?] at hgs
          by_cases hfl : fs.length ≤ n
          · rw [ite_eq_left hfl] at hgs
            by_cases hbb : 8 * (n - fs.length) + off + ty.toTTy.bytes ≤ pscal.length
            · rw [ite_eq_left hbb] at hgs; cases hgs
              obtain ⟨bv_y, o_y, hbv, ho_y, ha_y, hwf_y, hle244, hi_o, hb_o, hKh⟩ :=
                scalarProj_core inv hsv hgety hns_y' hlive_y hsc hfr hrho hfl hbb hpr hcont
              dsimp only [HVal.wp]; rw [hbv]; dsimp only
              exact ⟨o_y, ho_y, ha_y, hwf_y, hle244, hi_o, hb_o, hKh⟩
            · rw [ite_eq_right hbb] at hgs; cases hgs
          · rw [ite_eq_right hfl] at hgs; cases hgs
      | _ => rw [hrho] at hpr; cases hpr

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
  dsimp only [perceusValWf] at hpvwf
  have ⟨hfr, hp1⟩ := Bool.and_eq_true_iff.mp hpvwf
  have ⟨hty_o, hvy_m⟩ := Bool.and_eq_true_iff.mp hp1
  have hty_eq : ty = .tobject := (lcTy_beq_iff ty .tobject).mp hty_o
  subst hty_eq
  cases hgety : rf.ctx.get? y with
  | none => rw [hgety] at hvy_m; cases hvy_m
  | some vy =>
    rw [hgety] at hvy_m; dsimp only at hvy_m
    have hns_y' : vy.ty.isScalar = false :=
      bool_false_of_not_true (Bool.and_eq_true_iff.mp hvy_m).1
    cases hpb : rf.ctx.projBacking y with
    | error _ =>
      dsimp only [checkVal] at hcv; rw [hpb] at hcv; cases hcv
    | ok bp =>
      rcases bp with ⟨p?, pers⟩
      have hctx'_eq : ctx' = rf.ctx.bindBorrowed x .tobject p? pers := by
        dsimp only [checkVal] at hcv; rw [hpb] at hcv; exact (Except.ok.inj hcv).symm
      subst hctx'_eq
      have hlive_y : vy.isLive = true := by
        obtain ⟨_, hg', hl, _⟩ := projBacking_eq_ok_cases hpb
        rw [hgety] at hg'; cases hg'; exact hl
      dsimp only [PRValWp] at hpr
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
        dsimp only [Option.bind, PVal.getObj?] at hpr_env
        cases hget_fs : fs[i]? with
        | none => rw [hget_fs] at hpr_env; cases hpr_env
        | some pv_res =>
          rw [hget_fs] at hpr_env; dsimp only at hpr_env
          have hi_fs : i < fs.length := (List.getElem?_eq_some_iff.mp hget_fs).1
          unfold ValRep at hvr_y
          rw [hns_y', ite_eq_right (by decide)] at hvr_y
          rcases hvr_y with ⟨bv_y, rfl, hobj_y, _⟩
          unfold ObjRep at hobj_y
          rcases hobj_y with ⟨rfl, rfl, _, _⟩ | ⟨_, o_y, ho_y, ha_y, _, _, hle244, _, hfrep⟩
          · cases hi_fs
          · have hfl_eq : o_y.fields.length = fs.length := (objFieldsRep_length hfrep).symm
            have hi_o : i < o_y.fields.length := hfl_eq ▸ hi_fs
            have hmem_res : fs[i] = pv_res := (List.getElem?_eq_some_iff.mp hget_fs).2
            have hobj_res : ObjRep pv_res o_y.fields[i] σ.objs :=
              hmem_res ▸ objFieldsRep_getElem hfrep hi_fs hi_o
            have hvr_res : ValRep .tobject pv_res (Word.i64 o_y.fields[i]) σ.objs :=
              ⟨o_y.fields[i], rfl, hobj_res, (fun h => by cases h), (fun h => by cases h)⟩
            have hchild : o_y.fields[i] &&& 1#64 = 0#64 → o_y.fields[i] ∈ o_y.childFields := by
              intro _; unfold LcnfObj.childFields
              rw [ite_eq_left (Or.inl hle244)]; exact List.getElem_mem hi_o
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
              bind_borrowed_step_invs hrc hcl hpo hno hpcb hsth hhih hep hsbp hex hsh
                hfr rfl hpb hgety (by rw [hns_y']; decide) hev_hy ho_y ha_y hvr_res hchild
            let ctx' := rf.ctx.bindBorrowed x .tobject p? pers
            let rf' : RcFrame :=
              ⟨ctx', rf.envP.set x pv_res, rf.envH.set x .tobject (Word.i64 o_y.fields[i]),
                rf.extH, rf.ghostH⟩
            have hjsc' : JpsScopeIn ((jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map
                JpEntry.info) ctx' := by
              rw [jps_map_info_mut]; exact jpsScopeIn_put hrc.2.1 hjsc
            have hjok' := jpsOk_let_step (x := x) (rf' := rf') (ρP' := ρP.set x pv_res) hjok
              ⟨fun z hz => by
                dsimp only [rf', ctx', RcCtx.bindBorrowed]
                rw [get?_put_ne rf.ctx hrc.2.1 hz]; exact ⟨rfl, id⟩,
                fun p hp _ => by
                  refine ⟨hp, ?_⟩
                  unfold binderFreshOwned at hfr
                  have h1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hfr).1).2
                  exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1 p hp)).2⟩
              (fun z hz => ⟨pvalEnv_set_ne _ _ hz, hvalEnv_set_ne _ _ _ hz, pvalEnv_set_ne _ _ hz⟩)
              rfl
            dsimp only [HVal.wp]; rw [getBV64_of_envH hev_hy]; dsimp only
            exact ⟨o_y, ho_y, ha_y, hle244, hi_o,
              hcont (rf' := rf') (ρP' := ρP.set x pv_res) (pv := pv_res)
                (rw := Word.i64 o_y.fields[i]) hpr_env rfl rfl rfl rfl
                h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (shadowSmWf_filter_ne hsmwf) h12 hres
                hjsc' hjok' rfl⟩
      | _ => cases hpr_env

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
  dsimp only [perceusValWf] at hpvwf
  have ⟨hfr, hp1⟩ := Bool.and_eq_true_iff.mp hpvwf
  have ⟨hty_u, hvy_m⟩ := Bool.and_eq_true_iff.mp hp1
  have hty_eq : ty = .uint8 := (lcTy_beq_iff ty .uint8).mp hty_u
  subst hty_eq
  cases hgety : rf.ctx.get? y with
  | none => rw [hgety] at hvy_m; cases hvy_m
  | some vy =>
    rw [hgety] at hvy_m; dsimp only at hvy_m
    have ⟨hp2, hoy_b⟩ := Bool.and_eq_true_iff.mp hvy_m
    have hoy : vy.owned ≤ 1 := of_decide_eq_true hoy_b
    have hns_y' : vy.ty.isScalar = false :=
      bool_false_of_not_true (Bool.and_eq_true_iff.mp hp2).1
    obtain ⟨rfl, hlive_y⟩ := checkLive_bind_ok hgety (by unfold checkVal at hcv; exact hcv)
    dsimp only [PRValWp] at hpr
    cases hrho : ρP y with
    | none => rw [hrho] at hpr; cases hpr
    | some pv_y =>
      rw [hrho] at hpr; dsimp only at hpr
      rcases hpr with ⟨hnt, hK⟩
      obtain ⟨pvH, hev_py, hnt_H⟩ := shadowOk_isTaggedPVal_false hsh hgety hlive_y hrho hnt
      obtain ⟨pvH', w_y, hev_py', hev_hy, hvr_y, _⟩ :=
        hrc.2.2.2.1 vy (RcCtx.get?_mem hgety).1 hlive_y
      rw [(RcCtx.get?_mem hgety).2] at hev_py' hev_hy
      rw [hev_py] at hev_py'; cases hev_py'
      unfold ValRep at hvr_y
      rw [hns_y', ite_eq_right (by decide)] at hvr_y
      rcases hvr_y with ⟨bv_y, rfl, hobj_y, _⟩
      obtain ⟨o_y, ho_y, ha_y⟩ := objRep_not_tagged_mem hobj_y hnt_H
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
        bind_isShared_step_invs hrc hcl hpo hno hpcb hsth hhih hep hsbp hex hsh hfr
          hgety hlive_y hoy hev_hy ho_y ha_y
      let ctx1 := rf.ctx.bindOwned x .uint8
      let ctx' : RcCtx := { vars := ctx1.vars, sharedPreds := (x, y) :: ctx1.sharedPreds }
      let b := decide (o_y.rc ≠ 1#32)
      let rw := Word.i8 (if o_y.rc ≠ 1#32 then 1#8 else 0#8)
      let rf' : RcFrame :=
        ⟨ctx', rf.envP.set x (.bool b), rf.envH.set x .uint8 rw, rf.extH, rf.ghostH⟩
      have hjsc' : JpsScopeIn ((jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map
          JpEntry.info) ctx' := by
        rw [jps_map_info_mut]
        exact jpsScopeIn_put hrc.2.1
          (v := ⟨x, .uint8, true, false, 0, false, none, false, false⟩) hjsc
      have hjok' := jpsOk_let_step (x := x) (rf' := rf') (ρP' := ρP.set x (.bool b)) hjok
        ⟨fun z hz => by
          change Option.map RcVar.ty (ctx1.get? z) = Option.map RcVar.ty (rf.ctx.get? z) ∧
            (Option.map RcVar.isLive (ctx1.get? z) = some true →
              Option.map RcVar.isLive (rf.ctx.get? z) = some true)
          dsimp only [ctx1, RcCtx.bindOwned]
          rw [get?_put_ne rf.ctx hrc.2.1 hz]; exact ⟨rfl, id⟩,
        fun p hp hne => by
          rcases List.mem_cons.mp hp with rfl | hp1
          · exact absurd rfl hne
          · refine ⟨hp1, ?_⟩
            unfold binderFreshOwned at hfr
            have h1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hfr).1).2
            exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1 p hp1)).2⟩
        (fun z hz => ⟨pvalEnv_set_ne _ _ hz, hvalEnv_set_ne _ _ _ hz, pvalEnv_set_ne _ _ hz⟩) rfl
      dsimp only [HVal.wp]; rw [getBV64_of_envH hev_hy]; dsimp only
      exact ⟨o_y, ho_y, ha_y,
        hcont (rf' := rf') (ρP' := ρP.set x (.bool b)) (pv := .bool b) (rw := rw)
          (hK b) rfl rfl rfl rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
          (shadowSmWf_filter_ne hsmwf) h12 hres hjsc' hjok' rfl⟩

private theorem unbox_small_valRep {ty : LcTy} {pv_y pv_res : PVal} {bv_y : BitVec 64}
    {objs : List LcnfObj} (hsm : ty = .uint8 ∨ ty = .uint16 ∨ ty = .uint32)
    (hsc : ty.isScalar = true) (hobj_y : ObjRep pv_y bv_y objs)
    (hub : pv_y.unbox ty = some pv_res) (hsafe : unboxResSafe ty pv_y) :
    ValRep ty pv_res ⟨ty.toTTy, BitVec.setWidth ty.width (bv_y >>> 1)⟩ objs := by
  have hsf := unboxResSafe_small hsm pv_y hsafe
  have hw64 : ty.width < 64 := ty_width_lt64_of_small hsm
  unfold ValRep; rw [ite_eq_left hsc]
  left
  cases pv_y with
  | bits w v =>
    unfold ObjRep at hobj_y
    rcases hobj_y with ⟨_, rfl⟩ | ⟨hw64', _⟩
    · have hpv : pv_res = .bits ty.width (BitVec.setWidth ty.width v) := (Option.some.inj hub).symm
      have hres_eq : BitVec.setWidth ty.width ((BitVec.setWidth 64 v <<< 1 ||| 1#64) >>> 1) =
          BitVec.setWidth ty.width v := by
        rw [bv_setWidth_shift1_or1_ushift1 hw64]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
          decide_eq_true hi, decide_eq_true (Nat.lt_of_lt_of_le hi (Nat.le_of_lt hw64)),
          Bool.true_and, Bool.true_and]
      exact ⟨BitVec.setWidth ty.width v, hpv, by
        rw [hres_eq]; rcases hsm with rfl | rfl | rfl <;> rfl⟩
    · exact absurd hw64' (Nat.ne_of_lt hsf)
  | nat n =>
    unfold ObjRep natRep at hobj_y
    rw [ite_eq_left hsf] at hobj_y; subst hobj_y
    have hpv : pv_res = .bits ty.width (BitVec.ofNat ty.width n) := (Option.some.inj hub).symm
    exact ⟨BitVec.ofNat ty.width n, hpv, by
      rw [bv_setWidth_ofNat_2n1_ushift1 (Nat.le_of_lt hw64) hsf]
      rcases hsm with rfl | rfl | rfl <;> rfl⟩
  | ctor c fs sc =>
    cases fs with
    | cons _ _ => exact False.elim hsf
    | nil =>
      cases sc with
      | cons _ _ => exact False.elim hsf
      | nil =>
        unfold ObjRep at hobj_y
        rcases hobj_y with ⟨_, _, _, rfl⟩ | ⟨hneg, _⟩
        · have hpv : pv_res = .bits ty.width (BitVec.ofNat ty.width c) :=
            (Option.some.inj hub).symm
          exact ⟨BitVec.ofNat ty.width c, hpv, by
            rw [bv_setWidth_ofNat_2n1_ushift1 (Nat.le_of_lt hw64) hsf]
            rcases hsm with rfl | rfl | rfl <;> rfl⟩
        · exact absurd ⟨rfl, rfl⟩ hneg
  | erased =>
    unfold ObjRep at hobj_y; subst hobj_y
    have hpv : pv_res = .bits ty.width 0#ty.width := (Option.some.inj hub).symm
    have hz : BitVec.setWidth ty.width (1#64 >>> 1) = 0#ty.width := by
      rcases hsm with rfl | rfl | rfl <;> decide
    exact ⟨0#ty.width, hpv, by rw [hz]; rcases hsm with rfl | rfl | rfl <;> rfl⟩
  | str _ | arr _ | barr _ | int _ | clo _ _ _ => exact False.elim hsf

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
  have hsh := inv.1.inv.shadow
  have hrc := inv.1.inv.core.rcInv
  dsimp only [perceusValWf] at hpvwf
  have ⟨hfr, hp1⟩ := Bool.and_eq_true_iff.mp hpvwf
  have ⟨hsc, hvy_m⟩ := Bool.and_eq_true_iff.mp hp1
  cases hgety : rf.ctx.get? y with
  | none => rw [hgety] at hvy_m; cases hvy_m
  | some vy =>
    rw [hgety] at hvy_m; dsimp only at hvy_m
    have hns_y : vy.ty.isScalar = false := bool_false_of_not_true hvy_m
    obtain ⟨rfl, hlive_y⟩ := checkLive_bind_ok hgety (by unfold checkVal at hcv; exact hcv)
    dsimp only [PRValWp] at hpr
    cases hrho : ρP y with
    | none => rw [hrho] at hpr; cases hpr
    | some pv_y =>
      cases hub : pv_y.unbox ty with
      | none => rw [hrho] at hpr; dsimp only [Option.bind] at hpr; rw [hub] at hpr; cases hpr
      | some pv_res =>
        rw [hrho] at hpr; dsimp only [Option.bind] at hpr; rw [hub] at hpr; dsimp only at hpr
        rcases hpr with ⟨hsafe, hK⟩
        have hpeq := shadowOk_isVarInit hsh hgety hlive_y hsv
        obtain ⟨pv_y', w_y, hev_py, hev_hy, hvr_y, _⟩ :=
          hrc.2.2.2.1 vy (RcCtx.get?_mem hgety).1 hlive_y
        rw [(RcCtx.get?_mem hgety).2] at hev_py hev_hy
        rw [← hpeq, hrho] at hev_py; cases hev_py
        unfold ValRep at hvr_y
        rw [hns_y, ite_eq_right (by decide)] at hvr_y
        rcases hvr_y with ⟨bv_y, rfl, hobj_y, _⟩
        dsimp only [HVal.wp]; rw [getBV64_of_envH hev_hy]; dsimp only
        rcases ty_small_or_big hsc with hbig | hsm
        · have hbig' : ∃ v : BitVec 64, pv_y = .bits 64 v := by
            rcases hbig with rfl | rfl | rfl <;> exact hsafe
          rcases hbig' with ⟨v, rfl⟩
          have hpv : pv_res = .bits 64 v := by
            have hw64 := ty_big64_width hbig
            dsimp only [PVal.unbox] at hub
            rw [hw64, BitVec.setWidth_eq] at hub
            exact (Option.some.inj hub).symm
          subst hpv
          unfold ObjRep at hobj_y
          rcases hobj_y with ⟨hw64, _⟩ | ⟨_, o_y, ho_y, ha_y, _, htag0, hf0, hsc_y⟩
          · exact absurd hw64 (by decide)
          · have hlen8 : 8 ≤ o_y.scalarData.length := hsc_y ▸ Nat.le_refl 8
            have hrd : readBitsLE 64 o_y.scalarData 0 = v := hsc_y ▸ readBitsLE_writeNatLE_64 v
            have hvr_res : ValRep ty (.bits 64 v) (Word.i64 (readBitsLE 64 o_y.scalarData 0))
                σ.objs := by
              unfold ValRep; rw [ite_eq_left hsc, hrd]
              rcases hbig with rfl | rfl | rfl <;> exact Or.inl ⟨v, rfl, rfl⟩
            have hwrap := let_nonPtr_wrap inv hfr hvr_res (fun h => absurd hsc h) hK hcont
            rcases hbig with rfl | rfl | rfl <;>
              exact ⟨o_y, ho_y, ha_y, hrc.1.1.2.1 o_y ho_y, htag0, hf0, hlen8, hwrap⟩
        · have hvr_res := unbox_small_valRep hsm hsc hobj_y hub hsafe
          have hwrap := let_nonPtr_wrap inv hfr hvr_res (fun h => absurd hsc h) hK hcont
          rcases hsm with rfl | rfl | rfl <;> exact hwrap

private theorem checkVal_box_ok {env : RcModEnv} {ctx ctx' : RcCtx} {x : Nat} {t : LcTy} {y : Nat}
    {ty : LcTy} {vy : RcVar} (htsc : t.isScalar = true) (hgety : ctx.get? y = some vy)
    (hysc : vy.ty.isScalar = true) (hyw : vy.ty.width = t.width) (hns_ty : ty.isScalar = false)
    (hty_chk : (if (t == .uint64 || t == .usize || t == .float) = true then ty.needsRc
      else ty != .object) = true)
    (hcv : checkVal env ctx x ty (.box t y) = .ok ctx') :
    ctx' = ctx.bindOwned x ty (t == .uint64 || t == .usize || t == .float) ∧
      vy.isLive = true := by
  dsimp only [checkVal] at hcv
  rw [htsc, hns_ty, Bool.not_true, ite_eq_right (by decide), ite_eq_right (by decide), hgety] at hcv
  dsimp only at hcv
  cases hlive : vy.isLive
  · rw [hlive, Bool.not_false, ite_eq_left rfl] at hcv; cases hcv
  · rw [hlive, Bool.not_true, ite_eq_right (by decide), hysc, Bool.not_true, hyw, bne_self_eq_false,
      Bool.or_self, ite_eq_right (by decide)] at hcv
    by_cases hbig0 : (t == .uint64 || t == .usize || t == .float) = true
    · rw [ite_eq_left hbig0] at hty_chk
      rw [hbig0, hty_chk, Bool.not_true, Bool.and_false, ite_eq_right (by decide),
        Bool.false_and, ite_eq_right (by decide)] at hcv
      exact ⟨(Except.ok.inj hcv).symm.trans (by rw [hbig0]), rfl⟩
    · have hbig0_f := Bool.eq_false_iff.mpr hbig0
      rw [hbig0_f, ite_eq_right (by decide)] at hty_chk
      have hne_o : (ty == .object) = false := bool_false_of_not_true hty_chk
      rw [hbig0_f, Bool.false_and, ite_eq_right (by decide), hne_o, Bool.and_false,
        ite_eq_right (by decide)] at hcv
      exact ⟨(Except.ok.inj hcv).symm.trans (by rw [hbig0_f]), rfl⟩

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
    (hcont : LetCont rt rf0 σ0 Jp Jh jpsOk jumps rf ρP sm x ty ctx' K Kh (·.filter (·.1 != x))) :
    HVal.wp Δh rt rf.envH ty (.box t y) Kh Xh σ := by
  have inv0 := inv
  rcases inv with ⟨⟨⟨⟨hrc, hcl, hpo, hno, hpcb, hsth, hhih, hep⟩, hsbp, hex, hsmwf, hsh⟩,
    hres⟩, hjok, hjsc⟩
  dsimp only [perceusValWf] at hpvwf
  have ⟨hfr, hp1⟩ := Bool.and_eq_true_iff.mp hpvwf
  have ⟨htsc, hvy_m⟩ := Bool.and_eq_true_iff.mp hp1
  cases hgety : rf.ctx.get? y with
  | none => rw [hgety] at hvy_m; cases hvy_m
  | some vy =>
    rw [hgety] at hvy_m; dsimp only at hvy_m
    have ⟨hp2, hty_chk⟩ := Bool.and_eq_true_iff.mp hvy_m
    have ⟨hp3, htyns⟩ := Bool.and_eq_true_iff.mp hp2
    have ⟨hysc, hyw_b⟩ := Bool.and_eq_true_iff.mp hp3
    have hyw : vy.ty.width = t.width := beq_iff_eq.mp hyw_b
    have hns_ty : ty.isScalar = false := bool_false_of_not_true htyns
    obtain ⟨hctx'_eq, hlive_y⟩ := checkVal_box_ok htsc hgety hysc hyw hns_ty hty_chk hcv
    dsimp only [PRValWp] at hpr
    have hpeq := shadowOk_isVarInit hsh hgety hlive_y hsv
    obtain ⟨pv_y, w_y, hev_py, hev_hy, hvr_y, _⟩ :=
      hrc.2.2.2.1 vy (RcCtx.get?_mem hgety).1 hlive_y
    rw [(RcCtx.get?_mem hgety).2] at hev_py hev_hy
    rw [← hpeq] at hev_py
    unfold ValRep at hvr_y
    rw [ite_eq_left hysc, hyw] at hvr_y
    obtain ⟨bv_y, rfl, hbox_eq⟩ := scalarRep_extract_box htsc hvr_y
    have hev_at : rf.envH.evalArgAt (.var y) t = some ⟨t.toTTy, bv_y⟩ := by
      dsimp only [HValEnv.evalArgAt]; rw [hev_hy]; dsimp only; rw [ite_eq_left rfl]
    rw [hev_py] at hpr; dsimp only [Option.bind] at hpr; rw [hbox_eq] at hpr; dsimp only at hpr
    dsimp only [HVal.wp]; rw [hev_at]; dsimp only
    rcases ty_small_or_big htsc with hbig | hsm
    · have hbig_b : (t == .uint64 || t == .usize || t == .float) = true :=
        (ty_big_iff_beq t).mpr hbig
      have hctx'_true : ctx' = rf.ctx.bindOwned x ty true := hctx'_eq.trans (by rw [hbig_b])
      subst hctx'_true
      rw [ite_eq_left hbig_b] at hpr hty_chk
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
          Kh (Word.i64 p) ⟨st', newObj :: σ.objs, σ.scr, σ.scrLimbs⟩ := by
        intro bv64 p st' hK64 hpne hpmod hpfresh hpmeta hprem
        obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12', h13'⟩ :=
          box_fresh_alloc_step_invs hrc hcl hpo hno hpcb hsth hhih hep hsbp hex hsh
            hres h16 h1 hfr hty_chk hty_tag hpne hpmod hpfresh hpmeta hprem (bv := bv64)
        let ctx' := rf.ctx.bindOwned x ty true
        let rf' : RcFrame :=
          ⟨ctx', rf.envP.set x (.bits 64 bv64), rf.envH.set x ty (Word.i64 p), rf.extH, rf.ghostH⟩
        have hjsc' : JpsScopeIn ((jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map
            JpEntry.info) ctx' := by
          rw [jps_map_info_mut]; exact jpsScopeIn_put hrc.2.1 hjsc
        have hjok' := jpsOk_let_step (rf' := rf') (ρP' := ρP.set x (.bits 64 bv64)) hjok
          (ctx_step_props_bindOwned hrc.2.1 hfr ty true)
          (fun z hz => ⟨pvalEnv_set_ne _ _ hz, hvalEnv_set_ne _ _ _ hz, pvalEnv_set_ne _ _ hz⟩) rfl
        exact hcont (rf' := rf') (ρP' := ρP.set x (.bits 64 bv64))
          (pv := .bits 64 bv64) (rw := Word.i64 p) hK64 rfl rfl rfl rfl
          h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' h11' (shadowSmWf_filter_ne hsmwf) h12' h13'
          hjsc' hjok' rfl
      rcases hbig with rfl | rfl | rfl <;>
        exact ⟨hcan, fun p st' hpne hpmod hpfresh hpmeta _ hprem =>
          hsub bv_y hK hpne hpmod hpfresh hpmeta hprem⟩
    · have hbig_f : (t == .uint64 || t == .usize || t == .float) = false := by
        rcases hsm with rfl | rfl | rfl <;> rfl
      have hctx'_false : ctx' = rf.ctx.bindOwned x ty := hctx'_eq.trans (by rw [hbig_f])
      subst hctx'_false
      rw [hbig_f, ite_eq_right (by decide)] at hpr hty_chk
      have hne_obj : ty ≠ .object := fun h => by rw [h] at hty_chk; cases hty_chk
      have ht_lt64 := ty_width_lt64_of_small hsm
      let x64 := BitVec.setWidth 64 bv_y
      let bv_res := x64 <<< 1 ||| 1#64
      have hvr_res : ValRep ty (.bits t.width bv_y) (Word.i64 bv_res) σ.objs := by
        unfold ValRep; rw [hns_ty, ite_eq_right (by decide)]
        exact ⟨bv_res, rfl, Or.inl ⟨ht_lt64, rfl⟩,
          fun h => absurd h hne_obj, fun _ => bv_shift1_or1_and_one x64⟩
      have hwrap := let_nonPtr_wrap inv0 hfr hvr_res
        (fun _ => ⟨bv_res, rfl, bv_shift1_or1_and_one x64⟩) hpr hcont
      rcases hsm with rfl | rfl | rfl <;> exact hwrap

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
  dsimp only [PRValWp] at hpr
  cases hevp : ρP.evalArgs as with
  | none => rw [hevp] at hpr; cases hpr
  | some pvs =>
    rw [hevp] at hpr; dsimp only at hpr
    by_cases hsc_ci : ci.isScalar = true
    · dsimp only [perceusValWf] at hpvwf
      rw [ite_eq_left hsc_ci] at hpvwf
      have ⟨hfr, hty_m⟩ := Bool.and_eq_true_iff.mp hpvwf
      have hctx'_eq : ctx' = rf.ctx.bindOwned x ty := by
        dsimp only [checkVal] at hcv; rw [ite_eq_left hsc_ci] at hcv; exact (Except.ok.inj hcv).symm
      subst hctx'_eq
      have hmask : ctorBindMask x ci sm = sm.filter (·.1 != x) := by
        unfold ctorBindMask; dsimp only
        rw [hsc_ci, Bool.not_true, Bool.false_and, ite_eq_right (by decide)]
      dsimp only [PVal.mkCtor] at hpr; rw [ite_eq_left hsc_ci] at hpr
      dsimp only [HVal.wp]; rw [ite_eq_left hsc_ci]
      by_cases hty_sc : ty.isScalar = true
      · rw [ite_eq_left hty_sc] at hpr hty_m ⊢; dsimp only at hpr; rw [ite_eq_left hsc_ci] at hpr
        have hvr : ValRep ty (.bits ty.width (.ofNat ty.width ci.cidx))
            ⟨ty.toTTy, .ofNat ty.width ci.cidx⟩ σ.objs := by
          unfold ValRep; rw [ite_eq_left hty_sc]
          exact Or.inl ⟨.ofNat ty.width ci.cidx, rfl, rfl⟩
        exact let_nonPtr_wrap inv0 hfr hvr (fun h => absurd hty_sc h) hpr
          (fun hk1 hctx1 henv1 hrho1 hsm1 => hcont hk1 hctx1 henv1 hrho1 (hsm1.trans hmask.symm))
      · have hty_f : ty.isScalar = false := Bool.eq_false_iff.mpr hty_sc
        have hw64 : ty.width = 64 := ty_width_of_not_scalar hty_f
        rw [hty_f, ite_eq_right (by decide)] at hpr hty_m ⊢
        dsimp only at hpr; rw [ite_eq_left hsc_ci] at hpr
        have ⟨hlt_b, hne_obj⟩ := Bool.and_eq_true_iff.mp hty_m
        have hlt : ci.cidx < 2 ^ 63 := of_decide_eq_true hlt_b
        have hvr : ValRep ty (.ctor ci.cidx [] [])
            (Word.i64 (BitVec.ofNat 64 (2 * ci.cidx + 1))) σ.objs := by
          unfold ValRep; rw [hty_f, ite_eq_right (by decide)]
          exact ⟨BitVec.ofNat 64 (2 * ci.cidx + 1), rfl, Or.inl ⟨rfl, rfl, hlt, rfl⟩,
            (fun h => by rw [h] at hne_obj; cases hne_obj),
            (fun _ => bv_odd_of_mul2_add1 ci.cidx)⟩
        have hw_eq : (⟨ty.toTTy, BitVec.ofNat ty.width (2 * ci.cidx + 1)⟩ : Word) =
            Word.i64 (BitVec.ofNat 64 (2 * ci.cidx + 1)) := by
          unfold LcTy.toTTy Word.i64; rw [hw64]
        rw [hw_eq]
        exact let_nonPtr_wrap inv0 hfr hvr (fun _ => ⟨_, rfl, bv_odd_of_mul2_add1 ci.cidx⟩) hpr
          (fun hk1 hctx1 henv1 hrho1 hsm1 => hcont hk1 hctx1 henv1 hrho1 (hsm1.trans hmask.symm))
    · have hns_ci : ci.isScalar = false := Bool.eq_false_iff.mpr hsc_ci
      dsimp only [perceusValWf] at hpvwf
      rw [hns_ci, ite_eq_right (by decide)] at hpvwf
      have ⟨hfr, hp1⟩ := Bool.and_eq_true_iff.mp hpvwf
      have ⟨hp2, hnost⟩ := Bool.and_eq_true_iff.mp hp1
      have ⟨hp3, hans⟩ := Bool.and_eq_true_iff.mp hp2
      have ⟨hp4, hmax_b⟩ := Bool.and_eq_true_iff.mp hp3
      have ⟨hp5, hmin_b⟩ := Bool.and_eq_true_iff.mp hp4
      have ⟨hp6, hsize_b⟩ := Bool.and_eq_true_iff.mp hp5
      have ⟨htynrc, hcidx_b⟩ := Bool.and_eq_true_iff.mp hp6
      have hcidx : ci.cidx ≤ 244 := of_decide_eq_true hcidx_b
      have hsize : ci.size < 256 := of_decide_eq_true hsize_b
      have hmin : rtMinObjBytes ≤ ci.byteSize := of_decide_eq_true hmin_b
      have hmax : ci.byteSize < 65536 := of_decide_eq_true hmax_b
      cases happ : rf.ctx.applyArgs as (List.replicate as.length false) with
      | error _ =>
        dsimp only [checkVal] at hcv; rw [hns_ci, ite_eq_right (by decide), happ] at hcv; cases hcv
      | ok ctx1 =>
        have hctx'_eq : ctx' = ctx1.bindOwned x ty true := by
          dsimp only [checkVal] at hcv; rw [hns_ci, ite_eq_right (by decide), happ] at hcv
          exact (Except.ok.inj hcv).symm
        subst hctx'_eq
        cases hsz_eq : (pvs.length == ci.size) with
        | false =>
          dsimp only [PVal.mkCtor] at hpr
          rw [hns_ci, ite_eq_right (by decide), hsz_eq, ite_eq_right (by decide)] at hpr
          cases hpr
        | true =>
          dsimp only [PVal.mkCtor] at hpr
          rw [hns_ci, ite_eq_right (by decide), hsz_eq, ite_eq_left rfl] at hpr
          rcases hpr with ⟨hbytes, h1wr, hK⟩
          have hpvs_len : pvs.length = ci.size := beq_iff_eq.mp hsz_eq
          have hlive := applyArgs_var_live hrc.2.1 hcl happ
          have hl_eval : ∀ a ∈ as, match a with
              | .erased => True
              | .var z => ∃ v, rf.ctx.get? z = some v ∧ v.isLive = true := fun a ha =>
            (hlive a ha).elim (fun h => h ▸ trivial) fun ⟨_, v, h, hgz, hlv⟩ => h ▸ ⟨v, hgz, hlv⟩
          have hevp_rf : rf.envP.evalArgs as = some pvs := by
            rw [← shadowOk_evalArgs_init hsh (List.all_eq_true.mp hsv) hl_eval]; exact hevp
          obtain ⟨bvs, hev_obj, hfrep⟩ := evalObjArgs_sim hrc.2.2.2.1 hans hl_eval hevp_rf
          have hbvs_len : bvs.length = ci.size := (objFieldsRep_length hfrep).symm.trans hpvs_len
          have hcan : canAllocBytes σ.st ci.byteSize := Or.inr (Nat.le_trans hbytes hres.1)
          have hty_tag : ty ≠ .tagged := (ty_needsRc_ne_tagged htynrc).1
          dsimp only [HVal.wp]; rw [hns_ci, ite_eq_right (by decide), hev_obj]; dsimp only
          refine ⟨hbvs_len, hcidx, hsize, hmin, hmax, hcan, fun p st' scal hpne hpmod hpfresh
              hpmeta _ hprem hscal => ?_⟩
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
            ctor_fresh_alloc_step_invs hrc hcl hpo hno hpcb hsth hhih hep hsbp hex
              hsh hres hbytes h1wr hfr htynrc hty_tag (by rw [hns_ci]; decide) hcidx hsize hmin hmax
              hans hnost happ hpvs_len hev_obj hfrep hpne hpmod hpfresh hpmeta hprem hscal
          let ctx' := ctx1.bindOwned x ty true
          let pv_res := PVal.ctor ci.cidx pvs (List.replicate (8 * ci.usize + ci.ssize) 0)
          let newObj : LcnfObj := {
            addr := p, rc := 1#32, csSz := ci.byteSize, other := ci.size, tag := ci.cidx,
            fields := bvs, scalarData := scal }
          let σ' : HState := ⟨st', newObj :: σ.objs, σ.scr, σ.scrLimbs⟩
          let rf' : RcFrame :=
            ⟨ctx', rf.envP.set x (PVal.ctor ci.cidx pvs scal), rf.envH.set x ty (Word.i64 p),
              rf.extH, rf.ghostH⟩
          have hjsc' : JpsScopeIn ((jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map
              JpEntry.info) ctx' := by
            rw [jps_map_info_mut]
            exact jpsScopeIn_put (applyArgs_nodup hrc.2.1 happ)
              (jpsScopeIn_applyArgs hrc.2.1 happ hjsc)
          have hjok' := jpsOk_let_step (rf' := rf') (ρP' := ρP.set x pv_res) hjok
            (ctx_step_props_applyArgs_bindOwned hrc.2.1 happ hfr ty true)
            (fun z hz => ⟨pvalEnv_set_ne _ _ hz, hvalEnv_set_ne _ _ _ hz, pvalEnv_set_ne _ _ hz⟩)
            rfl
          exact hcont (rf' := rf') (σ' := σ') (ρP' := ρP.set x pv_res) (pv := pv_res)
            (rw := Word.i64 p) hK rfl rfl rfl rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
            (shadowSmWf_ctorBindMask hsmwf x ci) h12 h13 hjsc' hjok' rfl

private theorem lit_nat_step {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x n : Nat} {ty : LcTy}
    {env : RcModEnv} {Δr : PResEnv} {jpsOk : List JpEntry} {Jp : PResJEnv} {Jh : HJEnv}
    {jumps : List (Nat × RcCtx)} {rem wr rcr : Nat} {K : PResPost} {Xp : PResXPost}
    {Δh : HEnv} {Kh : HPost} {Xh : HXPost} {ctx' : RcCtx}
    (hpvwf : perceusValWf env rf.ctx x ty (.lit (.nat n)) = true)
    (hcv : checkVal env rf.ctx x ty (.lit (.nat n)) = .ok ctx')
    (hpr : PRValWp env Δr ρP ty (.lit (.nat n)) rem wr rcr K Xp)
    (inv : LetStepInv rt rf0 σ0 Jp Jh jpsOk jumps sm ρP rf σ rem wr rcr)
    (hcont : LetCont rt rf0 σ0 Jp Jh jpsOk jumps rf ρP sm x ty ctx' K Kh (·.filter (·.1 != x))) :
    HVal.wp Δh rt rf.envH ty (.lit (.nat n)) Kh Xh σ := by
  have inv0 := inv
  rcases inv with ⟨⟨⟨⟨hrc, hcl, hpo, hno, hpcb, hsth, hhih, hep⟩, hsbp, hex, _, hsh⟩,
    hres⟩, _, _⟩
  dsimp only [perceusValWf] at hpvwf
  have ⟨hfr, hnat_ok⟩ := Bool.and_eq_true_iff.mp hpvwf
  have ⟨hn1, hnoobj⟩ := Bool.and_eq_true_iff.mp hnat_ok
  have ⟨hn_or, hns⟩ := Bool.and_eq_true_iff.mp hn1
  have hns_f : ty.isScalar = false := bool_false_of_not_true hns
  by_cases hn : n < 2 ^ 63
  · have hctx'_eq : ctx' = rf.ctx.bindOwned x ty := by
      dsimp only [checkVal] at hcv
      by_cases hnrc : (!ty.needsRc) = true
      · rw [ite_eq_left hnrc] at hcv; exact (Except.ok.inj hcv).symm
      · rw [ite_eq_right hnrc, ite_eq_left hn] at hcv; exact (Except.ok.inj hcv).symm
    subst hctx'_eq
    dsimp only [PRValWp] at hpr; rw [ite_eq_left hn] at hpr
    have hvr : ValRep ty (PVal.nat n) (Word.i64 (BitVec.ofNat 64 (2 * n + 1))) σ.objs := by
      unfold ValRep; rw [hns_f, ite_eq_right (by decide)]
      refine ⟨BitVec.ofNat 64 (2 * n + 1), rfl, ?_,
        (fun h => by rw [h] at hnoobj; cases hnoobj), (fun _ => bv_odd_of_mul2_add1 n)⟩
      unfold ObjRep natRep; rw [ite_eq_left hn]
    dsimp only [HVal.wp]; rw [ite_eq_left hn]
    exact let_nonPtr_wrap inv0 hfr hvr (fun _ => ⟨_, rfl, bv_odd_of_mul2_add1 n⟩) hpr hcont
  · have ⟨hlimbs, hty_tobj⟩ : (natToLimbs n).length ≤ mpzMaxLimbs ∧ ty = .tobject := by
      rcases Bool.or_eq_true_iff.mp hn_or with hlt | h2
      · exact absurd (of_decide_eq_true hlt) hn
      · have ⟨hl, hty⟩ := Bool.and_eq_true_iff.mp h2
        exact ⟨of_decide_eq_true hl, (lcTy_beq_iff ty .tobject).mp hty⟩
    have hctx'_eq : ctx' = rf.ctx.bindOwned x ty false true false := by
      dsimp only [checkVal] at hcv
      have hnr_f : (!ty.needsRc) = false := by rw [hty_tobj]; rfl
      rw [hnr_f, ite_eq_right (by decide : ¬(false = true)), ite_eq_right hn] at hcv
      exact (Except.ok.inj hcv).symm
    subst hctx'_eq
    dsimp only [PRValWp] at hpr; rw [ite_eq_right hn] at hpr
    rcases hpr with ⟨_, hbytes_le, hwr_le, hprK⟩
    dsimp only [HVal.wp]; rw [ite_eq_right hn]
    refine ⟨hlimbs, Or.inr (Nat.le_trans hbytes_le hres.1),
      Nat.le_trans (Nat.add_le_add_left hwr_le _) hres.2.1, hrc.1.1.2.1, hrc.1.1.2.2.1,
      fun p st' objs' hmeta hwc hle_rem hlb_rem hnatRep hp_obj hor => ?_⟩
    obtain ⟨rem', wr', h1, h2, h3, h4, hsteps⟩ := bind_onceCell_step_invs (ty := ty)
      (pv := .nat n) (bytes := 16 + 8 * max 1 (natToLimbs n).length)
      hrc hcl hpo hno hpcb hsth hhih hep hsbp hex hsh hres hbytes_le hwr_le hfr hns_f
      (by rw [hty_tobj]; decide) (by rw [hty_tobj]; rfl)
      hmeta hwc hle_rem hlb_rem hnatRep hp_obj hor
    exact onceCell_cont_wrap inv0 hfr hsteps (hprK rem' wr' h1 h2 h3 h4) hcont

private theorem lit_str_step {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x : Nat} {s : String} {ty : LcTy}
    {env : RcModEnv} {Δr : PResEnv} {jpsOk : List JpEntry} {Jp : PResJEnv} {Jh : HJEnv}
    {jumps : List (Nat × RcCtx)} {rem wr rcr : Nat} {K : PResPost} {Xp : PResXPost}
    {Δh : HEnv} {Kh : HPost} {Xh : HXPost} {ctx' : RcCtx}
    (hpvwf : perceusValWf env rf.ctx x ty (.lit (.str s)) = true)
    (hcv : checkVal env rf.ctx x ty (.lit (.str s)) = .ok ctx')
    (hpr : PRValWp env Δr ρP ty (.lit (.str s)) rem wr rcr K Xp)
    (inv : LetStepInv rt rf0 σ0 Jp Jh jpsOk jumps sm ρP rf σ rem wr rcr)
    (hcont : LetCont rt rf0 σ0 Jp Jh jpsOk jumps rf ρP sm x ty ctx' K Kh (·.filter (·.1 != x))) :
    HVal.wp Δh rt rf.envH ty (.lit (.str s)) Kh Xh σ := by
  have inv0 := inv
  rcases inv with ⟨⟨⟨⟨hrc, hcl, hpo, hno, hpcb, hsth, hhih, hep⟩, hsbp, hex, _, hsh⟩,
    hres⟩, _, _⟩
  dsimp only [perceusValWf] at hpvwf
  have ⟨hfr, hstr_ok⟩ := Bool.and_eq_true_iff.mp hpvwf
  have hty_tobj : ty = .tobject := (lcTy_beq_iff ty .tobject).mp (Bool.and_eq_true_iff.mp hstr_ok).2
  have hctx'_eq : ctx' = rf.ctx.bindOwned x ty false true false := by
    unfold checkVal at hcv; exact (Except.ok.inj hcv).symm
  subst hctx'_eq
  dsimp only [PRValWp] at hpr
  rcases hpr with ⟨hbs, hslen, hbytes_le, hwr_le, hprK⟩
  dsimp only [HVal.wp]
  refine ⟨hbs, hslen, Or.inr (Nat.le_trans hbytes_le hres.1),
    Nat.le_trans (Nat.add_le_add_left hwr_le _) hres.2.1, hrc.1.1.2.1, hrc.1.1.2.2.1,
    fun p st' objs' hmeta hwc hle_rem hlb_rem hstr_ex hor => ?_⟩
  obtain ⟨op, hop_m, hop_a, hop_wf, hop_can, hop_rc0, hop_pay, hop_len⟩ := hstr_ex
  have hstr_rep : ObjRep (.str s) p objs' := ⟨op, hop_m, hop_a, hop_wf, hop_can, hop_pay, hop_len⟩
  obtain ⟨rem', wr', h1, h2, h3, h4, hsteps⟩ := bind_onceCell_step_invs (ty := ty)
    (pv := .str s) (bytes := strAllocBytes (s.toUTF8.toList.length + 1))
    hrc hcl hpo hno hpcb hsth hhih hep hsbp hex hsh hres hbytes_le hwr_le hfr
    (by rw [hty_tobj]; rfl) (by rw [hty_tobj]; decide) (by rw [hty_tobj]; rfl)
    hmeta hwc hle_rem hlb_rem hstr_rep ⟨op, hop_m, hop_a, hop_wf, hop_rc0⟩ hor
  exact onceCell_cont_wrap inv0 hfr hsteps (hprK rem' wr' h1 h2 h3 h4) hcont

public theorem letVal_step {m : LcModule} {Δr : PResEnv} {Δh : HEnv}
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
    | nat n => exact lit_nat_step hpvwf hcv hpr inv hcont
    | scalar n =>
      dsimp only [perceusValWf] at hpvwf
      have ⟨hfr, hsc⟩ := Bool.and_eq_true_iff.mp hpvwf
      have hctx'_eq : ctx' = rf.ctx.bindOwned x ty := by
        unfold checkVal at hcv; exact (Except.ok.inj hcv).symm
      subst hctx'_eq
      have hvr : ValRep ty (.bits ty.width (.ofNat ty.width n))
          ⟨ty.toTTy, .ofNat ty.width n⟩ σ.objs := by
        unfold ValRep; rw [ite_eq_left hsc]; exact Or.inl ⟨.ofNat ty.width n, rfl, rfl⟩
      exact let_nonPtr_wrap inv hfr hvr (fun h => absurd hsc h) hpr hcont
    | str s => exact lit_str_step hpvwf hcv hpr inv hcont
  | erased =>
    dsimp only [perceusValWf] at hpvwf
    have ⟨hfr, hp1⟩ := Bool.and_eq_true_iff.mp hpvwf
    have ⟨hns, hnoobj⟩ := Bool.and_eq_true_iff.mp hp1
    have hns_f : ty.isScalar = false := bool_false_of_not_true hns
    have hw64 : ty.width = 64 := ty_width_of_not_scalar hns_f
    have hctx'_eq : ctx' = rf.ctx.bindOwned x ty := by
      unfold checkVal at hcv; exact (Except.ok.inj hcv).symm
    subst hctx'_eq
    have hvr : ValRep ty .erased (Word.i64 1#64) σ.objs := by
      unfold ValRep; rw [hns_f, ite_eq_right (by decide)]
      exact ⟨1#64, rfl, rfl, (fun h => by rw [h] at hnoobj; cases hnoobj), (fun _ => by decide)⟩
    have hw_eq : (⟨ty.toTTy, BitVec.ofNat ty.width (if ty.isScalar = true then 0 else 1)⟩ : Word) =
        Word.i64 1#64 := by
      unfold LcTy.toTTy Word.i64; rw [hns_f, ite_eq_right (by decide), hw64]
    dsimp only [HVal.wp]; rw [hw_eq]
    exact let_nonPtr_wrap inv hfr hvr (fun _ => ⟨1#64, rfl, by decide⟩) hpr hcont
  | oproj i y => exact oproj_step hpvwf hcv hpr inv hcont
  | uproj i y => exact uproj_step hpvwf hsv hcv hpr inv hcont
  | sproj n off y => exact sproj_step hpvwf hsv hcv hpr inv hcont
  | isShared y => exact isShared_step hpvwf hcv hpr inv hcont
  | unbox y => exact unbox_step hpvwf hsv hcv hpr inv hcont
  | box t y => exact box_step hpvwf hsv hcv hpr inv hcont
  | ctor ci as => exact ctor_step hpvwf hsv hcv hpr inv hcont
  | fap f as =>
    have hinit : ∀ a ∈ as, argScalarInit sm a = true := List.all_eq_true.mp hsv
    cases hfind : (mkRcModEnv m).decls.find? (·.1 == f) with
    | some entry =>
      rcases entry with ⟨nm, borrows, pts, rty, isConst⟩
      exact fap_decl_step hmwf hcompat hfind hpvwf hinit hcv hpr hrc hcl hpo hno hpcb hsth hhih
        hep hsbv hsbp hex hsh hres
        (fun hK hctx1 hext1 henv1 hrho1 hother1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => by
          have hfr : binderFreshOwned rf.ctx x = true := (Bool.and_eq_true_iff.mp hpvwf).1
          have hhapp : ∃ ctx1, rf.ctx.applyArgs as borrows = .ok ctx1 ∧
              ctx' = ctx1.bindOwned x ty := by
            dsimp only [checkVal] at hcv
            have hncst : (isConst && as.isEmpty) = false := by
              dsimp only [perceusValWf] at hpvwf; rw [hfind] at hpvwf; dsimp only at hpvwf
              have hp2 := (Bool.and_eq_true_iff.mp hpvwf).2
              cases hc : (isConst && as.isEmpty)
              · rfl
              · rw [hc] at hp2; cases hp2
            rw [hfind] at hcv; dsimp only at hcv; rw [hncst, ite_eq_right (by decide)] at hcv
            cases happ : rf.ctx.applyArgs as borrows with
            | error _ => rw [happ] at hcv; cases hcv
            | ok ctx1 => rw [happ] at hcv; exact ⟨ctx1, rfl, (Except.ok.inj hcv).symm⟩
          rcases hhapp with ⟨ctx1, happ, hce⟩
          have hjsc' : JpsScopeIn ((jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map
              JpEntry.info) ctx' := by
            rw [jps_map_info_mut, hce]
            exact jpsScopeIn_put (applyArgs_nodup hrc.2.1 happ)
              (jpsScopeIn_applyArgs hrc.2.1 happ hjsc)
          have hjok' := jpsOk_let_step hjok (by
            rw [hctx1, hce]
            exact ctx_step_props_applyArgs_bindOwned hrc.2.1 happ hfr ty) hother1 hext1
          exact hcont hK hctx1 henv1 hrho1 rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
            (shadowSmWf_filter_ne hsmwf) h12 h13 (hctx1 ▸ hjsc') hjok' rfl) hx
    | none =>
      exact prim_step hfind hpvwf hinit hcv hpr hjok hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp
        hex hsh hsmwf hres hjsc hcont hx
  | pap _ _ | ap _ _ | reset _ _ | reuse _ _ _ _ =>
    exact False.elim (Bool.false_ne_true (Bool.and_eq_true_iff.mp hpvwf).2)

public theorem let_step {m : LcModule} {retTy : LcTy} {Δr : PResEnv} {Δh : HEnv}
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
  | error _ => rw [hcv] at hcc; cases hcc
  | ok ctx' =>
    rw [hcv] at hcc; dsimp only [Except.bind] at hcc
    have hpw_eq : perceusCodeWf (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) rf.ctx sm
        (.let_ x ty v k) =
        (perceusValWf (mkRcModEnv m) rf.ctx x ty v && valScalarWf sm ty v &&
          match checkVal (mkRcModEnv m) rf.ctx x ty v with
          | .ok ctx1 => perceusCodeWf (mkRcModEnv m) retTy (jpsOk.map JpEntry.info) ctx1
              (letNextMask x v sm) k
          | .error _ => false) := by
      cases v <;> rfl
    rw [hpw_eq, hcv] at hpw
    have ⟨hpw1, hpw_k⟩ := Bool.and_eq_true_iff.mp hpw
    have ⟨hpvwf, hsv⟩ := Bool.and_eq_true_iff.mp hpw1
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
        jpLiveNoMut e.info.id (baseCtxLiveIds e.baseCtx) e.mutVars k = true := fun e he => by
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩; exact hjmut e0 he0
    have hpb' : ∀ e ∈ jpsOk.map (fun e => { e with mutVars := x :: e.mutVars }),
        ∀ pvs, e.PBody pvs := fun e he pvs => by
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩; exact hpb e0 he0 pvs
    rw [← jps_map_info_mut jpsOk x] at hcc hpw_k hK
    subst hctx1; subst hrho1; subst hjmap
    exact hk hcc hpw_k hK h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hjsc' hjok' hjmut' hpb'

/-! ### Higher-Order Closure Lifting -/

private theorem lift_rcInvWith_mono {ct : CloTab} {rt : BitVec 64} {rf rf' : RcFrame}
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
    have hl0 := (hstep_ctx u.id hux).2 (by rw [hgu']; exact congrArg some hlu)
    cases hg0 : rf.ctx.get? u.id with
    | none => rw [hg0] at hl0; cases hl0
    | some u0 =>
      rw [hg0] at hl0; have hl0' := Option.some.inj hl0
      have hty_eq : u.ty = u0.ty := Option.some.inj (by
        have ht := (hstep_ctx u.id hux).1; rw [hgu', hg0] at ht; exact ht)
      obtain ⟨pu, wu, hPu, hHu, hvru, _⟩ :=
        (varInvWith_iff.mp (hrc_iff.2.2.2.1 u0 (RcCtx.get?_mem hg0).1)) hl0'
      rw [(RcCtx.get?_mem hg0).2] at hPu hHu
      have hvru' : ValRepWith ct u.ty pu wu σ'.objs :=
        valRepWith_mono_pred (fun o ho howf _ => hpres o ho howf)
          (fun _ _ _ _ _ _ _ => trivial) (hty_eq ▸ hvru) (fun _ _ _ _ => trivial)
      exact ⟨pu, wu, (henv_ne u.id hux).1.trans hPu,
        (henv_ne u.id hux).2.trans (hty_eq ▸ hHu), hvru'⟩

public theorem shadowOk_filter_set_same {sm : List (Nat × Nat × List Bool)} {ctx ctx' : RcCtx}
    {ρP envP : PValEnv} {x : Nat} {pv : PVal} (hnd' : (ctx'.vars.map RcVar.id).Nodup)
    (hsh : ShadowOk sm ctx ρP envP) (hstep_ctx : ∀ z, z ≠ x →
      ((ctx'.get? z).map RcVar.isLive = some true → (ctx.get? z).map RcVar.isLive = some true)) :
    ShadowOk (sm.filter (·.1 != x)) ctx' (ρP.set x pv) (envP.set x pv) := by
  intro u hu hlu
  by_cases hux : u.id = x
  · have his : isVarScalarInit (sm.filter (·.1 != x)) u.id = true := by
      rw [hux]; unfold isVarScalarInit
      exact List.all_eq_true.mpr fun e he => by
        have hne := bne_iff_ne.mp (List.mem_filter.mp he).2
        exact bne_iff_ne.mpr hne
    rw [ite_eq_left his]; unfold PValEnv.set; rw [ite_eq_left hux, ite_eq_left hux]
  · have hgu' := rcCtx_get?_of_mem hnd' hu
    have hl0 := hstep_ctx u.id hux (by rw [hgu']; exact congrArg some hlu)
    cases hg0 : ctx.get? u.id with
    | none => rw [hg0] at hl0; cases hl0
    | some u0 =>
      rw [hg0] at hl0; have hl0' := Option.some.inj hl0
      have h0 := hsh u0 (RcCtx.get?_mem hg0).1 hl0'
      rw [(RcCtx.get?_mem hg0).2] at h0
      have his : isVarScalarInit (sm.filter (·.1 != x)) u.id = isVarScalarInit sm u.id := by
        unfold isVarScalarInit
        rw [List.all_filter]; congr 1; funext e
        by_cases hex : e.1 = x
        · rw [hex, bne_self_eq_false, bne_iff_ne.mpr (Ne.symm hux)]; rfl
        · rw [bne_iff_ne.mpr hex]; rfl
      rw [his, pvalEnv_set_ne _ _ hux, pvalEnv_set_ne _ _ hux]
      by_cases hisu : isVarScalarInit sm u.id = true
      · rw [ite_eq_left hisu] at h0 ⊢; exact h0
      · rw [ite_eq_right hisu] at h0 ⊢; rw [find?_filter_ne sm hux]; exact h0

private theorem bindOwned_binds_x {c : RcCtx} (hnd : (c.vars.map RcVar.id).Nodup)
    (x : Nat) (ty : LcTy) (excl pers rtok : Bool) :
    ∃ vx ∈ (c.bindOwned x ty excl pers rtok).vars, vx.id = x ∧ vx.ty = ty ∧ vx.isLive = true := by
  refine ⟨_, (RcCtx.put_mem_iff hnd).mpr (Or.inl rfl), rfl, rfl, ?_⟩
  unfold RcVar.isLive
  cases ty.needsRc <;> cases pers <;> cases rtok <;> rfl

private theorem bindBorrowed_binds_x {c : RcCtx} (hnd : (c.vars.map RcVar.id).Nodup)
    (x : Nat) (ty : LcTy) (p? : Option Nat) (pers : Bool) :
    ∃ vx ∈ (c.bindBorrowed x ty p? pers).vars, vx.id = x ∧ vx.ty = ty ∧ vx.isLive = true := by
  refine ⟨_, (RcCtx.put_mem_iff hnd).mpr (Or.inl rfl), rfl, rfl, ?_⟩
  unfold RcVar.isLive
  cases ty.needsRc <;> cases pers <;> rfl

private theorem checkVal_box_binds_x {env : RcModEnv} {ctx ctx' : RcCtx} {x : Nat} {t : LcTy}
    {obj : Nat} {ty : LcTy} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hcv : checkVal env ctx x ty (.box t obj) = .ok ctx') :
    ∃ vx ∈ ctx'.vars, vx.id = x ∧ vx.ty = ty ∧ vx.isLive = true := by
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
              · rw [ite_eq_right hsm_obj] at hcv; cases hcv
                exact bindOwned_binds_x hnd x ty (t == .uint64 || t == .usize || t == .float)
                  false false

private theorem checkVal_fap_binds_x {env : RcModEnv} {ctx ctx' : RcCtx} {x : Nat} {ty : LcTy}
    {f : String} {as : List LcArg} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hcv : checkVal env ctx x ty (.fap f as) = .ok ctx') :
    ∃ vx ∈ ctx'.vars, vx.id = x ∧ vx.ty = ty ∧ vx.isLive = true := by
  dsimp only [checkVal] at hcv
  cases hfd : env.decls.find? (·.1 == f) with
  | some di =>
    rcases di with ⟨_, brs, _, _, isC⟩; rw [hfd] at hcv; dsimp only at hcv
    by_cases hc : (isC && as.isEmpty) = true
    · rw [ite_eq_left hc] at hcv; cases hcv; exact bindOwned_binds_x hnd x ty false true false
    · rw [ite_eq_right hc] at hcv
      cases ha : ctx.applyArgs as brs with
      | error _ => rw [ha] at hcv; cases hcv
      | ok c1 =>
        rw [ha] at hcv; cases hcv
        exact bindOwned_binds_x (applyArgs_nodup hnd ha) x ty false false false
  | none =>
    rw [hfd] at hcv; dsimp only at hcv
    cases hsig : primRcSig f as.length with
    | none => rw [hsig] at hcv; cases hcv
    | some sr =>
      rcases sr with ⟨brs, rk⟩; rw [hsig] at hcv; dsimp only at hcv
      cases ha : ctx.applyArgs as brs with
      | error _ => rw [ha] at hcv; cases hcv
      | ok c1 =>
        rw [ha] at hcv; dsimp only [Bind.bind, Except.bind] at hcv
        have hnd1 := applyArgs_nodup hnd ha
        cases rk with
        | owned => cases hcv; exact bindOwned_binds_x hnd1 x ty false false false
        | persistent => cases hcv; exact bindOwned_binds_x hnd1 x ty false true false
        | borrowed idx =>
          dsimp only at hcv
          cases hget : as[idx]? with
          | none => rw [hget] at hcv; cases hcv; exact bindBorrowed_binds_x hnd1 x ty none false
          | some ai =>
            rw [hget] at hcv
            cases ai with
            | erased => cases hcv; exact bindBorrowed_binds_x hnd1 x ty none false
            | var src =>
              dsimp only at hcv
              cases hp : c1.projBacking src with
              | error _ => rw [hp] at hcv; cases hcv
              | ok bp =>
                rcases bp with ⟨p?, pers⟩; rw [hp] at hcv; cases hcv
                exact bindBorrowed_binds_x hnd1 x ty p? pers

public theorem checkVal_nondecl_binds_x {env : RcModEnv} {ctx ctx' : RcCtx} {x : Nat}
    {ty : LcTy} {v : LcVal} (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hpvwf : perceusValWf env ctx x ty v = true) (hcv : checkVal env ctx x ty v = .ok ctx') :
    ∃ vx ∈ ctx'.vars, vx.id = x ∧ vx.ty = ty ∧ vx.isLive = true := by
  cases v with
  | lit l =>
    cases l with
    | nat n =>
      dsimp only [checkVal] at hcv
      by_cases h1 : (!ty.needsRc) = true
      · rw [ite_eq_left h1] at hcv; cases hcv; exact bindOwned_binds_x hnd x ty false false false
      · rw [ite_eq_right h1] at hcv
        by_cases h2 : n < 2 ^ 63
        · rw [ite_eq_left h2] at hcv; cases hcv; exact bindOwned_binds_x hnd x ty false false false
        · rw [ite_eq_right h2] at hcv; cases hcv; exact bindOwned_binds_x hnd x ty false true false
    | scalar _ =>
      dsimp only [checkVal] at hcv; cases hcv; exact bindOwned_binds_x hnd x ty false false false
    | str _ =>
      dsimp only [checkVal] at hcv; cases hcv; exact bindOwned_binds_x hnd x ty false true false
  | erased =>
    dsimp only [checkVal] at hcv; cases hcv; exact bindOwned_binds_x hnd x ty false false false
  | ctor ci as =>
    dsimp only [checkVal] at hcv
    by_cases hsc : ci.isScalar = true
    · rw [ite_eq_left hsc] at hcv; cases hcv; exact bindOwned_binds_x hnd x ty false false false
    · rw [ite_eq_right hsc] at hcv
      cases ha : ctx.applyArgs as (List.replicate as.length false) with
      | error _ => rw [ha] at hcv; cases hcv
      | ok c1 =>
        rw [ha] at hcv; cases hcv
        exact bindOwned_binds_x (applyArgs_nodup hnd ha) x ty true false false
  | oproj _ obj =>
    dsimp only [checkVal] at hcv
    cases hp : ctx.projBacking obj with
    | error _ => rw [hp] at hcv; cases hcv
    | ok bp =>
      rcases bp with ⟨p?, pers⟩; rw [hp] at hcv; cases hcv
      exact bindBorrowed_binds_x hnd x ty p? pers
  | uproj _ obj | sproj _ _ obj | unbox obj | isShared obj =>
    dsimp only [checkVal] at hcv
    cases hc : ctx.checkLive obj with
    | error _ => rw [hc] at hcv; cases hcv
    | ok _ => rw [hc] at hcv; cases hcv; exact bindOwned_binds_x hnd x ty false false false
  | box t obj => exact checkVal_box_binds_x hnd hcv
  | fap f as => exact checkVal_fap_binds_x hnd hcv
  | pap _ _ | ap _ _ | reset _ _ | reuse _ _ _ _ =>
    exact False.elim (Bool.false_ne_true (Bool.and_eq_true_iff.mp hpvwf).2)

public theorem unerase_let_frame {ct : CloTab} {rt : BitVec 64} {rf0 rf rf'_e : RcFrame}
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
    · rw [ite_eq_left his] at hs1 hs2
      dsimp only [rf']; rw [← hs1, ← hs2, hρ_eq]
      refine ⟨?_, fun cidx fs sc hctor => ?_⟩
      · cases (ρP.set x pv) u.id with
        | none => rfl
        | some p0 => exact eraseCloPVal_tag? p0
      · rw [hctor]; exact ⟨eraseCloPVals fs, sc, rfl⟩
    · rw [ite_eq_right his] at hs1 hs2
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
    have hteq : ((eraseCloFrame rf').envP pr.1).bind PVal.tag? =
        (rf'_e.envP pr.1).bind PVal.tag? := by
      have ha := (htag_agree vb (RcCtx.get?_mem hgb).1 hbl).1
      rw [(RcCtx.get?_mem hgb).2] at ha
      rw [ha]; dsimp only [eraseCloFrame, eraseCloEnvP]
      cases rf'.envP pr.1 with
      | none => rfl
      | some p0 => exact eraseCloPVal_tag? p0
    dsimp only [rf'] at hteq ⊢; rwa [hteq]
  have hrc_er' : RcInv rt (eraseCloFrame rf') (eraseCloState σ') := by
    refine ⟨hrc_e'.1, hrc_e'.2.1, hrc_e'.2.2.1, fun v hv hlv => ?_, hspi_er⟩
    obtain ⟨_, w_v, _, hH_v, _, hnon_v⟩ := hrc_e'.2.2.2.1 v hv hlv
    by_cases hvx : v.id = x
    · have hvt : v.ty = ty := hx_ty v hv hvx
      have hw_eq : w_v = rw := by
        rw [henvH, hvx] at hH_v; unfold HValEnv.set at hH_v
        rw [ite_eq_left rfl] at hH_v
        exact (congrArg Prod.snd (Option.some.inj hH_v)).symm
      rw [hw_eq] at hH_v hnon_v
      exact ⟨eraseCloPVal pv_h, rw,
        by dsimp only [eraseCloFrame, eraseCloEnvP, rf']; unfold PValEnv.set
           rw [ite_eq_left hvx]; rfl,
        hH_v, hvt ▸ valRep_eraseClo hvr_h, hnon_v⟩
    · have hgu' : rf'_e.ctx.get? v.id = some v := rcCtx_get?_of_mem hrc_e'.2.1 hv
      have hl0 := (hstep_ctx v.id hvx).2 (by rw [hgu']; exact congrArg some hlv)
      cases hg0 : rf.ctx.get? v.id with
      | none => rw [hg0] at hl0; cases hl0
      | some v0 =>
        rw [hg0] at hl0; have hl0' := Option.some.inj hl0
        have hty_eq : v.ty = v0.ty := Option.some.inj (by
          have ht := (hstep_ctx v.id hvx).1; rw [hgu', hg0] at ht; exact ht)
        obtain ⟨pv0, w0, hP0, hH0, hvr0, _⟩ :=
          (varInvWith_iff.mp (hrc_iff.2.2.2.1 v0 (RcCtx.get?_mem hg0).1)) hl0'
        rw [(RcCtx.get?_mem hg0).2] at hP0 hH0
        have hw_eq : w_v = w0 := by
          have hh := hH_v
          rw [henvH, hvalEnv_set_ne _ _ _ hvx, hH0] at hh
          exact (congrArg Prod.snd (Option.some.inj hh)).symm
        rw [hw_eq] at hH_v hnon_v
        have hvr0' : ValRepWith ct v.ty pv0 w0 σ'.objs :=
          valRepWith_mono_pred (fun o ho howf _ => hpres o ho howf)
            (fun _ _ _ _ _ _ _ => trivial) (hty_eq ▸ hvr0) (fun _ _ _ _ => trivial)
        exact ⟨eraseCloPVal pv0, w0,
          by dsimp only [eraseCloFrame, eraseCloEnvP, rf']
             rw [pvalEnv_set_ne _ _ hvx, hP0]; rfl,
          hH_v, valRep_eraseClo hvr0', hnon_v⟩
  have hrc' : RcInvWith ct rt rf' σ' :=
    lift_rcInvWith_mono hrc hcln' hpres hrc_er' hstep_ctx
      (fun z hz => ⟨pvalEnv_set_ne _ _ hz, by rw [henvH]; exact hvalEnv_set_ne _ _ _ hz⟩)
      ⟨by dsimp only [rf']; unfold PValEnv.set; rw [ite_eq_left rfl],
       by dsimp only [rf']; rw [henvH]; unfold HValEnv.set; rw [ite_eq_left rfl],
       hx_ty⟩ hvr_h
  have hep_step : EntryPres rf σ rf' σ' :=
    entryPres_of_erased_step hrc_iff.1.1.2.1 hwf_σ' hdeq_lift ⟨hep_e'.1, hep_e'.2.1, hep_e'.2.2⟩
  have hex' : ExclCtorHeap rf' := fun u hu hlu hexu hnou hpsu cidx fs sc hPu => by
    obtain ⟨fs_e, sc_e, hPu_e⟩ := (htag_agree u hu hlu).2 cidx fs sc hPu
    exact hex_e' u hu hlu hexu hnou hpsu cidx fs_e sc_e hPu_e
  exact ⟨hep_e'.2.2.1, hrc',
    parentChildBacked_eraseClo_iff.mp (show ParentChildBacked (eraseCloFrame rf') _ from hpcb_e'),
    hsth_e', handlesInHeap_eraseCloObj_iff.mp hhih_e',
    entryPres_trans hrc_iff.1.1.2.1 hrc_iff.1.2 hep hep_step,
    hex', hsh', resStateInv_eraseCloState_iff.mp hres_e'⟩

private theorem eraseCloPVal_box_scalar {t : LcTy} (htsc : t.isScalar = true) (yv : PVal) :
    (eraseCloPVal yv).box t = yv.box t ∧ ∀ r, yv.box t = some r → noCloRec r = true := by
  rw [pval_box_of_isScalar htsc, pval_box_of_isScalar htsc]
  cases yv with
  | nat _ | bits _ _ | erased =>
    exact ⟨rfl, fun _ h => by cases Option.some.inj h; rfl⟩
  | ctor _ fs sc =>
    cases fs with
    | nil =>
      cases sc with
      | nil => exact ⟨rfl, fun _ h => by cases Option.some.inj h; rfl⟩
      | cons _ _ => exact ⟨rfl, fun _ h => by cases h⟩
    | cons _ _ =>
      dsimp only [eraseCloPVal, eraseCloPVals]
      exact ⟨rfl, fun _ h => by cases h⟩
  | str _ | arr _ | barr _ | int _ | clo _ _ _ =>
    exact ⟨rfl, fun _ h => by cases h⟩

private theorem prValWp_fap_eraseClo {env : RcModEnv} {Δr : PResEnv} {ctx : RcCtx}
    {ρP : PValEnv} {x : Nat} {ty : LcTy} {f : String} {as : List LcArg} {rem wr rcr : Nat}
    {K : PResPost} {Xp : PResXPost} (hpvwf : perceusValWf env ctx x ty (.fap f as) = true)
    (hnone : env.decls.find? (·.1 == f) = none) (hne_oob : f ≠ "outOfBounds._redArg")
    (hpr : PRValWp env Δr ρP ty (.fap f as) rem wr rcr K Xp) :
    PRValWp env PResEnv.bot (eraseCloEnvP ρP) ty (.fap f as) rem wr rcr
      (fun pv_e rem' wr' rcr' =>
        ∃ pv, eraseCloPVal pv = pv_e ∧ K pv rem' wr' rcr' ∧
          nondeclValTag ρP ty (.fap f as) pv) Xp := by
  dsimp only [PRValWp] at hpr ⊢; rw [eraseCloEnvP_evalArgs]
  cases hevp : ρP.evalArgs as with
  | none => rw [hevp] at hpr; cases hpr
  | some pvs =>
    have hfind_f : (env.decls.find? (·.1 == f)).isSome = false := by rw [hnone]; rfl
    have hoob_f : (f == "outOfBounds._redArg") = false := beq_false_of_ne hne_oob
    rw [hevp] at hpr; rw [hfind_f, hoob_f] at hpr ⊢
    dsimp only [Option.map] at hpr ⊢
    rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hpr ⊢
    rcases hpr with ⟨hpprim, hm⟩
    cases hpval : primP f pvs with
    | none => rw [hpval] at hm; cases hm
    | some pv_res =>
      rw [hpval] at hm; dsimp only at hm
      have hpw : perceusPrimWf f as.length = true := by
        dsimp only [perceusValWf] at hpvwf; rw [hnone] at hpvwf
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
            hpvwf).2).1).1).1).1).1
      have hpvs_len : pvs.length = as.length := evalArgs_len_eq hevp
      obtain ⟨hsafe_e, hpval_e, hnc⟩ := primP_eraseClo hpw hpvs_len hm.1 hpval
      rw [hpval_e]
      refine ⟨hpprim, hsafe_e, pv_res, rfl, hm.2, ?_⟩
      dsimp only [nondeclValTag]
      by_cases h1 : (f == "Array.get!InternalBorrowed") = true
      · rw [ite_eq_left h1]; exact ⟨pvs, hevp, hm.1, hpval⟩
      · rw [ite_eq_right h1]
        by_cases h2 : (f == "Array.propagateMark" || f == "ByteArray.propagateMark" ||
            f == "String.propagateMark") = true
        · rw [ite_eq_left h2]
          refine ⟨pvs, hevp, ?_⟩
          rcases Bool.or_eq_true_iff.mp h2 with h2a | h2c
          · rcases Bool.or_eq_true_iff.mp h2a with h2aa | h2ab
            · have hf := beq_iff_eq.mp h2aa; subst hf
              obtain ⟨p0, p1, p2, ys, rfl⟩ :=
                list_eq4 (hpvs_len.trans (perceusPrimWf_arrPm_len hpw))
              cases Option.some.inj hpval; rfl
            · have hf := beq_iff_eq.mp h2ab; subst hf
              obtain ⟨p0, ys, rfl⟩ := list_eq2 (hpvs_len.trans (perceusPrimWf_baPm_len hpw))
              cases Option.some.inj hpval; rfl
          · have hf := beq_iff_eq.mp h2c; subst hf
            obtain ⟨p0, ys, rfl⟩ := list_eq2 (hpvs_len.trans (perceusPrimWf_strPm_len hpw))
            cases Option.some.inj hpval; rfl
        · have h2f := Bool.eq_false_iff.mpr h2
          rw [h2f, ite_eq_right (by decide)]
          exact hnc (fun heq => h1 (beq_iff_eq.mpr heq)) h2f

public theorem prValWp_nondecl_eraseClo {env : RcModEnv} {Δr : PResEnv} {ctx : RcCtx}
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
      · rw [ite_eq_left hn] at hpr ⊢; exact ⟨.nat n, rfl, hpr, rfl⟩
      · rw [ite_eq_right hn] at hpr ⊢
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
    | none => rw [hevp] at hpr; cases hpr
    | some pvs =>
      rw [hevp] at hpr; dsimp only [Option.map, PVal.mkCtor] at hpr ⊢
      by_cases hsc : ci.isScalar = true
      · rw [ite_eq_left hsc] at hpr ⊢
        by_cases hts : ty.isScalar = true
        · rw [ite_eq_left hts] at hpr ⊢; dsimp only at hpr ⊢; rw [ite_eq_left hsc] at hpr ⊢
          exact ⟨_, rfl, hpr, by dsimp only [nondeclValTag]; rw [ite_eq_left hsc]; rfl⟩
        · rw [ite_eq_right hts] at hpr ⊢; dsimp only at hpr ⊢; rw [ite_eq_left hsc] at hpr ⊢
          exact ⟨_, rfl, hpr, by dsimp only [nondeclValTag]; rw [ite_eq_left hsc]; rfl⟩
      · rw [ite_eq_right hsc] at hpr ⊢; rw [List.length_map]
        by_cases hsz : (pvs.length == ci.size) = true
        · rw [ite_eq_left hsz] at hpr ⊢; dsimp only at hpr ⊢; rw [ite_eq_right hsc] at hpr ⊢
          exact ⟨hpr.1, hpr.2.1, _, by unfold eraseCloPVal; rw [eraseCloPVals_eq_map], hpr.2.2,
            by dsimp only [nondeclValTag]; rw [ite_eq_right hsc]
               exact ⟨pvs, hevp, beq_iff_eq.mp hsz, rfl⟩⟩
        · rw [ite_eq_right hsz] at hpr; cases hpr
  | oproj i y =>
    dsimp only [PRValWp, eraseCloEnvP] at hpr ⊢
    cases hy : ρP y with
    | none => rw [hy] at hpr; cases hpr
    | some yv =>
      rw [hy] at hpr; dsimp only [Option.map, Option.bind] at hpr ⊢
      cases yv with
      | ctor cidx fs sc =>
        dsimp only [eraseCloPVal, PVal.getObj?] at hpr ⊢
        cases hfi : fs[i]? with
        | none => rw [hfi] at hpr; cases hpr
        | some pv =>
          rw [hfi] at hpr
          have hfi_e : (eraseCloPVals fs)[i]? = some (eraseCloPVal pv) := by
            rw [eraseCloPVals_eq_map, List.getElem?_map, hfi]; rfl
          rw [hfi_e]
          exact ⟨pv, rfl, hpr, by dsimp only [nondeclValTag]; rw [hy]; exact hfi⟩
      | _ => cases hpr
  | uproj i y =>
    dsimp only [PRValWp, eraseCloEnvP] at hpr ⊢
    cases hy : ρP y with
    | none => rw [hy] at hpr; cases hpr
    | some yv =>
      rw [hy] at hpr; dsimp only [Option.map, Option.bind] at hpr ⊢
      cases yv with
      | ctor cidx fs sc =>
        dsimp only [eraseCloPVal, PVal.getUsize?] at hpr ⊢
        rw [eraseCloPVals_length]
        by_cases h1 : fs.length ≤ i
        · rw [ite_eq_left h1] at hpr ⊢
          by_cases h2 : 8 * (i - fs.length) + 8 ≤ sc.length
          · rw [ite_eq_left h2] at hpr ⊢; exact ⟨_, rfl, hpr, rfl⟩
          · rw [ite_eq_right h2] at hpr; cases hpr
        · rw [ite_eq_right h1] at hpr; cases hpr
      | _ => cases hpr
  | sproj n off y =>
    dsimp only [PRValWp, eraseCloEnvP] at hpr ⊢
    cases hy : ρP y with
    | none => rw [hy] at hpr; cases hpr
    | some yv =>
      rw [hy] at hpr; dsimp only [Option.map, Option.bind] at hpr ⊢
      cases yv with
      | ctor cidx fs sc =>
        dsimp only [eraseCloPVal, PVal.getScalar?] at hpr ⊢
        rw [eraseCloPVals_length]
        by_cases h1 : fs.length ≤ n
        · rw [ite_eq_left h1] at hpr ⊢
          by_cases h2 : 8 * (n - fs.length) + off + ty.toTTy.bytes ≤ sc.length
          · rw [ite_eq_left h2] at hpr ⊢; exact ⟨_, rfl, hpr, rfl⟩
          · rw [ite_eq_right h2] at hpr; cases hpr
        · rw [ite_eq_right h1] at hpr; cases hpr
      | _ => cases hpr
  | box t y =>
    have htsc : t.isScalar = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hpvwf).2).1
    dsimp only [PRValWp, eraseCloEnvP] at hpr ⊢
    cases hy : ρP y with
    | none => rw [hy] at hpr; cases hpr
    | some yv =>
      rw [hy] at hpr; dsimp only [Option.map, Option.bind] at hpr ⊢
      have hbox_eq := eraseCloPVal_box_scalar htsc yv
      rw [hbox_eq.1]
      cases hb : yv.box t with
      | none => rw [hb] at hpr; cases hpr
      | some r =>
        have hnc := hbox_eq.2 r hb
        rw [hb] at hpr; dsimp only at hpr ⊢
        by_cases hbig : (t == .uint64 || t == .usize || t == .float) = true
        · rw [ite_eq_left hbig] at hpr ⊢
          exact ⟨hpr.1, hpr.2.1, r, eraseCloPVal_of_noCloRec hnc, hpr.2.2, hnc⟩
        · rw [ite_eq_right hbig] at hpr ⊢
          exact ⟨r, eraseCloPVal_of_noCloRec hnc, hpr, hnc⟩
  | unbox y =>
    dsimp only [PRValWp, eraseCloEnvP] at hpr ⊢
    cases hy : ρP y with
    | none => rw [hy] at hpr; cases hpr
    | some yv =>
      rw [hy] at hpr; dsimp only [Option.map, Option.bind] at hpr ⊢
      cases hub : yv.unbox ty with
      | none => rw [hub] at hpr; cases hpr
      | some r =>
        rw [hub] at hpr; dsimp only at hpr
        have hno : noCloRec yv = true ∧ noCloRec r = true := by
          cases yv with
          | bits _ _ | nat _ | erased => exact ⟨rfl, by cases Option.some.inj hub; rfl⟩
          | ctor _ fs sc =>
            cases fs with
            | nil =>
              cases sc with
              | nil => exact ⟨rfl, by cases Option.some.inj hub; rfl⟩
              | cons _ _ => cases hub
            | cons _ _ => cases hub
          | str _ | arr _ | barr _ | int _ | clo _ _ _ => cases hub
        rw [eraseCloPVal_of_noCloRec hno.1, hub]
        exact ⟨hpr.1, r, eraseCloPVal_of_noCloRec hno.2, hpr.2, hno.2⟩
  | isShared y =>
    dsimp only [PRValWp, eraseCloEnvP] at hpr ⊢
    cases hy : ρP y with
    | none => rw [hy] at hpr; cases hpr
    | some yv =>
      rw [hy] at hpr; dsimp only [Option.map] at hpr ⊢
      rw [isTaggedPVal_eraseCloPVal]
      exact ⟨hpr.1, fun b => ⟨.bool b, rfl, hpr.2 b, rfl⟩⟩
  | fap f as =>
    exact prValWp_fap_eraseClo hpvwf (hnondecl f as rfl).1 (hnondecl f as rfl).2 hpr
  | pap _ _ | ap _ _ | reset _ _ | reuse _ _ _ _ =>
    exact False.elim (Bool.false_ne_true (Bool.and_eq_true_iff.mp hpvwf).2)

private abbrev UnEraseKe (ct : CloTab) (rf : RcFrame) (σ : HState)
    (sm : List (Nat × Nat × List Bool)) (ρP : PValEnv) (x : Nat) (ty : LcTy) (v : LcVal)
    (ctx' : RcCtx) (Kh_e Kh : HPost) : Prop :=
  ∀ rw σ'_e, Kh_e rw σ'_e → ∀ (σ' : HState),
    σ'_e = eraseCloState σ' → (∀ o ∈ σ.objs, o ∈ σ'.objs) →
    (∀ o' ∈ σ'.objs, o' ∈ σ.objs ∨ o'.tag ≠ closureTag) →
    (∀ pv, (∀ o_e ∈ (eraseCloState σ').objs, o_e.Wf) → nondeclValTag ρP ty v pv →
      (noCloRec pv = true ∧ ∀ ci args, v = .ctor ci args → ci.isScalar = true) ∨
      ∃ pv_h, ValRepWith ct ty pv_h rw σ'.objs ∧
        ShadowOk (letNextMask x v sm) ctx' (ρP.set x pv) (rf.envP.set x pv_h)) →
    Kh rw σ'

private abbrev ArrGetWp (wdv : Word) (arrBv : BitVec 64) (idxNat : Nat)
    (σ : HState) (K : HPost) : Prop :=
  match wdv.toBV64?, some arrBv, some (BitVec.ofNat 64 (2 * idxNat + 1)) with
  | some dv, some arr, some idx =>
    ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
      let ret := if (idx &&& 1#64) ≠ 0#64 then
        if h : (idx >>> 1).toNat < arrObj.fields.length then arrObj.fields[(idx >>> 1).toNat]'h
        else dv else dv
      K (Word.i64 ret) σ
  | _, _, _ => False

private theorem hval_wp_fap_get_unerase {ct : CloTab} {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x : Nat} {ty : LcTy} {as : List LcArg}
    {pvs : List PVal} {ws : List Word} {ctx' : RcCtx} {Kh_e Kh : HPost} {Xh : HXPost}
    (hpw : perceusPrimWf "Array.get!InternalBorrowed" as.length = true)
    (hpretw : perceusPrimRetWf "Array.get!InternalBorrowed" ty = true)
    (hpaw : perceusPrimArgsWf rf.ctx "Array.get!InternalBorrowed" as = true)
    (hrc : RcInvWith ct rt rf σ) (hsh : ShadowOk sm rf.ctx ρP rf.envP)
    (hnd_ctx' : (ctx'.vars.map RcVar.id).Nodup)
    (hstep_ag : ∀ z, z ≠ x → (ctx'.get? z).map (·.ty) = (rf.ctx.get? z).map (·.ty) ∧
      ((ctx'.get? z).map RcVar.isLive = some true → (rf.ctx.get? z).map RcVar.isLive = some true))
    (hlive : ∀ a ∈ as, a = .erased ∨
      ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hevp : ρP.evalArgs as = some pvs) (hevp_rf : rf.envP.evalArgs as = some pvs)
    (hws : rf.envH.evalArgsOwn as = some ws) {pv_res : PVal}
    (hpval : primP "Array.get!InternalBorrowed" pvs = some pv_res)
    (hsafe : primResSafe "Array.get!InternalBorrowed" pvs)
    (hKe : UnEraseKe ct rf σ sm ρP x ty (.fap "Array.get!InternalBorrowed" as) ctx' Kh_e Kh)
    (hwp : HPrim.wp rt "Array.get!InternalBorrowed" ws Kh_e (fun c _ => Xh c σ)
      (eraseCloState σ)) :
    HPrim.wp rt "Array.get!InternalBorrowed" ws Kh Xh σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hty_eq : ty = .tobject := lcTy_beq_eq.mp hpretw
  subst hty_eq
  have has4 : as.length = 4 := perceusPrimWf_arrGet_len hpw
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list_eq4 has4
  obtain ⟨p0, pdv, pa, pi, rfl⟩ := list_eq4 ((evalArgs_len_eq hevp_rf).trans has4)
  obtain ⟨w0, wdv, wa, wi, rfl⟩ := list_eq4 ((evalArgsOwn_len_eq hws).trans has4)
  cases pa with
  | arr xs =>
    cases pi with
    | nat idxNat =>
      change some (xs.getD idxNat pdv) = some pv_res at hpval; cases hpval
      change idxNat < 2 ^ 63 ∧ idxNat < xs.length at hsafe
      obtain ⟨_, _, hep2, hew2⟩ :=
        evalArgs_getElem_pair hevp_rf hws (i := 2) (by dsimp only [List.length]; decide)
      obtain ⟨_, _, hep3, hew3⟩ :=
        evalArgs_getElem_pair hevp_rf hws (i := 3) (by dsimp only [List.length]; decide)
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hep2 hew2 hep3 hew3
      have hm2 : a2 ∈ [a0, a1, a2, a3] :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hans2 : argsNonScalar rf.ctx [a2] = true := by
        unfold argsNonScalar; rw [List.all_cons, List.all_nil, List.all_eq_true.mp hpaw a2 hm2]; rfl
      obtain ⟨arrBv, hwa_eq, harr_rep⟩ :=
        evalArg_nonSc_objRepWith hrc (hlive a2 hm2) hans2 hep2 hew2
      subst hwa_eq
      have hwi_eq : wi = Word.i64 (BitVec.ofNat 64 (2 * idxNat + 1)) := by
        rcases hlive a3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))) with
          rfl | ⟨z3, vz3, rfl, hgz3, hlz3⟩
        · cases hep3
        · obtain ⟨pv3, w3, hP3, hH3, hvr3, _⟩ :=
            (varInvWith_iff.mp (hrc_iff.2.2.2.1 vz3 (RcCtx.get?_mem hgz3).1)) hlz3
          rw [(RcCtx.get?_mem hgz3).2] at hP3 hH3
          dsimp only [PValEnv.evalArg] at hep3; rw [hP3] at hep3; cases Option.some.inj hep3
          dsimp only [HValEnv.evalArgOwn] at hew3; rw [hH3] at hew3; cases Option.some.inj hew3
          have hvr3' := valRepWith_iff.mp hvr3
          by_cases hsc3 : vz3.ty.isScalar = true
          · rw [ite_eq_left hsc3] at hvr3'
            rcases hvr3' with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          · rw [ite_eq_right hsc3] at hvr3'
            rcases hvr3' with ⟨bv3, rfl, hobj3, _⟩
            dsimp only [ObjRepWith] at hobj3; rw [(natRep_small hsafe.1).mp hobj3]
      subst hwi_eq
      have hsp : splitDot "Array.get!InternalBorrowed" = ["Array", "get!InternalBorrowed"] := rfl
      unfold HPrim.wp at hwp ⊢; rw [hsp] at hwp ⊢
      rcases hwp with hwp_a | hwp_ext
      · left
        change ArrGetWp wdv arrBv idxNat (eraseCloState σ) Kh_e at hwp_a
        change ArrGetWp wdv arrBv idxNat σ Kh
        unfold ArrGetWp at hwp_a ⊢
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
          have ho_eq := obj_eq_of_addr_nodup hrc_iff.1.2 hm_orig ho1 (haddr.trans hoa1.symm)
          subst ho_eq
          have hflen : arrObj.fields.length = xs.length := (objFieldsRepWith_length hfrep_xs).symm
          have hidx_sh := boxNat_ushift1_toNat hsafe.1
          have hlt_f : (BitVec.ofNat 64 (2 * idxNat + 1) >>> 1).toNat < arrObj.fields.length := by
            rw [hidx_sh, hflen]; exact hsafe.2
          refine ⟨arrObj, hm_orig, haddr, hcanon, hrc_iff.1.1.2.1, ?_⟩
          rw [dite_eq_left hlt_f, ite_eq_left (boxNat_and1_ne_zero idxNat)] at hk_e ⊢
          refine hKe _ _ hk_e σ rfl (fun _ h => h) (fun _ h => Or.inl h) fun pv _ htag => Or.inr ?_
          dsimp only [nondeclValTag] at htag; rw [ite_eq_left (by decide)] at htag
          rcases htag with ⟨pvs', hevp', _, hpval'⟩
          rw [hevp] at hevp'; cases Option.some.inj hevp'
          change some (xs.getD idxNat pdv) = some pv at hpval'
          have hpv_eq := Option.some.inj hpval'
          have hgetd : xs.getD idxNat pdv = xs[idxNat]'hsafe.2 := by
            unfold List.getD; rw [List.getElem?_eq_getElem hsafe.2]; rfl
          rw [← hpv_eq, hgetd]
          have hf_rep := objFieldsRepWith_getElem hfrep_xs hsafe.2 (hflen.symm ▸ hsafe.2)
          have hidx_elem : arrObj.fields[(BitVec.ofNat 64 (2 * idxNat + 1) >>> 1).toNat]'hlt_f =
              arrObj.fields[idxNat]'(hflen.symm ▸ hsafe.2) := by
            simp only [hidx_sh]
          rw [hidx_elem]
          refine ⟨xs[idxNat]'hsafe.2, ?_,
            shadowOk_filter_set_same hnd_ctx' hsh (fun z hz => (hstep_ag z hz).2)⟩
          rw [valRepWith_iff]
          exact ⟨_, rfl, hf_rep, (fun h => by cases h), (fun h => by cases h)⟩
      · exact False.elim hwp_ext
    | _ => cases hpval
  | _ => cases hpval

private theorem hval_wp_fap_pm_unerase {ct : CloTab} {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x : Nat} {ty : LcTy} {f : String}
    {as : List LcArg} {pvs : List PVal} {ws : List Word} {ctx' : RcCtx} {Kh_e Kh : HPost}
    {Xh : HXPost}
    (hf_pm : (f == "Array.propagateMark" || f == "ByteArray.propagateMark" ||
      f == "String.propagateMark") = true)
    (hpw : perceusPrimWf f as.length = true) (hpretw : perceusPrimRetWf f ty = true)
    (hpaw : perceusPrimArgsWf rf.ctx f as = true)
    (hpm_ty : (ty == .tobject ||
      match as.getLast? with
      | some (.var y) =>
          match rf.ctx.get? y with | some vy => vy.ty == .object | none => false
      | _ => false) = true)
    (hrc : RcInvWith ct rt rf σ) (hsh : ShadowOk sm rf.ctx ρP rf.envP)
    (hnd_ctx' : (ctx'.vars.map RcVar.id).Nodup)
    (hstep_ag : ∀ z, z ≠ x → (ctx'.get? z).map (·.ty) = (rf.ctx.get? z).map (·.ty) ∧
      ((ctx'.get? z).map RcVar.isLive = some true → (rf.ctx.get? z).map RcVar.isLive = some true))
    (hlive : ∀ a ∈ as, a = .erased ∨
      ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hevp : ρP.evalArgs as = some pvs) (hevp_rf : rf.envP.evalArgs as = some pvs)
    (hws : rf.envH.evalArgsOwn as = some ws)
    (hKe : UnEraseKe ct rf σ sm ρP x ty (.fap f as) ctx' Kh_e Kh)
    (hwp : HPrim.wp rt f ws Kh_e (fun c _ => Xh c σ) (eraseCloState σ)) :
    HPrim.wp rt f ws Kh Xh σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hpm_or : f = "Array.propagateMark" ∨ f = "ByteArray.propagateMark" ∨
      f = "String.propagateMark" :=
    (Bool.or_eq_true_iff.mp hf_pm).elim
      (fun h1 => (Bool.or_eq_true_iff.mp h1).elim
        (fun h => Or.inl (beq_iff_eq.mp h)) (fun h => Or.inr (Or.inl (beq_iff_eq.mp h))))
      (fun h => Or.inr (Or.inr (beq_iff_eq.mp h)))
  have hf_get_f : (f == "Array.get!InternalBorrowed") = false := by
    rcases hpm_or with rfl | rfl | rfl <;> rfl
  have hty_nrc : ty.needsRc = true := by rcases hpm_or with rfl | rfl | rfl <;> exact hpretw
  have hty_ns : ty.isScalar = false := lcTy_isScalar_false_of_needsRc hty_nrc
  have hty_nt : ty ≠ .tagged := (ty_needsRc_ne_tagged hty_nrc).1
  have hpa : argsNonScalar rf.ctx as = true := by
    rcases hpm_or with rfl | rfl | rfl
    · obtain ⟨_, _, _, _, h_as⟩ := list_eq4 (perceusPrimWf_arrPm_len hpw)
      rw [h_as] at hpaw ⊢; exact hpaw
    · obtain ⟨_, _, h_as⟩ := list_eq2 (perceusPrimWf_baPm_len hpw); rw [h_as] at hpaw ⊢; exact hpaw
    · obtain ⟨_, _, h_as⟩ := list_eq2 (perceusPrimWf_strPm_len hpw); rw [h_as] at hpaw ⊢; exact hpaw
  have hpm_step : ∀ {ai : LcArg} {pi : PVal} {wi : Word},
      ai ∈ as → as.getLast? = some ai → pvs.getLast? = some pi →
      rf.envP.evalArg ai = some pi → rf.envH.evalArgOwn ai = some wi →
      Kh_e wi (eraseCloState σ) → Kh wi σ := fun {ai pi wi} hmem has_last hlst hep hew hwp_k => by
    have hans_l : argsNonScalar rf.ctx [ai] = true := by
      unfold argsNonScalar; rw [List.all_cons, List.all_nil, List.all_eq_true.mp hpa ai hmem]; rfl
    obtain ⟨bv_l, hwl_eq, hobj_l⟩ := evalArg_nonSc_objRepWith hrc (hlive ai hmem) hans_l hep hew
    subst hwl_eq
    have hvr_l : ValRepWith ct ty pi (Word.i64 bv_l) σ.objs := by
      rw [valRepWith_iff]; rw [hty_ns, ite_eq_right (by decide)]
      refine ⟨bv_l, rfl, hobj_l, fun hty_obj => ?_, fun h => absurd h hty_nt⟩
      rw [hty_obj, show (LcTy.object == LcTy.tobject) = false from rfl,
        Bool.false_or, has_last] at hpm_ty
      cases ai with
      | erased => cases hpm_ty
      | var y_l =>
        dsimp only at hpm_ty
        cases hgy_l : rf.ctx.get? y_l with
        | none => rw [hgy_l] at hpm_ty; cases hpm_ty
        | some vy_l =>
          rw [hgy_l] at hpm_ty
          have hy_obj : vy_l.ty = .object := lcTy_beq_eq.mp hpm_ty
          rcases hlive (.var y_l) hmem with h0 | ⟨_, vz_l, heq_z, hgz_l, hlz_l⟩
          · cases h0
          · cases heq_z; rw [hgy_l] at hgz_l; cases Option.some.inj hgz_l
            obtain ⟨_, w0_l, _, hH_l, hvr0, _⟩ :=
              (varInvWith_iff.mp (hrc_iff.2.2.2.1 vy_l (RcCtx.get?_mem hgy_l).1)) hlz_l
            rw [(RcCtx.get?_mem hgy_l).2] at hH_l
            dsimp only [HValEnv.evalArgOwn] at hew; rw [hH_l] at hew; cases Option.some.inj hew
            have hvr0' := valRepWith_iff.mp (hy_obj ▸ hvr0)
            rcases hvr0' with ⟨bv0, hw0_eq, _, hev0, _⟩
            cases hw0_eq; exact hev0 rfl
    refine hKe _ _ hwp_k σ rfl (fun _ h => h) (fun _ h => Or.inl h) fun pv _ htag => Or.inr ?_
    dsimp only [nondeclValTag] at htag
    rw [hf_get_f, ite_eq_right (by decide), ite_eq_left hf_pm] at htag
    rcases htag with ⟨pvs', hevp', hlast_p⟩
    rw [hevp] at hevp'; cases Option.some.inj hevp'
    rw [hlst] at hlast_p; cases Option.some.inj hlast_p
    exact ⟨pi, hvr_l, shadowOk_filter_set_same hnd_ctx' hsh (fun z hz => (hstep_ag z hz).2)⟩
  rcases hpm_or with rfl | hpm2
  · have hlen4 := perceusPrimWf_arrPm_len hpw
    obtain ⟨a0, a1, a2, a3, rfl⟩ := list_eq4 hlen4
    obtain ⟨p0, p1, p2, p3, rfl⟩ := list_eq4 ((evalArgs_len_eq hevp_rf).trans hlen4)
    obtain ⟨w0, w1, w2, w3, rfl⟩ := list_eq4 ((evalArgsOwn_len_eq hws).trans hlen4)
    obtain ⟨_, _, hep3, hew3⟩ := evalArgs_getElem_pair hevp_rf hws (i := 3)
      (by dsimp only [List.length]; decide)
    exact hwp.elim (fun h => Or.inl ⟨h.1, hpm_step (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))) rfl rfl hep3 hew3 h.2⟩) False.elim
  · have hlen2 : as.length = 2 :=
      hpm2.elim (fun h => perceusPrimWf_baPm_len (h ▸ hpw))
        (fun h => perceusPrimWf_strPm_len (h ▸ hpw))
    obtain ⟨a0, a1, rfl⟩ := list_eq2 hlen2
    obtain ⟨p0, p1, rfl⟩ := list_eq2 ((evalArgs_len_eq hevp_rf).trans hlen2)
    obtain ⟨w0, w1, rfl⟩ := list_eq2 ((evalArgsOwn_len_eq hws).trans hlen2)
    obtain ⟨_, _, hep1, hew1⟩ := evalArgs_getElem_pair hevp_rf hws (i := 1)
      (by dsimp only [List.length]; decide)
    rcases hpm2 with rfl | rfl <;>
      exact hwp.elim (fun h => Or.inl ⟨h.1, hpm_step (List.mem_cons_of_mem _ List.mem_cons_self)
        rfl rfl hep1 hew1 h.2⟩) False.elim

private theorem hval_wp_fap_prim_unerase {m : LcModule} {ct : CloTab} {Δr : PResEnv} {Δh : HEnv}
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
    (hsh : ShadowOk sm rf.ctx ρP rf.envP)
    (hKe : UnEraseKe ct rf σ sm ρP x ty (.fap f as) ctx' Kh_e Kh)
    (hwp : HVal.wp HEnv.bot rt rf.envH ty (.fap f as) Kh_e (fun c _ => Xh c σ) (eraseCloState σ)) :
    HVal.wp Δh rt rf.envH ty (.fap f as) Kh Xh σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  have hstep_ag := checkVal_step_agree hrc_iff.2.1 hcv hpvwf
  have hnd_ctx' : (ctx'.vars.map RcVar.id).Nodup :=
    (checkVal_static_invs (ctxStaticInv_of hrc_iff.2.1 hcl hno hsbp) hpvwf hcv).1.1
  have hpvwf0 := hpvwf
  dsimp only [perceusValWf] at hpvwf0; rw [hfind] at hpvwf0
  have hp1 := (Bool.and_eq_true_iff.mp hpvwf0).2
  have hp2 := (Bool.and_eq_true_iff.mp hp1).1
  have hp3 := (Bool.and_eq_true_iff.mp hp2).1
  have ⟨hp4, hpm_ty⟩ := Bool.and_eq_true_iff.mp hp3
  have ⟨hp5, hpaw⟩ := Bool.and_eq_true_iff.mp hp4
  have ⟨hpw, hpretw⟩ := Bool.and_eq_true_iff.mp hp5
  have hlive : ∀ a ∈ as, a = .erased ∨
      ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true := by
    dsimp only [checkVal] at hcv; rw [hfind] at hcv; dsimp only at hcv
    cases hsig : primRcSig f as.length with
    | none => rw [hsig] at hcv; cases hcv
    | some sr =>
      rcases sr with ⟨brs, _⟩; rw [hsig] at hcv; dsimp only [Bind.bind, Except.bind] at hcv
      cases ha : rf.ctx.applyArgs as brs with
      | error _ => rw [ha] at hcv; cases hcv
      | ok _ => exact applyArgs_var_live hrc_iff.2.1 hcl ha
  have hl_eval : ∀ a ∈ as, argIsLiveHo rf.ctx a := fun a ha =>
    (hlive a ha).elim (fun h => h ▸ trivial) fun ⟨_, v, h, hgz, hlv⟩ => h ▸ ⟨v, hgz, hlv⟩
  dsimp only [PRValWp] at hpr
  cases hevp : ρP.evalArgs as with
  | none => rw [hevp] at hpr; cases hpr
  | some pvs =>
    have hevp_rf : rf.envP.evalArgs as = some pvs := by
      rw [← shadowOk_evalArgs_init hsh (List.all_eq_true.mp hsv) hl_eval]; exact hevp
    have hfind_f : ((mkRcModEnv m).decls.find? (·.1 == f)).isSome = false := by rw [hfind]; rfl
    have hoob_f : (f == "outOfBounds._redArg") = false := beq_false_of_ne hne_oob
    rw [hevp, hfind_f, hoob_f] at hpr; dsimp only at hpr
    rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hpr
    rcases hpr with ⟨his_prim, hm_prim⟩
    have his_prim' : isPrimName f = true := his_prim
    dsimp only [HVal.wp] at hwp ⊢
    cases hws : rf.envH.evalArgsOwn as with
    | none => rw [hws] at hwp; cases hwp
    | some ws =>
      rw [hws] at hwp; dsimp only at hwp ⊢; rw [ite_eq_left his_prim'] at hwp ⊢
      cases hpval : primP f pvs with
      | none => rw [hpval] at hm_prim; cases hm_prim
      | some pv_res =>
        rw [hpval] at hm_prim; dsimp only at hm_prim
        by_cases hf_get : (f == "Array.get!InternalBorrowed") = true
        · have hf := beq_iff_eq.mp hf_get; subst hf
          exact hval_wp_fap_get_unerase hpw hpretw hpaw hrc hsh hnd_ctx' hstep_ag.1 hlive
            hevp hevp_rf hws hpval hm_prim.1 hKe hwp
        · by_cases hf_pm : (f == "Array.propagateMark" || f == "ByteArray.propagateMark" ||
              f == "String.propagateMark") = true
          · rw [ite_eq_left hf_pm] at hpm_ty
            exact hval_wp_fap_pm_unerase hf_pm hpw hpretw hpaw hpm_ty hrc hsh hnd_ctx' hstep_ag.1
              hlive hevp hevp_rf hws hKe hwp
          · have hf_get_f := Bool.eq_false_iff.mpr hf_get
            have hf_pm_f := Bool.eq_false_iff.mpr hf_pm
            exact hprim_wp_unerase hrc hpw hpaw hlive hevp_rf hws hm_prim.1 hpval
              (fun rw hk_e => hKe rw _ hk_e σ rfl (fun _ h => h) (fun _ h => Or.inl h)
                fun pv _ htag => Or.inl ⟨by
                  dsimp only [nondeclValTag] at htag
                  rw [hf_get_f, ite_eq_right (by decide), hf_pm_f, ite_eq_right (by decide)] at htag
                  exact htag,
                  fun _ _ h => nomatch h⟩) hwp

private theorem hval_wp_ctor_unerase {m : LcModule} {ct : CloTab} {Δh : HEnv}
    {rt : BitVec 64} {rf : RcFrame} {σ : HState} {sm : List (Nat × Nat × List Bool)}
    {ρP : PValEnv} {x : Nat} {ty : LcTy} {ci : LcCtor} {as : List LcArg} {ctx' : RcCtx}
    {Kh_e Kh : HPost} {Xh : HXPost}
    (hpvwf : perceusValWf (mkRcModEnv m) rf.ctx x ty (.ctor ci as) = true)
    (hsv : valScalarWf sm ty (.ctor ci as) = true)
    (hcv : checkVal (mkRcModEnv m) rf.ctx x ty (.ctor ci as) = .ok ctx')
    (hrc : RcInvWith ct rt rf σ) (hcl : CleanVars rf.ctx)
    (hsh : ShadowOk sm rf.ctx ρP rf.envP)
    (hKe : UnEraseKe ct rf σ sm ρP x ty (.ctor ci as) ctx' Kh_e Kh)
    (hwp : HVal.wp HEnv.bot rt rf.envH ty (.ctor ci as) Kh_e (fun c _ => Xh c σ)
      (eraseCloState σ)) :
    HVal.wp Δh rt rf.envH ty (.ctor ci as) Kh Xh σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  dsimp only [HVal.wp] at hwp ⊢
  by_cases hsc : ci.isScalar = true
  · rw [ite_eq_left hsc] at hwp ⊢
    exact hKe _ _ hwp σ rfl (fun _ h => h) (fun _ h => Or.inl h)
      fun _ _ htag => Or.inl ⟨by dsimp only [nondeclValTag] at htag; rw [ite_eq_left hsc] at htag
                                 exact htag,
        fun ci' _ h => by injection h with h _; subst h; exact hsc⟩
  · have hns_ci := Bool.eq_false_iff.mpr hsc
    rw [hns_ci, ite_eq_right (by decide)] at hwp ⊢
    cases hev_obj : rf.envH.evalObjArgs as with
    | none => rw [hev_obj] at hwp; cases hwp
    | some bvs =>
      rw [hev_obj] at hwp; dsimp only at hwp ⊢
      rcases hwp with ⟨h1, h2, h3, h4, h5, h6, hk⟩
      refine ⟨h1, h2, h3, h4, h5, h6,
        fun p st' scal hpne hpmod hpfresh hpmeta hle hlb hscal => ?_⟩
      let newObj : LcnfObj := {
        addr := p, rc := 1#32, csSz := ci.byteSize, other := ci.size, tag := ci.cidx,
        fields := bvs, scalarData := scal }
      have hne_new : newObj.tag ≠ closureTag := Nat.ne_of_lt (Nat.lt_of_le_of_lt h2 (by decide))
      have hfr_e : ∀ o_e ∈ (eraseCloState σ).objs, o_e.addr ≠ p := fun o_e ho_e => by
        obtain ⟨o0, ho0, rfl⟩ := List.mem_map.mp ho_e
        rw [eraseCloObj_addr]; exact hpfresh o0 ho0
      have hk_e := hk p st' scal hpne hpmod hfr_e hpmeta hle hlb hscal
      let σ' : HState := { σ with st := st', objs := newObj :: σ.objs }
      have her_σ' : ({ eraseCloState σ with
          st := st', objs := newObj :: (eraseCloState σ).objs } : HState) = eraseCloState σ' := by
        unfold eraseCloState; dsimp only [σ']
        rw [List.map_cons, eraseCloObj_eq_self hne_new]
      rw [her_σ'] at hk_e
      refine hKe _ _ hk_e σ' rfl (fun o ho => List.mem_cons_of_mem newObj ho)
        (fun o' ho' => (List.mem_cons.mp ho').elim (fun h => Or.inr (h ▸ hne_new)) Or.inl) ?_
      intro pv hwf_e' htag; right
      dsimp only [nondeclValTag] at htag; rw [hns_ci, ite_eq_right (by decide)] at htag
      rcases htag with ⟨pvs, hevp, hpvs_len, rfl⟩
      dsimp only [perceusValWf] at hpvwf; rw [hns_ci, ite_eq_right (by decide)] at hpvwf
      have hp1 := (Bool.and_eq_true_iff.mp hpvwf).2
      have hp2 := (Bool.and_eq_true_iff.mp hp1).1
      have ⟨hp3, hans⟩ := Bool.and_eq_true_iff.mp hp2
      have hp4 := (Bool.and_eq_true_iff.mp hp3).1
      have ⟨hp5, hmin_b⟩ := Bool.and_eq_true_iff.mp hp4
      have htynrc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp5).1).1
      have hmin : rtMinObjBytes ≤ ci.byteSize := of_decide_eq_true hmin_b
      dsimp only [checkVal] at hcv; rw [hns_ci, ite_eq_right (by decide)] at hcv
      cases happ : rf.ctx.applyArgs as (List.replicate as.length false) with
      | error _ => rw [happ] at hcv; cases hcv
      | ok ctx1 =>
        rw [happ] at hcv; cases Except.ok.inj hcv
        have hlive := applyArgs_var_live hrc_iff.2.1 hcl happ
        have hl_eval : ∀ a ∈ as, argIsLiveHo rf.ctx a := fun a ha =>
          (hlive a ha).elim (fun h => h ▸ trivial) fun ⟨_, v0, h, hgz, hlv⟩ => h ▸ ⟨v0, hgz, hlv⟩
        have hevp_rf : rf.envP.evalArgs as = some pvs := by
          rw [← shadowOk_evalArgs_init hsh (List.all_eq_true.mp hsv) hl_eval]; exact hevp
        obtain ⟨bvs', hev_obj', _, hfrep⟩ :=
          evalObjArgs_sim_ho hrc_iff.2.2.2.1 hans hl_eval hevp_rf
        rw [hev_obj] at hev_obj'; cases Option.some.inj hev_obj'
        have hfrep' : objFieldsRepWith ct pvs bvs σ'.objs :=
          objFieldsRepWith_mono_pred
            (fun o ho howf _ => ⟨o, List.mem_cons_of_mem newObj ho, objDataEq_refl o howf⟩)
            (fun _ _ _ _ _ _ _ => trivial) hfrep (fun _ _ _ => trivial)
        have hnew_wf : newObj.Wf := hwf_e' newObj (by
          unfold eraseCloState; dsimp only [σ']
          rw [List.map_cons, eraseCloObj_eq_self hne_new]; exact List.mem_cons_self)
        have hne_pair : ¬(pvs = [] ∧ scal = []) := by
          rintro ⟨hp_nil, hs_nil⟩
          have hsz0 : ci.size = 0 := hpvs_len.symm.trans (by rw [hp_nil]; rfl)
          have hsc0 : 8 * ci.usize + ci.ssize = 0 := hscal.symm.trans (by rw [hs_nil]; rfl)
          unfold LcCtor.byteSize rtMinObjBytes at hmin
          rw [hsz0, Nat.mul_zero, Nat.add_zero, Nat.add_assoc 8 (8 * ci.usize) ci.ssize,
            hsc0, Nat.add_zero] at hmin
          exact absurd hmin (by decide)
        have hty_ns : ty.isScalar = false := lcTy_isScalar_false_of_needsRc htynrc
        have hty_nt : ty ≠ .tagged := (ty_needsRc_ne_tagged htynrc).1
        have hvr_h : ValRepWith ct ty (.ctor ci.cidx pvs scal) (Word.i64 p) σ'.objs := by
          rw [valRepWith_iff]; rw [hty_ns, ite_eq_right (by decide)]
          exact ⟨p, rfl, Or.inr ⟨hne_pair, newObj, List.mem_cons_self, rfl, hnew_wf,
            rfl, h2, rfl, hfrep'⟩,
            fun _ => bv64_and1_zero_of_mod8_val hpmod, fun h => absurd h hty_nt⟩
        have hsh1 := shadowOk_applyArgs hrc_iff.2.1 hsh happ
        let vx : RcVar := {
          id := x, ty := ty, noRc := false, persistent := false, owned := 1, excl := true,
          resetTok := false }
        have hput_eq : ctx1.bindOwned x ty true = ctx1.put vx := by
          unfold RcCtx.bindOwned; rw [htynrc]; rfl
        have hsh' : ShadowOk (ctorBindMask x ci sm) (ctx1.bindOwned x ty true)
            (ρP.set x (.ctor ci.cidx pvs (List.replicate (8 * ci.usize + ci.ssize) 0)))
            (rf.envP.set x (.ctor ci.cidx pvs scal)) := by
          rw [hput_eq]
          exact shadowOk_bind_ctor (applyArgs_nodup hrc_iff.2.1 happ) hsh1 (vx := vx) rfl
            (by rw [hns_ci]; decide) hpvs_len hscal
        exact ⟨.ctor ci.cidx pvs scal, hvr_h, hsh'⟩

private theorem hval_wp_oproj_unerase {m : LcModule} {ct : CloTab} {Δh : HEnv}
    {rt : BitVec 64} {rf : RcFrame} {σ : HState} {sm : List (Nat × Nat × List Bool)}
    {ρP : PValEnv} {x i y : Nat} {ty : LcTy} {ctx' : RcCtx} {Kh_e Kh : HPost} {Xh : HXPost}
    (hpvwf : perceusValWf (mkRcModEnv m) rf.ctx x ty (.oproj i y) = true)
    (hcv : checkVal (mkRcModEnv m) rf.ctx x ty (.oproj i y) = .ok ctx')
    (hrc : RcInvWith ct rt rf σ) (hsh : ShadowOk sm rf.ctx ρP rf.envP)
    (hnd_ctx' : (ctx'.vars.map RcVar.id).Nodup)
    (hstep_ag : ∀ z, z ≠ x → (ctx'.get? z).map (·.ty) = (rf.ctx.get? z).map (·.ty) ∧
      ((ctx'.get? z).map RcVar.isLive = some true →
        (rf.ctx.get? z).map RcVar.isLive = some true))
    (hKe : UnEraseKe ct rf σ sm ρP x ty (.oproj i y) ctx' Kh_e Kh)
    (hwp : HVal.wp HEnv.bot rt rf.envH ty (.oproj i y) Kh_e (fun c _ => Xh c σ)
      (eraseCloState σ)) :
    HVal.wp Δh rt rf.envH ty (.oproj i y) Kh Xh σ := by
  have hrc_iff := rcInvWith_iff.mp hrc
  dsimp only [HVal.wp] at hwp ⊢
  cases hgy_bv : rf.envH.getBV64? y with
  | none => rw [hgy_bv] at hwp; cases hwp
  | some addr =>
    rw [hgy_bv] at hwp; dsimp only at hwp ⊢
    rcases hwp with ⟨o_e, hm_e, hoa, hotle, hi, hk_e⟩
    have hm_orig : o_e ∈ σ.objs :=
      eraseCloObj_mem_of_tag_ne_array hm_e (Nat.ne_of_lt (Nat.lt_of_le_of_lt hotle (by decide)))
    refine ⟨o_e, hm_orig, hoa, hotle, hi,
      hKe _ _ hk_e σ rfl (fun _ h => h) (fun _ h => Or.inl h) fun pv _ htag => Or.inr ?_⟩
    dsimp only [nondeclValTag] at htag; dsimp only [perceusValWf] at hpvwf
    have ⟨hty_b, hvy_m⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hpvwf).2
    have hty_eq : ty = .tobject := lcTy_beq_eq.mp hty_b
    subst hty_eq
    cases hgy : rf.ctx.get? y with
    | none => rw [hgy] at hvy_m; cases hvy_m
    | some vy =>
      rw [hgy] at hvy_m; dsimp only at hvy_m
      have hvy_ns : vy.ty.isScalar = false :=
        bool_false_of_not_true (Bool.and_eq_true_iff.mp hvy_m).1
      have hlive_y : vy.isLive = true := by
        dsimp only [checkVal, RcCtx.projBacking] at hcv; rw [hgy] at hcv; dsimp only at hcv
        cases hly : vy.isLive
        · rw [hly] at hcv; cases hcv
        · rfl
      cases hρy : ρP y with
      | none => rw [hρy] at htag; cases htag
      | some yv =>
        rw [hρy] at htag; dsimp only [Option.bind] at htag
        cases yv with
        | ctor cidx fs pscal =>
          dsimp only [PVal.getObj?] at htag
          have hi_fs : i < fs.length ∧ fs[i]? = some pv :=
            ⟨(List.getElem?_eq_some_iff.mp htag).1, htag⟩
          have hsh_y := hsh vy (RcCtx.get?_mem hgy).1 hlive_y
          rw [(RcCtx.get?_mem hgy).2] at hsh_y
          have hey_fs : ∃ hscal, rf.envP y = some (.ctor cidx fs hscal) := by
            by_cases his_y : isVarScalarInit sm y = true
            · rw [ite_eq_left his_y] at hsh_y; exact ⟨pscal, hsh_y.symm.trans hρy⟩
            · rw [ite_eq_right his_y] at hsh_y
              rcases hsh_y with ⟨_, _, _, c1, fs1, _, hs1, hρ1, he1, _⟩
              rw [hρy] at hρ1; injection hρ1 with h1; injection h1 with h1 h2 _
              subst h1; subst h2; exact ⟨hs1, he1⟩
          obtain ⟨hscal, hEy⟩ := hey_fs
          obtain ⟨pv0, w0, hP0, hH0, hvr0, _⟩ :=
            (varInvWith_iff.mp (hrc_iff.2.2.2.1 vy (RcCtx.get?_mem hgy).1)) hlive_y
          rw [(RcCtx.get?_mem hgy).2] at hP0 hH0
          rw [hEy] at hP0; cases Option.some.inj hP0
          have hvr0' := valRepWith_iff.mp hvr0
          rw [hvy_ns, ite_eq_right (by decide)] at hvr0'
          rcases hvr0' with ⟨bv0, rfl, hobj_y, _⟩
          have hbv_eq : bv0 = addr := by
            dsimp only [HValEnv.getBV64?, HValEnv.evalArgOwn] at hgy_bv
            rw [hH0] at hgy_bv; exact Option.some.inj hgy_bv
          subst hbv_eq
          have hev_addr : (bv0 &&& 1#64) = 0#64 :=
            hoa ▸ obj_addr_and1_zero (hrc_iff.1.1.2.1 o_e hm_orig)
          dsimp only [ObjRepWith] at hobj_y
          rcases hobj_y with ⟨_, _, _, hbox⟩ | ⟨_, o1, ho1, hoa1, _, _, _, _, hfrep_y⟩
          · rw [hbox] at hev_addr; exact absurd hev_addr (boxNat_and1_ne_zero _)
          · have ho_eq := obj_eq_of_addr_nodup hrc_iff.1.2 hm_orig ho1 (hoa.trans hoa1.symm)
            subst ho_eq
            have hrep_i := objFieldsRepWith_getElem hfrep_y hi_fs.1 hi
            have hfs_i : fs[i]'hi_fs.1 = pv :=
              Option.some.inj ((List.getElem?_eq_getElem hi_fs.1).symm.trans hi_fs.2)
            rw [hfs_i] at hrep_i
            refine ⟨pv, ?_,
              shadowOk_filter_set_same hnd_ctx' hsh (fun z hz => (hstep_ag z hz).2)⟩
            rw [valRepWith_iff]
            exact ⟨_, rfl, hrep_i, (fun h => by cases h), (fun h => by cases h)⟩
        | _ => cases htag

private abbrev Box64Wp (w : Word) (σ : HState) (K : HPost) : Prop :=
  match w.toBV64? with
  | none => False
  | some v =>
    canAllocBytes σ.st 16 ∧ ∀ (p : BitVec 64) (st' : RtC0State),
      p ≠ 0#64 → p.toNat % 8 = 0 → (∀ o ∈ σ.objs, o.addr ≠ p) →
      st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → σ.st.rem - 16 ≤ st'.rem →
      let newObj : LcnfObj := {
        addr := p, rc := 1#32, csSz := 16, other := 0, tag := 0,
        scalarData := writeNatLE v.toNat 8 }
      K (Word.i64 p) { σ with st := st', objs := newObj :: σ.objs }

private theorem hval_wp_box_unerase {ct : CloTab} {Δh : HEnv} {rt : BitVec 64} {rf : RcFrame}
    {σ : HState} {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x : Nat} {t : LcTy}
    {y : Nat} {ty : LcTy} {ctx' : RcCtx} {Kh_e Kh : HPost} {Xh : HXPost}
    (hKe : UnEraseKe ct rf σ sm ρP x ty (.box t y) ctx' Kh_e Kh)
    (hwp : HVal.wp HEnv.bot rt rf.envH ty (.box t y) Kh_e (fun c _ => Xh c σ) (eraseCloState σ)) :
    HVal.wp Δh rt rf.envH ty (.box t y) Kh Xh σ := by
  have hKe_same : ∀ {rw : Word}, Kh_e rw (eraseCloState σ) → Kh rw σ := fun hk_e =>
    hKe _ _ hk_e σ rfl (fun _ h => h) (fun _ h => Or.inl h)
      fun _ _ htag => Or.inl ⟨htag, fun _ _ h => nomatch h⟩
  dsimp only [HVal.wp] at hwp ⊢
  cases hy : rf.envH.evalArgAt (.var y) t with
  | none => rw [hy] at hwp; cases hwp
  | some w =>
    rw [hy] at hwp; dsimp only at hwp ⊢
    have h64_run : Box64Wp w (eraseCloState σ) Kh_e → Box64Wp w σ Kh := by
      unfold Box64Wp; intro hwp0
      cases hbv : w.toBV64? with
      | none => rw [hbv] at hwp0; exact False.elim hwp0
      | some bv =>
        rw [hbv] at hwp0; dsimp only at hwp0 ⊢
        rcases hwp0 with ⟨hcan, hk⟩
        refine ⟨hcan, fun p st' hpne hpmod hpfresh hpmeta hle hlb => ?_⟩
        let newObj : LcnfObj := {
          addr := p, rc := 1#32, csSz := 16, other := 0, tag := 0,
          scalarData := writeNatLE bv.toNat 8 }
        have hne_new : newObj.tag ≠ closureTag := by dsimp only [newObj]; decide
        have hfr_e : ∀ o_e ∈ (eraseCloState σ).objs, o_e.addr ≠ p := fun o_e ho_e => by
          obtain ⟨o0, ho0, rfl⟩ := List.mem_map.mp ho_e
          rw [eraseCloObj_addr]; exact hpfresh o0 ho0
        have hk_e := hk p st' hpne hpmod hfr_e hpmeta hle hlb
        let σ' : HState := { σ with st := st', objs := newObj :: σ.objs }
        have her_σ' : ({ eraseCloState σ with
            st := st', objs := newObj :: (eraseCloState σ).objs } : HState) = eraseCloState σ' := by
          unfold eraseCloState; dsimp only [σ']
          rw [List.map_cons, eraseCloObj_eq_self hne_new]
        rw [her_σ'] at hk_e
        exact hKe _ _ hk_e σ' rfl (fun o ho => List.mem_cons_of_mem newObj ho)
          (fun o' ho' => (List.mem_cons.mp ho').elim (fun h => Or.inr (h ▸ hne_new)) Or.inl)
          fun _ _ htag => Or.inl ⟨htag, fun _ _ h => nomatch h⟩
    have hsm_run :
        (match (w.toWidth 64).bind Word.toBV64? with
         | some x64 => Kh_e (Word.i64 (x64 <<< 1 ||| 1#64)) (eraseCloState σ) | none => False) →
        (match (w.toWidth 64).bind Word.toBV64? with
         | some x64 => Kh (Word.i64 (x64 <<< 1 ||| 1#64)) σ | none => False) := fun hwp0 => by
      cases h64 : (w.toWidth 64).bind Word.toBV64? with
      | none => rw [h64] at hwp0; exact False.elim hwp0
      | some x64 => rw [h64] at hwp0; exact hKe_same hwp0
    cases t <;> (
      dsimp only at hwp ⊢
      first | exact h64_run hwp | exact hsm_run hwp | exact hKe_same hwp | exact False.elim hwp)

public theorem hval_wp_nondecl_unerase {m : LcModule} {ct : CloTab} {Δr : PResEnv} {Δh : HEnv}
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
  have hKe_same : ∀ {rw : Word}, (∀ pv, nondeclValTag ρP ty v pv → noCloRec pv = true) →
      (∀ ci as, v ≠ .ctor ci as) → Kh_e rw (eraseCloState σ) → Kh rw σ :=
    fun hnc hnot_c hk_e => hKe _ _ hk_e σ rfl (fun _ h => h) (fun _ h => Or.inl h)
      fun _ _ htag => Or.inl ⟨hnc _ htag, fun ci as hc => absurd hc (hnot_c ci as)⟩
  cases v with
  | lit _ => exact hval_wp_lit_unerase hrc hKe hwp
  | erased => exact hKe_same (fun _ h => h) (fun _ _ h => nomatch h) hwp
  | ctor ci as => exact hval_wp_ctor_unerase hpvwf hsv hcv hrc hcl hsh hKe hwp
  | oproj i y => exact hval_wp_oproj_unerase hpvwf hcv hrc hsh hnd_ctx' hstep_ag.1 hKe hwp
  | uproj _ y | sproj _ _ y =>
    dsimp only [HVal.wp] at hwp ⊢
    cases hgy : rf.envH.getBV64? y with
    | none => rw [hgy] at hwp; cases hwp
    | some addr =>
      rw [hgy] at hwp; dsimp only at hwp ⊢
      rcases hwp with ⟨o_e, hm_e, hoa, howf, hotle, hfl, hsc, hk_e⟩
      exact ⟨o_e, eraseCloObj_mem_of_tag_ne_array hm_e
        (Nat.ne_of_lt (Nat.lt_of_le_of_lt hotle (by decide))),
        hoa, howf, hotle, hfl, hsc, hKe_same (fun _ h => h) (fun _ _ h => nomatch h) hk_e⟩
  | box t y => exact hval_wp_box_unerase hKe hwp
  | unbox y =>
    dsimp only [HVal.wp] at hwp ⊢
    cases hgy : rf.envH.getBV64? y with
    | none => rw [hgy] at hwp; cases hwp
    | some addr =>
      rw [hgy] at hwp; dsimp only at hwp ⊢
      have h64 : (∃ o ∈ (eraseCloState σ).objs, o.addr = addr ∧ o.Wf ∧ o.tag = 0 ∧
            o.fields = [] ∧ 8 ≤ o.scalarData.length ∧
            Kh_e (Word.i64 (readBitsLE 64 o.scalarData 0)) (eraseCloState σ)) →
          (∃ o ∈ σ.objs, o.addr = addr ∧ o.Wf ∧ o.tag = 0 ∧
            o.fields = [] ∧ 8 ≤ o.scalarData.length ∧
            Kh (Word.i64 (readBitsLE 64 o.scalarData 0)) σ) := by
        rintro ⟨o_e, hm_e, hoa, howf, htag0, hfl0, hsc0, hk_e⟩
        exact ⟨o_e, eraseCloObj_mem_of_tag_ne_array hm_e (by rw [htag0]; decide),
          hoa, howf, htag0, hfl0, hsc0, hKe_same (fun _ h => h) (fun _ _ h => nomatch h) hk_e⟩
      cases ty <;>
        first | exact h64 hwp | exact hKe_same (fun _ h => h) (fun _ _ h => nomatch h) hwp
  | isShared y =>
    dsimp only [HVal.wp] at hwp ⊢
    cases hgy : rf.envH.getBV64? y with
    | none => rw [hgy] at hwp; cases hwp
    | some addr =>
      rw [hgy] at hwp; dsimp only at hwp ⊢
      rcases hwp with ⟨o_e, hm_e, hoa, hk_e⟩
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hm_e
      rw [eraseCloObj_addr] at hoa; rw [eraseCloObj_rc] at hk_e
      exact ⟨o, ho, hoa, hKe_same (fun _ h => h) (fun _ _ h => nomatch h) hk_e⟩
  | fap f as =>
    exact hval_wp_fap_prim_unerase (hnondecl f as rfl).1 (hnondecl f as rfl).2 hpvwf hsv hcv hpr
      hrc hcl hno hsbp hsh hKe hwp
  | pap _ _ | ap _ _ | reset _ _ | reuse _ _ _ _ =>
    exact False.elim (Bool.false_ne_true (Bool.and_eq_true_iff.mp hpvwf).2)

end LeanQbe.T.LeanLCNF.Sem
