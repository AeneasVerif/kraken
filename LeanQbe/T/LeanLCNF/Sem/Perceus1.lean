module
public import LeanQbe.T.LeanLCNF.Sem.ValRep
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.LeanLCNF.Sem.PLemmas
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
public import LeanQbe.T.Logic.ProofKit
set_option autoImplicit false
namespace LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
private theorem cloTab_mem_of_lookup {ct : CloTab} {f : String} {p : Nat × Nat}
    (h : ct.lookup f = some p) : (f, p) ∈ ct := by
  induction ct with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.lookup] at h
    by_cases hfk : (f == k) = true
    · simp only [hfk, Option.some.injEq] at h
      subst h; rw [beq_iff_eq.mp hfk]; exact List.mem_cons_self
    · simp only [Bool.eq_false_iff.mpr hfk] at h
      exact List.mem_cons_of_mem _ (ih h)
private theorem modCloTab_lookup_arity {m : LcModule} {f : String} {fid arity : Nat}
    (hlu : (modCloTab m).lookup f = some (fid, arity)) :
    modArityOf m f = some arity := by
  have hmem := cloTab_mem_of_lookup hlu
  obtain ⟨⟨f0, i⟩, _, hfm⟩ := List.mem_filterMap.mp hmem
  dsimp only at hfm
  cases hfd : m.decls.find? (·.name == f0) with
  | none => rw [hfd] at hfm; cases hfm
  | some d =>
    rw [hfd] at hfm; dsimp only at hfm
    split at hfm
    · simp only [Option.some.injEq, Prod.mk.injEq] at hfm
      rcases hfm with ⟨rfl, rfl, rfl⟩
      simp [modArityOf, hfd]
    · cases hfm
private theorem hApplyResSpec_arity_eq {m : LcModule} {ct : CloTab} {Δr : PResEnv}
    {n n' : Nat} {allWs : List Word} {σ : HState} {Q : HPost} {X : HXPost}
    (hlen : allWs.length = n + 1) (h : hApplyResSpec m ct Δr n' allWs σ Q X) :
    hApplyResSpec m ct Δr n allWs σ Q X := by
  have h0 := h
  rcases h0 with ⟨_, _, _, _, bvs, _, _, _, _, _, _, _, _, _, hlb, hws, _⟩
  have hnn : n' = n := by
    have hl := congrArg List.length hws
    simp only [List.length_map, List.length_cons, hlb, hlen] at hl
    omega
  exact hnn ▸ h
private theorem combinedPRes_le {Δp₁ Δp₂ : PEnv} {Δr₁ Δr₂ : PResEnv}
    (hp : PEnv.le Δp₁ Δp₂) (hr : PResEnv.le Δr₁ Δr₂) :
    PResEnv.le (combinedPRes Δp₁ Δr₁) (combinedPRes Δp₂ Δr₂) := by
  intro fn as rem wr rcr Q X ⟨Qp, Xp, Pr, Er, hdp, hdr, hQ, hX⟩
  exact ⟨Qp, Xp, Pr, Er, hp fn as Qp Xp hdp, hr fn as rem wr rcr Pr Er hdr, hQ, hX⟩
/-- Higher-order Tier-H specification induced by resource-aware Tier-P contract `Δr` on `m`. -/
@[expose] public def hOfPRHo (m : LcModule) (Δr : PResEnv) : HEnv :=
  fun fn as σ Q X =>
    (∃ rt d pvs extH ghostH rem₀ wr₀ rcr₀ Pr Er, d ∈ m.decls ∧ d.name = fn ∧
      RcInvWith (modCloTab m) rt (entryRcFrame d pvs as extH ghostH) σ ∧
      HandlesInHeap (extH ++ ghostH) σ.objs ∧ ResStateInv σ rem₀ wr₀ rcr₀ ∧
      pvs.length = d.params.length ∧ Δr fn pvs rem₀ wr₀ rcr₀ Pr Er ∧
      (∀ r rw σ' rem' wr' rcr',
        Pr r rem' wr' rcr' → HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' →
        ValRepWith (modCloTab m) d.retTy r rw σ'.objs →
        (¬d.retTy.isScalar = true → ¬d.retTy.needsRc = true →
          ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) →
        HandlesRcSound (retHandles d.retTy rw ++ extH ++ ghostH) σ'.objs →
        CallPreserve (nonScalarWords d.params as) (extH ++ ghostH) σ σ' → Q rw σ') ∧
      (∀ c rem' wr' rcr' σ', Er c rem' wr' rcr' → X (BitVec.ofNat 64 c) σ')) ∨
    (∃ f : String, fn = papSym f ∧ hPapSpec (modCloTab m) f as σ Q X) ∨
    (∃ n : Nat, fn = applySym n ∧ hApplyResSpec m (modCloTab m) Δr n as σ Q X)
/-- Higher-order measure-indexed resource-aware Tier-H environment induced by `Δr : Nat → PResEnv`.
Index `0` exposes `papSym` and under-application `applySym` (with `PResEnv.bot`); index `k + 1`
exposes declarations and saturated `applySym` at fuel `k`. -/
@[expose] public def hOfPRHoIdx (m : LcModule) (Δr : Nat → PResEnv) (k : Nat) : HEnv :=
  fun fn as σ Q X =>
    (match k with
     | 0 => False
     | k' + 1 =>
       ∃ rt d pvs extH ghostH rem₀ wr₀ rcr₀ Pr Er, d ∈ m.decls ∧ d.name = fn ∧
         RcInvWith (modCloTab m) rt (entryRcFrame d pvs as extH ghostH) σ ∧
         HandlesInHeap (extH ++ ghostH) σ.objs ∧ ResStateInv σ rem₀ wr₀ rcr₀ ∧
         pvs.length = d.params.length ∧ Δr k' fn pvs rem₀ wr₀ rcr₀ Pr Er ∧
         (∀ r rw σ' rem' wr' rcr',
           Pr r rem' wr' rcr' → HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' →
           ValRepWith (modCloTab m) d.retTy r rw σ'.objs →
           (¬d.retTy.isScalar = true → ¬d.retTy.needsRc = true →
             ∃ bv, rw = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) →
           HandlesRcSound (retHandles d.retTy rw ++ extH ++ ghostH) σ'.objs →
           CallPreserve (nonScalarWords d.params as) (extH ++ ghostH) σ σ' → Q rw σ') ∧
         (∀ c rem' wr' rcr' σ', Er c rem' wr' rcr' → X (BitVec.ofNat 64 c) σ')) ∨
    (∃ f : String, fn = papSym f ∧ hPapSpec (modCloTab m) f as σ Q X) ∨
    (∃ n : Nat, fn = applySym n ∧
      hApplyResSpec m (modCloTab m) (match k with | 0 => PResEnv.bot | k' + 1 => Δr k')
        n as σ Q X)
/-- Monotonicity of `hOfPRHoIdx` along a monotone `PResEnv` family. -/
public theorem hOfPRHoIdx_le {m : LcModule} {Δr : Nat → PResEnv}
    (hmono : ∀ k, (Δr k).le (Δr (k + 1))) :
    ∀ k, HEnv.le (hOfPRHoIdx m Δr k) (hOfPRHoIdx m Δr (k + 1)) := by
  intro k fn as σ Q X h
  rcases h with hdecl | hpap | ⟨n, hfn, hap⟩
  · left
    cases k with
    | zero => exact False.elim hdecl
    | succ k' =>
      obtain ⟨rt, d, pvs, extH, ghostH, rem₀, wr₀, rcr₀, Pr, Er,
        hd, hnm, hrc, hhih, hres, hlen, hdr, hq, hx⟩ := hdecl
      exact ⟨rt, d, pvs, extH, ghostH, rem₀, wr₀, rcr₀, Pr, Er,
        hd, hnm, hrc, hhih, hres, hlen, hmono k' _ _ _ _ _ _ _ hdr, hq, hx⟩
  · exact Or.inr (Or.inl hpap)
  · right; right
    refine ⟨n, hfn, hApplyResSpec_le ?_ n as σ Q X hap⟩
    cases k with
    | zero => intro _ _ _ _ _ _ _ hf; exact False.elim hf
    | succ k' => exact hmono k'
/-- Higher-order Tier-P + resource postcondition lift to Tier-H `HEnv` for `perceus_sound_ho`. -/
@[expose] public def hOfPHo (m : LcModule) (Δp : PEnv) : HEnv :=
  fun fn as σ Q X =>
    (∃ (rt : BitVec 64) (d : LcDecl) (Δr : PResEnv) (pvs : List PVal)
      (extH ghostH : List (BitVec 64)) (rem₀ wr₀ rcr₀ : Nat)
      (Qp : PPost) (Xp : PXPost) (Pr : PResPost) (Er : PResXPost), d ∈ m.decls ∧ d.name = fn ∧
      PResOkHo Δr m ∧ RcInvWith (modCloTab m) rt (entryRcFrame d pvs as extH ghostH) σ ∧
      HandlesInHeap (extH ++ ghostH) σ.objs ∧ ResStateInv σ rem₀ wr₀ rcr₀ ∧
      pvs.length = d.params.length ∧ Δp fn pvs Qp Xp ∧ Δr fn pvs rem₀ wr₀ rcr₀ Pr Er ∧
      (∀ r rw σ' rem' wr' rcr',
        Qp r → Pr r rem' wr' rcr' → HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' →
        ValRepWith (modCloTab m) d.retTy r rw σ'.objs →
        (¬d.retTy.isScalar → ¬d.retTy.needsRc → ∃ bv, rw = Word.i64 bv ∧ (bv &&& 1#64) ≠ 0#64) →
        HandlesRcSound (retHandles d.retTy rw ++ extH ++ ghostH) σ'.objs →
        CallPreserve (nonScalarWords d.params as) (extH ++ ghostH) σ σ' →
        Q rw σ') ∧
      (∀ c rem' wr' rcr' σ', Xp c → Er c rem' wr' rcr' → X (BitVec.ofNat 64 c) σ')) ∨
    (∃ f : String, fn = papSym f ∧ hPapSpec (modCloTab m) f as σ Q X) ∨
    (∃ (n : Nat) (Δr : PResEnv), fn = applySym n ∧ PResOkHo Δr m ∧
      hApplyResSpec m (modCloTab m) (combinedPRes Δp Δr) n as σ Q X)
/-- Higher-order measure-indexed Tier-P + resource lifter `hOfPHoIdx` for `perceus_sound_ho_idx`. -/
@[expose] public def hOfPHoIdx (m : LcModule) (Δp : Nat → PEnv) (k : Nat) : HEnv :=
  fun fn as σ Q X =>
    (match k with
     | 0 => False
     | k' + 1 =>
       ∃ (rt : BitVec 64) (d : LcDecl) (Δr : Nat → PResEnv) (pvs : List PVal)
         (extH ghostH : List (BitVec 64)) (rem₀ wr₀ rcr₀ : Nat)
         (Qp : PPost) (Xp : PXPost) (Pr : PResPost) (Er : PResXPost), d ∈ m.decls ∧ d.name = fn ∧
         PResOkHoIdx Δr m ∧ RcInvWith (modCloTab m) rt (entryRcFrame d pvs as extH ghostH) σ ∧
         HandlesInHeap (extH ++ ghostH) σ.objs ∧ ResStateInv σ rem₀ wr₀ rcr₀ ∧
         pvs.length = d.params.length ∧ Δp k' fn pvs Qp Xp ∧ Δr k' fn pvs rem₀ wr₀ rcr₀ Pr Er ∧
         (∀ r rw σ' rem' wr' rcr',
           Qp r → Pr r rem' wr' rcr' → HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' →
           ValRepWith (modCloTab m) d.retTy r rw σ'.objs →
           (¬d.retTy.isScalar → ¬d.retTy.needsRc →
             ∃ bv, rw = Word.i64 bv ∧ (bv &&& 1#64) ≠ 0#64) →
           HandlesRcSound (retHandles d.retTy rw ++ extH ++ ghostH) σ'.objs →
           CallPreserve (nonScalarWords d.params as) (extH ++ ghostH) σ σ' →
           Q rw σ') ∧
         (∀ c rem' wr' rcr' σ', Xp c → Er c rem' wr' rcr' → X (BitVec.ofNat 64 c) σ')) ∨
    (∃ f : String, fn = papSym f ∧ hPapSpec (modCloTab m) f as σ Q X) ∨
    (∃ (n : Nat) (Δr : Nat → PResEnv), fn = applySym n ∧ PResOkHoIdx Δr m ∧
      hApplyResSpec m (modCloTab m)
        (combinedPRes (match k with | 0 => PEnv.bot | k' + 1 => Δp k')
          (match k with | 0 => PResEnv.bot | k' + 1 => Δr k'))
        n as σ Q X)
/-- Monotonicity of `hOfPHoIdx` along a monotone `PEnv` family. -/
public theorem hOfPHoIdx_le {m : LcModule} {Δp : Nat → PEnv}
    (hp : ∀ k, PEnv.le (Δp k) (Δp (k + 1))) (k : Nat) :
    HEnv.le (hOfPHoIdx m Δp k) (hOfPHoIdx m Δp (k + 1)) := by
  intro fn as σ Q X h
  rcases h with hdecl | hpap | ⟨n, Δr, hfn, hidx, hap⟩
  · left
    cases k with
    | zero => exact False.elim hdecl
    | succ k' =>
      obtain ⟨rt, d, Δr, pvs, extH, ghostH, rem₀, wr₀, rcr₀, Qp, Xp, Pr, Er,
        hd, hnm, hidx, hinv, hhih, hres, hlen, hdp, hdr, hq, hx⟩ := hdecl
      exact ⟨rt, d, Δr, pvs, extH, ghostH, rem₀, wr₀, rcr₀, Qp, Xp, Pr, Er,
        hd, hnm, hidx, hinv, hhih, hres, hlen, hp k' _ _ _ _ hdp,
        hidx.1 k' _ _ _ _ _ _ _ hdr, hq, hx⟩
  · exact Or.inr (Or.inl hpap)
  · right; right
    refine ⟨n, Δr, hfn, hidx, hApplyResSpec_le ?_ n as σ Q X hap⟩
    cases k with
    | zero =>
      exact combinedPRes_le (fun _ _ _ _ hf => False.elim hf)
        (fun _ _ _ _ _ _ _ hf => False.elim hf)
    | succ k' => exact combinedPRes_le (hp k') (hidx.1 k')
public theorem heapClean_of_erased_wf {rt : BitVec 64} {σ' : HState}
    (hwf' : ∀ o' ∈ σ'.objs, o'.Wf) (hc_e : HeapClean rt (eraseCloState σ')) :
    HeapClean rt σ' :=
  ⟨⟨hc_e.1.1, hwf', lcnfHeapClosed_eraseCloObj_iff.mp hc_e.1.2.2.1,
    by simpa [eraseCloState] using hc_e.1.2.2.2.1,
    fun o' ho' => by
      have h := hc_e.1.2.2.2.2 (eraseCloObj o') (List.mem_map_of_mem ho')
      rwa [eraseCloObj_rc] at h⟩,
    by have h := hc_e.2; dsimp only [eraseCloState] at h; rwa [map_addr_eraseCloObj] at h⟩
public theorem heapClean_of_erased_new_nonClo {rt : BitVec 64} {σ σ' : HState}
    (hwf_old : ∀ o ∈ σ.objs, o.Wf) (hnonClo : ∀ o' ∈ σ'.objs, o' ∈ σ.objs ∨ o'.tag ≠ closureTag)
    (hc_e : HeapClean rt (eraseCloState σ')) :
    HeapClean rt σ' := by
  refine ⟨⟨hc_e.1.1, fun o' ho' => ?_, lcnfHeapClosed_eraseCloObj_iff.mp hc_e.1.2.2.1,
    by simpa [eraseCloState] using hc_e.1.2.2.2.1,
    fun o' ho' => by
      have h := hc_e.1.2.2.2.2 (eraseCloObj o') (List.mem_map_of_mem ho')
      rwa [eraseCloObj_rc] at h⟩,
    by have h := hc_e.2; dsimp only [eraseCloState] at h; rwa [map_addr_eraseCloObj] at h⟩
  rcases hnonClo o' ho' with hold | hne
  · exact hwf_old o' hold
  · have h := hc_e.1.2.1 (eraseCloObj o') (List.mem_map_of_mem ho')
    rwa [eraseCloObj_eq_self hne] at h
@[expose] public def nondeclValTag (ρP : PValEnv) (_ty : LcTy) (v : LcVal) (pv : PVal) : Prop :=
  match v with
  | .ctor ci as =>
    if ci.isScalar then noCloRec pv = true
    else ∃ pvs, ρP.evalArgs as = some pvs ∧ pvs.length = ci.size ∧
      pv = .ctor ci.cidx pvs (List.replicate (8 * ci.usize + ci.ssize) 0)
  | .oproj i y => (ρP y).bind (·.getObj? i) = some pv
  | .fap f as =>
    if f == "Array.get!InternalBorrowed" then
      ∃ pvs, ρP.evalArgs as = some pvs ∧ primResSafe f pvs ∧ primP f pvs = some pv
    else if f == "Array.propagateMark" || f == "ByteArray.propagateMark" ||
        f == "String.propagateMark" then
      ∃ pvs, ρP.evalArgs as = some pvs ∧ pvs.getLast? = some pv
    else noCloRec pv = true
  | _ => noCloRec pv = true
public theorem heapClean_swap_rt {rt1 rt2 : BitVec 64} {σ : HState}
    (hc : HeapClean rt1 σ) (hrt2 : rt2.toNat + LcnfC0BigNumRt.sizeof < 2 ^ 64) :
    HeapClean rt2 σ :=
  ⟨⟨⟨hc.1.1.1, hrt2, hc.1.1.2.2⟩, hc.1.2⟩, hc.2⟩
public theorem rcInv_swap_rt {rt1 rt2 : BitVec 64} {rf : RcFrame} {σ : HState}
    (hrc : RcInv rt1 rf σ) (hinv2 : HInv rt2 σ) : RcInv rt2 rf σ :=
  ⟨⟨⟨hinv2, hrc.1.1.2⟩, hrc.1.2⟩, hrc.2⟩
public theorem rcInvWith_swap_rt {ct : CloTab} {rt1 rt2 : BitVec 64} {rf : RcFrame} {σ : HState}
    (hrc : RcInvWith ct rt1 rf σ) (hinv2 : HInv rt2 σ) : RcInvWith ct rt2 rf σ := by
  rw [rcInvWith_iff] at hrc ⊢
  exact ⟨⟨⟨hinv2, hrc.1.1.2⟩, hrc.1.2⟩, hrc.2⟩
public theorem handlesRcSound_add_persist_ret {hs : List (BitVec 64)} {objs : List LcnfObj}
    (hsnd : HandlesRcSound hs objs) (hnodup : (objs.map LcnfObj.addr).Nodup)
    {bv : BitVec 64} {o : LcnfObj} (ho : o ∈ objs) (hoa : o.addr = bv) (horc0 : o.rc = 0#32) :
    HandlesRcSound (bv :: hs) objs := by
  refine ⟨hsnd.1, fun q hq hpos => ?_⟩
  have hqne : q.addr ≠ bv := fun heq => by
    have hqeq := obj_eq_of_addr_nodup hnodup hq ho (heq.trans hoa.symm)
    subst hqeq; rw [horc0] at hpos; simp at hpos
  rw [List.count_cons_of_ne (Ne.symm hqne)]
  exact hsnd.2 q hq hpos
public theorem mod_decl_unique {m : LcModule} (hnd : (m.decls.map LcDecl.name).Nodup)
    {d d' : LcDecl} (hd : d ∈ m.decls) (hd' : d' ∈ m.decls) (heq : d'.name = d.name) :
    d' = d := by
  generalize m.decls = ds at hnd hd hd'
  induction ds with
  | nil => cases hd
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hd with rfl | hd_r <;> rcases List.mem_cons.mp hd' with rfl | hd'_r
    · rfl
    · exact absurd ⟨d', hd'_r, heq⟩ hnd.1
    · exact absurd ⟨d, hd_r, heq.symm⟩ hnd.1
    · exact ih hnd.2 hd_r hd'_r
private theorem checkModule_for_aux (env : RcModEnv) (ds : List LcDecl) :
    (match (do
      for d in ds do
        match checkDeclRc env d with
        | .ok () => pure ()
        | .error msg => throw (d.name, msg)
      pure () : Except (String × String) Unit) with
    | .ok () => true
    | .error _ => false) = true →
    ∀ d ∈ ds, checkDeclRc env d = .ok () := by
  induction ds with
  | nil => intro _ d hd; cases hd
  | cons d0 tl ih =>
    intro h d hd
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, MonadExcept.throw, List.forIn_cons] at h
    cases hck : checkDeclRc env d0 with
    | error msg => simp [hck] at h
    | ok _ =>
      simp only [hck] at h
      rcases List.mem_cons.mp hd with rfl | htl
      · exact hck
      · exact ih (by simpa [bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw, MonadExcept.throw] using h) d htl
public theorem rcCheck_decl_checkCode {m : LcModule} (hrc : RcCheck m = true)
    {d : LcDecl} (hd : d ∈ m.decls) :
    ∃ jumps, checkCode (mkRcModEnv m) d.retTy [] ((RcCtx.mk [] []).bindParams d.params)
      d.body = .ok jumps := by
  have hdecl := checkModule_for_aux (mkRcModEnv m) m.decls hrc d hd
  unfold checkDeclRc at hdecl; dsimp only at hdecl
  cases hcc : checkCode (mkRcModEnv m) d.retTy [] ((RcCtx.mk [] []).bindParams d.params)
      d.body with
  | error e => rw [hcc] at hdecl; cases hdecl
  | ok js => exact ⟨js, rfl⟩
public theorem jpAltsLiveNoMut_mem {j : Nat} {liveIds mutVars : List Nat}
    {alts : List (LcPat × LcCode)} (ha : jpAltsLiveNoMut j liveIds mutVars alts = true)
    {pat : LcPat} {b : LcCode} (hm : (pat, b) ∈ alts) :
    jpLiveNoMut j liveIds mutVars b = true := by
  induction alts with
  | nil => cases hm
  | cons a rest ih =>
    rcases a with ⟨p1, b1⟩
    have ha_eq : jpAltsLiveNoMut j liveIds mutVars ((p1, b1) :: rest) =
        (jpLiveNoMut j liveIds mutVars b1 && jpAltsLiveNoMut j liveIds mutVars rest) := rfl
    rw [ha_eq, Bool.and_eq_true] at ha
    rcases List.mem_cons.mp hm with hhead | hrest
    · cases hhead; exact ha.1
    · exact ih ha.2 hrest
/-- Terminal simulation for `LcCode.unreach`. -/
public theorem unreach_step {m : LcModule} {env : RcModEnv} {retTy : LcTy} {Δr : PResEnv}
    {Δh : HEnv} {rt : BitVec 64} {Jh : HJEnv} {Jp : PResJEnv} {Qp : PResPost} {Xp : PResXPost}
    {Qh : HPost} {Xh : HXPost} {jps : List RcJpInfo} {rf : RcFrame} {σ : HState}
    {ρP : PValEnv} {rem wr rcr : Nat}
    (hpr : PRWp m env retTy Δr jps rf.ctx Jp ρP rem wr rcr Qp Xp .unreach) (_hrc : RcInv rt rf σ)
    (hx : ∀ {c rem' wr' rcr' : Nat} {σ' : HState},
      Xp c rem' wr' rcr' → Xh (BitVec.ofNat 64 c) σ') :
    HWp Δh rt retTy Jh rf.envH Qh Xh .unreach σ := by
  have hpr' : Xp panicUnreachable rem wr rcr := hpr
  exact hx hpr'
public theorem perceusModWf_facts {m : LcModule} (hmwf : perceusModWf m = true) :
    (m.decls.map LcDecl.name).Nodup ∧
    ∀ d ∈ m.decls, !isPrimName d.name = true ∧ (d.params.map LcParam.id).Nodup ∧
      perceusCodeWf (mkRcModEnv m) d.retTy [] ((RcCtx.mk [] []).bindParams d.params) []
        d.body = true := by
  unfold perceusModWf at hmwf; simp only [Bool.and_eq_true, List.all_eq_true] at hmwf
  refine ⟨of_decide_eq_true hmwf.1, fun d hd => ?_⟩
  have h0 := hmwf.2 d hd
  simp only [decide_eq_true_eq] at h0
  exact ⟨h0.1.1, h0.1.2, h0.2⟩
public theorem perceusHoModWf_facts {m : LcModule} (hmwf : perceusHoModWf m = true) :
    (m.decls.map LcDecl.name).Nodup ∧ m.papTargets.Nodup ∧
    (∀ f ∈ m.papTargets, ((modCloTab m).lookup f).isSome = true) ∧
    ∀ d ∈ m.decls, !isPrimName d.name = true ∧ !isReservedHoSym d.name = true ∧
      (d.params.map LcParam.id).Nodup ∧ perceusHoCodeWf (mkRcModEnv m) (modCloTab m) d.retTy []
        ((RcCtx.mk [] []).bindParams d.params) [] d.body = true := by
  unfold perceusHoModWf at hmwf; simp only [Bool.and_eq_true, List.all_eq_true] at hmwf
  refine ⟨of_decide_eq_true hmwf.1.1.1, of_decide_eq_true hmwf.1.1.2, hmwf.1.2, fun d hd => ?_⟩
  have h0 := hmwf.2 d hd
  exact ⟨h0.1.1.1, h0.1.1.2, of_decide_eq_true h0.1.2, h0.2⟩
public theorem ctx_props_refl (ctx : RcCtx) :
    ((∀ z, Option.map RcVar.ty (ctx.get? z) = Option.map RcVar.ty (ctx.get? z) ∧
      (Option.map RcVar.isLive (ctx.get? z) = some true →
        Option.map RcVar.isLive (ctx.get? z) = some true)) ∧
      (∀ p, p ∈ ctx.sharedPreds → p ∈ ctx.sharedPreds)) ∧
    (∀ id, (ctx.get? id).isSome = true → (ctx.get? id).isSome = true) :=
  ⟨⟨fun _ => ⟨rfl, fun h => h⟩, fun _ h => h⟩, fun _ h => h⟩
public theorem ctx_props_trans {ctx0 ctx1 ctx2 : RcCtx}
    (h1 : ((∀ z, Option.map RcVar.ty (ctx1.get? z) = Option.map RcVar.ty (ctx0.get? z) ∧
        (Option.map RcVar.isLive (ctx1.get? z) = some true →
          Option.map RcVar.isLive (ctx0.get? z) = some true)) ∧
        (∀ p, p ∈ ctx1.sharedPreds → p ∈ ctx0.sharedPreds)) ∧
      (∀ id, (ctx0.get? id).isSome = true → (ctx1.get? id).isSome = true))
    (h2 : ((∀ z, Option.map RcVar.ty (ctx2.get? z) = Option.map RcVar.ty (ctx1.get? z) ∧
        (Option.map RcVar.isLive (ctx2.get? z) = some true →
          Option.map RcVar.isLive (ctx1.get? z) = some true)) ∧
        (∀ p, p ∈ ctx2.sharedPreds → p ∈ ctx1.sharedPreds)) ∧
      (∀ id, (ctx1.get? id).isSome = true → (ctx2.get? id).isSome = true)) :
    ((∀ z, Option.map RcVar.ty (ctx2.get? z) = Option.map RcVar.ty (ctx0.get? z) ∧
        (Option.map RcVar.isLive (ctx2.get? z) = some true →
          Option.map RcVar.isLive (ctx0.get? z) = some true)) ∧
        (∀ p, p ∈ ctx2.sharedPreds → p ∈ ctx0.sharedPreds)) ∧
      (∀ id, (ctx0.get? id).isSome = true → (ctx2.get? id).isSome = true) :=
  ⟨⟨fun z => ⟨(h2.1.1 z).1.trans (h1.1.1 z).1, fun h => (h1.1.1 z).2 ((h2.1.1 z).2 h)⟩,
    fun p hp => h1.1.2 p (h2.1.2 p hp)⟩, fun id hid => h2.2 id (h1.2 id hid)⟩
public theorem checkCode_inc_ctx {env : RcModEnv} {retTy : LcTy} {jps : List RcJpInfo}
    {ctx : RcCtx} {x n : Nat} {chk : Bool} {k : LcCode} {jumps : List (Nat × RcCtx)}
    (hcc : checkCode env retTy jps ctx (.inc x n chk k) = .ok jumps) :
    ∃ v, ctx.get? x = some v ∧ v.isLive = true ∧ checkCode env retTy jps
        (if v.noRc || v.persistent || n == 0 then ctx
         else ctx.put { v with owned := v.owned + n, excl := false }) k = .ok jumps := by
  dsimp only [checkCode] at hcc
  cases hgx : ctx.get? x with
  | none => rw [hgx] at hcc; cases hcc
  | some v =>
    rw [hgx] at hcc
    dsimp only at hcc
    cases hlv : v.isLive with
    | false => rw [hlv] at hcc; cases hcc
    | true =>
      rw [hlv] at hcc
      dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
        Pure.pure, Except.pure] at hcc
      refine ⟨v, rfl, hlv, ?_⟩
      by_cases hsk : (v.noRc || v.persistent || n == 0) = true
      · rw [ite_eq_left hsk] at hcc ⊢; exact hcc
      · rw [ite_eq_right hsk] at hcc ⊢; exact hcc
public theorem checkCode_uset_unwrap {env : RcModEnv} {retTy : LcTy} {jps : List RcJpInfo}
    {ctx : RcCtx} {x i y : Nat} {k : LcCode} {jumps : List (Nat × RcCtx)}
    (hcc : checkCode env retTy jps ctx (.uset x i y k) = .ok jumps) :
    ctx.checkExcl x "uset" = .ok () ∧ ctx.checkLive y = .ok () ∧
      checkCode env retTy jps ctx k = .ok jumps := by
  dsimp only [checkCode] at hcc
  cases hc1 : ctx.checkExcl x "uset" with
  | error e => rw [hc1] at hcc; cases hcc
  | ok _ =>
    rw [hc1] at hcc; dsimp only [Bind.bind, Except.bind] at hcc
    cases hc2 : ctx.checkLive y with
    | error e => rw [hc2] at hcc; cases hcc
    | ok _ => rw [hc2] at hcc; exact ⟨rfl, rfl, hcc⟩
public theorem checkCode_sset_unwrap {env : RcModEnv} {retTy : LcTy} {jps : List RcJpInfo}
    {ctx : RcCtx} {x n off y : Nat} {ty : LcTy} {k : LcCode} {jumps : List (Nat × RcCtx)}
    (hcc : checkCode env retTy jps ctx (.sset x n off y ty k) = .ok jumps) :
    ctx.checkExcl x "sset" = .ok () ∧ ctx.checkLive y = .ok () ∧
      checkCode env retTy jps ctx k = .ok jumps := by
  dsimp only [checkCode] at hcc
  cases hc1 : ctx.checkExcl x "sset" with
  | error e => rw [hc1] at hcc; cases hcc
  | ok _ =>
    rw [hc1] at hcc; dsimp only [Bind.bind, Except.bind] at hcc
    cases hc2 : ctx.checkLive y with
    | error e => rw [hc2] at hcc; cases hcc
    | ok _ => rw [hc2] at hcc; exact ⟨rfl, rfl, hcc⟩
public theorem checkCode_setTag_unwrap {env : RcModEnv} {retTy : LcTy} {jps : List RcJpInfo}
    {ctx : RcCtx} {x cidx : Nat} {k : LcCode} {jumps : List (Nat × RcCtx)}
    (hcc : checkCode env retTy jps ctx (.setTag x cidx k) = .ok jumps) :
    ctx.checkExcl x "setTag" = .ok () ∧ checkCode env retTy jps ctx k = .ok jumps := by
  dsimp only [checkCode] at hcc
  cases hc1 : ctx.checkExcl x "setTag" with
  | error e => rw [hc1] at hcc; cases hcc
  | ok _ => rw [hc1] at hcc; exact ⟨rfl, hcc⟩
private theorem mkRcModEnv_decl_not_prim {m : LcModule}
    (hmwf : ∀ d ∈ m.decls, !isPrimName d.name = true ∧ (d.params.map LcParam.id).Nodup)
    {f : String} (hfd : ((mkRcModEnv m).decls.find? (·.1 == f)).isSome = true) :
    pIsPrimName f = false := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hfd
  have hmem := List.mem_of_find?_eq_some he
  have hbeq : (e.1 == f) = true :=
    List.find?_some (p := fun (x : String × List Bool × List LcTy × LcTy × Bool) => x.1 == f) he
  have hid : e.1 = f := beq_iff_eq.mp hbeq
  simp only [mkRcModEnv, List.mem_map] at hmem
  obtain ⟨d, hd, rfl⟩ := hmem
  have hnp := (hmwf d hd).1
  dsimp only at hid
  rw [hid] at hnp
  change !pIsPrimName f = true at hnp
  exact Bool.eq_false_iff.mpr (by simpa using hnp)
@[expose] public def synCtor : LcCtor :=
  { name := "_syn", cidx := 0, size := 1, usize := 0, ssize := 0 }
mutual
@[expose] public def synEraseCode : LcCode → LcCode
  | .let_ x ty (.pap _ as) k =>
    .let_ x ty (.ctor synCtor as) (synEraseCode k)
  | .let_ x ty (.ap f as) k =>
    .let_ x ty (.ctor synCtor (.var f :: as))
      (.del x (.let_ x ty (.lit (.nat 0)) (synEraseCode k)))
  | .let_ x ty v k => .let_ x ty v (synEraseCode k)
  | .jp j ps body k => .jp j ps (synEraseCode body) (synEraseCode k)
  | .jmp j as => .jmp j as
  | .cases x alts => .cases x (synEraseAlts alts)
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i y k => .oset x i y (synEraseCode k)
  | .uset x i y k => .uset x i y (synEraseCode k)
  | .sset x n off y ty k => .sset x n off y ty (synEraseCode k)
  | .setTag x cidx k => .setTag x cidx (synEraseCode k)
  | .inc x n chk k => .inc x n chk (synEraseCode k)
  | .dec x n chk k => .dec x n chk (synEraseCode k)
  | .del x k => .del x (synEraseCode k)
@[expose] public def synEraseAlts : List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (pat, b) :: rest => (pat, synEraseCode b) :: synEraseAlts rest
end
private theorem put_go_same_id {v1 v2 : RcVar} (hid : v1.id = v2.id) :
    ∀ vars : List RcVar, RcCtx.put.go v2 (RcCtx.put.go v1 vars) = RcCtx.put.go v2 vars
  | [] => by simp [RcCtx.put.go, hid]
  | u :: rest => by
    simp only [RcCtx.put.go]
    by_cases hu : u.id = v1.id
    · simp [hu, hid, RcCtx.put.go]
    · have hu2 : (u.id == v2.id) = false := beq_false_of_ne (hid ▸ hu)
      have hu1 : (u.id == v1.id) = false := beq_false_of_ne hu
      simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte, RcCtx.put.go]
      exact congrArg (u :: ·) (put_go_same_id hid rest)
public theorem put_put_same_id (ctx : RcCtx) (v1 v2 : RcVar) (hid : v1.id = v2.id) :
    (ctx.put v1).put v2 = ctx.put v2 := by
  cases ctx; simp [RcCtx.put, put_go_same_id hid]
public theorem invalidateChildren_noop {ctx : RcCtx} {x : Nat}
    (hvars : ∀ v ∈ ctx.vars, v.parent? ≠ some x) (hpreds : ∀ p ∈ ctx.sharedPreds, p.2 ≠ x) :
    ctx.invalidateChildren x = ctx := by
  rcases ctx with ⟨vars, preds⟩
  unfold RcCtx.invalidateChildren; simp only [RcCtx.mk.injEq]
  refine ⟨?_, List.filter_eq_self.mpr fun p hp => bne_iff_ne.mpr (hpreds p hp)⟩
  have hm : (vars.map fun v =>
      if v.parent? == some x then { v with borrowed := false, parent? := none } else v) =
      vars.map id := by
    apply List.map_congr_left
    intro v hv; simp [beq_false_of_ne (hvars v hv)]
  simpa using hm
private theorem jpLiveNoMut_dup_head (j x : Nat) :
    ∀ (c : LcCode) (liveIds mutated : List Nat),
      jpLiveNoMut j liveIds (x :: x :: mutated) c = jpLiveNoMut j liveIds (x :: mutated) c := by
  intro c liveIds mutated
  have h_eq : ∀ (m1 m2 : List Nat), (∀ z, z ∈ m1 ↔ z ∈ m2) →
      ∀ (c0 : LcCode), jpLiveNoMut j liveIds m1 c0 = jpLiveNoMut j liveIds m2 c0 := by
    let P1 : LcCode → Prop := fun c0 =>
      ∀ m1 m2, (∀ z, z ∈ m1 ↔ z ∈ m2) → jpLiveNoMut j liveIds m1 c0 = jpLiveNoMut j liveIds m2 c0
    let P2 : List (LcPat × LcCode) → Prop := fun alts =>
      ∀ m1 m2, (∀ z, z ∈ m1 ↔ z ∈ m2) →
        jpAltsLiveNoMut j liveIds m1 alts = jpAltsLiveNoMut j liveIds m2 alts
    intro m1 m2 hm c0
    refine (@LcCode.rec P1 P2 (fun a => P1 a.2)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ c0) m1 m2 hm
    · intro y _ _ k ih m1 m2 hm
      dsimp only [jpLiveNoMut]
      exact ih (y :: m1) (y :: m2) (fun z => by simp [hm z])
    · intro _ ps b k ihB ihK m1 m2 hm
      dsimp only [jpLiveNoMut]
      rw [ihB (ps.map (·.id) ++ m1) (ps.map (·.id) ++ m2)
        (fun z => by simp only [List.mem_append]; exact or_congr_right (hm z)),
        ihK m1 m2 hm]
    · intro j' _ m1 m2 hm
      dsimp only [jpLiveNoMut]
      by_cases hj : (j' == j) = true
      · simp only [hj, ↓reduceIte]
        congr 1; apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.contains_iff_mem]
        exact ⟨fun ⟨z, hz, hl⟩ => ⟨z, (hm z).mp hz, hl⟩,
          fun ⟨z, hz, hl⟩ => ⟨z, (hm z).mpr hz, hl⟩⟩
      · simp [hj]
    · intro _ alts ihA m1 m2 hm
      dsimp only [jpLiveNoMut]; exact ihA m1 m2 hm
    · intro _ _ _ _; rfl
    · intro _ _ _; rfl
    · intro y _ _ k ih m1 m2 hm
      dsimp only [jpLiveNoMut]
      exact ih (y :: m1) (y :: m2) (fun z => by simp [hm z])
    · intro y _ _ k ih m1 m2 hm
      dsimp only [jpLiveNoMut]
      exact ih (y :: m1) (y :: m2) (fun z => by simp [hm z])
    · intro y _ _ _ _ k ih m1 m2 hm
      dsimp only [jpLiveNoMut]
      exact ih (y :: m1) (y :: m2) (fun z => by simp [hm z])
    · intro y _ k ih m1 m2 hm
      dsimp only [jpLiveNoMut]
      exact ih (y :: m1) (y :: m2) (fun z => by simp [hm z])
    · intro _ _ _ k ih m1 m2 hm; dsimp only [jpLiveNoMut]; exact ih m1 m2 hm
    · intro _ _ _ k ih m1 m2 hm; dsimp only [jpLiveNoMut]; exact ih m1 m2 hm
    · intro _ k ih m1 m2 hm; dsimp only [jpLiveNoMut]; exact ih m1 m2 hm
    · intro _ _ _; rfl
    · intro hd tl ihB ihR m1 m2 hm
      rcases hd with ⟨pat, b⟩
      dsimp only [jpAltsLiveNoMut]
      change P1 b at ihB
      rw [ihB m1 m2 hm, ihR m1 m2 hm]
    · intro _ _ ih; exact ih
  exact h_eq (x :: x :: mutated) (x :: mutated) (fun z => by simp) c
public theorem synErase_jpLiveNoMut (j : Nat) :
    ∀ (c : LcCode) (liveIds mutated : List Nat),
      jpLiveNoMut j liveIds mutated (synEraseCode c) = jpLiveNoMut j liveIds mutated c := by
  let P1 : LcCode → Prop := fun c =>
    ∀ liveIds mutated,
      jpLiveNoMut j liveIds mutated (synEraseCode c) = jpLiveNoMut j liveIds mutated c
  let P2 : List (LcPat × LcCode) → Prop := fun alts =>
    ∀ liveIds mutated,
      jpAltsLiveNoMut j liveIds mutated (synEraseAlts alts) =
        jpAltsLiveNoMut j liveIds mutated alts
  intro c
  refine @LcCode.rec P1 P2 (fun a => P1 a.2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ c
  · intro x ty v k ih liveIds mutated
    cases v with
    | pap f as =>
      change jpLiveNoMut j liveIds mutated (.let_ x ty (.ctor synCtor as) (synEraseCode k)) = _
      dsimp only [jpLiveNoMut]; exact ih liveIds (x :: mutated)
    | ap f as =>
      change jpLiveNoMut j liveIds mutated
        (.let_ x ty (.ctor synCtor (.var f :: as))
          (.del x (.let_ x ty (.lit (.nat 0)) (synEraseCode k)))) = _
      dsimp only [jpLiveNoMut]
      rw [jpLiveNoMut_dup_head, ih liveIds (x :: mutated)]
    | lit _ | erased | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
    | fap _ _ | reset _ _ | reuse _ _ _ _ | box _ _ | unbox _ | isShared _ =>
      dsimp only [synEraseCode, jpLiveNoMut]
      exact ih liveIds (x :: mutated)
  · intro _ ps b k ihB ihK liveIds mutated
    dsimp only [synEraseCode, jpLiveNoMut]; rw [ihB _ _, ihK _ _]
  · intro _ _ _ _; rfl
  · intro _ alts ihA liveIds mutated
    dsimp only [synEraseCode, jpLiveNoMut]; exact ihA _ _
  · intro _ _ _; rfl
  · intro _ _; rfl
  · intro x _ _ k ih l m; dsimp only [synEraseCode, jpLiveNoMut]; exact ih l (x :: m)
  · intro x _ _ k ih l m; dsimp only [synEraseCode, jpLiveNoMut]; exact ih l (x :: m)
  · intro x _ _ _ _ k ih l m; dsimp only [synEraseCode, jpLiveNoMut]; exact ih l (x :: m)
  · intro x _ k ih l m; dsimp only [synEraseCode, jpLiveNoMut]; exact ih l (x :: m)
  · intro _ _ _ k ih l m; dsimp only [synEraseCode, jpLiveNoMut]; exact ih l m
  · intro _ _ _ k ih l m; dsimp only [synEraseCode, jpLiveNoMut]; exact ih l m
  · intro _ k ih l m; dsimp only [synEraseCode, jpLiveNoMut]; exact ih l m
  · intro _ _; rfl
  · intro hd tl ihB ihR l m
    rcases hd with ⟨pat, b⟩; dsimp only [synEraseAlts, jpAltsLiveNoMut] at *
    change P1 b at ihB; rw [ihB l m, ihR l m]
  · intro _ _ ih; exact ih
private theorem ne_of_all_bne {jps : List RcJpInfo} {j : Nat}
    (hall : jps.all (·.id != j) = true) {info : RcJpInfo} (hinfo : info ∈ jps) :
    info.id ≠ j :=
  bne_iff_ne.mp (List.all_eq_true.mp hall info hinfo)
private theorem jpBaseCtx_branches {env : RcModEnv} {retTy : LcTy} {jps : List RcJpInfo}
    {ctx : RcCtx} {j : Nat} {ps : List LcParam} {body k : LcCode} {jumps : List (Nat × RcCtx)}
    (hcc : checkCode env retTy jps ctx (.jp j ps body k) = .ok jumps) :
    let jInfo : RcJpInfo := { id := j, params := ps, scopeIds := ctx.vars.map (·.id) }
    (∃ jumpsK, checkCode env retTy (jInfo :: jps) ctx k = .ok jumpsK) ∧
    (∃ jumpsB, checkCode env retTy jps ((jpBaseCtx env retTy jps ctx j ps k).bindParams ps)
      body = .ok jumpsB) := by
  intro jInfo
  have hcc' := hcc
  dsimp only [checkCode] at hcc'
  cases hck : checkCode env retTy (jInfo :: jps) ctx k with
  | error e => rw [hck] at hcc'; cases hcc'
  | ok jumpsK =>
    rw [hck] at hcc'
    dsimp only [Bind.bind, Except.bind, pure, Except.pure] at hcc'
    cases hmj : mergeJpList ((jumpsK.filter (·.1 == j)).map Prod.snd) with
    | error e => rw [hmj] at hcc'; cases hcc'
    | ok base? =>
      have hbc : jpBaseCtx env retTy jps ctx j ps k =
          match base? with | some c => c | none => ctx := by
        dsimp only [jpBaseCtx]
        simp only [jInfo, hck, hmj]
        cases base? <;> rfl
      rw [hmj] at hcc'
      cases base? with
      | none =>
        dsimp only at hcc'
        cases hcb : checkCode env retTy jps (ctx.bindParams ps) body with
        | error e => rw [hcb] at hcc'; cases hcc'
        | ok jumpsB => exact ⟨⟨jumpsK, rfl⟩, ⟨jumpsB, by rwa [hbc]⟩⟩
      | some base =>
        dsimp only at hcc'
        cases hcb : checkCode env retTy jps (base.bindParams ps) body with
        | error e => rw [hcb] at hcc'; cases hcc'
        | ok jumpsB => exact ⟨⟨jumpsK, rfl⟩, ⟨jumpsB, by rwa [hbc]⟩⟩
private def altBranchCtx (env : RcModEnv) (x : Nat) (target? : Option Nat)
    (pat : LcPat) (ctx : RcCtx) : RcCtx :=
  match pat with
  | .dflt => ctx
  | .ctor ci cname =>
    let ctx1 := if env.scalarCtors.contains cname then ctx.markScalarBranch x else ctx
    match target?, ci with
    | some tgt, 0 => ctx1.markExcl tgt
    | _, _ => ctx1
private theorem checkAlts_step_cons {env : RcModEnv} {retTy : LcTy} {jps : List RcJpInfo}
    {ctx : RcCtx} {x : Nat} {target? : Option Nat} {pat : LcPat} {b : LcCode}
    {rest : List (LcPat × LcCode)} {jumps : List (Nat × RcCtx)}
    (hca : checkAlts env retTy jps ctx x target? ((pat, b) :: rest) = .ok jumps) :
    (∃ j1, checkCode env retTy jps (altBranchCtx env x target? pat ctx) b = .ok j1) ∧
    (∃ j2, checkAlts env retTy jps ctx x target? rest = .ok j2) := by
  let ctxB := altBranchCtx env x target? pat ctx
  have heq : checkAlts env retTy jps ctx x target? ((pat, b) :: rest) =
      (do
        let j1 ← checkCode env retTy jps ctxB b
        let j2 ← checkAlts env retTy jps ctx x target? rest
        pure (j1 ++ j2)) := by
    cases pat with
    | dflt => cases target? <;> rfl
    | ctor ci _ => cases ci <;> cases target? <;> rfl
  rw [heq] at hca
  cases h1 : checkCode env retTy jps ctxB b with
  | error _ => rw [h1] at hca; cases hca
  | ok j1 =>
    rw [h1] at hca; dsimp only [Bind.bind, Except.bind] at hca
    cases h2 : checkAlts env retTy jps ctx x target? rest with
    | error _ => rw [h2] at hca; cases hca
    | ok j2 => exact ⟨⟨j1, rfl⟩, ⟨j2, rfl⟩⟩
private theorem checkCode_cases_unwrap {env : RcModEnv} {retTy : LcTy} {jps : List RcJpInfo}
    {ctx : RcCtx} {x : Nat} {alts : List (LcPat × LcCode)} {jumps : List (Nat × RcCtx)}
    (hcc : checkCode env retTy jps ctx (.cases x alts) = .ok jumps) :
    checkAlts env retTy jps ctx x
      ((ctx.sharedPreds.find? (·.1 == x)).map Prod.snd) alts = .ok jumps := by
  dsimp only [checkCode] at hcc
  cases hlv : ctx.checkLive x with
  | error _ => rw [hlv] at hcc; cases hcc
  | ok _ => rw [hlv] at hcc; exact hcc
mutual
private theorem PWp_jp_congr_of_check {ar : PArity} {Δ : PEnv} {env : RcModEnv} {retTy : LcTy} :
    ∀ (c : LcCode) {jps : List RcJpInfo} {ctx : RcCtx} {jumps : List (Nat × RcCtx)}
      {J₁ J₂ : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
      checkCode env retTy jps ctx c = .ok jumps →
      (∀ info ∈ jps, ∀ vs, J₁ info.id vs → J₂ info.id vs) →
      PWp ar Δ J₁ ρ Q X c → PWp ar Δ J₂ ρ Q X c
  | .let_ x ty v k, jps, ctx, jumps, J₁, J₂, ρ, Q, X, hcc, hJ, h => by
    dsimp only [checkCode] at hcc
    cases hcv : checkVal env ctx x ty v with
    | error _ => rw [hcv] at hcc; cases hcc
    | ok ctx' =>
      rw [hcv] at hcc; dsimp only [Bind.bind, Except.bind] at hcc
      dsimp only [PWp] at h ⊢
      exact PVal.wp_conseq (PEnv.le_refl Δ)
        (fun r hk => PWp_jp_congr_of_check k hcc hJ hk) (fun _ hx => hx) h
  | .jp j ps body k, jps, ctx, jumps, J₁, J₂, ρ, Q, X, hcc, hJ, h => by
    obtain ⟨⟨jK, hccK⟩, ⟨jB, hccB⟩⟩ := jpBaseCtx_branches hcc
    dsimp only [PWp] at h ⊢
    intro Jj hbody
    have hset : ∀ info ∈ ({ id := j, params := ps, scopeIds := ctx.vars.map (·.id) } :: jps),
        ∀ vs, (J₁.set j Jj) info.id vs → (J₂.set j Jj) info.id vs := by
      intro info hinfo vs
      dsimp only [PJEnv.set]
      rcases List.mem_cons.mp hinfo with rfl | hmem
      · simp
      · by_cases heq : info.id = j
        · simp [heq]
        · simp [heq]; exact hJ info hmem vs
    have hbody1 : ∀ as, as.length = ps.length →
        PWp ar Δ (J₁.set j Jj) (ρ.bindAll ps as) Q X body → Jj as := by
      intro as hlen hb1
      have hsetB : ∀ info ∈ jps, ∀ vs, (J₁.set j Jj) info.id vs → (J₂.set j Jj) info.id vs :=
        fun info hinfo => hset info (List.mem_cons_of_mem _ hinfo)
      exact hbody as hlen (PWp_jp_congr_of_check body hccB hsetB hb1)
    exact PWp_jp_congr_of_check k hccK hset (h Jj hbody1)
  | .jmp j as, jps, ctx, jumps, J₁, J₂, ρ, Q, X, hcc, hJ, h => by
    dsimp only [checkCode] at hcc
    cases hfj : jps.find? (·.id == j) with
    | none => rw [hfj] at hcc; cases hcc
    | some info =>
      have hmem := List.mem_of_find?_eq_some hfj
      have hid : info.id = j :=
        beq_iff_eq.mp (List.find?_some (p := fun x : RcJpInfo => x.id == j) hfj)
      dsimp only [PWp] at h ⊢
      cases hev : ρ.evalArgs as with
      | none => rw [hev] at h; exact False.elim h
      | some vs =>
        rw [hev] at h; dsimp only at h ⊢
        rw [← hid] at h ⊢
        exact hJ info hmem vs h
  | .cases x alts, jps, ctx, jumps, J₁, J₂, ρ, Q, X, hcc, hJ, h => by
    have hca := checkCode_cases_unwrap hcc
    dsimp only [PWp] at h ⊢
    cases htg : (ρ x).bind PVal.tag? with
    | none => rw [htg] at h; exact False.elim h
    | some tag =>
      rw [htg] at h; dsimp only at h ⊢
      have halts := PWp_jp_congr_alts (ar := ar) (Δ := Δ) (env := env) (retTy := retTy) alts
        (jps := jps) (ctx := ctx) (x := x)
        (tgt? := (ctx.sharedPreds.find? (·.1 == x)).map Prod.snd)
        (J₁ := J₁) (J₂ := J₂) (ρ := ρ) (Q := Q) (X := X) (tag := tag) ⟨jumps, hca⟩ hJ
      exact halts.2 _ _ halts.1 h
  | .ret _, _, _, _, _, _, _, _, _, _, _, h => h
  | .unreach, _, _, _, _, _, _, _, _, _, _, h => h
  | .oset x i y k, jps, ctx, jumps, J₁, J₂, ρ, Q, X, hcc, hJ, h => by
    dsimp only [checkCode] at hcc
    cases h1 : ctx.checkExcl x "oset" with
    | error _ => rw [h1] at hcc; cases hcc
    | ok _ =>
      rw [h1] at hcc; dsimp only [Bind.bind, Except.bind] at hcc
      cases h2 : ctx.consumeArg y with
      | error _ => rw [h2] at hcc; cases hcc
      | ok ctx1 =>
        rw [h2] at hcc; dsimp only [Bind.bind, Except.bind] at hcc
        dsimp only [PWp] at h ⊢
        cases hx : ρ x with
        | none => rw [hx] at h; exact False.elim h
        | some xv =>
          cases hy : ρ.evalArg y with
          | none => rw [hx, hy] at h; exact False.elim h
          | some yv =>
            rw [hx, hy] at h; dsimp only at h ⊢
            cases hs : xv.setObj i yv with
            | none => rw [hs] at h; exact False.elim h
            | some xv' =>
              rw [hs] at h; dsimp only at h ⊢; exact PWp_jp_congr_of_check k hcc hJ h
  | .uset x i y k, jps, ctx, jumps, J₁, J₂, ρ, Q, X, hcc, hJ, h => by
    have hccK := (checkCode_uset_unwrap hcc).2.2
    dsimp only [PWp] at h ⊢
    cases hx : ρ x with
    | none => rw [hx] at h; exact False.elim h
    | some xv =>
      cases hy : ρ y with
      | none => rw [hx, hy] at h; exact False.elim h
      | some yv =>
        rw [hx, hy] at h; dsimp only at h ⊢
        cases hs : xv.setUsize i yv with
        | none => rw [hs] at h; exact False.elim h
        | some xv' => rw [hs] at h; dsimp only at h ⊢; exact PWp_jp_congr_of_check k hccK hJ h
  | .sset x n off y ty k, jps, ctx, jumps, J₁, J₂, ρ, Q, X, hcc, hJ, h => by
    have hccK := (checkCode_sset_unwrap hcc).2.2
    dsimp only [PWp] at h ⊢
    cases hx : ρ x with
    | none => rw [hx] at h; exact False.elim h
    | some xv =>
      cases hy : ρ y with
      | none => rw [hx, hy] at h; exact False.elim h
      | some yv =>
        rw [hx, hy] at h; dsimp only at h ⊢
        cases hs : xv.setScalar n off ty yv with
        | none => rw [hs] at h; exact False.elim h
        | some xv' => rw [hs] at h; dsimp only at h ⊢; exact PWp_jp_congr_of_check k hccK hJ h
  | .setTag x cidx k, jps, ctx, jumps, J₁, J₂, ρ, Q, X, hcc, hJ, h => by
    have hccK := (checkCode_setTag_unwrap hcc).2
    dsimp only [PWp] at h ⊢
    cases hs : (ρ x).bind (·.setTag cidx) with
    | none => rw [hs] at h; exact False.elim h
    | some xv' => rw [hs] at h; dsimp only at h ⊢; exact PWp_jp_congr_of_check k hccK hJ h
  | .inc _ _ _ k, _, _, _, _, _, _, _, _, hcc, hJ, h => by
    obtain ⟨_, _, _, hccK⟩ := checkCode_inc_ctx hcc
    dsimp only [PWp] at h ⊢
    exact PWp_jp_congr_of_check k hccK hJ h
  | .dec x n _ k, jps, ctx, jumps, J₁, J₂, ρ, Q, X, hcc, hJ, h => by
    dsimp only [checkCode] at hcc
    cases h1 : ctx.consumeVar x n with
    | error _ => rw [h1] at hcc; cases hcc
    | ok _ =>
      rw [h1] at hcc; dsimp only [Bind.bind, Except.bind] at hcc
      dsimp only [PWp] at h ⊢; exact PWp_jp_congr_of_check k hcc hJ h
  | .del x k, jps, ctx, jumps, J₁, J₂, ρ, Q, X, hcc, hJ, h => by
    dsimp only [checkCode] at hcc
    cases h1 : ctx.checkExcl x "del" with
    | error _ => rw [h1] at hcc; cases hcc
    | ok _ =>
      rw [h1] at hcc; dsimp only [Bind.bind, Except.bind] at hcc
      cases h2 : ctx.consumeVar x with
      | error _ => rw [h2] at hcc; cases hcc
      | ok _ =>
        rw [h2] at hcc; dsimp only [Bind.bind, Except.bind] at hcc
        dsimp only [PWp] at h ⊢; exact PWp_jp_congr_of_check k hcc hJ h
private theorem PWp_jp_congr_alts {ar : PArity} {Δ : PEnv} {env : RcModEnv} {retTy : LcTy} :
    ∀ (alts : List (LcPat × LcCode)) {jps : List RcJpInfo} {ctx : RcCtx}
      {x : Nat} {tgt? : Option Nat} {J₁ J₂ : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost}
      {tag : Nat},
      (∃ j, checkAlts env retTy jps ctx x tgt? alts = .ok j) →
      (∀ info ∈ jps, ∀ vs, J₁ info.id vs → J₂ info.id vs) →
      (PWpDfltAlts ar Δ J₁ ρ Q X alts → PWpDfltAlts ar Δ J₂ ρ Q X alts) ∧
      (∀ d₁ d₂, (d₁ → d₂) →
        PWpCtorAlts ar Δ J₁ ρ Q X tag alts d₁ → PWpCtorAlts ar Δ J₂ ρ Q X tag alts d₂)
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => ⟨fun hd => hd, fun _ _ hd hct => hd hct⟩
  | (pat, b) :: rest, jps, ctx, x, tgt?, J₁, J₂, ρ, Q, X, tag, ⟨j0, hj0⟩, hJ => by
    obtain ⟨⟨_, hccb⟩, hcar⟩ := checkAlts_step_cons hj0
    have ih := PWp_jp_congr_alts (ar := ar) (Δ := Δ) (env := env) (retTy := retTy) rest
      (jps := jps) (ctx := ctx) (x := x) (tgt? := tgt?)
      (J₁ := J₁) (J₂ := J₂) (ρ := ρ) (Q := Q) (X := X) (tag := tag) hcar hJ
    refine ⟨fun hd => ?_, fun d₁ d₂ hd hct => ?_⟩
    · cases pat with
      | dflt => dsimp only [PWpDfltAlts] at hd ⊢; exact PWp_jp_congr_of_check b hccb hJ hd
      | ctor _ _ => dsimp only [PWpDfltAlts] at hd ⊢; exact ih.1 hd
    · cases pat with
      | dflt => dsimp only [PWpCtorAlts] at hct ⊢; exact ih.2 d₁ d₂ hd hct
      | ctor ci _ =>
        dsimp only [PWpCtorAlts] at hct ⊢
        by_cases htg_eq : ci = tag
        · rw [ite_eq_left htg_eq] at hct ⊢; exact PWp_jp_congr_of_check b hccb hJ hct
        · rw [ite_eq_right htg_eq] at hct ⊢; exact ih.2 d₁ d₂ hd hct
end
private theorem combine_val_wp {m : LcModule} {Δp : PEnv} {Δr : PResEnv}
    (hmwf : ∀ d ∈ m.decls, !isPrimName d.name = true ∧ (d.params.map LcParam.id).Nodup)
    {ρ : PValEnv} {ty : LcTy} {v : LcVal} {rem wr rcr : Nat}
    {Kp : PPost} {Xp : PXPost} {Kr : PResPost} {Xr : PResXPost} {Kc : PResPost} {Xc : PResXPost}
    (hK : ∀ r rem' wr' rcr', Kp r → Kr r rem' wr' rcr' → Kc r rem' wr' rcr')
    (hX : ∀ c rem' wr' rcr', Xp c → Xr c rem' wr' rcr' → Xc c rem' wr' rcr')
    (hp : PVal.wp (modArityOf m) Δp ρ ty v Kp Xp)
    (hr : PRValWp (mkRcModEnv m) Δr ρ ty v rem wr rcr Kr Xr) :
    PRValWp (mkRcModEnv m) (combinedPRes Δp Δr) ρ ty v rem wr rcr Kc Xc := by
  cases v with
  | lit l =>
    cases l with
    | nat n =>
      dsimp only [PVal.wp] at hp; dsimp only [PRValWp] at hr ⊢
      by_cases hn : n < 2 ^ 63
      · simp only [hn, ↓reduceIte] at hr ⊢
        exact hK _ _ _ _ hp hr
      · simp only [hn, ↓reduceIte] at hr ⊢
        exact ⟨hr.1, hr.2.1, hr.2.2.1, fun rem' wr' h1 h2 h3 h4 =>
          hK _ _ _ _ hp (hr.2.2.2 rem' wr' h1 h2 h3 h4)⟩
    | str _ =>
      dsimp only [PVal.wp] at hp; dsimp only [PRValWp] at hr ⊢
      exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, fun rem' wr' h1 h2 h3 h4 =>
        hK _ _ _ _ hp (hr.2.2.2.2 rem' wr' h1 h2 h3 h4)⟩
    | scalar _ => exact hK _ _ _ _ hp hr
  | erased => exact hK _ _ _ _ hp hr
  | ctor ci as =>
    dsimp only [PVal.wp] at hp; dsimp only [PRValWp] at hr ⊢
    cases has : ρ.evalArgs as with
    | none => rw [has] at hr; exact False.elim hr
    | some vs =>
      rw [has] at hp hr; dsimp only at hp hr ⊢
      cases hmk : PVal.mkCtor ty ci vs with
      | none => rw [hmk] at hr; exact False.elim hr
      | some r =>
        rw [hmk] at hp hr; dsimp only at hp hr ⊢
        by_cases hsc : ci.isScalar = true
        · rw [ite_eq_left hsc] at hr ⊢; exact hK _ _ _ _ hp hr
        · rw [ite_eq_right hsc] at hr ⊢
          exact ⟨hr.1, hr.2.1, hK _ _ _ _ hp hr.2.2⟩
  | oproj i x =>
    dsimp only [PVal.wp] at hp; dsimp only [PRValWp] at hr ⊢
    cases h : (ρ x).bind (·.getObj? i) with
    | none => rw [h] at hr; exact False.elim hr
    | some r => rw [h] at hp hr; exact hK _ _ _ _ hp hr
  | uproj i x =>
    dsimp only [PVal.wp] at hp; dsimp only [PRValWp] at hr ⊢
    cases h : (ρ x).bind (·.getUsize? i) with
    | none => rw [h] at hr; exact False.elim hr
    | some r => rw [h] at hp hr; exact hK _ _ _ _ hp hr
  | sproj n off x =>
    dsimp only [PVal.wp] at hp; dsimp only [PRValWp] at hr ⊢
    cases h : (ρ x).bind (·.getScalar? n off ty) with
    | none => rw [h] at hr; exact False.elim hr
    | some r => rw [h] at hp hr; exact hK _ _ _ _ hp hr
  | box t x =>
    dsimp only [PVal.wp] at hp; dsimp only [PRValWp] at hr ⊢
    cases h : (ρ x).bind (PVal.box t) with
    | none => rw [h] at hr; exact False.elim hr
    | some r =>
      rw [h] at hp hr; dsimp only at hp hr ⊢
      by_cases hbx : (t == .uint64 || t == .usize || t == .float) = true
      · rw [ite_eq_left hbx] at hr ⊢; exact ⟨hr.1, hr.2.1, hK _ _ _ _ hp hr.2.2⟩
      · rw [ite_eq_right hbx] at hr ⊢; exact hK _ _ _ _ hp hr
  | unbox x =>
    dsimp only [PVal.wp] at hp; dsimp only [PRValWp] at hr ⊢
    cases hx : ρ x with
    | none => rw [hx] at hr; exact False.elim hr
    | some pv =>
      rw [hx] at hp hr; dsimp only [Option.bind] at hp hr ⊢
      cases hb : PVal.unbox ty pv with
      | none => rw [hb] at hr; exact False.elim hr
      | some r => rw [hb] at hp hr; exact ⟨hr.1, hK _ _ _ _ hp hr.2⟩
  | isShared x =>
    dsimp only [PVal.wp] at hp; dsimp only [PRValWp] at hr ⊢
    cases hx : ρ x with
    | none => rw [hx] at hr; exact False.elim hr
    | some pv =>
      rw [hx] at hr; dsimp only at hr ⊢
      exact ⟨hr.1, fun b => hK _ _ _ _ (hp.2 b) (hr.2 b)⟩
  | fap f as =>
    dsimp only [PVal.wp] at hp; dsimp only [PRValWp] at hr ⊢
    cases has : ρ.evalArgs as with
    | none => rw [has] at hr; exact False.elim hr
    | some vs =>
      rw [has] at hp hr; dsimp only at hp hr ⊢
      by_cases hoob : (f == "outOfBounds._redArg") = true
      · rw [ite_eq_left hoob] at hp hr ⊢
        rcases vs with _ | ⟨dv, _ | _⟩
        · exact False.elim hr
        · exact ⟨hr.1, hK _ _ _ _ hp hr.2⟩
        · exact False.elim hr
      · rw [ite_eq_right hoob] at hp hr ⊢
        by_cases hfd : ((mkRcModEnv m).decls.find? (·.1 == f)).isSome = true
        · have hnp := mkRcModEnv_decl_not_prim hmwf hfd
          rw [ite_eq_right (Bool.eq_false_iff.mp hnp)] at hp
          rw [ite_eq_left hfd] at hr ⊢
          rcases hp with ⟨Qp', Xp', hΔp, hQp', hXp'⟩
          rcases hr with ⟨Pr', Er', hΔr, hPr', hEr'⟩
          refine ⟨fun r rem' wr' rcr' => Qp' r ∧ Pr' r rem' wr' rcr',
            fun c rem' wr' rcr' => Xp' c ∧ Er' c rem' wr' rcr',
            ⟨Qp', Xp', Pr', Er', hΔp, hΔr, fun _ _ _ _ => And.intro, fun _ _ _ _ => And.intro⟩,
            fun r rem' wr' rcr' ⟨hq', hr'⟩ => hK _ _ _ _ (hQp' r hq') (hPr' r rem' wr' rcr' hr'),
            fun c rem' wr' rcr' ⟨hx', he'⟩ => hX _ _ _ _ (hXp' c hx') (hEr' c rem' wr' rcr' he')⟩
        · rw [ite_eq_right hfd] at hr ⊢
          rcases hr with ⟨hpprim, hprim⟩
          rw [ite_eq_left hpprim] at hp
          refine ⟨hpprim, ?_⟩
          cases hpf : primP f vs with
          | none => rw [hpf] at hprim; exact False.elim hprim
          | some r => rw [hpf] at hp hprim; exact ⟨hprim.1, hK _ _ _ _ hp hprim.2⟩
  | ap _ _ | pap _ _ | reset _ _ | reuse _ _ _ _ => exact False.elim hr
private theorem fo_to_ho_val {env : RcModEnv} {ct : CloTab} {ctx : RcCtx}
    {sm : List (Nat × Nat × List Bool)} {x : Nat} {ty : LcTy} {v : LcVal}
    (h : perceusValWf env ctx x ty v = true) : perceusHoValWf env ct ctx x ty v = true ∧
    valScalarWfHo sm ty v = valScalarWf sm ty v ∧ ∀ m Δr ρ rem wr rcr K X,
      PRValWpHo m env ct Δr ρ ty v rem wr rcr K X ↔ PRValWp env Δr ρ ty v rem wr rcr K X := by
  cases v <;> first
    | exact False.elim (Bool.false_ne_true (Bool.and_eq_true _ _ |>.mp h).2)
    | exact ⟨h, rfl, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
mutual
private theorem fo_to_ho_code (m : LcModule) (env : RcModEnv) (ct : CloTab) :
    ∀ (c : LcCode) {retTy : LcTy} {jps : List RcJpInfo} {ctx : RcCtx}
      {sm : List (Nat × Nat × List Bool)}, perceusCodeWf env retTy jps ctx sm c = true →
      perceusHoCodeWf env ct retTy jps ctx sm c = true ∧ ∀ Δr J ρ rem wr rcr Q X,
        PRWp m env retTy Δr jps ctx J ρ rem wr rcr Q X c ↔
          PRWpHo m env ct retTy Δr jps ctx J ρ rem wr rcr Q X c
  | .let_ x ty v k, retTy, jps, ctx, sm, hwf => by
    dsimp only [perceusCodeWf] at hwf
    cases hcv : checkVal env ctx x ty v with
    | error _ => rw [hcv, Bool.and_false] at hwf; cases hwf
    | ok ctx' =>
      rw [hcv] at hwf; dsimp only at hwf
      simp only [Bool.and_eq_true] at hwf
      obtain ⟨⟨hpv, hsv⟩, hwfK⟩ := hwf
      obtain ⟨hpv_ho, hsv_eq, hval_iff⟩ := fo_to_ho_val (ct := ct) (sm := sm) hpv
      obtain ⟨hwfK_ho, hk_iff⟩ := fo_to_ho_code m env ct k hwfK
      refine ⟨?_, fun Δr J ρ rem wr rcr Q X => ?_⟩
      · dsimp only [perceusHoCodeWf]
        rw [hcv]; dsimp only
        simp only [Bool.and_eq_true]
        exact ⟨⟨hpv_ho, hsv_eq.trans hsv⟩, hwfK_ho⟩
      · dsimp only [PRWp, PRWpHo]
        rw [hcv]; dsimp only
        rw [hval_iff]
        have hfun : (fun r rem' wr' rcr' =>
            PRWp m env retTy Δr jps ctx' J (ρ.set x r) rem' wr' rcr' Q X k) =
            (fun r rem' wr' rcr' =>
            PRWpHo m env ct retTy Δr jps ctx' J (ρ.set x r) rem' wr' rcr' Q X k) := by
          funext r rem' wr' rcr'; exact propext (hk_iff Δr J (ρ.set x r) rem' wr' rcr' Q X)
        rw [hfun]
  | .jp j ps body k, retTy, jps, ctx, sm, hwf => by
    dsimp only [perceusCodeWf] at hwf
    simp only [Bool.and_eq_true] at hwf
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hwfK⟩, hwfB⟩ := hwf
    obtain ⟨hwfK_ho, hk_iff⟩ := fo_to_ho_code m env ct k hwfK
    obtain ⟨hwfB_ho, hb_iff⟩ := fo_to_ho_code m env ct body hwfB
    refine ⟨?_, fun Δr J ρ rem wr rcr Q X => ?_⟩
    · dsimp only [perceusHoCodeWf]; simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hwfK_ho⟩, hwfB_ho⟩
    · dsimp only [PRWp, PRWpHo]
      constructor
      · intro h Jj hJj; rw [← hk_iff]
        exact h Jj fun as rem' wr' rcr' hlen hb =>
          hJj as rem' wr' rcr' hlen ((hb_iff _ _ _ _ _ _ _ _).mp hb)
      · intro h Jj hJj; rw [hk_iff]
        exact h Jj fun as rem' wr' rcr' hlen hb =>
          hJj as rem' wr' rcr' hlen ((hb_iff _ _ _ _ _ _ _ _).mpr hb)
  | .jmp _ _, _, _, _, _, hwf => ⟨hwf, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | .ret _, _, _, _, _, hwf => ⟨hwf, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | .unreach, _, _, _, _, _ => ⟨rfl, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | .cases x alts, retTy, jps, ctx, sm, hwf => by
    dsimp only [perceusCodeWf] at hwf
    cases hgx : ctx.get? x with
    | none => rw [hgx] at hwf; cases hwf
    | some vx =>
      rw [hgx] at hwf; dsimp only at hwf
      obtain ⟨hwf_ho, hd_iff, hc_iff⟩ :=
        fo_to_ho_alts m env ct alts (retTy := retTy) (jps := jps) (ctx := ctx) (sm := sm)
          (x := x) (scruTy := vx.ty)
          (tgt? := (ctx.sharedPreds.find? (·.1 == x)).map Prod.snd) hwf
      refine ⟨by dsimp only [perceusHoCodeWf]; rw [hgx]; exact hwf_ho,
        fun Δr J ρ rem wr rcr Q X => ?_⟩
      dsimp only [PRWp, PRWpHo]; rw [hgx]
      cases hpx : ρ x with
      | none => exact Iff.rfl
      | some pv =>
        cases htg : pv.tag? with
        | none => dsimp only [Option.bind]; rw [htg]
        | some tag =>
          dsimp only [Option.bind]; rw [htg]; dsimp only
          exact and_congr_right fun _ =>
            hc_iff Δr J ρ pv tag rem wr rcr Q X _ _ (hd_iff Δr J ρ rem wr rcr Q X)
  | .oset x i y k, retTy, jps, ctx, sm, hwf => by
    dsimp only [perceusCodeWf] at hwf
    cases h2 : ctx.consumeArg y with
    | error _ => rw [h2, Bool.and_false] at hwf; cases hwf
    | ok ctx1 =>
      rw [h2] at hwf; dsimp only at hwf; simp only [Bool.and_eq_true] at hwf
      obtain ⟨hwfK_ho, hk_iff⟩ := fo_to_ho_code m env ct k hwf.2
      refine ⟨by dsimp only [perceusHoCodeWf]; rw [h2]; dsimp only
                 simp only [Bool.and_eq_true]; exact ⟨hwf.1, hwfK_ho⟩,
        fun Δr J ρ rem wr rcr Q X => ?_⟩
      dsimp only [PRWp, PRWpHo]; rw [h2]
      cases ρ x with
      | none => exact Iff.rfl
      | some xv =>
        cases ρ.evalArg y with
        | none => exact Iff.rfl
        | some yv =>
          dsimp only
          cases xv.setObj i yv with
          | none => exact Iff.rfl
          | some _ => exact hk_iff _ _ _ _ _ _ _ _
  | .uset x i y k, retTy, jps, ctx, sm, hwf => by
    dsimp only [perceusCodeWf] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨hwfK_ho, hk_iff⟩ := fo_to_ho_code m env ct k hwf.2
    refine ⟨by dsimp only [perceusHoCodeWf]; simp only [Bool.and_eq_true]; exact ⟨hwf.1, hwfK_ho⟩,
      fun Δr J ρ rem wr rcr Q X => ?_⟩
    dsimp only [PRWp, PRWpHo]
    cases ρ x with
    | none => exact Iff.rfl
    | some xv =>
      cases ρ y with
      | none => exact Iff.rfl
      | some yv =>
        dsimp only
        cases xv.setUsize i yv with
        | none => exact Iff.rfl
        | some _ => exact hk_iff _ _ _ _ _ _ _ _
  | .sset x n off y ty k, retTy, jps, ctx, sm, hwf => by
    dsimp only [perceusCodeWf] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨hwfK_ho, hk_iff⟩ := fo_to_ho_code m env ct k hwf.2
    refine ⟨by dsimp only [perceusHoCodeWf]; simp only [Bool.and_eq_true]; exact ⟨hwf.1, hwfK_ho⟩,
      fun Δr J ρ rem wr rcr Q X => ?_⟩
    dsimp only [PRWp, PRWpHo]
    cases ρ x with
    | none => exact Iff.rfl
    | some xv =>
      cases ρ y with
      | none => exact Iff.rfl
      | some yv =>
        dsimp only
        cases xv.setScalar n off ty yv with
        | none => exact Iff.rfl
        | some _ => exact hk_iff _ _ _ _ _ _ _ _
  | .setTag x cidx k, retTy, jps, ctx, sm, hwf => by
    dsimp only [perceusCodeWf] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨hwfK_ho, hk_iff⟩ := fo_to_ho_code m env ct k hwf.2
    refine ⟨by dsimp only [perceusHoCodeWf]; simp only [Bool.and_eq_true]; exact ⟨hwf.1, hwfK_ho⟩,
      fun Δr J ρ rem wr rcr Q X => ?_⟩
    dsimp only [PRWp, PRWpHo]
    cases (ρ x).bind (·.setTag cidx) with
    | none => exact Iff.rfl
    | some _ => exact hk_iff _ _ _ _ _ _ _ _
  | .inc x n chk k, retTy, jps, ctx, sm, hwf => by
    dsimp only [perceusCodeWf] at hwf
    cases hgx : ctx.get? x with
    | none => rw [hgx, Bool.and_false] at hwf; cases hwf
    | some v =>
      rw [hgx] at hwf; dsimp only at hwf; simp only [Bool.and_eq_true] at hwf
      by_cases hsk : (v.noRc || v.persistent || n == 0) = true
      · rw [ite_eq_left hsk] at hwf
        obtain ⟨hwfK_ho, hk_iff⟩ := fo_to_ho_code m env ct k hwf.2.2
        refine ⟨by dsimp only [perceusHoCodeWf]; rw [hgx]; dsimp only
                   rw [ite_eq_left hsk]; simp only [Bool.and_eq_true]
                   exact ⟨hwf.1, hwf.2.1, hwfK_ho⟩,
          fun Δr J ρ rem wr rcr Q X => ?_⟩
        dsimp only [PRWp, PRWpHo]; rw [hgx]; dsimp only
        rw [ite_eq_left hsk, ite_eq_left hsk]; exact hk_iff _ _ _ _ _ _ _ _
      · rw [ite_eq_right hsk] at hwf; simp only [Bool.and_eq_true] at hwf
        obtain ⟨hwfK_ho, hk_iff⟩ := fo_to_ho_code m env ct k hwf.2.2.2
        refine ⟨by dsimp only [perceusHoCodeWf]; rw [hgx]; dsimp only
                   rw [ite_eq_right hsk]; simp only [Bool.and_eq_true]
                   exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwfK_ho⟩,
          fun Δr J ρ rem wr rcr Q X => ?_⟩
        dsimp only [PRWp, PRWpHo]; rw [hgx]; dsimp only
        rw [ite_eq_right hsk, ite_eq_right hsk]
        exact and_congr_right fun _ => hk_iff _ _ _ _ _ _ _ _
  | .dec x n chk k, retTy, jps, ctx, sm, hwf => by
    dsimp only [perceusCodeWf] at hwf
    cases hgx : ctx.get? x with
    | none => rw [hgx] at hwf; cases hwf
    | some v =>
      cases h1 : ctx.consumeVar x n with
      | error _ => rw [hgx] at hwf; dsimp only at hwf; rw [h1, Bool.and_false] at hwf; cases hwf
      | ok ctx1 =>
        rw [hgx] at hwf; dsimp only at hwf; rw [h1] at hwf; dsimp only at hwf
        simp only [Bool.and_eq_true] at hwf
        obtain ⟨hwfK_ho, hk_iff⟩ := fo_to_ho_code m env ct k hwf.2
        refine ⟨by dsimp only [perceusHoCodeWf]; rw [hgx]; dsimp only; rw [h1]; dsimp only
                   simp only [Bool.and_eq_true]; exact ⟨hwf.1, hwfK_ho⟩,
          fun Δr J ρ rem wr rcr Q X => ?_⟩
        dsimp only [PRWp, PRWpHo]; rw [h1]; dsimp only
        exact and_congr_right fun _ => hk_iff _ _ _ _ _ _ _ _
  | .del x k, retTy, jps, ctx, sm, hwf => by
    dsimp only [perceusCodeWf] at hwf
    cases h1 : ctx.consumeVar x with
    | error _ => rw [h1] at hwf; cases hwf
    | ok ctx1 =>
      rw [h1] at hwf; dsimp only at hwf
      obtain ⟨hwfK_ho, hk_iff⟩ := fo_to_ho_code m env ct k hwf
      refine ⟨by dsimp only [perceusHoCodeWf]; rw [h1]; exact hwfK_ho,
        fun Δr J ρ rem wr rcr Q X => ?_⟩
      dsimp only [PRWp, PRWpHo]; rw [h1]; dsimp only
      exact hk_iff _ _ _ _ _ _ _ _
private theorem fo_to_ho_alts (m : LcModule) (env : RcModEnv) (ct : CloTab) :
    ∀ (alts : List (LcPat × LcCode)) {retTy : LcTy} {jps : List RcJpInfo} {ctx : RcCtx}
      {sm : List (Nat × Nat × List Bool)} {x : Nat} {scruTy : LcTy} {tgt? : Option Nat},
      perceusAltsWf env retTy jps ctx sm x scruTy tgt? alts = true →
      perceusHoAltsWf env ct retTy jps ctx sm x scruTy tgt? alts = true ∧
      (∀ Δr J ρ rem wr rcr Q X, PRWpDfltAlts m env retTy Δr jps ctx J ρ rem wr rcr Q X alts ↔
          PRWpHoDfltAlts m env ct retTy Δr jps ctx J ρ rem wr rcr Q X alts) ∧
      (∀ Δr J ρ pv tag rem wr rcr Q X d1 d2, (d1 ↔ d2) →
        (PRWpCtorAlts m env retTy Δr jps ctx x tgt? pv J ρ tag rem wr rcr Q X alts d1 ↔
          PRWpHoCtorAlts m env ct retTy Δr jps ctx x tgt? pv J ρ tag rem wr rcr Q X alts d2))
  | [], _, _, _, _, _, _, _, _ =>
    ⟨rfl, fun _ _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ hd => hd⟩
  | (pat, b) :: rest, retTy, jps, ctx, sm, x, scruTy, tgt?, hwf1 => by
    dsimp only [perceusAltsWf] at hwf1; simp only [Bool.and_eq_true] at hwf1
    obtain ⟨hwfB_ho, hb_iff⟩ := fo_to_ho_code m env ct b hwf1.1.2
    obtain ⟨hwfR_ho, hd_iff, hc_iff⟩ := fo_to_ho_alts m env ct rest hwf1.2
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [perceusHoAltsWf]; simp only [Bool.and_eq_true]
      exact ⟨⟨hwf1.1.1, hwfB_ho⟩, hwfR_ho⟩
    · intro Δr J ρ rem wr rcr Q X
      cases pat with
      | dflt =>
        dsimp only [PRWpDfltAlts, PRWpHoDfltAlts]
        cases tgt? <;> exact hb_iff Δr J ρ rem wr rcr Q X
      | ctor _ _ =>
        dsimp only [PRWpDfltAlts, PRWpHoDfltAlts]
        exact hd_iff Δr J ρ rem wr rcr Q X
    · intro Δr J ρ pv tag rem wr rcr Q X d1 d2 hd12
      cases pat with
      | dflt =>
        dsimp only [PRWpCtorAlts, PRWpHoCtorAlts]
        exact hc_iff Δr J ρ pv tag rem wr rcr Q X d1 d2 hd12
      | ctor ci cname =>
        dsimp only [PRWpCtorAlts, PRWpHoCtorAlts]
        by_cases hci : ci = tag
        · rw [ite_eq_left hci, ite_eq_left hci]
          cases tgt? <;> cases ci <;>
            (dsimp only at hb_iff ⊢
             exact and_congr_right fun _ => hb_iff Δr J ρ rem wr rcr Q X)
        · rw [ite_eq_right hci, ite_eq_right hci]
          exact hc_iff Δr J ρ pv tag rem wr rcr Q X d1 d2 hd12
end
private theorem PApply_PRApply_combine {m : LcModule} {ct : CloTab} {Δp : PEnv} {Δr : PResEnv} :
    ∀ (fn : PVal) (args : List PVal) {rem wr rcr : Nat}
      {Kp : PPost} {Xp : PXPost} {Kr : PResPost} {Xr : PResXPost}
      {Kc : PResPost} {Xc : PResXPost},
      (∀ r rem' wr' rcr', Kp r → Kr r rem' wr' rcr' → Kc r rem' wr' rcr') →
      (∀ c rem' wr' rcr', Xp c → Xr c rem' wr' rcr' → Xc c rem' wr' rcr') →
      PApply Δp fn args Kp Xp → PRApply m ct Δr fn args rem wr rcr Kr Xr →
      PRApply m ct (combinedPRes Δp Δr) fn args rem wr rcr Kc Xc := by
  intro fn args
  cases fn with
  | clo f arity fixed =>
    intro rem wr rcr Kp Xp Kr Xr Kc Xc hK hX hp hr
    unfold PApply at hp; unfold PRApply at hr ⊢
    dsimp only at hp hr ⊢
    by_cases hemp : args.isEmpty = true
    · simp only [hemp, ↓reduceIte] at hp hr ⊢; exact hK _ _ _ _ hp hr
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hp hr ⊢
      by_cases h0 : arity - fixed.length = 0
      · rw [dite_eq_left h0] at hr; exact False.elim hr
      · simp only [h0, ↓reduceDIte] at hp hr ⊢
        by_cases hlt : args.length < arity - fixed.length
        · simp only [hlt, ↓reduceDIte] at hp hr ⊢
          exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hK _ _ _ _ hp hr.2.2.2.2.2⟩
        · simp only [hlt, ↓reduceDIte] at hp hr ⊢
          by_cases heq : args.length = arity - fixed.length
          · simp only [heq, ↓reduceDIte] at hp hr ⊢
            rcases hp with ⟨Pp, Ep, hΔp, hPp, hEp⟩
            rcases hr with ⟨d, hd, hnm, hlen, hns, hlu, hmax, hrcr, hcompat, Pr, Er, hΔr, hPr, hEr⟩
            refine ⟨d, hd, hnm, hlen, hns, hlu, hmax, hrcr, hcompat,
              (fun r rem' wr' rcr' => Pp r ∧ Pr r rem' wr' rcr'),
              (fun c rem' wr' rcr' => Ep c ∧ Er c rem' wr' rcr'),
              ⟨Pp, Ep, Pr, Er, hΔp, hΔr, fun _ _ _ _ => And.intro, fun _ _ _ _ => And.intro⟩,
              fun r rem' wr' rcr' ⟨hp', hr'⟩ => hK _ _ _ _ (hPp r hp') (hPr r rem' wr' rcr' hr'),
              fun c rem' wr' rcr' ⟨hx1, hx2⟩ => hX _ _ _ _ (hEp c hx1) (hEr c rem' wr' rcr' hx2)⟩
          · simp only [heq, ↓reduceDIte] at hp hr ⊢
            rcases hp with ⟨Pp, Ep, hΔp, hPp, hEp⟩
            rcases hr with ⟨d, hd, hnm, hlen, hns, hlu, hmax, hrcr, hcompat, Pr, Er, hΔr, hPr, hEr⟩
            refine ⟨d, hd, hnm, hlen, hns, hlu, hmax, hrcr, hcompat,
              (fun r rem' wr' rcr' => Pp r ∧ Pr r rem' wr' rcr'),
              (fun c rem' wr' rcr' => Ep c ∧ Er c rem' wr' rcr'),
              ⟨Pp, Ep, Pr, Er, hΔp, hΔr, fun _ _ _ _ => And.intro, fun _ _ _ _ => And.intro⟩,
              fun r rem' wr' rcr' ⟨hp', hr'⟩ =>
                PApply_PRApply_combine r (args.drop (arity - fixed.length)) hK hX
                  (hPp r hp') (hPr r rem' wr' rcr' hr'),
              fun c rem' wr' rcr' ⟨hx1, hx2⟩ => hX _ _ _ _ (hEp c hx1) (hEr c rem' wr' rcr' hx2)⟩
  | _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hr
    unfold PRApply at hr; exact False.elim hr
termination_by _ args => args.length
decreasing_by
  simp only [List.length_drop]
  omega
private theorem combine_val_wp_ho {m : LcModule} {Δp : PEnv} {Δr : PResEnv}
    (hmwf : ∀ d ∈ m.decls, !isPrimName d.name = true ∧ (d.params.map LcParam.id).Nodup)
    {ρ : PValEnv} {ty : LcTy} {v : LcVal} {rem wr rcr : Nat}
    {Kp : PPost} {Xp : PXPost} {Kr : PResPost} {Xr : PResXPost} {Kc : PResPost} {Xc : PResXPost}
    (hK : ∀ r rem' wr' rcr', Kp r → Kr r rem' wr' rcr' → Kc r rem' wr' rcr')
    (hX : ∀ c rem' wr' rcr', Xp c → Xr c rem' wr' rcr' → Xc c rem' wr' rcr')
    (hp : PVal.wp (modArityOf m) Δp ρ ty v Kp Xp)
    (hr : PRValWpHo m (mkRcModEnv m) (modCloTab m) Δr ρ ty v rem wr rcr Kr Xr) :
    PRValWpHo m (mkRcModEnv m) (modCloTab m) (combinedPRes Δp Δr) ρ ty v rem wr rcr Kc Xc := by
  cases v with
  | pap f as =>
    dsimp only [PVal.wp] at hp; dsimp only [PRValWpHo] at hr ⊢
    cases hlu : (modCloTab m).lookup f with
    | none => rw [hlu] at hr; exact False.elim hr
    | some fa =>
      rcases fa with ⟨fid, arity⟩
      cases has : ρ.evalArgs as with
      | none => rw [hlu, has] at hr; exact False.elim hr
      | some vs =>
        rw [hlu, has] at hr; dsimp only at hr ⊢
        rw [modCloTab_lookup_arity hlu, has] at hp
        dsimp only at hp; rw [ite_eq_left hr.1] at hp
        exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hK _ _ _ _ hp hr.2.2.2.2⟩
  | ap f as =>
    dsimp only [PVal.wp] at hp; dsimp only [PRValWpHo] at hr ⊢
    cases hf : ρ f with
    | none => rw [hf] at hr; exact False.elim hr
    | some fn =>
      cases has : ρ.evalArgs as with
      | none => rw [hf, has] at hr; exact False.elim hr
      | some vs =>
        rw [hf, has] at hp hr; dsimp only at hp hr ⊢
        exact PApply_PRApply_combine fn vs hK hX hp hr
  | _ =>
    dsimp only [PRValWpHo] at hr ⊢
    exact combine_val_wp hmwf hK hX hp hr
mutual
private theorem PWp_PRWpHo_combine_go {m : LcModule} {Δp : PEnv} {Δr : PResEnv}
    (hmwf : ∀ d ∈ m.decls, !isPrimName d.name = true ∧ (d.params.map LcParam.id).Nodup) :
    ∀ (c : LcCode) {retTy : LcTy} {jps : List RcJpInfo} {ctx : RcCtx}
      {sm : List (Nat × Nat × List Bool)} {jumps : List (Nat × RcCtx)}
      {Jw : PJEnv} {Jp Jc : PResJEnv} {ρ : PValEnv} {rem wr rcr : Nat}
      {Qp : PPost} {Xp : PXPost} {Qr : PResPost} {Xr : PResXPost},
      checkCode (mkRcModEnv m) retTy jps ctx c = .ok jumps →
      perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps ctx sm c = true →
      (∀ info ∈ jps, ∀ vs rem' wr' rcr',
        Jw info.id vs → Jp info.id vs rem' wr' rcr' → Jc info.id vs rem' wr' rcr') →
      PWp (modArityOf m) Δp Jw ρ Qp Xp c →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps ctx Jp ρ rem wr rcr Qr Xr c →
      PRWpHo m (mkRcModEnv m) (modCloTab m) retTy (combinedPRes Δp Δr) jps ctx Jc ρ rem wr rcr
        (fun r rem' wr' rcr' => Qp r ∧ Qr r rem' wr' rcr')
        (fun code rem' wr' rcr' => Xp code ∧ Xr code rem' wr' rcr') c
  | .let_ x ty v k, _, _, ctx, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hcc, hwf, hJ, hp, hr => by
    dsimp only [checkCode] at hcc
    cases hcv : checkVal (mkRcModEnv m) ctx x ty v with
    | error _ => rw [hcv] at hcc; cases hcc
    | ok ctx' =>
      rw [hcv] at hcc; dsimp only [Bind.bind, Except.bind] at hcc
      dsimp only [perceusHoCodeWf] at hwf; rw [hcv] at hwf; dsimp only at hwf
      simp only [Bool.and_eq_true] at hwf
      dsimp only [PWp] at hp; dsimp only [PRWpHo] at hr ⊢
      rw [hcv] at hr ⊢; dsimp only at hr ⊢
      exact combine_val_wp_ho hmwf
        (fun r rem' wr' rcr' hpk hrk => PWp_PRWpHo_combine_go hmwf k hcc hwf.2 hJ hpk hrk)
        (fun _ _ _ _ => And.intro) hp hr
  | .jp j ps body k, retTy, jps, ctx, _, _, Jw, Jp, Jc, ρ, _, _, _, Qp, Xp, Qr, Xr,
      hcc, hwf, hJ, hp, hr => by
    obtain ⟨⟨jK, hccK⟩, ⟨jB, hccB⟩⟩ := jpBaseCtx_branches hcc
    have hwf' := hwf
    dsimp only [perceusHoCodeWf] at hwf'
    simp only [Bool.and_eq_true] at hwf'
    obtain ⟨⟨⟨⟨⟨⟨hjps_no, _⟩, _⟩, _⟩, _⟩, hwfK⟩, hwfB⟩ := hwf'
    dsimp only [PWp] at hp; dsimp only [PRWpHo] at hr ⊢
    intro Jc_new hJc_body
    let baseCtx := jpBaseCtx (mkRcModEnv m) retTy jps ctx j ps k
    let Jj_w : List PVal → Prop := fun as =>
      as.length = ps.length ∧ PWp (modArityOf m) Δp Jw (ρ.bindAll ps as) Qp Xp body
    let Jj_p : List PVal → Nat → Nat → Nat → Prop := fun as rem' wr' rcr' =>
      Jj_w as → Jc_new as rem' wr' rcr'
    have hJw_body : ∀ as, as.length = ps.length →
        PWp (modArityOf m) Δp (Jw.set j Jj_w) (ρ.bindAll ps as) Qp Xp body → Jj_w as := by
      intro as hlen hb
      refine ⟨hlen, PWp_jp_congr_of_check body hccB ?_ hb⟩
      intro info hinfo vs
      simp [PJEnv.set, ne_of_all_bne hjps_no hinfo]
    have hJp_body : ∀ as rem' wr' rcr', as.length = ps.length →
        PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps (baseCtx.bindParams ps) (Jp.set j Jj_p)
          (ρ.bindAll ps as) rem' wr' rcr' Qr Xr body → Jj_p as rem' wr' rcr' := by
      intro as rem' wr' rcr' hlen hrb hwb
      refine hJc_body as rem' wr' rcr' hlen (PWp_PRWpHo_combine_go hmwf body hccB hwfB ?_ hwb.2 hrb)
      intro info hinfo vs rem1 wr1 rcr1 hw_i hp_i
      simp only [PResJEnv.set, ne_of_all_bne hjps_no hinfo, ↓reduceIte] at hp_i ⊢
      exact hJ info hinfo vs rem1 wr1 rcr1 hw_i hp_i
    refine PWp_PRWpHo_combine_go hmwf k hccK hwfK ?_ (hp Jj_w hJw_body) (hr Jj_p hJp_body)
    intro info hinfo vs rem1 wr1 rcr1 hw_i hp_i
    rcases List.mem_cons.mp hinfo with rfl | hmem
    · simp only [PJEnv.set, PResJEnv.set, ↓reduceIte] at hw_i hp_i ⊢; exact hp_i hw_i
    · simp only [PJEnv.set, PResJEnv.set, ne_of_all_bne hjps_no hmem, ↓reduceIte] at hw_i hp_i ⊢
      exact hJ info hmem vs rem1 wr1 rcr1 hw_i hp_i
  | .jmp j as, _, jps, _, _, _, _, _, _, ρ, rem, wr, rcr, _, _, _, _,
      hcc, _, hJ, hp, hr => by
    dsimp only [checkCode] at hcc
    cases hfj : jps.find? (·.id == j) with
    | none => rw [hfj] at hcc; cases hcc
    | some info =>
      have hmem := List.mem_of_find?_eq_some hfj
      have hid : info.id = j :=
        beq_iff_eq.mp (List.find?_some (p := fun x : RcJpInfo => x.id == j) hfj)
      dsimp only [PWp] at hp; dsimp only [PRWpHo] at hr ⊢
      cases hev : ρ.evalArgs as with
      | none => rw [hev] at hr; exact False.elim hr
      | some vs =>
        rw [hev] at hp hr; dsimp only at hp hr ⊢
        rw [← hid] at hp hr ⊢
        exact hJ info hmem vs rem wr rcr hp hr
  | .cases x alts, retTy, jps, ctx, sm, jumps, Jw, Jp, Jc, ρ, rem, wr, rcr, Qp, Xp, Qr, Xr,
      hcc, hwf, hJ, hp, hr => by
    have hca := checkCode_cases_unwrap hcc
    dsimp only [perceusHoCodeWf] at hwf
    dsimp only [PWp] at hp; dsimp only [PRWpHo] at hr ⊢
    cases hgx : ctx.get? x with
    | none => rw [hgx] at hwf; cases hwf
    | some vx =>
      rw [hgx] at hwf hr; dsimp only at hwf hr ⊢
      cases hpx : ρ x with
      | none => rw [hpx] at hr; exact False.elim hr
      | some pv =>
        rw [hpx] at hp hr; dsimp only [Option.bind] at hp hr ⊢
        cases htg : pv.tag? with
        | none => rw [htg] at hr; exact False.elim hr
        | some tag =>
          rw [htg] at hp hr; dsimp only at hp hr ⊢
          refine ⟨hr.1, ?_⟩
          have halts := PWp_PRWpHo_combine_alts (m := m) (Δp := Δp) (Δr := Δr) hmwf alts
            (retTy := retTy) (jps := jps) (ctx := ctx) (sm := sm) (x := x) (vxTy := vx.ty)
            (tgt? := (ctx.sharedPreds.find? (·.1 == x)).map Prod.snd)
            (Jw := Jw) (Jp := Jp) (Jc := Jc) (ρ := ρ) (pv := pv) (tag := tag)
            (rem := rem) (wr := wr) (rcr := rcr) (Qp := Qp) (Xp := Xp) (Qr := Qr) (Xr := Xr)
            ⟨jumps, hca⟩ hwf hJ
          exact halts.2 _ _ _ halts.1 hp hr.2
  | .ret a, _, _, _, _, _, _, _, _, ρ, _, _, _, _, _, _, _, _, _, _, hp, hr => by
    dsimp only [PWp] at hp; dsimp only [PRWpHo] at hr ⊢
    cases ha : ρ.evalArg a with
    | none => rw [ha] at hr; exact False.elim hr
    | some _ => rw [ha] at hp hr; exact ⟨hp, hr⟩
  | .unreach, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp, hr => ⟨hp, hr⟩
  | .oset x i y k, _, _, ctx, _, _, _, _, _, ρ, _, _, _, _, _, _, _,
      hcc, hwf, hJ, hp, hr => by
    dsimp only [checkCode] at hcc
    cases h1 : ctx.checkExcl x "oset" with
    | error _ => rw [h1] at hcc; cases hcc
    | ok _ =>
      rw [h1] at hcc; dsimp only [Bind.bind, Except.bind] at hcc
      cases h2 : ctx.consumeArg y with
      | error _ => rw [h2] at hcc; cases hcc
      | ok _ =>
        rw [h2] at hcc; dsimp only [Bind.bind, Except.bind] at hcc
        dsimp only [perceusHoCodeWf] at hwf; rw [h2] at hwf; dsimp only at hwf
        simp only [Bool.and_eq_true] at hwf
        dsimp only [PWp] at hp; dsimp only [PRWpHo] at hr ⊢; rw [h2] at hr ⊢
        cases hx : ρ x with
        | none => rw [hx] at hr; exact False.elim hr
        | some xv =>
          cases hy : ρ.evalArg y with
          | none => rw [hx, hy] at hr; exact False.elim hr
          | some yv =>
            rw [hx, hy] at hp hr; dsimp only at hp hr ⊢
            cases hs : xv.setObj i yv with
            | none => rw [hs] at hr; exact False.elim hr
            | some _ =>
              rw [hs] at hp hr; dsimp only at hp hr ⊢
              exact PWp_PRWpHo_combine_go hmwf k hcc hwf.2 hJ hp hr
  | .uset x i y k, _, _, _, _, _, _, _, _, ρ, _, _, _, _, _, _, _,
      hcc, hwf, hJ, hp, hr => by
    have hccK := (checkCode_uset_unwrap hcc).2.2
    dsimp only [perceusHoCodeWf] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [PWp] at hp; dsimp only [PRWpHo] at hr ⊢
    cases hx : ρ x with
    | none => rw [hx] at hr; exact False.elim hr
    | some xv =>
      cases hy : ρ y with
      | none => rw [hx, hy] at hr; exact False.elim hr
      | some yv =>
        rw [hx, hy] at hp hr; dsimp only at hp hr ⊢
        cases hs : xv.setUsize i yv with
        | none => rw [hs] at hr; exact False.elim hr
        | some _ =>
          rw [hs] at hp hr; dsimp only at hp hr ⊢
          exact PWp_PRWpHo_combine_go hmwf k hccK hwf.2 hJ hp hr
  | .sset x n off y ty k, _, _, _, _, _, _, _, _, ρ, _, _, _, _, _, _, _,
      hcc, hwf, hJ, hp, hr => by
    have hccK := (checkCode_sset_unwrap hcc).2.2
    dsimp only [perceusHoCodeWf] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [PWp] at hp; dsimp only [PRWpHo] at hr ⊢
    cases hx : ρ x with
    | none => rw [hx] at hr; exact False.elim hr
    | some xv =>
      cases hy : ρ y with
      | none => rw [hx, hy] at hr; exact False.elim hr
      | some yv =>
        rw [hx, hy] at hp hr; dsimp only at hp hr ⊢
        cases hs : xv.setScalar n off ty yv with
        | none => rw [hs] at hr; exact False.elim hr
        | some _ =>
          rw [hs] at hp hr; dsimp only at hp hr ⊢
          exact PWp_PRWpHo_combine_go hmwf k hccK hwf.2 hJ hp hr
  | .setTag x cidx k, _, _, _, _, _, _, _, _, ρ, _, _, _, _, _, _, _,
      hcc, hwf, hJ, hp, hr => by
    have hccK := (checkCode_setTag_unwrap hcc).2
    dsimp only [perceusHoCodeWf] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [PWp] at hp; dsimp only [PRWpHo] at hr ⊢
    cases hs : (ρ x).bind (·.setTag cidx) with
    | none => rw [hs] at hr; exact False.elim hr
    | some _ =>
      rw [hs] at hp hr; dsimp only at hp hr ⊢
      exact PWp_PRWpHo_combine_go hmwf k hccK hwf.2 hJ hp hr
  | .inc x n _ k, _, _, ctx, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hcc, hwf, hJ, hp, hr => by
    obtain ⟨v, hgx, _, hccK⟩ := checkCode_inc_ctx hcc
    dsimp only [PWp] at hp; dsimp only [PRWpHo] at hr ⊢
    dsimp only [perceusHoCodeWf] at hwf
    rw [hgx] at hwf hr ⊢; dsimp only at hwf hr ⊢
    simp only [Bool.and_eq_true] at hwf
    by_cases hskip : (v.noRc || v.persistent || n == 0) = true
    · rw [ite_eq_left hskip] at hccK hwf hr ⊢
      exact PWp_PRWpHo_combine_go hmwf k hccK hwf.2.2 hJ hp hr
    · rw [ite_eq_right hskip] at hccK hwf hr ⊢
      simp only [Bool.and_eq_true] at hwf
      exact ⟨hr.1, PWp_PRWpHo_combine_go hmwf k hccK hwf.2.2.2 hJ hp hr.2⟩
  | .dec x n _ k, _, _, ctx, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hcc, hwf, hJ, hp, hr => by
    dsimp only [checkCode] at hcc
    cases h1 : ctx.consumeVar x n with
    | error _ => rw [h1] at hcc; cases hcc
    | ok _ =>
      rw [h1] at hcc; dsimp only [Bind.bind, Except.bind] at hcc
      dsimp only [perceusHoCodeWf] at hwf
      cases hgx : ctx.get? x with
      | none => rw [hgx] at hwf; cases hwf
      | some _ =>
        rw [hgx] at hwf; dsimp only at hwf; rw [h1] at hwf; dsimp only at hwf
        simp only [Bool.and_eq_true] at hwf
        dsimp only [PWp] at hp; dsimp only [PRWpHo] at hr ⊢; rw [h1] at hr ⊢; dsimp only at hr ⊢
        exact ⟨hr.1, PWp_PRWpHo_combine_go hmwf k hcc hwf.2 hJ hp hr.2⟩
  | .del x k, _, _, ctx, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hcc, hwf, hJ, hp, hr => by
    dsimp only [checkCode] at hcc
    cases h1 : ctx.checkExcl x "del" with
    | error _ => rw [h1] at hcc; cases hcc
    | ok _ =>
      rw [h1] at hcc; dsimp only [Bind.bind, Except.bind] at hcc
      cases h2 : ctx.consumeVar x with
      | error _ => rw [h2] at hcc; cases hcc
      | ok _ =>
        rw [h2] at hcc; dsimp only [Bind.bind, Except.bind] at hcc
        dsimp only [perceusHoCodeWf] at hwf; rw [h2] at hwf; dsimp only at hwf
        dsimp only [PWp] at hp; dsimp only [PRWpHo] at hr ⊢; rw [h2] at hr ⊢; dsimp only at hr ⊢
        exact PWp_PRWpHo_combine_go hmwf k hcc hwf hJ hp hr
private theorem PWp_PRWpHo_combine_alts {m : LcModule} {Δp : PEnv} {Δr : PResEnv}
    (hmwf : ∀ d ∈ m.decls, !isPrimName d.name = true ∧ (d.params.map LcParam.id).Nodup) :
    ∀ (alts : List (LcPat × LcCode)) {retTy : LcTy} {jps : List RcJpInfo} {ctx : RcCtx}
      {sm : List (Nat × Nat × List Bool)} {x : Nat} {vxTy : LcTy} {tgt? : Option Nat}
      {Jw : PJEnv} {Jp Jc : PResJEnv} {ρ : PValEnv} {pv : PVal} {tag rem wr rcr : Nat}
      {Qp : PPost} {Xp : PXPost} {Qr : PResPost} {Xr : PResXPost},
      (∃ j, checkAlts (mkRcModEnv m) retTy jps ctx x tgt? alts = .ok j) →
      perceusHoAltsWf (mkRcModEnv m) (modCloTab m) retTy jps ctx sm x vxTy tgt? alts = true →
      (∀ info ∈ jps, ∀ vs rem' wr' rcr',
        Jw info.id vs → Jp info.id vs rem' wr' rcr' → Jc info.id vs rem' wr' rcr') →
      (PWpDfltAlts (modArityOf m) Δp Jw ρ Qp Xp alts →
        PRWpHoDfltAlts m (mkRcModEnv m) (modCloTab m) retTy Δr jps ctx Jp ρ rem wr rcr Qr Xr alts →
        PRWpHoDfltAlts m (mkRcModEnv m) (modCloTab m) retTy (combinedPRes Δp Δr) jps ctx Jc ρ
          rem wr rcr (fun r rem' wr' rcr' => Qp r ∧ Qr r rem' wr' rcr')
          (fun code rem' wr' rcr' => Xp code ∧ Xr code rem' wr' rcr') alts) ∧
      (∀ dc dp dr : Prop, (dp → dr → dc) →
        PWpCtorAlts (modArityOf m) Δp Jw ρ Qp Xp tag alts dp →
        PRWpHoCtorAlts m (mkRcModEnv m) (modCloTab m) retTy Δr jps ctx x tgt? pv Jp ρ tag
          rem wr rcr Qr Xr alts dr →
        PRWpHoCtorAlts m (mkRcModEnv m) (modCloTab m) retTy (combinedPRes Δp Δr) jps ctx x
          tgt? pv Jc ρ tag rem wr rcr (fun r rem' wr' rcr' => Qp r ∧ Qr r rem' wr' rcr')
          (fun code rem' wr' rcr' => Xp code ∧ Xr code rem' wr' rcr') alts dc)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨fun _ hr1 => hr1, fun _ _ _ hdc hcp hcr => hdc hcp hcr⟩
  | (pat, b) :: rest, retTy, jps, ctx, sm, x, vxTy, tgt?, Jw, Jp, Jc, ρ, pv, tag,
      rem, wr, rcr, Qp, Xp, Qr, Xr, ⟨j0, hj0⟩, hwf1, hJ => by
    obtain ⟨⟨_, hccb⟩, hcar⟩ := checkAlts_step_cons hj0
    dsimp only [perceusHoAltsWf] at hwf1; simp only [Bool.and_eq_true] at hwf1
    have ih := PWp_PRWpHo_combine_alts (m := m) (Δp := Δp) (Δr := Δr) hmwf rest
      (retTy := retTy) (jps := jps) (ctx := ctx) (sm := sm) (x := x) (vxTy := vxTy) (tgt? := tgt?)
      (Jw := Jw) (Jp := Jp) (Jc := Jc) (ρ := ρ) (pv := pv) (tag := tag)
      (rem := rem) (wr := wr) (rcr := rcr) (Qp := Qp) (Xp := Xp) (Qr := Qr) (Xr := Xr)
      hcar hwf1.2 hJ
    refine ⟨fun hp1 hr1 => ?_, fun dc dp dr hdc hcp hcr => ?_⟩
    · cases pat with
      | dflt =>
        have hwfB : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps ctx sm b = true := by
          cases tgt? <;> exact hwf1.1.2
        dsimp only [PWpDfltAlts] at hp1; dsimp only [PRWpHoDfltAlts] at hr1 ⊢
        exact PWp_PRWpHo_combine_go hmwf b hccb hwfB hJ hp1 hr1
      | ctor _ _ =>
        dsimp only [PWpDfltAlts] at hp1; dsimp only [PRWpHoDfltAlts] at hr1 ⊢
        exact ih.1 hp1 hr1
    · cases pat with
      | dflt =>
        dsimp only [PWpCtorAlts] at hcp; dsimp only [PRWpHoCtorAlts] at hcr ⊢
        exact ih.2 dc dp dr hdc hcp hcr
      | ctor ci cname =>
        dsimp only [PWpCtorAlts] at hcp; dsimp only [PRWpHoCtorAlts] at hcr ⊢
        by_cases htg_eq : ci = tag
        · rw [ite_eq_left htg_eq] at hcp
          cases tgt? <;> cases ci <;>
            (rw [ite_eq_left htg_eq] at hcr ⊢
             exact ⟨hcr.1, PWp_PRWpHo_combine_go hmwf b hccb hwf1.1.2 hJ hcp hcr.2⟩)
        · rw [ite_eq_right htg_eq] at hcp
          cases tgt? <;> cases ci <;>
            (rw [ite_eq_right htg_eq] at hcr ⊢
             exact ih.2 dc dp dr hdc hcp hcr)
end
public theorem PWp_PRWpHo_combine {m : LcModule} {Δp : PEnv} {Δr : PResEnv}
    (hmwf : ∀ d ∈ m.decls, !isPrimName d.name = true ∧ (d.params.map LcParam.id).Nodup)
    (c : LcCode) {retTy : LcTy} {jps : List RcJpInfo} {ctx : RcCtx}
    {sm : List (Nat × Nat × List Bool)} {jumps : List (Nat × RcCtx)}
    {Jw : PJEnv} {Jp Jc : PResJEnv} {ρ : PValEnv} {rem wr rcr : Nat}
    {Qp : PPost} {Xp : PXPost} {Qr : PResPost} {Xr : PResXPost}
    (hcc : checkCode (mkRcModEnv m) retTy jps ctx c = .ok jumps)
    (hwf : perceusHoCodeWf (mkRcModEnv m) (modCloTab m) retTy jps ctx sm c = true)
    (hJ : ∀ info ∈ jps, ∀ vs rem' wr' rcr',
      Jw info.id vs → Jp info.id vs rem' wr' rcr' → Jc info.id vs rem' wr' rcr')
    (hp : PWp (modArityOf m) Δp Jw ρ Qp Xp c)
    (hr : PRWpHo m (mkRcModEnv m) (modCloTab m) retTy Δr jps ctx Jp ρ rem wr rcr Qr Xr c) :
    PRWpHo m (mkRcModEnv m) (modCloTab m) retTy (combinedPRes Δp Δr) jps ctx Jc ρ rem wr rcr
      (fun r rem' wr' rcr' => Qp r ∧ Qr r rem' wr' rcr')
      (fun code rem' wr' rcr' => Xp code ∧ Xr code rem' wr' rcr') c :=
  PWp_PRWpHo_combine_go hmwf c hcc hwf hJ hp hr
public theorem PWp_PRWp_combine {m : LcModule} {Δp : PEnv} {Δr : PResEnv}
    (hmwf : ∀ d ∈ m.decls, !isPrimName d.name = true ∧ (d.params.map LcParam.id).Nodup)
    (c : LcCode) {retTy : LcTy} {jps : List RcJpInfo} {ctx : RcCtx}
    {sm : List (Nat × Nat × List Bool)} {jumps : List (Nat × RcCtx)}
    {Jw : PJEnv} {Jp Jc : PResJEnv} {ρ : PValEnv} {rem wr rcr : Nat}
    {Qp : PPost} {Xp : PXPost} {Qr : PResPost} {Xr : PResXPost}
    (hcc : checkCode (mkRcModEnv m) retTy jps ctx c = .ok jumps)
    (hwf : perceusCodeWf (mkRcModEnv m) retTy jps ctx sm c = true)
    (hJ : ∀ info ∈ jps, ∀ vs rem' wr' rcr',
      Jw info.id vs → Jp info.id vs rem' wr' rcr' → Jc info.id vs rem' wr' rcr')
    (hp : PWp (modArityOf m) Δp Jw ρ Qp Xp c)
    (hr : PRWp m (mkRcModEnv m) retTy Δr jps ctx Jp ρ rem wr rcr Qr Xr c) :
    PRWp m (mkRcModEnv m) retTy (combinedPRes Δp Δr) jps ctx Jc ρ rem wr rcr
      (fun r rem' wr' rcr' => Qp r ∧ Qr r rem' wr' rcr')
      (fun code rem' wr' rcr' => Xp code ∧ Xr code rem' wr' rcr') c := by
  obtain ⟨hwf_ho, hiff⟩ := fo_to_ho_code m (mkRcModEnv m) (modCloTab m) c hwf
  rw [hiff] at hr ⊢
  exact PWp_PRWpHo_combine hmwf c hcc hwf_ho hJ hp hr
public theorem checkLive_bind_ok {α : Type} {ctx : RcCtx} {y : Nat} {vy : RcVar}
    {f : α} {r : α} (hgety : ctx.get? y = some vy)
    (heq : (do ctx.checkLive y; pure f) = Except.ok r) :
    r = f ∧ vy.isLive = true := by
  unfold RcCtx.checkLive at heq; simp only [hgety] at heq
  cases hlv : vy.isLive
  · simp only [hlv, ↓reduceIte, Bool.false_eq_true, Bind.bind, Except.bind] at heq
    cases heq
  · simp only [hlv, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at heq
    cases heq; exact ⟨rfl, rfl⟩
/-- Compute the updated scalar-initialization shadow mask after binding `x` to `v`. -/
@[expose] public def letNextMask (x : Nat) (v : LcVal)
    (sm : List (Nat × Nat × List Bool)) : List (Nat × Nat × List Bool) :=
  match v with
  | .ctor ci _ => ctorBindMask x ci sm
  | _ => sm.filter (·.1 != x)
public theorem evalArg_nonSc_objRepWith {ct : CloTab} {rt : BitVec 64} {rf : RcFrame}
    {σ : HState} {a : LcArg} {pv : PVal} {w : Word} (hrc : RcInvWith ct rt rf σ)
    (hlive : a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hans : argsNonScalar rf.ctx [a] = true)
    (hp : rf.envP.evalArg a = some pv) (hw : rf.envH.evalArgOwn a = some w) :
    ∃ bv, w = Word.i64 bv ∧ ObjRepWith ct pv bv σ.objs := by
  have hrc_iff := rcInvWith_iff.mp hrc
  rcases hlive with rfl | ⟨z, vz, rfl, hgz, hlz⟩
  · simp [PValEnv.evalArg] at hp; simp [HValEnv.evalArgOwn] at hw
    subst hp; subst hw
    exact ⟨1#64, rfl, rfl⟩
  · obtain ⟨pv0, w0, hP0, hH0, hvr0, _⟩ :=
      (varInvWith_iff.mp (hrc_iff.2.2.2.1 vz (RcCtx.get?_mem hgz).1)) hlz
    rw [(RcCtx.get?_mem hgz).2] at hP0 hH0
    simp only [PValEnv.evalArg, hP0, Option.some.injEq] at hp; subst hp
    simp only [HValEnv.evalArgOwn, hH0, Option.map_some, Option.some.injEq] at hw; subst hw
    simp only [argsNonScalar, List.all_cons, List.all_nil, Bool.and_true, hgz,
      Bool.not_eq_true'] at hans
    have hvr := valRepWith_iff.mp hvr0
    simp only [hans, Bool.false_eq_true, ↓reduceIte] at hvr
    rcases hvr with ⟨bv, rfl, ho, _⟩
    exact ⟨bv, rfl, ho⟩
public theorem obj_in_orig_of_erased_addr {ct : CloTab} {rt : BitVec 64} {rf : RcFrame}
    {σ : HState} (hrc : RcInvWith ct rt rf σ) {pv : PVal} {addr : BitVec 64}
    (horep : ObjRepWith ct pv addr σ.objs) (hev : (addr &&& 1#64) = 0#64)
    (hnot_clo : ∀ f ar fs, pv ≠ .clo f ar fs)
    {o_e : LcnfObj} (ho_e : o_e ∈ (eraseCloState σ).objs) (hoa : o_e.addr = addr) :
    o_e ∈ σ.objs := by
  have hrc_iff := rcInvWith_iff.mp hrc
  obtain ⟨o, ho, hoa0⟩ := objRepWith_even_mem horep hev
  have htag_ne : o.tag ≠ closureTag := by
    cases pv with
    | clo f ar fs => exact absurd rfl (hnot_clo f ar fs)
    | erased => dsimp only [ObjRepWith] at horep; rw [horep] at hev; exact absurd hev (by decide)
    | bits bw bval =>
      dsimp only [ObjRepWith] at horep
      rcases horep with ⟨_, hbv⟩ | ⟨_, o1, ho1, ha1, _, ht1, _⟩
      · rw [hbv] at hev; exfalso; have := congrArg (·.getLsbD 0) hev; simp at this
      · have heq := obj_eq_of_addr_nodup hrc_iff.1.2 ho ho1 (hoa0.trans ha1.symm)
        rw [heq, ht1]; decide
    | nat n =>
      dsimp only [ObjRepWith, natRep] at horep
      by_cases hn : n < 2 ^ 63
      · simp only [hn, ↓reduceIte] at horep
        rw [horep] at hev; exact absurd hev (boxNat_and1_ne_zero n)
      · simp only [hn, ↓reduceIte] at horep
        rcases horep with ⟨_, o1, ho1, ha1, hc1⟩
        have heq := obj_eq_of_addr_nodup hrc_iff.1.2 ho ho1 (hoa0.trans ha1.symm)
        rw [heq, hc1.2.1]; decide
    | ctor cidx fs sc =>
      dsimp only [ObjRepWith] at horep
      rcases horep with ⟨_, _, _, hbv⟩ | ⟨_, o1, ho1, ha1, _, _, htle, _⟩
      · rw [hbv] at hev; exact absurd hev (boxNat_and1_ne_zero cidx)
      · have heq := obj_eq_of_addr_nodup hrc_iff.1.2 ho ho1 (hoa0.trans ha1.symm)
        rw [heq]; unfold closureTag; omega
    | str _ =>
      dsimp only [ObjRepWith] at horep
      rcases horep with ⟨o1, ho1, ha1, _, hc1, _⟩
      have heq := obj_eq_of_addr_nodup hrc_iff.1.2 ho ho1 (hoa0.trans ha1.symm)
      rw [heq, hc1.2.2.2.2.2.1]; decide
    | arr _ =>
      dsimp only [ObjRepWith] at horep
      rcases horep with ⟨o1, ho1, ha1, _, hc1, _⟩
      have heq := obj_eq_of_addr_nodup hrc_iff.1.2 ho ho1 (hoa0.trans ha1.symm)
      rw [heq, hc1.2.2.2.2.2.1]; decide
    | barr _ =>
      dsimp only [ObjRepWith] at horep
      rcases horep with ⟨o1, ho1, ha1, _, hc1, _⟩
      have heq := obj_eq_of_addr_nodup hrc_iff.1.2 ho ho1 (hoa0.trans ha1.symm)
      rw [heq, hc1.2.2.2.2.2.1]; decide
    | int _ => exact False.elim horep
  obtain ⟨o0, ho0, rfl⟩ := List.mem_map.mp ho_e
  rw [eraseCloObj_addr] at hoa
  have heq0 := obj_eq_of_addr_nodup hrc_iff.1.2 ho0 ho (hoa.trans hoa0.symm)
  subst heq0; rw [eraseCloObj_eq_self htag_ne]
  exact ho0
end LeanQbe.T.LeanLCNF.Sem
