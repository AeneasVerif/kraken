module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound2c
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.LeanLCNF.Sem.SpecNormEnv
import LeanQbe.T.LeanLCNF.Sem.NoSplitTactic

/-!
# Tier-H Extended `ByteArray.*` & `String.*` Lowering Soundness (`LowerSound2f`)

Companion to `LowerSound2c.lean` covering all extended container/string primitives in
`HByteArrayPrimExtWp` and `HStringPrimExtWp`:
* `byteArrayPrimExt_sound`: `empty`, `emptyWithCapacity`, `mk`, `data`, `uget`, `set!`, `set`,
  `uset`, `beq`, `decEq`, `decidableLT`, `compare`.
* `stringPrimExt_sound`: `toListImpl`, `data`, `ofList`, `mk`, `push`, `compare`, and all
  `String.*` / `String.Pos.Raw.*` cursor primitives (`lcnf_string_pos_op`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Spec.Rt Runtime.Spec.BigNum Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings Runtime.Proofs.Full Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open LeanQbe.T.Frontend.C0
open Std.ExtHashMap

private theorem hinv_of_preservesMetaExceptBaEmpty {rt : BitVec 64} {σ : HState}
    {st' : RtC0State} {objs' : List LcnfObj}
    (hinv : HInv rt σ) (hpm : st'.PreservesMetaExceptBaEmpty σ.st) :
    HInv rt { st := st', objs := objs', scr := σ.scr, scrLimbs := σ.scrLimbs } := by
  refine ⟨?_, hinv.2⟩
  simpa [RtC0State.Bounded48, hpm.2.2.1] using hinv.1

private theorem evalWordArg_zext64_of_toBits {w : Nat} {word : Word} {bv : BitVec w}
    (h : word.toBits? w = some bv) : word.zext64 = bv.setWidth 64 := by
  rcases word with ⟨t, v⟩
  cases t with
  | bits bw =>
    delta Word.toBits? at h; delta Word.toBits?.match_1 at h
    dsimp only [Word.toBV64?._sparseCasesOn_1] at h
    by_cases hbw : bw = w
    · rw [dite_eq_left hbw] at h; injection h with hbv; subst hbv; subst hbw; rfl
    · rw [dite_eq_right hbw] at h; cases h
  | bool | float _ | pair _ _ =>
    delta Word.toBits? at h; delta Word.toBits?.match_1 at h
    dsimp only [Word.toBV64?._sparseCasesOn_1] at h; cases h

@[expose] public def rtScrFrame (rt : BitVec 64) (σ : HState) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 (rt + 33672#64) σ.scr ⋆
  cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
  array64 σ.scr σ.scrLimbs ⋆ R

public theorem hm_rt_heap {rt : BitVec 64} {σ : HState} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (σ.mem rt ⋆ R) mem) :
    (rtC0Inv rt σ.st ⋆ lcnfHeap σ.objs ⋆ rtScrFrame rt σ R) mem := by
  rw [hstate_mem_unfold] at hm; exact sep_cast hm (by dsimp only [rtScrFrame]; ac_rfl)

public theorem hm_rt_focus {rt : BitVec 64} {σ : HState} {R : Mem 64 → Prop} {mem : Mem 64}
    {idx : Nat} (hidx : idx < σ.objs.length) (hm : (σ.mem rt ⋆ R) mem) :
    (rtC0Inv rt σ.st ⋆ lcnfObjMem (σ.objs[idx]'hidx) ⋆
      (lcnfHeap (σ.objs.take idx) ⋆ lcnfHeap (σ.objs.drop (idx + 1)) ⋆
        rtScrFrame rt σ R)) mem := by
  rw [hstate_mem_unfold, lcnfHeap_focus σ.objs hidx] at hm
  exact sep_cast hm (by dsimp only [rtScrFrame]; ac_rfl)

public theorem hm_rt_erase {rt : BitVec 64} {σ : HState} {R : Mem 64 → Prop} {mem : Mem 64}
    {idx : Nat} (hidx : idx < σ.objs.length) (hm : (σ.mem rt ⋆ R) mem) :
    (rtC0Inv rt σ.st ⋆ lcnfObjMem (σ.objs[idx]'hidx) ⋆
      lcnfHeap (σ.objs.eraseIdx idx) ⋆ rtScrFrame rt σ R) mem := by
  rw [hstate_mem_unfold, lcnfHeap_eraseIdx σ.objs hidx] at hm
  exact sep_cast hm (by dsimp only [rtScrFrame]; ac_rfl)

public theorem hmPost_append {rt : BitVec 64} {σ : HState} {R : Mem 64 → Prop} {st' : RtC0State}
    {resObjs objs' : List LcnfObj} {m' : Mem 64}
    (hmObj : (rtC0Inv rt st' ⋆ lcnfHeap resObjs ⋆ lcnfHeap objs' ⋆ rtScrFrame rt σ R) m') :
    (({ σ with st := st', objs := resObjs ++ objs' }.mem rt ⋆ R) m') := by
  rw [hstate_mem_unfold]; dsimp only; rw [lcnfHeap_append]
  exact sep_cast hmObj (by dsimp only [rtScrFrame]; ac_rfl)

public theorem hmPost_push {rt : BitVec 64} {σ : HState} {R : Mem 64 → Prop} {st' : RtC0State}
    {rObj : LcnfObj} {objs' : List LcnfObj} {m' : Mem 64}
    (hmObj : (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ lcnfHeap objs' ⋆ rtScrFrame rt σ R) m') :
    (({ σ with st := st', objs := rObj :: objs' }.mem rt ⋆ R) m') := by
  rw [hstate_mem_unfold]; dsimp only; rw [lcnfHeap.eq_2]
  exact sep_cast hmObj (by dsimp only [rtScrFrame]; ac_rfl)

public theorem hmPost_set {rt : BitVec 64} {σ : HState} {R : Mem 64 → Prop} {st' : RtC0State}
    {idx : Nat} (hidx : idx < σ.objs.length) {rObj : LcnfObj} {m' : Mem 64}
    (hmObj : (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ (lcnfHeap (σ.objs.take idx) ⋆
      lcnfHeap (σ.objs.drop (idx + 1)) ⋆ rtScrFrame rt σ R)) m') :
    (({ σ with st := st', objs := σ.objs.set idx rObj }.mem rt ⋆ R) m') := by
  rw [hstate_mem_unfold]; dsimp only; rw [lcnfHeap_set σ.objs hidx rObj]
  exact sep_cast hmObj (by dsimp only [rtScrFrame]; ac_rfl)

public theorem hmPost_cons_set {rt : BitVec 64} {σ : HState} {R : Mem 64 → Prop} {st' : RtC0State}
    {idx : Nat} (hidx : idx < σ.objs.length) {rObj o2 : LcnfObj} {m' : Mem 64}
    (hmObj : (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ lcnfObjMem o2 ⋆
      (lcnfHeap (σ.objs.take idx) ⋆ lcnfHeap (σ.objs.drop (idx + 1)) ⋆
        rtScrFrame rt σ R)) m') :
    (({ σ with st := st', objs := rObj :: σ.objs.set idx o2 }.mem rt ⋆ R) m') := by
  rw [hstate_mem_unfold]; dsimp only; rw [lcnfHeap.eq_2, lcnfHeap_set σ.objs hidx o2]
  exact sep_cast hmObj (by dsimp only [rtScrFrame]; ac_rfl)

public theorem rtCall1_hrw_cont {Γ : Env} {rs : List Ty} {QT : Post rs} {XT : XPost}
    {k : LArg → LM LExpr} {n n' rw : Nat} {ρ : Frontend.C0.VEnv} {J : JEnv}
    {rt : BitVec 64} {R : Mem 64 → Prop} {K : HPost}
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec rw) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' (.bits rw) r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits rw, res⟩ σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    ∀ (ret : BitVec 64) (m' : Mem 64),
      (∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K ⟨.bits rw, ret.setWidth rw⟩ σ') →
      ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat),
        n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
        LArg.eval ρ' (.bits rw) r = some (ret.setWidth rw) → LExpr.wp Γ QT XT ek ρ' J m' :=
  fun ret m' ⟨σ', hinv', hm'', hK⟩ r ek ρ' nr hnr hek hr hagr hrEv =>
    hk r ek ρ' nr (ret.setWidth rw) σ' m' hnr hek hr hagr hrEv hinv' hm'' hK

public theorem rtCall1_h64_cont {Γ : Env} {rs : List Ty} {QT : Post rs} {XT : XPost}
    {k : LArg → LM LExpr} {n n' : Nat} {ρ : Frontend.C0.VEnv} {J : JEnv}
    {rt : BitVec 64} {R : Mem 64 → Prop} {K : HPost}
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    ∀ (ret : BitVec 64) (m' : Mem 64),
      (∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 ret) σ') →
      ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat),
        n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
        LArg.eval ρ' (.bits 64) r = some (ret.setWidth 64) → LExpr.wp Γ QT XT ek ρ' J m' := by
  intro ret m' ⟨σ', hinv', hm'', hK⟩ r ek ρ' nr hnr hek hr hagr hrEv
  have hrEv' : LArg.eval ρ' i64 r = some ret := by simpa [BitVec.setWidth_eq] using hrEv
  exact hk r ek ρ' nr ret σ' m' hnr hek hr hagr hrEv' hinv' hm'' hK

private theorem bv64_setWidth32_and_mask (c : BitVec 32) :
    (c.setWidth 64 &&& 0xffffffff#64).toNat = c.toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_and]
  rcases Nat.lt_or_ge i 32 with hi | hi
  · have hi64 : i < 64 := by omega
    have hm : (0xffffffff#64 : BitVec 64).getLsbD i = true := by
      simp only [BitVec.getLsbD_ofNat, hi64, decide_true, Bool.true_and]
      rw [show (0xffffffff : Nat) = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one]
      simp [hi]
    simp [hm, hi64, BitVec.testBit_toNat]
  · have hm : (0xffffffff#64 : BitVec 64).getLsbD i = false := by
      by_cases hi64 : i < 64
      · simp only [BitVec.getLsbD_ofNat, hi64, decide_true, Bool.true_and]
        rw [show (0xffffffff : Nat) = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one]
        simp [Nat.not_lt.mpr hi]
      · exact BitVec.getLsbD_of_ge _ i (by omega)
    have hlt : c.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by decide) hi)
    rw [hm, Bool.and_false]
    exact (Nat.testBit_lt_two_pow hlt).symm

/-! ## 1. `ByteArray` Extended Runtime Bridges (`byteArrayPrimExt_sound`) -/

private theorem baEmpty_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg : LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_ba_empty" [] 64 k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hpre : if σ.st.hdr.s_ba_empty ≠ 0#64 then K (Word.i64 σ.st.hdr.s_ba_empty) σ
      else 1 ≤ σ.st.workCap ∧ canAllocBytes σ.st 24 ∧
        ∀ p st', p ≠ 0#64 → p.toNat % 8 = 0 →
          st'.PreservesMetaExceptBaEmpty σ.st → st'.rem ≤ σ.st.rem → st'.hdr.s_ba_empty = p →
          K (Word.i64 p) { σ with st := st', objs := mkBaObj p 0#32 0 [] :: σ.objs })
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  let F := lcnfHeap σ.objs ⋆ rtScrFrame rt σ R
  have hm' : (rtC0Inv rt σ.st ⋆ F) mem := sep_cast (hm_rt_heap hm) (by dsimp only [F]; ac_rfl)
  let P : Post [i64] := fun (p, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 p) σ'
  have hspec : lcnfBaEmptySpec (rt, ()) mem P (fun _ _ _ _ => False) := by
    refine ⟨σ.st, F, hm', ?_⟩
    by_cases hne : σ.st.hdr.s_ba_empty ≠ 0#64
    · rw [ite_eq_left hne] at hpre ⊢
      exact ⟨σ, hinv, hm, hpre⟩
    · rw [ite_eq_right hne] at hpre ⊢
      rcases hpre with ⟨hwc, hcan, hpost⟩
      refine ⟨hwc, hcan, fun p st' m' hp0 hp8 hpm hrem hba hmObj => ?_⟩
      exact ⟨_, hinv_of_preservesMetaExceptBaEmpty hinv hpm,
        hmPost_push (sep_cast hmObj (by dsimp only [F]; ac_rfl)),
        hpost p st' hp0 hp8 hpm hrem hba⟩
  have hsig : ("lcnf_ba_empty", [i64], [i64]) ∈ rtCoreCallSigs := by decide
  exact rtCall1_wp hrun hrt hnrt (fun _ h => by cases h) (evalRtArgs_nil ρ)
    (hΓ.rt hsig
      (Runtime.Spec.Containers.has_lcnf_ba_empty rtC0CoreEnv_sat_containers _ _ _ _ hspec))
    (fun _ _ _ _ hf => False.elim hf) (rtCall1_h64_cont hk)

private theorem baMkEmpty_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg capArg : LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt cap : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_ba_mk_empty" [capArg] 64 k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hcapId : argIdsBelow capArg n) (hcapEv : EvalRtArg ρ capArg cap)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hpre :
      let c := if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0
      if c ≤ baMaxCap then
        canAllocBytes σ.st (baAllocBytes c) ∧
        ∀ p st', p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          let baObj := mkBaObj p 1#32 c []
          BaCanon baObj → K (Word.i64 p) { σ with st := st', objs := baObj :: σ.objs }
      else X panicCapCode σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  let F := lcnfHeap σ.objs ⋆ rtScrFrame rt σ R
  have hm' : (rtC0Inv rt σ.st ⋆ F) mem := sep_cast (hm_rt_heap hm) (by dsimp only [F]; ac_rfl)
  let P : Post [i64] := fun (p, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 p) σ'
  have hspec : lcnfBaMkEmptySpec (rt, cap, ()) mem P XT := by
    dsimp only [lcnfBaMkEmptySpec] at hpre ⊢
    by_cases hc : (if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0) ≤ baMaxCap
    · rw [ite_eq_left hc] at hpre ⊢
      refine ⟨σ.st, F, hpre.1, hm', fun p st' m' hp0 hp8 hpm hrem hcan hmObj => ?_⟩
      exact ⟨_, hinv_of_preservesMeta hinv hpm,
        hmPost_push (sep_cast hmObj (by dsimp only [F]; ac_rfl)),
        hpre.2 p st' hp0 hp8 hpm hrem hcan⟩
    · rw [ite_eq_right hc] at hpre ⊢
      exact hX panicCapCode σ hpre mem hm
  have hsig : ("lcnf_ba_mk_empty", [i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  exact rtCall1_wp hrun hrt hnrt (by simp [hcapId])
    (evalRtArgs_cons hcapEv (evalRtArgs_nil ρ))
    (hΓ.rt hsig
      (Runtime.Spec.Containers.has_lcnf_ba_mk_empty rtC0CoreEnv_sat_containers _ _ _ _ hspec))
    (fun _ _ _ _ h => h) (rtCall1_h64_cont hk)

private theorem baMk_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg arrArg : LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt arr : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_ba_mk" [arrArg] 64 k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (harrId : argIdsBelow arrArg n) (harrEv : EvalRtArg ρ arrArg arr)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hpre : ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
      (∀ f ∈ arrObj.fields, (f &&& 1#64) = 1#64) ∧ (∀ o ∈ σ.objs, o.Wf) ∧
      (arrObj.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧
        lcnfHeapClosed σ.objs ∧ RcSound arr σ.objs) ∧
      canAllocBytes σ.st (baAllocBytes arrObj.fields.length) ∧
      ∀ ba st' objs',
        ba ≠ 0#64 → ba.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        let data := arrObj.fields.map fun elem => UInt8.ofNat (elem >>> 1#64).toNat
        let baObj := mkBaObj ba 1#32 arrObj.fields.length data
        BaCanon baObj → DecObjRel arr σ.objs objs' →
        K (Word.i64 ba) { σ with st := st', objs := baObj :: objs' })
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨arrObj, hmArr, haArr, hcArr, hbits, hwf, hrc, hneed, hpost⟩
  have hm' := hm_rt_heap hm
  let P : Post [i64] := fun (ba, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 ba) σ'
  have hspec : lcnfBaMkSpec (rt, arr, ()) mem P (fun _ _ _ _ => False) := by
    refine ⟨σ.st, arrObj, σ.objs, rtScrFrame rt σ R, hmArr, haArr, hcArr, hbits, hwf, hrc, hneed,
      hm', fun ba st' objs' m' h1 h2 h3 h4 hcan hdec hmObj =>
        ⟨_, hinv_of_preservesMeta hinv h3, hmPost_push hmObj,
          hpost ba st' objs' h1 h2 h3 h4 hcan hdec⟩⟩
  have hsig : ("lcnf_ba_mk", [i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  exact rtCall1_wp hrun hrt hnrt (by simp [harrId])
    (evalRtArgs_cons harrEv (evalRtArgs_nil ρ))
    (hΓ.rt hsig (Runtime.Spec.Containers.has_lcnf_ba_mk rtC0CoreEnv_sat_containers _ _ _ _ hspec))
    (fun _ _ _ _ hf => False.elim hf) (rtCall1_h64_cont hk)

private theorem baData_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg baArg : LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt ba : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_ba_data" [baArg] 64 k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hbaId : argIdsBelow baArg n) (hbaEv : EvalRtArg ρ baArg ba)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hpre : ∃ baObj ∈ σ.objs, baObj.addr = ba ∧ BaCanon baObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
      (baObj.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧
        lcnfHeapClosed σ.objs ∧ RcSound ba σ.objs) ∧
      let n := baObj.scalarData.length
      if arrMaxCap < n then X panicCapCode σ
      else
        canAllocBytes σ.st (arrAllocBytes n) ∧
        ∀ arr st' objs',
          arr ≠ 0#64 → arr.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          let elems := baObj.scalarData.map fun b => boxNat b.toNat
          let arrObj := mkArrObj arr 1#32 n elems
          ArrCanon arrObj → DecObjRel ba σ.objs objs' →
          K (Word.i64 arr) { σ with st := st', objs := arrObj :: objs' })
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨baObj, hmBa, haBa, hcBa, hwf, hrc, hbody⟩
  dsimp only at hbody
  have hm' := hm_rt_heap hm
  let P : Post [i64] := fun (arr, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 arr) σ'
  have hspec : lcnfBaDataSpec (rt, ba, ()) mem P XT := by
    refine ⟨σ.st, baObj, σ.objs, rtScrFrame rt σ R, hmBa, haBa, hcBa, hwf, hrc, hm', ?_⟩
    dsimp only
    by_cases hcap : arrMaxCap < baObj.scalarData.length
    · rw [ite_eq_left hcap] at hbody ⊢; exact hX panicCapCode σ hbody mem hm
    · rw [ite_eq_right hcap] at hbody ⊢
      rcases hbody with ⟨hneed, hpost⟩
      refine ⟨hneed, fun arr st' objs' m' h1 h2 h3 h4 hcan hdec hmObj =>
        ⟨_, hinv_of_preservesMeta hinv h3, hmPost_push hmObj,
          hpost arr st' objs' h1 h2 h3 h4 hcan hdec⟩⟩
  have hsig : ("lcnf_ba_data", [i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  exact rtCall1_wp hrun hrt hnrt (by simp [hbaId])
    (evalRtArgs_cons hbaEv (evalRtArgs_nil ρ))
    (hΓ.rt hsig (Runtime.Spec.Strings.has_lcnf_ba_data rtC0CoreEnv_sat_strings _ _ _ _ hspec))
    (fun _ _ _ _ h => h) (rtCall1_h64_cont hk)

private theorem baSet_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg baArg idxArg bArg : LArg} {unboxed : Nat}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt ba idx : BitVec 64} {b : BitVec 8}
    {σ : HState} {R : Mem 64 → Prop} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ) (_hunb : unboxed = 0 ∨ unboxed = 1)
    (hrun : (rtCall1 rtArg "lcnf_ba_set" [baArg, idxArg, bArg, imm64 unboxed] 64 k).run n =
      .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hbaId : argIdsBelow baArg n) (hbaEv : EvalRtArg ρ baArg ba)
    (hidxId : argIdsBelow idxArg n) (hidxEv : EvalRtArg ρ idxArg idx)
    (hbId : argIdsBelow bArg n) (hbEv : EvalRtArg ρ bArg (b.setWidth 64))
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hpre : ∃ (k : Nat) (hk : k < σ.objs.length),
      let baObj := σ.objs[k]'hk
      baObj.addr = ba ∧ BaCanon baObj ∧
      let iNat :=
        if BitVec.ofNat 64 unboxed ≠ 0#64 then idx.toNat
        else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
        else baObj.arrSize
      if iNat ≥ baObj.arrSize then K (Word.i64 ba) σ
      else
        (baObj.rc ≠ 1#32 → canAllocBytes σ.st (baAllocBytes baObj.cap)) ∧
        ∀ r st',
          r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          (baObj.rc = 1#32 → r = ba ∧ st' = σ.st) →
          let rObj := mkBaObj r 1#32 baObj.cap (baObj.scalarData.set iNat (UInt8.ofNat b.toNat))
          BaCanon rObj →
          let objs' :=
            if baObj.rc = 1#32 then σ.objs.set k rObj
            else rObj :: σ.objs.set k (baObj.withRc (decNonExclRc baObj.rc))
          K (Word.i64 r) { σ with st := st', objs := objs' })
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨idxObj, hidx, ha, hc, hbody⟩
  let baObj := σ.objs[idxObj]'hidx
  let scrFrame :=
    lcnfHeap (σ.objs.take idxObj) ⋆ lcnfHeap (σ.objs.drop (idxObj + 1)) ⋆ rtScrFrame rt σ R
  have hm' : (rtC0Inv rt σ.st ⋆ lcnfObjMem baObj ⋆ scrFrame) mem := hm_rt_focus hidx hm
  have hbToNat : UInt8.ofNat (b.setWidth 64).toNat = UInt8.ofNat b.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  let P : Post [i64] := fun (r, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 r) σ'
  have hspec : lcnfBaSetSpec (rt, ba, idx, b.setWidth 64, BitVec.ofNat 64 unboxed, ()) mem P
      (fun _ _ _ _ => False) := by
    refine ⟨σ.st, baObj, scrFrame, ha, hc, hm', ?_⟩
    dsimp only at hbody ⊢
    by_cases hge :
        (if BitVec.ofNat 64 unboxed ≠ 0#64 then idx.toNat
         else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
         else baObj.arrSize) ≥ baObj.arrSize
    · rw [ite_eq_left hge] at hbody ⊢
      exact ⟨σ, hinv, hm, hbody⟩
    · rw [ite_eq_right hge] at hbody ⊢
      rcases hbody with ⟨hneed, hpost⟩
      refine ⟨hneed, fun r st' m' hr0 hr8 hpm hrem hIn hcan hmObj => ?_⟩
      rw [hbToNat] at hcan hmObj
      have hmPost : ({ σ with
          st := st',
          objs := if baObj.rc = 1#32 then
              σ.objs.set idxObj
                (mkBaObj r 1#32 baObj.cap
                  (baObj.scalarData.set
                    (if BitVec.ofNat 64 unboxed ≠ 0#64 then idx.toNat
                     else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
                     else baObj.arrSize)
                    (UInt8.ofNat b.toNat)))
            else
              mkBaObj r 1#32 baObj.cap
                  (baObj.scalarData.set
                    (if BitVec.ofNat 64 unboxed ≠ 0#64 then idx.toNat
                     else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
                     else baObj.arrSize)
                    (UInt8.ofNat b.toNat)) ::
                σ.objs.set idxObj (baObj.withRc (decNonExclRc baObj.rc)) }.mem rt ⋆ R) m' := by
        by_cases hrc1 : baObj.rc = 1#32
        · simp only [hrc1, ↓reduceIte] at hmObj ⊢
          exact hmPost_set hidx (sep_cast hmObj (by dsimp only [scrFrame]; ac_rfl))
        · simp only [hrc1, ↓reduceIte] at hmObj ⊢; exact hmPost_cons_set hidx hmObj
      exact ⟨_, hinv_of_preservesMeta hinv hpm, hmPost, hpost r st' hr0 hr8 hpm hrem hIn hcan⟩
  have hsig : ("lcnf_ba_set", [i64, i64, i64, i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  have hids : ∀ a ∈ [baArg, idxArg, bArg, imm64 unboxed], argIdsBelow a n := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hbaId
    · exact hidxId
    · exact hbId
    · exact argIdsBelow_imm _ _ _
  exact rtCall1_wp hrun hrt hnrt hids
    (evalRtArgs_cons hbaEv (evalRtArgs_cons hidxEv
      (evalRtArgs_cons hbEv (evalRtArgs_cons (evalRtArg_imm64 ρ unboxed) (evalRtArgs_nil ρ)))))
    (hΓ.rt hsig (Runtime.Spec.Containers.has_lcnf_ba_set rtC0CoreEnv_sat_containers _ _ _ _ hspec))
    (fun _ _ _ _ hf => False.elim hf) (rtCall1_h64_cont hk)

private theorem baCmpOp_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg aArg bArg : LArg} {code : Nat}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt va vb : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_ba_cmp_op" [imm64 code, aArg, bArg] 8 k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (haId : argIdsBelow aArg n) (haEv : EvalRtArg ρ aArg va)
    (hbId : argIdsBelow bArg n) (hbEv : EvalRtArg ρ bArg vb)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hpre : ∃ aObj ∈ σ.objs, ∃ bObj ∈ σ.objs,
      aObj.addr = va ∧ bObj.addr = vb ∧ BaCanon aObj ∧ BaCanon bObj ∧
      K (Word.i8
        ((baCmpOpVal (BitVec.ofNat 64 code) va vb aObj.scalarData bObj.scalarData).setWidth 8)) σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 8) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i8 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i8 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨aObj, hmA, bObj, hmB, haA, hbB, hcA, hcB, hK⟩
  obtain ⟨idxA, hidxA, rfl⟩ := List.mem_iff_getElem.mp hmA
  obtain ⟨idxB, hidxB, rfl⟩ := List.mem_iff_getElem.mp hmB
  obtain ⟨FA, hmObjA⟩ := hmem_focus_obj hidxA hm
  obtain ⟨FB, hmObjB⟩ := hmem_focus_obj hidxB hm
  let P : Post [i64] := fun (r, ()) m' => m' = mem ∧ K (Word.i8 (r.setWidth 8)) σ
  have hspec : lcnfBaCmpOpSpec (rt, BitVec.ofNat 64 code, va, vb, ()) mem P
      (fun _ _ _ _ => False) :=
    ⟨σ.objs[idxA], σ.objs[idxB], FA, FB, haA, hbB, hcA, hcB, hmObjA, hmObjB, rfl, hK⟩
  have hsig : ("lcnf_ba_cmp_op", [i64, i64, i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  have hids : ∀ a ∈ [imm64 code, aArg, bArg], argIdsBelow a n := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact argIdsBelow_imm _ _ _
    · exact haId
    · exact hbId
  refine rtCall1_wp hrun hrt hnrt hids
    (evalRtArgs_cons (evalRtArg_imm64 ρ code)
      (evalRtArgs_cons haEv (evalRtArgs_cons hbEv (evalRtArgs_nil ρ))))
    (hΓ.rt hsig
      (Runtime.Spec.Containers.has_lcnf_ba_cmp_op rtC0CoreEnv_sat_containers _ _ _ _ hspec))
    (fun _ _ _ _ hf => False.elim hf) ?_
  intro ret m' ⟨hmEq, hretK⟩ r ek ρ' nr hnr hek hr hagr hrEv
  rw [← hmEq] at hm
  exact hk r ek ρ' nr (ret.setWidth 8) σ m' hnr hek hr hagr hrEv hinv hm hretK

private theorem hBaExt_empty {K : HPost} {X : HXPost} {σ : HState} :
    HByteArrayPrimExtWp "empty" [] K X σ =
      (if σ.st.hdr.s_ba_empty ≠ 0#64 then K (Word.i64 σ.st.hdr.s_ba_empty) σ
      else
        1 ≤ σ.st.workCap ∧ canAllocBytes σ.st 24 ∧
        ∀ p st', p ≠ 0#64 → p.toNat % 8 = 0 →
          st'.PreservesMetaExceptBaEmpty σ.st → st'.rem ≤ σ.st.rem → st'.hdr.s_ba_empty = p →
          K (Word.i64 p) { σ with st := st', objs := mkBaObj p 0#32 0 [] :: σ.objs }) := rfl

private theorem hBaExt_emptyWithCapacity {wc : Word} {K : HPost} {X : HXPost} {σ : HState} :
    HByteArrayPrimExtWp "emptyWithCapacity" [wc] K X σ =
      match wc.toBV64? with
      | none => False
      | some cap =>
        let c := if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0
        if c ≤ baMaxCap then
          canAllocBytes σ.st (baAllocBytes c) ∧
          ∀ p st', p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
            let baObj := mkBaObj p 1#32 c []
            BaCanon baObj → K (Word.i64 p) { σ with st := st', objs := baObj :: σ.objs }
        else X panicCapCode σ := rfl

private theorem hBaExt_mk {wa : Word} {K : HPost} {X : HXPost} {σ : HState} :
    HByteArrayPrimExtWp "mk" [wa] K X σ =
      match wa.toBV64? with
      | none => False
      | some arr =>
        ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
          (∀ f ∈ arrObj.fields, (f &&& 1#64) = 1#64) ∧ (∀ o ∈ σ.objs, o.Wf) ∧
          (arrObj.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧
            lcnfHeapClosed σ.objs ∧ RcSound arr σ.objs) ∧
          canAllocBytes σ.st (baAllocBytes arrObj.fields.length) ∧
          ∀ ba st' objs',
            ba ≠ 0#64 → ba.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
            let data := arrObj.fields.map fun elem => UInt8.ofNat (elem >>> 1#64).toNat
            let baObj := mkBaObj ba 1#32 arrObj.fields.length data
            BaCanon baObj → DecObjRel arr σ.objs objs' →
            K (Word.i64 ba) { σ with st := st', objs := baObj :: objs' } := rfl

private theorem hBaExt_data {wba : Word} {K : HPost} {X : HXPost} {σ : HState} :
    HByteArrayPrimExtWp "data" [wba] K X σ =
      match wba.toBV64? with
      | none => False
      | some ba =>
        ∃ baObj ∈ σ.objs, baObj.addr = ba ∧ BaCanon baObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
          (baObj.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧
            lcnfHeapClosed σ.objs ∧ RcSound ba σ.objs) ∧
          let n := baObj.scalarData.length
          if arrMaxCap < n then X panicCapCode σ
          else
            canAllocBytes σ.st (arrAllocBytes n) ∧
            ∀ arr st' objs',
              arr ≠ 0#64 → arr.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
              let elems := baObj.scalarData.map fun b => boxNat b.toNat
              let arrObj := mkArrObj arr 1#32 n elems
              ArrCanon arrObj → DecObjRel ba σ.objs objs' →
              K (Word.i64 arr) { σ with st := st', objs := arrObj :: objs' } := rfl

private theorem hBaExt_uget {wba wi w2 : Word} {K : HPost} {X : HXPost} {σ : HState} :
    HByteArrayPrimExtWp "uget" [wba, wi, w2] K X σ =
      match wba.toBV64?, wi.toBV64? with
      | some ba, some idx => ∃ baObj ∈ σ.objs, baObj.addr = ba ∧ BaCanon baObj ∧
          K (Word.i8 ((baGetVal baObj.scalarData idx 1#64).setWidth 8)) σ
      | _, _ => False := rfl

private abbrev baSetMatch (unboxed : Nat) (wba wi wb : Word)
    (K : HPost) (σ : HState) : Prop :=
  match wba.toBV64?, wi.toBV64?, wb.toBits? 8 with
  | some ba, some idx, some b =>
    ∃ (k : Nat) (hk : k < σ.objs.length),
      let baObj := σ.objs[k]'hk
      baObj.addr = ba ∧ BaCanon baObj ∧
      let iNat :=
        if BitVec.ofNat 64 unboxed ≠ 0#64 then idx.toNat
        else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
        else baObj.arrSize
      if iNat ≥ baObj.arrSize then K (Word.i64 ba) σ
      else
        (baObj.rc ≠ 1#32 → canAllocBytes σ.st (baAllocBytes baObj.cap)) ∧
        ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          (baObj.rc = 1#32 → r = ba ∧ st' = σ.st) →
          let sData' := baObj.scalarData.set iNat (UInt8.ofNat b.toNat)
          let rObj := mkBaObj r 1#32 baObj.cap sData'
          BaCanon rObj →
          let objs' :=
            if baObj.rc = 1#32 then σ.objs.set k rObj
            else rObj :: σ.objs.set k (baObj.withRc (decNonExclRc baObj.rc))
          K (Word.i64 r) { σ with st := st', objs := objs' }
  | _, _, _ => False

private abbrev baCmpMatch (code : Nat) (wa wb : Word) (K : HPost) (σ : HState) : Prop :=
  match wa.toBV64?, wb.toBV64? with
  | some a, some b =>
    ∃ aObj ∈ σ.objs, ∃ bObj ∈ σ.objs,
      aObj.addr = a ∧ bObj.addr = b ∧ BaCanon aObj ∧ BaCanon bObj ∧
      K (Word.i8 ((baCmpOpVal (BitVec.ofNat 64 code) a b
        aObj.scalarData bObj.scalarData).setWidth 8)) σ
  | _, _ => False

private theorem hBaExt_other_false {op : String} {ws : List Word}
    {K : HPost} {X : HXPost} {σ : HState}
    (h1 : op ≠ "empty") (h2 : op ≠ "emptyWithCapacity") (h3 : op ≠ "mk")
    (h4 : op ≠ "data") (h5 : op ≠ "uget")
    (h6a : op ≠ "set!") (h6b : op ≠ "set") (h6c : op ≠ "uset")
    (h8a : op ≠ "beq") (h8b : op ≠ "decEq") (h8c : op ≠ "decidableLT") (h8d : op ≠ "compare")
    (hwp : HByteArrayPrimExtWp op ws K X σ) : False := by
  unfold HByteArrayPrimExtWp HByteArrayPrimExtWp.match_3 at hwp
  dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
  revert hwp
  repeat first
    | exact False.elim
    | (refine dite_true_false
        (fun hc h => by
          first
            | exact h1 hc | exact h2 hc | exact h3 hc | exact h4 hc | exact h5 hc
            | exact h6a hc | exact h6b hc | exact h6c hc
            | exact h8a hc | exact h8b hc | exact h8c hc | exact h8d hc
            | (subst hc; cases h))
        (fun _ => ?_))

public theorem byteArrayPrimExt_sound {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg : LArg} {op : String} {args : List LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {ws : List Word} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (byteArrayPrim rtArg op args k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hargsIds : ∀ a ∈ args, argIdsBelow a n) (hargsEv : EvalWordArgs ρ args ws)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hwp : HByteArrayPrimExtWp op ws K X σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv) (nr nk rw : Nat)
        (vr : BitVec rw) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρ → JEnvAgreeBelow n J' J →
      LArg.eval ρ' (.bits rw) r = some vr → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits rw, vr⟩ σ' → LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  by_cases h1 : op = "empty"
  · subst h1
    rcases args with _ | _
    · rcases ws with _ | _
      · rw [hBaExt_empty] at hwp
        unfold byteArrayPrim at hrun
        exact baEmpty_rtCall1_wp hΓ hrun hrt hnrt hinv hm hwp
          fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
          hk r ek ρ' J nr n' 64 res σ' m' hnr hek hr hagr
            (JEnvAgreeBelow.refl n J) hrEv hinv' hm' hK
      · have hl := hargsEv.1; simp at hl
    · unfold byteArrayPrim at hrun; cases hrun
  by_cases h2 : op = "emptyWithCapacity"
  · subst h2
    rcases args with _ | ⟨capArg, _ | _⟩
    · unfold byteArrayPrim at hrun; cases hrun
    · rcases ws with _ | ⟨wc, _ | _⟩
      · have hl := hargsEv.1; simp at hl
      · rw [hBaExt_emptyWithCapacity] at hwp
        have hcId := hargsIds capArg List.mem_cons_self
        have hcW := hargsEv.2 (capArg, wc) List.mem_cons_self
        cases hwc : wc.toBV64? with
        | none => rw [hwc] at hwp; ns_reduce_opt at hwp; cases hwp
        | some cap =>
          rw [hwc] at hwp; ns_reduce_opt at hwp
          unfold byteArrayPrim at hrun
          exact baMkEmpty_rtCall1_wp hΓ hrun hrt hnrt hcId (hcW.toRtArgBV64 hwc) hinv hm hX hwp
            fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
            hk r ek ρ' J nr n' 64 res σ' m' hnr hek hr hagr
              (JEnvAgreeBelow.refl n J) hrEv hinv' hm' hK
      · have hl := hargsEv.1; simp at hl
    · unfold byteArrayPrim at hrun; cases hrun
  by_cases h3 : op = "mk"
  · subst h3
    rcases args with _ | ⟨arrArg, _ | _⟩
    · unfold byteArrayPrim at hrun; cases hrun
    · rcases ws with _ | ⟨wa, _ | _⟩
      · have hl := hargsEv.1; simp at hl
      · rw [hBaExt_mk] at hwp
        have haId := hargsIds arrArg List.mem_cons_self
        have haW := hargsEv.2 (arrArg, wa) List.mem_cons_self
        cases hwa : wa.toBV64? with
        | none => rw [hwa] at hwp; ns_reduce_opt at hwp; cases hwp
        | some arr =>
          rw [hwa] at hwp; ns_reduce_opt at hwp
          unfold byteArrayPrim at hrun
          exact baMk_rtCall1_wp hΓ hrun hrt hnrt haId (haW.toRtArgBV64 hwa) hinv hm hwp
            fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
            hk r ek ρ' J nr n' 64 res σ' m' hnr hek hr hagr
              (JEnvAgreeBelow.refl n J) hrEv hinv' hm' hK
      · have hl := hargsEv.1; simp at hl
    · unfold byteArrayPrim at hrun; cases hrun
  by_cases h4 : op = "data"
  · subst h4
    rcases args with _ | ⟨baArg, _ | _⟩
    · unfold byteArrayPrim at hrun; cases hrun
    · rcases ws with _ | ⟨wba, _ | _⟩
      · have hl := hargsEv.1; simp at hl
      · rw [hBaExt_data] at hwp
        have hbaId := hargsIds baArg List.mem_cons_self
        have hbaW := hargsEv.2 (baArg, wba) List.mem_cons_self
        cases hwba : wba.toBV64? with
        | none => rw [hwba] at hwp; ns_reduce_opt at hwp; cases hwp
        | some ba =>
          rw [hwba] at hwp; ns_reduce_opt at hwp
          unfold byteArrayPrim at hrun
          exact baData_rtCall1_wp hΓ hrun hrt hnrt hbaId (hbaW.toRtArgBV64 hwba) hinv hm hX hwp
            fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
            hk r ek ρ' J nr n' 64 res σ' m' hnr hek hr hagr
              (JEnvAgreeBelow.refl n J) hrEv hinv' hm' hK
      · have hl := hargsEv.1; simp at hl
    · unfold byteArrayPrim at hrun; cases hrun
  by_cases h5 : op = "uget"
  · subst h5
    rcases args with _ | ⟨baArg, _ | ⟨idxArg, _ | ⟨a2, _ | _⟩⟩⟩ <;>
      try (unfold byteArrayPrim at hrun; cases hrun)
    rcases ws with _ | ⟨wba, _ | ⟨wi, _ | ⟨w2, _ | _⟩⟩⟩ <;>
      try (have hl := hargsEv.1; simp at hl; done)
    rw [hBaExt_uget] at hwp
    have hbaId := hargsIds baArg List.mem_cons_self
    have hiId := hargsIds idxArg (List.mem_cons_of_mem _ List.mem_cons_self)
    have hbaW := hargsEv.2 (baArg, wba) List.mem_cons_self
    have hiW := hargsEv.2 (idxArg, wi) (List.mem_cons_of_mem _ List.mem_cons_self)
    cases hwba : wba.toBV64? with
    | none => rw [hwba] at hwp; ns_reduce_opt at hwp; cases hwp
    | some ba =>
    rw [hwba] at hwp
    cases hwi : wi.toBV64? with
    | none => rw [hwi] at hwp; ns_reduce_opt at hwp; cases hwp
    | some idx =>
    rw [hwi] at hwp; ns_reduce_opt at hwp
    unfold byteArrayPrim at hrun
    exact baGet_rtCall1_wp hΓ hrun hrt hnrt hbaId (hbaW.toRtArgBV64 hwba) hiId (hiW.toRtArgBV64 hwi)
      hinv hm hwp fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
      hk r ek ρ' J nr n' 8 res σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl n J) hrEv hinv' hm' hK
  by_cases h6 : op = "set!" ∨ op = "set" ∨ op = "uset"
  · have hset : ∀ (unboxed : Nat) (hunb : unboxed = 0 ∨ unboxed = 1)
        (baArg idxArg bArg : LArg) (wba wi wb : Word),
        (rtCall1 rtArg "lcnf_ba_set" [baArg, idxArg, bArg, imm64 unboxed] 64 k).run n =
          .ok (e, n') →
        argIdsBelow baArg n → argIdsBelow idxArg n → argIdsBelow bArg n →
        EvalWordArg ρ baArg wba → EvalWordArg ρ idxArg wi → EvalWordArg ρ bArg wb →
        baSetMatch unboxed wba wi wb K σ →
        LExpr.wp Γ QT XT e ρ J mem := by
      intro unboxed hunb baArg idxArg bArg wba wi wb hr1 hbaId hiId hbId hbaW hiW hbW hp'
      dsimp only [baSetMatch] at hp'
      cases hwba : wba.toBV64? with
      | none => rw [hwba] at hp'; ns_reduce_opt at hp'; cases hp'
      | some ba =>
      rw [hwba] at hp'
      cases hwb : wb.toBits? 8 with
      | none =>
        rw [hwb] at hp'
        cases hwi : wi.toBV64? with
        | none => rw [hwi] at hp'; ns_reduce_opt at hp'; cases hp'
        | some _ => rw [hwi] at hp'; ns_reduce_opt at hp'; cases hp'
      | some b8 =>
      rw [hwb] at hp'
      cases hwi : wi.toBV64? with
      | none => rw [hwi] at hp'; ns_reduce_opt at hp'; cases hp'
      | some idx =>
      rw [hwi] at hp'; ns_reduce_opt at hp'
      have hbRt : EvalRtArg ρ bArg (b8.setWidth 64) := by
        rw [← evalWordArg_zext64_of_toBits hwb]; exact hbW.toRtArg
      exact baSet_rtCall1_wp hΓ hunb hr1 hrt hnrt hbaId (hbaW.toRtArgBV64 hwba)
        hiId (hiW.toRtArgBV64 hwi) hbId hbRt hinv hm hp'
        fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
        hk r ek ρ' J nr n' 64 res σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl n J) hrEv hinv' hm' hK
    rcases h6 with rfl | rfl | rfl
    · rcases args with _ | ⟨baArg, _ | ⟨idxArg, _ | ⟨bArg, _ | _⟩⟩⟩ <;>
        try (unfold byteArrayPrim at hrun; cases hrun)
      rcases ws with _ | ⟨wba, _ | ⟨wi, _ | ⟨wb, _ | _⟩⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      rw [show HByteArrayPrimExtWp "set!" [wba, wi, wb] K X σ =
        baSetMatch 0 wba wi wb K σ from rfl] at hwp
      unfold byteArrayPrim at hrun
      exact hset 0 (Or.inl rfl) baArg idxArg bArg wba wi wb hrun
        (hargsIds baArg List.mem_cons_self)
        (hargsIds idxArg (List.mem_cons_of_mem _ List.mem_cons_self))
        (hargsIds bArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (hargsEv.2 (baArg, wba) List.mem_cons_self)
        (hargsEv.2 (idxArg, wi) (List.mem_cons_of_mem _ List.mem_cons_self))
        (hargsEv.2 (bArg, wb)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hwp
    · rcases args with _ | ⟨baArg, _ | ⟨idxArg, _ | ⟨bArg, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;>
        try (unfold byteArrayPrim at hrun; cases hrun)
      rcases ws with _ | ⟨wba, _ | ⟨wi, _ | ⟨wb, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      rw [show HByteArrayPrimExtWp "set" [wba, wi, wb, w3] K X σ =
        baSetMatch 0 wba wi wb K σ from rfl] at hwp
      unfold byteArrayPrim at hrun
      exact hset 0 (Or.inl rfl) baArg idxArg bArg wba wi wb hrun
        (hargsIds baArg List.mem_cons_self)
        (hargsIds idxArg (List.mem_cons_of_mem _ List.mem_cons_self))
        (hargsIds bArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (hargsEv.2 (baArg, wba) List.mem_cons_self)
        (hargsEv.2 (idxArg, wi) (List.mem_cons_of_mem _ List.mem_cons_self))
        (hargsEv.2 (bArg, wb)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hwp
    · rcases args with _ | ⟨baArg, _ | ⟨idxArg, _ | ⟨bArg, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;>
        try (unfold byteArrayPrim at hrun; cases hrun)
      rcases ws with _ | ⟨wba, _ | ⟨wi, _ | ⟨wb, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      rw [show HByteArrayPrimExtWp "uset" [wba, wi, wb, w3] K X σ =
        baSetMatch 1 wba wi wb K σ from rfl] at hwp
      unfold byteArrayPrim at hrun
      exact hset 1 (Or.inr rfl) baArg idxArg bArg wba wi wb hrun
        (hargsIds baArg List.mem_cons_self)
        (hargsIds idxArg (List.mem_cons_of_mem _ List.mem_cons_self))
        (hargsIds bArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (hargsEv.2 (baArg, wba) List.mem_cons_self)
        (hargsEv.2 (idxArg, wi) (List.mem_cons_of_mem _ List.mem_cons_self))
        (hargsEv.2 (bArg, wb)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hwp
  by_cases h8 : op = "beq" ∨ op = "decEq" ∨ op = "decidableLT" ∨ op = "compare"
  · have hcmp : ∀ (code : Nat) (aArg bArg : LArg) (wa wb : Word),
        (rtCall1 rtArg "lcnf_ba_cmp_op" [imm64 code, aArg, bArg] 8 k).run n = .ok (e, n') →
        argIdsBelow aArg n → argIdsBelow bArg n →
        EvalWordArg ρ aArg wa → EvalWordArg ρ bArg wb →
        baCmpMatch code wa wb K σ →
        LExpr.wp Γ QT XT e ρ J mem := by
      intro code aArg bArg wa wb hr1 haId hbId haW hbW hp'
      dsimp only [baCmpMatch] at hp'
      cases hwa : wa.toBV64? with
      | none => rw [hwa] at hp'; ns_reduce_opt at hp'; cases hp'
      | some va =>
      rw [hwa] at hp'
      cases hwb : wb.toBV64? with
      | none => rw [hwb] at hp'; ns_reduce_opt at hp'; cases hp'
      | some vb =>
      rw [hwb] at hp'; ns_reduce_opt at hp'
      exact baCmpOp_rtCall1_wp hΓ hr1 hrt hnrt haId (haW.toRtArgBV64 hwa)
        hbId (hbW.toRtArgBV64 hwb) hinv hm hp'
        fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
        hk r ek ρ' J nr n' 8 res σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl n J) hrEv hinv' hm' hK
    rcases h8 with rfl | rfl | rfl | rfl <;> (
      rcases args with _ | ⟨aArg, _ | ⟨bArg, _ | _⟩⟩
      · unfold byteArrayPrim at hrun; cases hrun
      · unfold byteArrayPrim at hrun; cases hrun
      · rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩
        · have hl := hargsEv.1; simp at hl
        · have hl := hargsEv.1; simp at hl
        · rw [show HByteArrayPrimExtWp _ [wa, wb] K X σ =
            baCmpMatch _ wa wb K σ from rfl] at hwp
          unfold byteArrayPrim at hrun
          exact hcmp _ aArg bArg wa wb hrun
            (hargsIds aArg List.mem_cons_self)
            (hargsIds bArg (List.mem_cons_of_mem _ List.mem_cons_self))
            (hargsEv.2 (aArg, wa) List.mem_cons_self)
            (hargsEv.2 (bArg, wb) (List.mem_cons_of_mem _ List.mem_cons_self)) hwp
        · have hl := hargsEv.1; simp at hl
      · unfold byteArrayPrim at hrun; cases hrun)
  rcases not_or.mp h8 with ⟨h8a, h8r1⟩; rcases not_or.mp h8r1 with ⟨h8b, h8r2⟩
  rcases not_or.mp h8r2 with ⟨h8c, h8d⟩
  rcases not_or.mp h6 with ⟨h6a, h6r⟩; rcases not_or.mp h6r with ⟨h6b, h6c⟩
  exact False.elim (hBaExt_other_false h1 h2 h3 h4 h5 h6a h6b h6c h8a h8b h8c h8d hwp)

/-! ## 2. `String` & `String.Pos.Raw` Extended Runtime Bridges (`stringPrimExt_sound`) -/

private theorem stringToList_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg sArg : LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt s : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_string_to_list" [sArg] 64 k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hsId : argIdsBelow sArg n) (hsEv : EvalRtArg ρ sArg s)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hpre : ∃ sObj ∈ σ.objs, sObj.addr = s ∧ StrCanon sObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
      (sObj.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧ lcnfHeapClosed σ.objs ∧
        RcSound s σ.objs) ∧
      let cps := utf8DecodeFrom (strPayload sObj) 0
      24 * cps.length ≤ σ.st.rem ∧
      ∀ res st' resObjs objs',
        st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        ExclListMem res cps resObjs → DecObjRel s σ.objs objs' →
        K (Word.i64 res) { σ with st := st', objs := resObjs ++ objs' })
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨sObj, hmS, haS, hcS, hwf, hrc, hrem, hpost⟩
  have hm' := hm_rt_heap hm
  let P : Post [i64] := fun (res, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 res) σ'
  have hspec : lcnfStringToListSpec (rt, s, ()) mem P (fun _ _ _ _ => False) :=
    ⟨σ.st, sObj, σ.objs, rtScrFrame rt σ R, hmS, haS, hcS, hwf, hrc, hrem, hm',
      fun res st' resObjs objs' m' h1 h2 h3 h4 hmObj =>
        ⟨_, hinv_of_preservesMeta hinv h1, hmPost_append hmObj,
          hpost res st' resObjs objs' h1 h2 h3 h4⟩⟩
  have hsig : ("lcnf_string_to_list", [i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  exact rtCall1_wp hrun hrt hnrt (by simp [hsId])
    (evalRtArgs_cons hsEv (evalRtArgs_nil ρ))
    (hΓ.rt hsig
      (Runtime.Spec.Strings.has_lcnf_string_to_list rtC0CoreEnv_sat_strings _ _ _ _ hspec))
    (fun _ _ _ _ hf => False.elim hf) (rtCall1_h64_cont hk)

private theorem stringMk_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg csArg : LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt cs : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_string_mk" [csArg] 64 k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hcsId : argIdsBelow csArg n) (hcsEv : EvalRtArg ρ csArg cs)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hpre : ∃ cps, IsListInHeap σ.objs cs cps ∧ (∀ o ∈ σ.objs, o.Wf) ∧
      (cs ≠ 1#64 → ∃ o ∈ σ.objs, o.addr = cs ∧
        (o.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧
          lcnfHeapClosed σ.objs ∧ RcSound cs σ.objs)) ∧
      let bs := utf8EncodeList cps
      if strMaxCap ≤ bs.length then X panicCapCode σ
      else
        canAllocBytes σ.st (strAllocBytes (bs.length + 1)) ∧
        ∀ r st' objs',
          r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          let rObj := mkStrObj r 1#32 (bs.length + 1) bs (cps.length % 2 ^ 64)
          StrCanon rObj → DecObjRel cs σ.objs objs' →
          K (Word.i64 r) { σ with st := st', objs := rObj :: objs' })
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨cps, hl, hwf, hrc, hbody⟩
  dsimp only at hbody
  have hm' := hm_rt_heap hm
  let P : Post [i64] := fun (r, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 r) σ'
  have hspec : lcnfStringMkSpec (rt, cs, ()) mem P XT := by
    refine ⟨σ.st, cps, σ.objs, rtScrFrame rt σ R, hl, hwf, hrc, hm', ?_⟩
    dsimp only
    by_cases hcap : strMaxCap ≤ (utf8EncodeList cps).length
    · rw [ite_eq_left hcap] at hbody ⊢; exact hX panicCapCode σ hbody mem hm
    · rw [ite_eq_right hcap] at hbody ⊢
      rcases hbody with ⟨hneed, hpost⟩
      refine ⟨hneed, fun r st' objs' m' h1 h2 h3 h4 hcan hdec hmObj =>
        ⟨_, hinv_of_preservesMeta hinv h3, hmPost_push hmObj,
          hpost r st' objs' h1 h2 h3 h4 hcan hdec⟩⟩
  have hsig : ("lcnf_string_mk", [i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  exact rtCall1_wp hrun hrt hnrt (by simp [hcsId])
    (evalRtArgs_cons hcsEv (evalRtArgs_nil ρ))
    (hΓ.rt hsig (Runtime.Spec.Strings.has_lcnf_string_mk rtC0CoreEnv_sat_strings _ _ _ _ hspec))
    (fun _ _ _ _ h => h) (rtCall1_h64_cont hk)

private theorem stringPush_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg sArg cArg : LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt s : BitVec 64} {c : BitVec 32}
    {σ : HState} {R : Mem 64 → Prop} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_string_push" [sArg, cArg] 64 k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hsId : argIdsBelow sArg n) (hsEv : EvalRtArg ρ sArg s)
    (hcId : argIdsBelow cArg n) (hcEv : EvalRtArg ρ cArg (c.setWidth 64))
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hpre : ∃ (k : Nat) (hk : k < σ.objs.length),
      let sObj := σ.objs[k]'hk
      sObj.addr = s ∧ StrCanon sObj ∧
      let bs := strPayload sObj ++ utf8EncodeBytes c.toNat
      if strMaxCap ≤ bs.length then X panicCapCode σ
      else
        let inPlace := sObj.rc = 1#32 ∧ bs.length + 1 ≤ sObj.cap
        let newCap := if inPlace then sObj.cap else strGrowCap sObj.rc sObj.cap (bs.length + 1)
        (¬ inPlace → canAllocBytes σ.st (strAllocBytes newCap) ∧
          (sObj.rc = 1#32 → 1 ≤ σ.st.workCap)) ∧
        ∀ r st',
          r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          (inPlace → r = s ∧ st' = σ.st) →
          let rObj := mkStrObj r 1#32 newCap bs ((sObj.strLen + 1) % 2 ^ 64)
          StrCanon rObj →
          let objs' :=
            if sObj.rc = 1#32 then σ.objs.set k rObj
            else rObj :: σ.objs.set k (sObj.withRc (decNonExclRc sObj.rc))
          K (Word.i64 r) { σ with st := st', objs := objs' })
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨idx, hidx, ha, hc, hbody⟩
  let sObj := σ.objs[idx]'hidx
  let scrFrame :=
    lcnfHeap (σ.objs.take idx) ⋆ lcnfHeap (σ.objs.drop (idx + 1)) ⋆ rtScrFrame rt σ R
  have hm' : (rtC0Inv rt σ.st ⋆ lcnfObjMem sObj ⋆ scrFrame) mem := hm_rt_focus hidx hm
  have hcp : (c.setWidth 64 &&& 0xffffffff#64).toNat = c.toNat := bv64_setWidth32_and_mask c
  let P : Post [i64] := fun (r, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 r) σ'
  have hspec : lcnfStringPushSpec (rt, s, c.setWidth 64, ()) mem P XT := by
    refine ⟨σ.st, sObj, scrFrame, ha, hc, hm', ?_⟩
    dsimp only at hbody ⊢
    rw [hcp]
    by_cases hcap : strMaxCap ≤ (strPayload sObj ++ utf8EncodeBytes c.toNat).length
    · rw [ite_eq_left hcap] at hbody ⊢; exact hX panicCapCode σ hbody mem hm
    · rw [ite_eq_right hcap] at hbody ⊢
      rcases hbody with ⟨hneed, hpost⟩
      refine ⟨hneed, fun r st' m' hr0 hr8 hpm hrem hIn hcan hmObj => ?_⟩
      let bs := strPayload sObj ++ utf8EncodeBytes c.toNat
      let inPlace := sObj.rc = 1#32 ∧ bs.length + 1 ≤ sObj.cap
      let newCap := if inPlace then sObj.cap else strGrowCap sObj.rc sObj.cap (bs.length + 1)
      let rObj := mkStrObj r 1#32 newCap bs ((sObj.strLen + 1) % 2 ^ 64)
      let objs' :=
        if sObj.rc = 1#32 then σ.objs.set idx rObj
        else rObj :: σ.objs.set idx (sObj.withRc (decNonExclRc sObj.rc))
      let σ' : HState := { σ with st := st', objs := objs' }
      have hmPost : (σ'.mem rt ⋆ R) m' := by
        dsimp only [σ', objs']
        dsimp only [scrFrame, newCap, rObj, bs, inPlace, sObj] at hmObj ⊢
        by_cases hrc1 : (σ.objs[idx]'hidx).rc = 1#32
        · simp only [hrc1, true_and, ↓reduceIte] at hmObj ⊢
          exact hmPost_set hidx (sep_cast hmObj (by ac_rfl))
        · simp only [hrc1, false_and, ↓reduceIte] at hmObj ⊢; exact hmPost_cons_set hidx hmObj
      exact ⟨σ', hinv_of_preservesMeta hinv hpm, hmPost, hpost r st' hr0 hr8 hpm hrem hIn hcan⟩
  have hsig : ("lcnf_string_push", [i64, i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  exact rtCall1_wp hrun hrt hnrt (by simp [hsId, hcId])
    (evalRtArgs_cons hsEv (evalRtArgs_cons hcEv (evalRtArgs_nil ρ)))
    (hΓ.rt hsig (Runtime.Spec.Strings.has_lcnf_string_push rtC0CoreEnv_sat_strings _ _ _ _ hspec))
    (fun _ _ _ _ h => h) (rtCall1_h64_cont hk)

private theorem stringPosOp_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg sArg iArg eArg : LArg} {op rw : Nat}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt s idxV endV : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hop : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5)
    (hrun : (rtCall1 rtArg "lcnf_string_pos_op" [imm64 op, sArg, iArg, eArg] rw k).run n =
      .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hsId : argIdsBelow sArg n) (hsEv : EvalRtArg ρ sArg s)
    (hiId : argIdsBelow iArg n) (hiEv : EvalRtArg ρ iArg idxV)
    (heId : argIdsBelow eArg n) (heEv : EvalRtArg ρ eArg endV)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hpre : ∃ (idx : Nat) (hk : idx < σ.objs.length),
      let sObj := σ.objs[idx]'hk
      let objs := σ.objs.eraseIdx idx
      sObj.addr = s ∧ StrCanon sObj ∧
      (∀ o ∈ objs, o.Wf) ∧
      let bs := strPayload sObj
      if BitVec.ofNat 64 op = 3#64 then
        let range := strPosExtractRange bs idxV endV
        let b := range.1
        let e := range.2
        let sub := if b < e then (bs.take e).drop b else []
        let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
        canAllocBytes σ.st (strAllocBytes (sub.length + 1)) ∧
        ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
          StrCanon rObj →
          K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
      else if BitVec.ofNat 64 op = 1#64 ∧
          ((idxV &&& 1#64) = 0#64 ∨ idxV = 0xffffffffffffffff#64) then
        let nextK (newLimbs : List (BitVec 64)) : Prop :=
          if 33554429 < newLimbs.length then X panicCapCode σ
          else
            canAllocBytes σ.st (mpzAllocBytes newLimbs.length) ∧
            ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
              let rObj := mkMpzObj r 1#32 newLimbs
              MpzCanon rObj →
              K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
        if (idxV &&& 1#64) = 0#64 then
          ∃ iObj ∈ objs, iObj.addr = idxV ∧ MpzCanon iObj ∧
            nextK (Runtime.Spec.Strings.mpzLimbsSucc (iObj.limbs.take iObj.arrSize))
        else
          nextK [0x8000000000000000#64]
      else
        K ⟨.bits rw, (strPosOpVal (BitVec.ofNat 64 op) bs idxV endV).setWidth rw⟩ σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec rw) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' (.bits rw) r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits rw, res⟩ σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨idx, hidx, ha, hc, hwf, hbody⟩
  dsimp only at hbody
  let sObj := σ.objs[idx]'hidx
  let objs := σ.objs.eraseIdx idx
  have hm' : (rtC0Inv rt σ.st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ rtScrFrame rt σ R) mem :=
    hm_rt_erase hidx hm
  let P : Post [i64] := fun (res, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K ⟨.bits rw, res.setWidth rw⟩ σ'
  have hspec : lcnfStringPosOpSpec (rt, BitVec.ofNat 64 op, s, idxV, endV, ()) mem P XT := by
    refine ⟨σ.st, sObj, objs, rtScrFrame rt σ R, ha, hc, hwf, hm', ?_⟩
    dsimp only
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (
      rw [ite_eq_right (fun h => absurd h.1 (by decide)), ite_eq_left (by decide)]
      rw [ite_eq_right (by decide), ite_eq_right (fun h => absurd h.1 (by decide))] at hbody
      exact fun m' hmObj => ⟨σ, hinv, by
        rw [hstate_mem_unfold, lcnfHeap_eraseIdx σ.objs hidx]
        exact sep_cast hmObj (by dsimp only [sObj, objs, rtScrFrame]; ac_rfl), hbody⟩)
    · have mpzStep : ∀ newLimbs : List (BitVec 64),
          (if 33554429 < newLimbs.length then X panicCapCode σ
          else
            canAllocBytes σ.st (mpzAllocBytes newLimbs.length) ∧
            ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
              let rObj := mkMpzObj r 1#32 newLimbs
              MpzCanon rObj →
              K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }) →
          Runtime.Spec.Strings.mpzAllocPost rt σ.st sObj objs (rtScrFrame rt σ R) newLimbs
            mem P XT := by
        intro newLimbs hb
        dsimp only [Runtime.Spec.Strings.mpzAllocPost]
        by_cases hbig : 33554429 < newLimbs.length
        · rw [ite_eq_left hbig] at hb ⊢
          exact hX panicCapCode σ hb mem hm
        · rw [ite_eq_right hbig] at hb ⊢
          rcases hb with ⟨hneed, hpost⟩
          refine ⟨hneed, fun r st' m' hr0 hr8 hpm hrem hcan hmObj => ?_⟩
          let rObj := mkMpzObj r 1#32 newLimbs
          let σ' : HState := { σ with st := st', objs := rObj :: σ.objs }
          have hmPost : (σ'.mem rt ⋆ R) m' := by
            rw [hstate_mem_unfold]; dsimp only [σ']
            rw [lcnfHeap.eq_2, lcnfHeap_eraseIdx σ.objs hidx]
            exact sep_cast hmObj (by dsimp only [rObj, sObj, objs, rtScrFrame]; ac_rfl)
          exact ⟨σ', hinv_of_preservesMeta hinv hpm, hmPost, hpost r st' hr0 hr8 hpm hrem hcan⟩
      by_cases hmpz : (idxV &&& 1#64) = 0#64 ∨ idxV = 0xffffffffffffffff#64
      · rw [ite_eq_left ⟨rfl, hmpz⟩]
        rw [ite_eq_right (by decide), ite_eq_left ⟨rfl, hmpz⟩] at hbody
        by_cases hev : (idxV &&& 1#64) = 0#64
        · rw [ite_eq_left hev] at hbody ⊢
          rcases hbody with ⟨iObj, hiMem, hiAddr, hiCanon, hb⟩
          exact ⟨iObj, hiMem, hiAddr, hiCanon, mpzStep _ hb⟩
        · rw [ite_eq_right hev] at hbody ⊢
          exact mpzStep _ hbody
      · rw [ite_eq_right (fun h => hmpz h.2), ite_eq_left (Or.inr (Or.inl rfl))]
        rw [ite_eq_right (by decide), ite_eq_right (fun h => hmpz h.2)] at hbody
        exact fun m' hmObj => ⟨σ, hinv, by
          rw [hstate_mem_unfold, lcnfHeap_eraseIdx σ.objs hidx]
          exact sep_cast hmObj (by dsimp only [sObj, objs, rtScrFrame]; ac_rfl), hbody⟩
    · rw [ite_eq_right (fun h => absurd h.1 (by decide)),
        ite_eq_right (by decide), ite_eq_left rfl]
      rw [ite_eq_left rfl] at hbody
      rcases hbody with ⟨hneed, hpost⟩
      refine ⟨hneed, fun r st' m' hr0 hr8 hpm hrem hcan hmObj => ?_⟩
      let bs := strPayload sObj
      let range := strPosExtractRange bs idxV endV
      let b := range.1
      let eP := range.2
      let sub := if b < eP then (bs.take eP).drop b else []
      let subLen := if b < eP then utf8CountFrom (bs.take eP) b else 0
      let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
      let σ' : HState := { σ with st := st', objs := rObj :: σ.objs }
      have hmPost : (σ'.mem rt ⋆ R) m' := by
        rw [hstate_mem_unfold]; dsimp only [σ']
        rw [lcnfHeap.eq_2, lcnfHeap_eraseIdx σ.objs hidx]
        exact sep_cast hmObj
          (by dsimp only [rObj, bs, range, b, eP, sub, subLen, sObj, objs, rtScrFrame]; ac_rfl)
      exact ⟨σ', hinv_of_preservesMeta hinv hpm, hmPost, hpost r st' hr0 hr8 hpm hrem hcan⟩
  have hsig : ("lcnf_string_pos_op", [i64, i64, i64, i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  have hids : ∀ a ∈ [imm64 op, sArg, iArg, eArg], argIdsBelow a n := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact argIdsBelow_imm _ _ _
    · exact hsId
    · exact hiId
    · exact heId
  refine rtCall1_wp hrun hrt hnrt hids
    (evalRtArgs_cons (evalRtArg_imm64 ρ op) (evalRtArgs_cons hsEv
      (evalRtArgs_cons hiEv (evalRtArgs_cons heEv (evalRtArgs_nil ρ)))))
    (hΓ.rt hsig (Runtime.Spec.Strings.has_lcnf_string_pos_op rtC0CoreEnv_sat_strings _ _ _ _ hspec))
    (fun _ _ _ _ h => h) ?_
  exact rtCall1_hrw_cont hk

private abbrev strToListMatch (ws : Word) (K : HPost) (σ : HState) : Prop :=
  match ws.toBV64? with
  | none => False
  | some s =>
    ∃ sObj ∈ σ.objs, sObj.addr = s ∧ StrCanon sObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
      (sObj.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧ lcnfHeapClosed σ.objs ∧
        RcSound s σ.objs) ∧
      let cps := utf8DecodeFrom (strPayload sObj) 0
      24 * cps.length ≤ σ.st.rem ∧
      ∀ res st' resObjs objs',
        st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        ExclListMem res cps resObjs → DecObjRel s σ.objs objs' →
        K (Word.i64 res) { σ with st := st', objs := resObjs ++ objs' }

private abbrev strMkMatch (wcs : Word) (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match wcs.toBV64? with
  | none => False
  | some cs =>
    ∃ cps, IsListInHeap σ.objs cs cps ∧ (∀ o ∈ σ.objs, o.Wf) ∧
      (cs ≠ 1#64 → ∃ o ∈ σ.objs, o.addr = cs ∧
        (o.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧
          lcnfHeapClosed σ.objs ∧ RcSound cs σ.objs)) ∧
      let bs := utf8EncodeList cps
      if strMaxCap ≤ bs.length then X panicCapCode σ
      else
        canAllocBytes σ.st (strAllocBytes (bs.length + 1)) ∧
        ∀ r st' objs',
          r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          let rObj := mkStrObj r 1#32 (bs.length + 1) bs (cps.length % 2 ^ 64)
          StrCanon rObj → DecObjRel cs σ.objs objs' →
          K (Word.i64 r) { σ with st := st', objs := rObj :: objs' }

private theorem hStrExt_push {ws wc : Word} {K : HPost} {X : HXPost} {σ : HState} :
    HStringPrimExtWp ["push"] [ws, wc] K X σ =
      match ws.toBV64?, wc.toBits? 32 with
      | some s, some c =>
        ∃ (k : Nat) (hk : k < σ.objs.length),
          let sObj := σ.objs[k]'hk
          sObj.addr = s ∧ StrCanon sObj ∧
          let bs := strPayload sObj ++ utf8EncodeBytes c.toNat
          if strMaxCap ≤ bs.length then X panicCapCode σ
          else
            let inPlace := sObj.rc = 1#32 ∧ bs.length + 1 ≤ sObj.cap
            let newCap := if inPlace then sObj.cap else strGrowCap sObj.rc sObj.cap (bs.length + 1)
            (¬ inPlace → canAllocBytes σ.st (strAllocBytes newCap) ∧
              (sObj.rc = 1#32 → 1 ≤ σ.st.workCap)) ∧
            ∀ r st',
              r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
              (inPlace → r = s ∧ st' = σ.st) →
              let rObj := mkStrObj r 1#32 newCap bs ((sObj.strLen + 1) % 2 ^ 64)
              StrCanon rObj →
              let objs' :=
                if sObj.rc = 1#32 then σ.objs.set k rObj
                else rObj :: σ.objs.set k (sObj.withRc (decNonExclRc sObj.rc))
              K (Word.i64 r) { σ with st := st', objs := objs' }
      | _, _ => False := rfl

private theorem hStrExt_compare {w1 w2 : Word} {K : HPost} {X : HXPost} {σ : HState} :
    HStringPrimExtWp ["compare"] [w1, w2] K X σ =
      match w1.toBV64?, w2.toBV64? with
      | some s1, some s2 =>
        if s1 = s2 then K (Word.i8 ((strCmpOpVal 2#64 [] []).setWidth 8)) σ
        else ∃ s1Obj ∈ σ.objs, s1Obj.addr = s1 ∧ StrCanon s1Obj ∧
          ∃ s2Obj ∈ σ.objs, s2Obj.addr = s2 ∧ StrCanon s2Obj ∧
            K (Word.i8 ((strCmpOpVal 2#64 (strPayload s1Obj) (strPayload s2Obj)).setWidth 8)) σ
      | _, _ => False := rfl

private theorem hStrExt_other_false {parts : List String} {ws : List Word}
    {K : HPost} {X : HXPost} {σ : HState}
    (h1 : parts ≠ ["toListImpl"] ∧ parts ≠ ["data"])
    (h2 : parts ≠ ["ofList"] ∧ parts ≠ ["mk"])
    (h3 : parts ≠ ["push"])
    (h4 : parts ≠ ["compare"])
    (h5 : parts ≠ ["get"] ∧ parts ≠ ["get!"] ∧ parts ≠ ["Internal", "get"] ∧
      parts ≠ ["Pos", "Raw", "get"] ∧ parts ≠ ["Pos", "Raw", "get!"])
    (h6 : parts ≠ ["get'"] ∧ parts ≠ ["decodeChar"] ∧ parts ≠ ["Pos", "Raw", "get'"])
    (h7 : parts ≠ ["next"] ∧ parts ≠ ["Internal", "next"] ∧ parts ≠ ["Pos", "Raw", "next"])
    (h8 : parts ≠ ["Pos", "next"] ∧ parts ≠ ["Pos", "Raw", "next'"])
    (h9 : parts ≠ ["atEnd"] ∧ parts ≠ ["Internal", "atEnd"] ∧ parts ≠ ["Pos", "Raw", "atEnd"])
    (h10 : parts ≠ ["getUTF8Byte"] ∧ parts ≠ ["getUtf8Byte"] ∧
      parts ≠ ["Internal", "getUTF8Byte"])
    (h11 : parts ≠ ["Pos", "Raw", "isValid"])
    (h12 : parts ≠ ["extract"] ∧ parts ≠ ["Internal", "extract"] ∧
      parts ≠ ["Pos", "Raw", "extract"])
    (hwp : HStringPrimExtWp parts ws K X σ) : False := by
  unfold HStringPrimExtWp HStringPrimExtWp.match_3 at hwp
  rcases parts with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩
  · dsimp only [isPrimName._sparseCasesOn_1] at hwp
  · simp only [ne_eq, List.cons.injEq, and_true] at h1 h2 h3 h4 h5 h6 h7 h9 h10 h12
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
    exfalso; revert hwp
    repeat first
      | exact False.elim
      | (refine dite_true_false
          (fun hc h => by
            first
              | exact h1.1 hc | exact h1.2 hc | exact h2.1 hc | exact h2.2 hc
              | exact h3 hc | exact h4 hc | exact h5.1 hc | exact h5.2.1 hc
              | exact h6.1 hc | exact h6.2.1 hc | exact h7.1 hc | exact h9.1 hc
              | exact h10.1 hc | exact h10.2.1 hc | exact h12.1 hc
              | (subst hc; cases h))
          (fun _ => ?_))
  · simp only [ne_eq, List.cons.injEq, and_true, not_and] at h5 h7 h8 h9 h10 h12
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
    exfalso; revert hwp
    repeat first
      | exact False.elim
      | (refine dite_true_false
          (fun hc h => by
            subst hc; revert h
            repeat first
              | exact False.elim
              | (refine dite_true_false
                  (fun hc2 h2 => by
                    first
                      | exact h5.2.2.1 rfl hc2 | exact h7.2.1 rfl hc2 | exact h9.2.1 rfl hc2
                      | exact h10.2.2 rfl hc2 | exact h12.2.1 rfl hc2 | exact h8.1 rfl hc2
                      | (subst hc2; cases h2))
                  (fun _ => ?_)))
          (fun _ => ?_))
  · simp only [ne_eq, List.cons.injEq, and_true, not_and] at h5 h6 h7 h8 h9 h11 h12
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
    exfalso; revert hwp
    repeat first
      | exact False.elim
      | (refine dite_true_false
          (fun hc h => by
            subst hc; revert h
            repeat first
              | exact False.elim
              | (refine dite_true_false
                  (fun hc2 h2 => by
                    subst hc2; revert h2
                    repeat first
                      | exact False.elim
                      | (refine dite_true_false
                          (fun hc3 h3 => by
                            first
                              | exact h5.2.2.2.1 rfl rfl hc3 | exact h5.2.2.2.2 rfl rfl hc3
                              | exact h6.2.2 rfl rfl hc3 | exact h7.2.2 rfl rfl hc3
                              | exact h8.2 rfl rfl hc3 | exact h9.2.2 rfl rfl hc3
                              | exact h11 rfl rfl hc3 | exact h12.2.2 rfl rfl hc3
                              | (subst hc3; cases h3))
                          (fun _ => ?_)))
                  (fun _ => ?_)))
          (fun _ => ?_))
  · dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
    exfalso; revert hwp
    repeat first
      | exact False.elim
      | (refine dite_true_false
          (fun hc h => by
            subst hc; revert h
            repeat first
              | exact False.elim
              | (refine dite_true_false
                  (fun hc2 h2 => by
                    subst hc2; revert h2
                    repeat first
                      | exact False.elim
                      | (refine dite_true_false
                          (fun hc3 h3 => by subst hc3; cases h3)
                          (fun _ => ?_)))
                  (fun _ => ?_)))
          (fun _ => ?_))

public theorem stringPrimExt_sound {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg : LArg} {parts : List String} {args : List LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {ws : List Word} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (stringPrim rtArg parts args k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hargsIds : ∀ a ∈ args, argIdsBelow a n) (hargsEv : EvalWordArgs ρ args ws)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hwp : HStringPrimExtWp parts ws K X σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv) (nr nk rw : Nat)
        (vr : BitVec rw) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρ → JEnvAgreeBelow n J' J →
      LArg.eval ρ' (.bits rw) r = some vr → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits rw, vr⟩ σ' → LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  have hpos2 : ∀ (op rw : Nat) (hop : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5)
      (sArg iArg : LArg) (restA : List LArg) (ws0 wi : Word) (restW : List Word),
      args = sArg :: iArg :: restA → ws = ws0 :: wi :: restW →
      (rtCall1 rtArg "lcnf_string_pos_op" [imm64 op, sArg, iArg, imm64 0] rw k).run n =
        .ok (e, n') →
      hStrPosOpBody (BitVec.ofNat 64 op) rw ws0 wi (Word.i64 0#64) K X σ →
      LExpr.wp Γ QT XT e ρ J mem := by
    intro op rw hop sArg iArg restA ws0 wi restW ha hw hr1 hp'
    rw [ha] at hargsIds hargsEv; rw [hw] at hargsEv
    dsimp only [hStrPosOpBody] at hp'
    cases hws : ws0.toBV64? with
    | none => rw [hws] at hp'; ns_reduce_opt at hp'; cases hp'
    | some s =>
    rw [hws] at hp'
    cases hwi : wi.toBV64? with
    | none => rw [hwi] at hp'; ns_reduce_opt at hp'; cases hp'
    | some idxV =>
    rw [hwi] at hp'; ns_reduce_opt at hp'
    rw [show (Word.i64 0#64).toBV64? = some 0#64 from rfl] at hp'
    ns_reduce_opt at hp'
    exact stringPosOp_rtCall1_wp hΓ hop hr1 hrt hnrt
      (hargsIds sArg List.mem_cons_self)
      ((hargsEv.2 (sArg, ws0) List.mem_cons_self).toRtArgBV64 hws)
      (hargsIds iArg (List.mem_cons_of_mem _ List.mem_cons_self))
      ((hargsEv.2 (iArg, wi) (List.mem_cons_of_mem _ List.mem_cons_self)).toRtArgBV64 hwi)
      (argIdsBelow_imm _ _ _) (evalRtArg_imm64 ρ 0) hinv hm hX hp'
      fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
      hk r ek ρ' J nr n' rw res σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl n J) hrEv hinv' hm' hK
  have hextract : ∀ (sArg bArg eArg : LArg) (ws0 wb we : Word),
      (rtCall1 rtArg "lcnf_string_pos_op" [imm64 3, sArg, bArg, eArg] 64 k).run n =
        .ok (e, n') →
      argIdsBelow sArg n → argIdsBelow bArg n → argIdsBelow eArg n →
      EvalWordArg ρ sArg ws0 → EvalWordArg ρ bArg wb → EvalWordArg ρ eArg we →
      hStrPosOpBody 3#64 64 ws0 wb we K X σ →
      LExpr.wp Γ QT XT e ρ J mem := by
    intro sArg bArg eArg ws0 wb we hr1 hsId hbId heId hsW hbW heW hp'
    dsimp only [hStrPosOpBody] at hp'
    cases hws : ws0.toBV64? with
    | none => rw [hws] at hp'; ns_reduce_opt at hp'; cases hp'
    | some s =>
    rw [hws] at hp'
    cases hwb : wb.toBV64? with
    | none => rw [hwb] at hp'; ns_reduce_opt at hp'; cases hp'
    | some bv =>
    rw [hwb] at hp'
    cases hwe : we.toBV64? with
    | none => rw [hwe] at hp'; ns_reduce_opt at hp'; cases hp'
    | some ev =>
    rw [hwe] at hp'; ns_reduce_opt at hp'
    exact stringPosOp_rtCall1_wp hΓ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hr1 hrt hnrt
      hsId (hsW.toRtArgBV64 hws) hbId (hbW.toRtArgBV64 hwb) heId (heW.toRtArgBV64 hwe)
      hinv hm hX hp'
      fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
      hk r ek ρ' J nr n' 64 res σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl n J) hrEv hinv' hm' hK
  by_cases h1 : parts = ["toListImpl"] ∨ parts = ["data"]
  · rcases h1 with rfl | rfl <;> (
      rcases ws with _ | ⟨ws0, _ | _⟩ <;> try exact False.elim hwp
      rcases args with _ | ⟨sArg, _ | _⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
      have hsId := hargsIds sArg List.mem_cons_self
      have hsW := hargsEv.2 (sArg, ws0) List.mem_cons_self
      rw [show HStringPrimExtWp _ [ws0] K X σ = strToListMatch ws0 K σ from rfl] at hwp
      dsimp only [strToListMatch] at hwp
      cases hws : ws0.toBV64? with
      | none => rw [hws] at hwp; ns_reduce_opt at hwp; cases hwp
      | some s =>
      rw [hws] at hwp; ns_reduce_opt at hwp
      unfold stringPrim at hrun
      exact stringToList_rtCall1_wp hΓ hrun hrt hnrt hsId (hsW.toRtArgBV64 hws) hinv hm hwp
        fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
        hk r ek ρ' J nr n' 64 res σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl n J) hrEv hinv' hm' hK)
  by_cases h2 : parts = ["ofList"] ∨ parts = ["mk"]
  · rcases h2 with rfl | rfl <;> (
      rcases ws with _ | ⟨wcs, _ | _⟩ <;> try exact False.elim hwp
      rcases args with _ | ⟨csArg, _ | _⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
      have hcsId := hargsIds csArg List.mem_cons_self
      have hcsW := hargsEv.2 (csArg, wcs) List.mem_cons_self
      rw [show HStringPrimExtWp _ [wcs] K X σ = strMkMatch wcs K X σ from rfl] at hwp
      dsimp only [strMkMatch] at hwp
      cases hwcs : wcs.toBV64? with
      | none => rw [hwcs] at hwp; ns_reduce_opt at hwp; cases hwp
      | some cs =>
      rw [hwcs] at hwp; ns_reduce_opt at hwp
      unfold stringPrim at hrun
      exact stringMk_rtCall1_wp hΓ hrun hrt hnrt hcsId (hcsW.toRtArgBV64 hwcs) hinv hm hX hwp
        fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
        hk r ek ρ' J nr n' 64 res σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl n J) hrEv hinv' hm' hK)
  by_cases h3 : parts = ["push"]
  · subst h3
    rcases ws with _ | ⟨ws0, _ | ⟨wc, _ | _⟩⟩ <;> try exact False.elim hwp
    rcases args with _ | ⟨sArg, _ | ⟨cArg, _ | _⟩⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
    have hsId := hargsIds sArg List.mem_cons_self
    have hcId := hargsIds cArg (List.mem_cons_of_mem _ List.mem_cons_self)
    have hsW := hargsEv.2 (sArg, ws0) List.mem_cons_self
    have hcW := hargsEv.2 (cArg, wc) (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hStrExt_push] at hwp
    cases hws : ws0.toBV64? with
    | none => rw [hws] at hwp; ns_reduce_opt at hwp; cases hwp
    | some s =>
    rw [hws] at hwp
    cases hwc : wc.toBits? 32 with
    | none => rw [hwc] at hwp; ns_reduce_opt at hwp; cases hwp
    | some c32 =>
    rw [hwc] at hwp; ns_reduce_opt at hwp
    have hcRt : EvalRtArg ρ cArg (c32.setWidth 64) := by
      rw [← evalWordArg_zext64_of_toBits hwc]; exact hcW.toRtArg
    unfold stringPrim at hrun
    exact stringPush_rtCall1_wp hΓ hrun hrt hnrt hsId (hsW.toRtArgBV64 hws) hcId hcRt
      hinv hm hX hwp fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
      hk r ek ρ' J nr n' 64 res σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl n J) hrEv hinv' hm' hK
  by_cases h4 : parts = ["compare"]
  · subst h4
    rcases ws with _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩ <;> try exact False.elim hwp
    rcases args with _ | ⟨s1Arg, _ | ⟨s2Arg, _ | _⟩⟩ <;>
      try (have hl := hargsEv.1; simp at hl; done)
    have hs1Id := hargsIds s1Arg List.mem_cons_self
    have hs2Id := hargsIds s2Arg (List.mem_cons_of_mem _ List.mem_cons_self)
    have hs1W := hargsEv.2 (s1Arg, w1) List.mem_cons_self
    have hs2W := hargsEv.2 (s2Arg, w2) (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hStrExt_compare] at hwp
    cases hw1 : w1.toBV64? with
    | none => rw [hw1] at hwp; ns_reduce_opt at hwp; cases hwp
    | some s1 =>
    rw [hw1] at hwp
    cases hw2 : w2.toBV64? with
    | none => rw [hw2] at hwp; ns_reduce_opt at hwp; cases hwp
    | some s2 =>
    rw [hw2] at hwp; ns_reduce_opt at hwp
    unfold stringPrim at hrun
    exact stringCmpOp_rtCall1_wp hΓ (Or.inr (Or.inr rfl)) hrun hrt hnrt hs1Id
      (hs1W.toRtArgBV64 hw1) hs2Id (hs2W.toRtArgBV64 hw2) hinv hm hwp
      fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
      hk r ek ρ' J nr n' 8 res σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl n J) hrEv hinv' hm' hK
  by_cases h5 : parts = ["get"] ∨ parts = ["get!"] ∨ parts = ["Internal", "get"] ∨
      parts = ["Pos", "Raw", "get"] ∨ parts = ["Pos", "Raw", "get!"]
  · rcases h5 with rfl | rfl | rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim hwp
      rcases args with _ | ⟨sArg, _ | ⟨iArg, _ | _⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      rw [show HStringPrimExtWp _ [ws0, wi] K X σ =
        hStrPosOpBody (BitVec.ofNat 64 0) 32 ws0 wi (Word.i64 0#64) K X σ from rfl] at hwp
      unfold stringPrim at hrun
      exact hpos2 0 32 (Or.inl rfl) sArg iArg _ ws0 wi _ rfl rfl hrun hwp)
  by_cases h6 : parts = ["get'"] ∨ parts = ["decodeChar"] ∨ parts = ["Pos", "Raw", "get'"]
  · rcases h6 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim hwp
      rcases args with _ | ⟨sArg, _ | ⟨iArg, _ | ⟨a2, _ | _⟩⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      rw [show HStringPrimExtWp _ [ws0, wi, w2] K X σ =
        hStrPosOpBody (BitVec.ofNat 64 0) 32 ws0 wi (Word.i64 0#64) K X σ from rfl] at hwp
      unfold stringPrim at hrun
      exact hpos2 0 32 (Or.inl rfl) sArg iArg _ ws0 wi _ rfl rfl hrun hwp)
  by_cases h7 : parts = ["next"] ∨ parts = ["Internal", "next"] ∨ parts = ["Pos", "Raw", "next"]
  · rcases h7 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim hwp
      rcases args with _ | ⟨sArg, _ | ⟨iArg, _ | _⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      rw [show HStringPrimExtWp _ [ws0, wi] K X σ =
        hStrPosOpBody (BitVec.ofNat 64 1) 64 ws0 wi (Word.i64 0#64) K X σ from rfl] at hwp
      unfold stringPrim at hrun
      exact hpos2 1 64 (Or.inr (Or.inl rfl)) sArg iArg _ ws0 wi _ rfl rfl hrun hwp)
  by_cases h8 : parts = ["Pos", "next"] ∨ parts = ["Pos", "Raw", "next'"]
  · rcases h8 with rfl | rfl <;> (
      rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim hwp
      rcases args with _ | ⟨sArg, _ | ⟨iArg, _ | ⟨a2, _ | _⟩⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      rw [show HStringPrimExtWp _ [ws0, wi, w2] K X σ =
        hStrPosOpBody (BitVec.ofNat 64 1) 64 ws0 wi (Word.i64 0#64) K X σ from rfl] at hwp
      unfold stringPrim at hrun
      exact hpos2 1 64 (Or.inr (Or.inl rfl)) sArg iArg _ ws0 wi _ rfl rfl hrun hwp)
  by_cases h9 : parts = ["atEnd"] ∨ parts = ["Internal", "atEnd"] ∨ parts = ["Pos", "Raw", "atEnd"]
  · rcases h9 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim hwp
      rcases args with _ | ⟨sArg, _ | ⟨iArg, _ | _⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      rw [show HStringPrimExtWp _ [ws0, wi] K X σ =
        hStrPosOpBody (BitVec.ofNat 64 2) 8 ws0 wi (Word.i64 0#64) K X σ from rfl] at hwp
      unfold stringPrim at hrun
      exact hpos2 2 8 (Or.inr (Or.inr (Or.inl rfl))) sArg iArg _ ws0 wi _ rfl rfl hrun hwp)
  by_cases h10 : parts = ["getUTF8Byte"] ∨ parts = ["getUtf8Byte"] ∨
      parts = ["Internal", "getUTF8Byte"]
  · rcases h10 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim hwp
      rcases args with _ | ⟨sArg, _ | ⟨iArg, _ | ⟨a2, _ | _⟩⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      rw [show HStringPrimExtWp _ [ws0, wi, w2] K X σ =
        hStrPosOpBody (BitVec.ofNat 64 4) 8 ws0 wi (Word.i64 0#64) K X σ from rfl] at hwp
      unfold stringPrim at hrun
      exact hpos2 4 8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        sArg iArg _ ws0 wi _ rfl rfl hrun hwp)
  by_cases h11 : parts = ["Pos", "Raw", "isValid"]
  · subst h11
    rcases ws with _ | ⟨ws0, _ | ⟨wi, _ | _⟩⟩ <;> try exact False.elim hwp
    rcases args with _ | ⟨sArg, _ | ⟨iArg, _ | _⟩⟩ <;>
      try (have hl := hargsEv.1; simp at hl; done)
    rw [show HStringPrimExtWp ["Pos", "Raw", "isValid"] [ws0, wi] K X σ =
      hStrPosOpBody (BitVec.ofNat 64 5) 8 ws0 wi (Word.i64 0#64) K X σ from rfl] at hwp
    unfold stringPrim at hrun
    exact hpos2 5 8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      sArg iArg _ ws0 wi _ rfl rfl hrun hwp
  by_cases h12 : parts = ["extract"] ∨ parts = ["Internal", "extract"] ∨
      parts = ["Pos", "Raw", "extract"]
  · rcases h12 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨ws0, _ | ⟨wb, _ | ⟨we, _ | _⟩⟩⟩ <;> try exact False.elim hwp
      rcases args with _ | ⟨sArg, _ | ⟨bArg, _ | ⟨eArg, _ | _⟩⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      rw [show HStringPrimExtWp _ [ws0, wb, we] K X σ =
        hStrPosOpBody 3#64 64 ws0 wb we K X σ from rfl] at hwp
      unfold stringPrim at hrun
      exact hextract sArg bArg eArg ws0 wb we hrun
        (hargsIds sArg List.mem_cons_self)
        (hargsIds bArg (List.mem_cons_of_mem _ List.mem_cons_self))
        (hargsIds eArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (hargsEv.2 (sArg, ws0) List.mem_cons_self)
        (hargsEv.2 (bArg, wb) (List.mem_cons_of_mem _ List.mem_cons_self))
        (hargsEv.2 (eArg, we) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        hwp)
  simp only [not_or] at h1 h2 h5 h6 h7 h8 h9 h10 h12
  exact False.elim (hStrExt_other_false h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hwp)

end LeanQbe.T.LeanLCNF.Sem
