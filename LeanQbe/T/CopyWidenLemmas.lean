module

public import LeanQbe.T.CopyWiden
public import LeanQbe.T.CopyWidenLemmas0
public import LeanQbe.T.CopyWidenLemmas2
public import LeanQbe.T.Module
import LeanQbe.T.CopyWidenLemmas1
import LeanQbe.T.CopyWidenLemmas3
import LeanQbe.T.CopyWidenLemmas3b
import LeanQbe.T.ZeroPeelLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.GroupLfpLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.PassFlatKit
import Kraken.Mem

/-!
# Soundness & Well-Formedness of `LeanQbe.T.CopyWiden`

Proves:
* Multi-stream 2x wide body WP (`emitWideCopyStreams_wp`, `mkCopyWideBody_multi_wp`) and
  single-stream 32B forward-overlap + poison wide body WP (`mkCopyWideBody_single_wp`).
* Sunk wide-entry leaf (`mkWideEntryLeaf_wp`) and runtime guard refinement
  (`mkPairChecksTup_wp`, `emitGuardInterval_wp`, `emitGuardIntervalCached_wp`,
  `mkCopyBoundsMulti_wp`, `mkCopyBounds_wp`, `mkCopyWideWrapper_wp`, `widenCopySingle_wp`).
* Bottom-up `TFlat` pass soundness (`copyWidenTF_wp`) and top-level closed-function / module
  contracts (`Func.copyWidenWith_spec`, `Func.copyWiden_wf`, `Func.copyWiden_spec`,
  `Func.copyWiden_callsOk`, `Fn.copyWiden_wf`, `Fn.copyWiden_spec`, `Fn.copyWiden_callsOk`,
  `Module.copyWiden_ok`).
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std Std.ExtHashMap
open TFlatShiftKit
open ZeroPeel
open PassFlatKit (pushTup_singleton)

namespace CopyWiden

private theorem evalBits_ule {n : Nat} (a b : BitVec n) :
    CmpOp.evalBits .ule a b = a.ule b := rfl

/-! ## Section 1: Precomputed `limit` Latch & Multi-Stream Wide Body WP -/

private theorem denoteArg_limit {w : Nat} {isTwo : Bool}
    {ivs : Tup Val (ivSig w isTwo)} {lim : BitVec w}
    {vsRest : List ((t : Ty) × Val t)} :
    denoteArg (pushTup ivs (⟨.bits w, lim⟩ :: vsRest)) (.var (numIVs isTwo)) =
      some (.var (t := .bits w) lim) := by
  cases isTwo with
  | false =>
    cases ivs with | mk v0 u =>
    cases u
    change denoteArg (⟨.bits w, v0⟩ :: ⟨.bits w, lim⟩ :: vsRest) (.var 1) =
      some (.var (t := .bits w) lim)
    dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
  | true =>
    cases ivs with | mk v0 r =>
    cases r with | mk v1 u =>
    cases u
    change denoteArg (⟨.bits w, v1⟩ :: ⟨.bits w, v0⟩ :: ⟨.bits w, lim⟩ :: vsRest) (.var 2) =
      some (.var (t := .bits w) lim)
    dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]

private theorem ule_limit_iff {w : Nat} {iv bnd : BitVec w} {stride rem : Nat}
    (hStW : stride < 2 ^ w) (hStBnd : stride ≤ bnd.toNat)
    (hle : iv ≤ bnd) (hrem : (bnd - iv).toNat = rem) :
    iv.ule (bnd - BitVec.ofNat w stride) = decide (stride ≤ rem) := by
  have hleN : iv.toNat ≤ bnd.toNat := BitVec.le_def.mp hle
  have hsub : (bnd - iv).toNat = bnd.toNat - iv.toNat := BitVec.toNat_sub_of_le hle
  have hstLe : BitVec.ofNat w stride ≤ bnd := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStW]; exact hStBnd
  have hlim : (bnd - BitVec.ofNat w stride).toNat = bnd.toNat - stride := by
    rw [BitVec.toNat_sub_of_le hstLe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStW]
  simp only [BitVec.ule, hlim]
  exact decide_eq_decide.mpr (by omega)

private theorem evalCopyStreams_singleton_is64 {vs : List ((t : Ty) × Val t)}
    {st : CopyStream} {cs : ConcCopyStream}
    (hEv : evalCopyStreams vs [st] = some [cs]) : cs.is64 = st.is64 := by
  dsimp only [evalCopyStreams, evalCopyStream] at hEv
  cases hs : evalAddrSpec vs st.src with
  | none => simp [hs] at hEv
  | some sp =>
    rw [hs] at hEv; simp only [Option.bind_eq_bind, Option.bind_some] at hEv
    cases hd : evalAddrSpec vs st.dst with
    | none => simp [hd] at hEv
    | some dp =>
      rw [hd] at hEv
      simp only [Option.bind_some, Option.some.injEq, List.cons.injEq, and_true] at hEv
      subst hEv; rfl

/-- Wide destination byte intervals (`2 * elemBytes` each) for `csts` at `ivs`. -/
private def wideDstRanges (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (csts : List ConcCopyStream) : List (BitVec 64 × Nat) :=
  csts.map fun s => (s.dstPtr w isTwo ivs, 2 * s.elemBytes)

private theorem emitWideCopyStreams_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsPre vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo useVec16 : Bool} {outerShift : Nat} {JWide : Cont (ivSig w isTwo)}
    {ivs : Tup Val (ivSig w isTwo)} {m0 : Mem 64} {cAll : List ConcCopyStream}
    (ho : vsPre.length = outerShift)
    (hAllDisj : ∀ s ∈ cAll, RangeDisjFrom (wideDstRanges w isTwo ivs cAll)
      (s.srcPtr w isTwo ivs) (2 * s.elemBytes)) :
    ∀ {streams : List CopyStream} {csts : List ConcCopyStream}
      {vsLocal : List ((t : Ty) × Val t)} {d : Nat} {m : Mem 64},
      vsLocal.length = d →
      BodyVal64Ok w isTwo ivs vsLocal →
      evalCopyStreams vsOuter streams = some csts →
      (∀ s ∈ csts, s ∈ cAll) →
      CopyStep2Ok w isTwo ivs m0 csts →
      MemAgreesOutside (wideDstRanges w isTwo ivs cAll) m0 m →
      (∀ q, (m.get? q).isSome = (m0.get? q).isSome) →
      JWide (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) (applyWideCopyBytes w isTwo ivs m0 csts m) →
      wp Γ Q X (denote Val Cont (emitWideCopyStreams w isTwo useVec16 outerShift streams d)
        (vsLocal ++ pushTup ivs (vsPre ++ vsOuter)) (⟨ivSig w isTwo, JWide⟩ :: lsOuter)) m
  | [], csts, vsLocal, d, m, hd, _, hev, _, _, _, _, hJ => by
    cases hev; exact mkStepJump_wp hd hJ
  | st :: rest, csts, vsLocal, d, m, hd, hok, hev, hsub, hstep2, hagr, hdom, hJ => by
    dsimp only [evalCopyStreams] at hev
    cases hcs : evalCopyStream vsOuter st with
    | none => simp [hcs] at hev
    | some cs =>
      rw [hcs] at hev; simp only [Option.bind_eq_bind, Option.bind_some] at hev
      cases hcr : evalCopyStreams vsOuter rest with
      | none => simp [hcr] at hev
      | some cr =>
        rw [hcr] at hev; simp only [Option.bind_some, Option.some.injEq] at hev
        subst hev
        dsimp only [evalCopyStream] at hcs
        cases hsrcEv : evalAddrSpec vsOuter st.src with
        | none => simp [hsrcEv] at hcs
        | some sp =>
          rcases sp with ⟨sb, so⟩
          rw [hsrcEv] at hcs; simp only [Option.bind_eq_bind, Option.bind_some] at hcs
          cases hdstEv : evalAddrSpec vsOuter st.dst with
          | none => simp [hdstEv] at hcs
          | some dp =>
            rcases dp with ⟨db, doff⟩
            rw [hdstEv] at hcs; simp only [Option.bind_some, Option.some.injEq] at hcs
            subst hcs
            let cst0 : ConcCopyStream :=
              { is64 := st.is64, srcBase := sb, srcOff := so, srcIvIdx := st.src.ivIdx,
                dstBase := db, dstOff := doff, dstIvIdx := st.dst.ivIdx }
            have hcsIn : cst0 ∈ cAll := hsub _ (List.mem_cons_self ..)
            have hcrSub : ∀ s ∈ cr, s ∈ cAll := fun s hs => hsub s (List.mem_cons_of_mem _ hs)
            have hcsOk := hstep2 _ (List.mem_cons_self ..)
            have hcrOk : CopyStep2Ok w isTwo ivs m0 cr :=
              fun s hs => hstep2 s (List.mem_cons_of_mem _ hs)
            obtain ⟨bs2, hbs2⟩ := Option.isSome_iff_exists.mp hcsOk.1
            have hlen2 := loadBytes_length hbs2
            have hbs2M : m.loadBytes (cst0.srcPtr w isTwo ivs) (2 * cst0.elemBytes) = some bs2 :=
              (loadBytes_eq_of_agreesOutside hagr (hAllDisj _ hcsIn)).trans hbs2
            have hdstIn : (cst0.dstPtr w isTwo ivs, bs2.length) ∈
                wideDstRanges w isTwo ivs cAll := by
              rw [hlen2]; exact List.mem_map.mpr ⟨cst0, hcsIn, rfl⟩
            have hdom' : ∀ q, ((m.storeBytes (cst0.dstPtr w isTwo ivs) bs2).get? q).isSome =
                (m0.get? q).isSome := by
              intro q
              rw [storeBytes_preserves_dom m (cst0.dstPtr w isTwo ivs) bs2
                (fun j hj => by rw [hdom]; exact hcsOk.2 j (hlen2 ▸ hj)), hdom]
            have hagr' : MemAgreesOutside (wideDstRanges w isTwo ivs cAll) m0
                (m.storeBytes (cst0.dstPtr w isTwo ivs) bs2) :=
              memAgreesOutside_storeBytes hagr hdstIn
            dsimp only [applyWideCopyBytes] at hJ
            rw [hbs2] at hJ
            dsimp only [emitWideCopyStreams]
            have hshLt : st.shift < 64 := by dsimp [CopyStream.shift]; cases st.is64 <;> decide
            refine emitBodyAddr_wp hd ho hok hsrcEv hshLt
              fun vs1 srcLvl d1 hd1 hsrc1 _ hok1 => ?_
            refine emitBodyAddr_wp hd1 ho hok1 hdstEv hshLt
              fun vs2 dstLvl d2 hd2 hdst2 hext2 hok2 => ?_
            have hsrc2 := hext2 srcLvl _ hsrc1
            cases his64 : st.is64 with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              simp only [cst0, his64, ConcCopyStream.elemBytes, ConcCopyStream.srcPtr,
                ConcCopyStream.dstPtr, ConcCopyStream.shift, CopyStream.shift,
                Bool.false_eq_true, ↓reduceIte]
                at hbs2 hbs2M hlen2 hcsOk hdom' hagr' hJ hsrc2 hdst2 ⊢
              rw [denote_load_eq, denoteArg_lvl hd2 hsrc2]; dsimp only [wp]
              obtain ⟨v64, hlv64⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hbs2M
              obtain ⟨bs', hbs', _, hstEq⟩ :=
                loadVal_nonBool_spec (t := i64) (by decide) rfl hlv64
              change m.loadBytes _ (2 * 4) = some bs' at hbs'
              rw [hbs2M] at hbs'; cases hbs'
              refine ⟨v64, hlv64, ?_⟩
              rw [← List.cons_append, denote_store_eq, denoteArg_var0_app]
              have hdst3 := denoteArg_lvl (vsLocal := ⟨i64, v64⟩ :: vs2)
                (vsRest := pushTup ivs (vsPre ++ vsOuter))
                (d := d2 + 1) (by simp [hd2]) (rev_getElem?_cons hdst2)
              rw [Nat.add_sub_cancel] at hdst3
              rw [hdst3]; dsimp only [wp, arg_val_var]
              refine ⟨?_, ?_⟩
              · rw [storeOk_of_dom hdom, storeOk_iff_forall_mem]
                exact fun j hj => hcsOk.2 j hj
              · rw [hstEq]
                exact emitWideCopyStreams_wp ho hAllDisj (by simp [hd2]) (bodyVal64Ok_cons hok2)
                  hcr hcrSub hcrOk hagr' hdom' hJ
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases useVec16 with
              | true =>
                simp only [↓reduceIte]
                simp only [cst0, his64, ConcCopyStream.elemBytes, ConcCopyStream.srcPtr,
                  ConcCopyStream.dstPtr, ConcCopyStream.shift, CopyStream.shift, ↓reduceIte]
                  at hbs2 hbs2M hlen2 hcsOk hdom' hagr' hJ hsrc2 hdst2 ⊢
                rw [denote_load_eq, denoteArg_lvl hd2 hsrc2]; dsimp only [wp]
                obtain ⟨v128, hlv128⟩ :=
                  loadVal_of_loadBytes_nonBool (t := v4i32) (by decide) hbs2M
                obtain ⟨bs', hbs', _, hstEq⟩ :=
                  loadVal_nonBool_spec (t := v4i32) (by decide) rfl hlv128
                change m.loadBytes _ (2 * 8) = some bs' at hbs'
                rw [hbs2M] at hbs'; cases hbs'
                refine ⟨v128, hlv128, ?_⟩
                rw [← List.cons_append, denote_store_eq, denoteArg_var0_app]
                have hdst3 := denoteArg_lvl (vsLocal := ⟨v4i32, v128⟩ :: vs2)
                  (vsRest := pushTup ivs (vsPre ++ vsOuter))
                  (d := d2 + 1) (by simp [hd2]) (rev_getElem?_cons hdst2)
                rw [Nat.add_sub_cancel] at hdst3
                rw [hdst3]; dsimp only [wp, arg_val_var]
                refine ⟨?_, ?_⟩
                · rw [storeOk_of_dom hdom, storeOk_iff_forall_mem]
                  exact fun j hj => hcsOk.2 j hj
                · rw [hstEq]
                  exact emitWideCopyStreams_wp ho hAllDisj (by simp [hd2]) (bodyVal64Ok_cons hok2)
                    hcr hcrSub hcrOk hagr' hdom' hJ
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                simp only [cst0, his64, ConcCopyStream.elemBytes, ConcCopyStream.srcPtr,
                  ConcCopyStream.dstPtr, ConcCopyStream.shift, CopyStream.shift, ↓reduceIte]
                  at hbs2 hbs2M hlen2 hcsOk hdom' hagr' hJ hsrc2 hdst2 ⊢
                have hsplit := hbs2M
                rw [show 2 * 8 = 8 + 8 from rfl, loadBytes_add] at hsplit
                let sPtr := sb + ((ivTupVal64 w isTwo ivs st.src.ivIdx + so) <<< 3)
                let dPtr := db + ((ivTupVal64 w isTwo ivs st.dst.ivIdx + doff) <<< 3)
                cases hlb0 : m.loadBytes sPtr 8 with
                | none => rw [hlb0] at hsplit; cases hsplit
                | some bs0 =>
                  rw [hlb0] at hsplit
                  cases hlb1 : m.loadBytes (sPtr + 8#64) 8 with
                  | none => rw [hlb1] at hsplit; cases hsplit
                  | some bs1 =>
                    rw [hlb1] at hsplit
                    simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hsplit
                    have hlen0 := loadBytes_length hlb0
                    have hlen1 := loadBytes_length hlb1
                    rw [denote_load_eq, denoteArg_lvl hd2 hsrc2]; dsimp only [wp]
                    obtain ⟨v0, hlv0⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hlb0
                    obtain ⟨bs0', hbs0', _, hst0⟩ :=
                      loadVal_nonBool_spec (t := i64) (by decide) rfl hlv0
                    change m.loadBytes sPtr 8 = some bs0' at hbs0'
                    rw [hlb0] at hbs0'; cases hbs0'
                    refine ⟨v0, hlv0, ?_⟩
                    rw [← List.cons_append, wp_let_op2,
                      denoteArg_lvl (vsLocal := ⟨i64, v0⟩ :: vs2) (d := d2 + 1) (by simp [hd2])
                        (rev_getElem?_cons hsrc2)]
                    dsimp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, lift2, pushTup]
                    rw [denote_load_eq, denoteArg_var0]; dsimp only [wp]
                    obtain ⟨v1, hlv1⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hlb1
                    obtain ⟨bs1', hbs1', _, hst1⟩ :=
                      loadVal_nonBool_spec (t := i64) (by decide) rfl hlv1
                    change m.loadBytes (sPtr + 8#64) 8 = some bs1' at hbs1'
                    rw [hlb1] at hbs1'; cases hbs1'
                    refine ⟨v1, hlv1, ?_⟩
                    let vs5 := ⟨i64, v1⟩ :: ⟨i64, sPtr + 8#64⟩ :: ⟨i64, v0⟩ :: vs2
                    have hv0_5 : vs5.reverse[d2]? = some ⟨i64, v0⟩ :=
                      rev_getElem?_cons (rev_getElem?_cons (by simp [List.reverse_cons, hd2]))
                    have hdst_5 : vs5.reverse[dstLvl]? = some ⟨i64, dPtr⟩ :=
                      rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons hdst2))
                    rw [← List.cons_append, ← List.cons_append, denote_store_eq,
                      denoteArg_lvl (vsLocal := vs5) (d := d2 + 3) (by simp [vs5, hd2]) hv0_5,
                      denoteArg_lvl (vsLocal := vs5) (d := d2 + 3) (by simp [vs5, hd2]) hdst_5]
                    dsimp only [wp, arg_val_var]
                    have hstOk0 : storeOk m i64 dPtr := by
                      rw [storeOk_of_dom hdom, storeOk_iff_forall_mem]
                      exact fun j hj => hcsOk.2 j (by omega)
                    refine ⟨hstOk0, ?_⟩
                    rw [hst0]
                    have hdom0 : ∀ q, ((m.storeBytes dPtr bs0).get? q).isSome =
                        (m0.get? q).isSome := by
                      intro q
                      rw [storeBytes_preserves_dom m dPtr bs0
                        (fun j hj => by rw [hdom]; exact hcsOk.2 j (by omega)), hdom]
                    rw [wp_let_op2,
                      denoteArg_lvl (vsLocal := vs5) (d := d2 + 3) (by simp [vs5, hd2]) hdst_5]
                    dsimp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, lift2, pushTup]
                    rw [← List.cons_append, denote_store_eq]
                    let vs6 := ⟨i64, dPtr + 8#64⟩ :: vs5
                    have hv1_6 : vs6.reverse[d2 + 2]? = some ⟨i64, v1⟩ :=
                      rev_getElem?_cons (by simp [vs5, List.reverse_cons, hd2])
                    have hargV1 := denoteArg_lvl (vsLocal := vs6)
                      (vsRest := pushTup ivs (vsPre ++ vsOuter))
                      (d := d2 + 4) (by simp [vs6, vs5, hd2]) hv1_6
                    have heqIdx : d2 + 4 - 1 - (d2 + 2) = d2 + 1 + 2 - (d2 + 1 + 1) := by omega
                    rw [heqIdx] at hargV1
                    rw [hargV1, denoteArg_var0_app]; dsimp only [wp, arg_val_var]
                    have hstOk1 : storeOk (m.storeBytes dPtr bs0) i64 (dPtr + 8#64) := by
                      rw [storeOk_of_dom hdom0, storeOk_iff_forall_mem]
                      intro j hj
                      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                      exact hcsOk.2 (8 + j) (by omega)
                    refine ⟨hstOk1, ?_⟩
                    have hst01 : (m.storeBytes dPtr bs0).storeBytes (dPtr + 8#64) bs1 =
                        m.storeBytes dPtr bs2 := by
                      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 bs0.length by rw [hlen0],
                        storeBytes_append m dPtr bs0 bs1 (by rw [hlen0, hlen1]; decide), hsplit]
                    rw [hst1, hst01]
                    exact emitWideCopyStreams_wp ho hAllDisj (by simp [hd2])
                      (bodyVal64Ok_cons (bodyVal64Ok_cons (bodyVal64Ok_cons (bodyVal64Ok_cons
                        hok2))))
                      hcr hcrSub hcrOk hagr' hdom' hJ

private theorem stepDisj_of_copyDisjInv {w : Nat} {isTwo : Bool}
    {ivs : Tup Val (ivSig w isTwo)} {rem k : Nat} {cAll : List ConcCopyStream}
    (hinv : CopyDisjInv w isTwo ivs rem cAll) (hk : k < rem) :
    ∀ s ∈ cAll, RangeDisjFrom (stepDstRanges w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w k)) cAll)
      (s.srcPtr w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w k))) s.elemBytes := by
  rcases hinv with ⟨hnw, _, hst, hsd, _⟩
  intro s hs p hp i hi j hj
  rw [stepDstRanges, List.mem_map] at hp
  rcases hp with ⟨s2, hs2, rfl⟩
  have ⟨hsi1, hdi1, hsnw1, _⟩ := hst s hs
  have ⟨hsi2, hdi2, _, hdnw2⟩ := hst s2 hs2
  have ⟨hps1, _⟩ := ptr_add_step hnw hk hsi1 hdi1
  have ⟨_, hpd2⟩ := ptr_add_step hnw hk hsi2 hdi2
  rw [hps1, hpd2]
  have hsub1 : k * s.elemBytes + s.elemBytes ≤ rem * s.elemBytes := by
    have : (k + 1) * s.elemBytes ≤ rem * s.elemBytes := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have hsub2 : k * s2.elemBytes + s2.elemBytes ≤ rem * s2.elemBytes := by
    have : (k + 1) * s2.elemBytes ≤ rem * s2.elemBytes := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  exact interval_sub_addr_ne hsnw1 hdnw2 (hsd s hs s2 hs2) hsub1 hsub2 hi hj

private theorem wideDisj_of_copyDisjInv {w : Nat} {isTwo : Bool}
    {ivs : Tup Val (ivSig w isTwo)} {rem : Nat} {cAll : List ConcCopyStream}
    (hinv : CopyDisjInv w isTwo ivs rem cAll) (hge : 2 ≤ rem) :
    ∀ s ∈ cAll, RangeDisjFrom (wideDstRanges w isTwo ivs cAll)
      (s.srcPtr w isTwo ivs) (2 * s.elemBytes) := by
  rcases hinv with ⟨_, _, hst, hsd, _⟩
  intro s hs p hp i hi j hj
  change p ∈ cAll.map (fun s => (s.dstPtr w isTwo ivs, 2 * s.elemBytes)) at hp
  rw [List.mem_map] at hp
  rcases hp with ⟨s2, hs2, rfl⟩
  have ⟨_, _, hsnw1, _⟩ := hst s hs
  have ⟨_, _, _, hdnw2⟩ := hst s2 hs2
  have hsub1 : 0 + 2 * s.elemBytes ≤ rem * s.elemBytes := by
    have := Nat.mul_le_mul_right s.elemBytes hge; omega
  have hsub2 : 0 + 2 * s2.elemBytes ≤ rem * s2.elemBytes := by
    have := Nat.mul_le_mul_right s2.elemBytes hge; omega
  simpa using interval_sub_addr_ne hsnw1 hdnw2 (hsd s hs s2 hs2) hsub1 hsub2 hi hj

private theorem mkCopyWideBody_single_eq {rs : List Ty} (cfg : CopyWidenConfig) (w : Nat)
    (isTwo : Bool) (ivIdx outerShift : Nat) (st : CopyStream) (poison? : Option (BitVec 32)) :
    mkCopyWideBody (rs := rs) cfg w isTwo ivIdx outerShift [st] poison? =
    .let_ (op2 (.cmp .ule (.bits w) .bool rfl) (.var (ivVarIdx 0 isTwo ivIdx))
        (.var (numIVs isTwo)))
      (.jnz (.var 0)
        (if w == 32 then
          if isTwo then
            .let_ (op1 (.zext 32 64) (.var (ivVarIdx 1 true 0)))
              (.let_ (op1 (.zext 32 64) (.var (ivVarIdx 2 true 1)))
                (emitWideCopySingle32B w isTwo
                  (cfg.useVec16 && (st.is64 || cfg.useVec16U32)) outerShift st poison? 3))
          else
            .let_ (op1 (.zext 32 64) (.var (ivVarIdx 1 false 0)))
              (emitWideCopySingle32B w isTwo
                (cfg.useVec16 && (st.is64 || cfg.useVec16U32)) outerShift st poison? 2)
        else
          emitWideCopySingle32B w isTwo
            (cfg.useVec16 && (st.is64 || cfg.useVec16U32)) outerShift st poison? 1)
        (mkTailJump w isTwo 1)) := rfl

private theorem mkCopyWideBody_multi_eq {rs : List Ty} (cfg : CopyWidenConfig) (w : Nat)
    (isTwo : Bool) (ivIdx outerShift : Nat) {streams : List CopyStream}
    (hMulti : ∀ s, streams ≠ [s]) (poison? : Option (BitVec 32)) :
    mkCopyWideBody (rs := rs) cfg w isTwo ivIdx outerShift streams poison? =
    .let_ (op2 (.cmp .ule (.bits w) .bool rfl) (.var (ivVarIdx 0 isTwo ivIdx))
        (.var (numIVs isTwo)))
      (.jnz (.var 0)
        (if w == 32 then
          if isTwo then
            .let_ (op1 (.zext 32 64) (.var (ivVarIdx 1 true 0)))
              (.let_ (op1 (.zext 32 64) (.var (ivVarIdx 2 true 1)))
                (if cfg.useVec16 then emitWideCopyStreams w isTwo true outerShift streams 3
                 else emitWideCopyStreams4 w isTwo outerShift streams 3))
          else
            .let_ (op1 (.zext 32 64) (.var (ivVarIdx 1 false 0)))
              (if cfg.useVec16 then emitWideCopyStreams w isTwo true outerShift streams 2
               else emitWideCopyStreams4 w isTwo outerShift streams 2)
        else
          if cfg.useVec16 then emitWideCopyStreams w isTwo true outerShift streams 1
          else emitWideCopyStreams4 w isTwo outerShift streams 1)
        (mkTailJump w isTwo 1)) := by
  cases streams with
  | nil => rfl
  | cons s r =>
    cases r with
    | nil => exact absurd rfl (hMulti s)
    | cons _ _ => rfl

/-- Single-stream 32B wide copy loop body WP (forward-overlap + optional `u32` poison,
precomputed `limit = bound - stride`). -/
private theorem mkCopyWideBody_single_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {cfg : CopyWidenConfig}
    {vsGuard vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 isTwo isLt : Bool} {ivIdx outerShift : Nat}
    {body : TFlat rs} {bnd : Arg K (.bits (if is32 then 32 else 64))}
    {bndA : Arg Val (.bits (if is32 then 32 else 64))}
    {st : CopyStream} {cs : ConcCopyStream} {poison? : Option (BitVec 32)}
    {JLoop JWide : Cont (ivSig (if is32 then 32 else 64) isTwo)}
    (ho : (⟨.bits (if is32 then 32 else 64),
      bndA.val - BitVec.ofNat (if is32 then 32 else 64) (if cs.is64 then 4 else 8)⟩ ::
        vsGuard).length = outerShift)
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hEv : evalCopyStreams vsOuter [st] = some [cs])
    (hm : matchCopyBody is32 isTwo #[] body = some (mkCopyBound is32 isLt ivIdx bnd, [st], poison?))
    (hpU32 : poison?.isSome = true → cs.is64 = false)
    (hStBnd : (if cs.is64 then 4 else 8) ≤ bndA.val.toNat)
    (hJLoopUnfold : ∀ ivs m, JLoop ivs m →
      wp Γ Q X (denote Val Cont body (pushTup ivs vsOuter)
        (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m)
    (hJWideUnfold : ∀ ivs m,
      wp Γ Q X (denote Val Cont
        (mkCopyWideBody cfg (if is32 then 32 else 64) isTwo ivIdx outerShift [st] poison?)
        (pushTup ivs (⟨.bits (if is32 then 32 else 64),
          bndA.val - BitVec.ofNat (if is32 then 32 else 64) (if cs.is64 then 4 else 8)⟩ ::
            vsGuard ++ vsOuter))
        (⟨ivSig (if is32 then 32 else 64) isTwo, JWide⟩ ::
         ⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m →
      JWide ivs m) :
    let w := if is32 then 32 else 64
    ∀ (rem : Nat) (ivs : Tup Val (ivSig w isTwo)) (m : Mem 64),
      (bndA.val - ivTupVal w isTwo ivs ivIdx).toNat = rem →
      ivTupVal w isTwo ivs ivIdx ≤ bndA.val →
      SingleCopyInv w isTwo ivs rem cs →
      JLoop ivs m →
      JWide ivs m := by
  intro w
  let stride := if cs.is64 then 4 else 8
  let limVal : BitVec w := bndA.val - BitVec.ofNat w stride
  let vsPre : List ((t : Ty) × Val t) := ⟨.bits w, limVal⟩ :: vsGuard
  have hStW : stride < 2 ^ w := by dsimp [stride, w]; cases is32 <;> cases cs.is64 <;> decide
  have hStPos : 0 < stride := by dsimp [stride]; cases cs.is64 <;> decide
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro ivs m hrem hle hinv hJLoop
    apply hJWideUnfold ivs m
    change wp Γ Q X (denote Val Cont (mkCopyWideBody cfg w isTwo ivIdx outerShift [st] poison?)
      (pushTup ivs (vsPre ++ vsOuter))
      (⟨ivSig w isTwo, JWide⟩ :: ⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m
    rw [mkCopyWideBody_single_eq]
    rw [wp_let_op2]
    have hiv0 := denoteArg_ivVarIdx (vsLocal := []) (vsInner := vsPre ++ vsOuter) w isTwo ivs 0
      rfl ivIdx
    simp only [List.nil_append] at hiv0
    have hlim0 := denoteArg_limit (w := w) (isTwo := isTwo) (ivs := ivs) (lim := limVal)
      (vsRest := vsGuard ++ vsOuter)
    rw [hiv0, show vsPre ++ vsOuter = ⟨.bits w, limVal⟩ :: (vsGuard ++ vsOuter) from rfl, hlim0]
    dsimp only [OpCode.wp, arg_val_var, liftCmp, evalBits_ule, pushTup]
    rw [denote_jnz_eq, denoteArg_var0]
    dsimp only [wp, arg_val_var]
    rw [ule_limit_iff hStW hStBnd hle hrem]
    constructor
    · intro hgeB
      have hge : stride ≤ rem := of_decide_eq_true hgeB
      obtain ⟨bs32, hbs32, hdstOk, hJLoopNext⟩ :=
        singleCopy_iterN_wp hBnd hEv hm hpU32 hJLoopUnfold hrem hle hinv hge hJLoop
          stride (Nat.le_refl _)
      rw [singleCopy_strideBytes cs] at hbs32 hdstOk
      have hleNat : (ivTupVal w isTwo ivs ivIdx).toNat ≤ bndA.val.toNat := BitVec.le_def.mp hle
      have hsubNat : (bndA.val - ivTupVal w isTwo ivs ivIdx).toNat =
          bndA.val.toNat - (ivTupVal w isTwo ivs ivIdx).toNat := BitVec.toNat_sub_of_le hle
      have hBndLt : bndA.val.toNat < 2 ^ w := bndA.val.isLt
      have hivNextNat : (ivTupVal w isTwo ivs ivIdx + BitVec.ofNat w stride).toNat =
          (ivTupVal w isTwo ivs ivIdx).toNat + stride := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStW,
          Nat.mod_eq_of_lt (by omega)]
      have hleNext : ivTupVal w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w stride)) ivIdx ≤
          bndA.val := by
        rw [ivTupVal_add, BitVec.le_def, hivNextNat]; omega
      have hremNext : (bndA.val -
          ivTupVal w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w stride)) ivIdx).toNat =
          rem - stride := by
        rw [BitVec.toNat_sub_of_le hleNext, ivTupVal_add, hivNextNat]; omega
      have hJWideNext : JWide (ivTupAdd w isTwo ivs (BitVec.ofNat w stride))
          (singleAfterK m (cs.srcPtr w isTwo ivs) (cs.dstPtr w isTwo ivs) bs32 poison? stride) :=
        ih (rem - stride) (by omega) _ _ hremNext hleNext (singleCopyInv_step hinv hge) hJLoopNext
      have hAfterEq : singleAfterK m (cs.srcPtr w isTwo ivs) (cs.dstPtr w isTwo ivs) bs32
          poison? stride =
          singleAfterK m (cs.srcPtr w isTwo ivs) (cs.dstPtr w isTwo ivs) bs32 poison? 8 := by
        cases hpo : poison? with
        | none => rfl
        | some c =>
          have hF := hpU32 (by rw [hpo]; rfl)
          dsimp [stride]; rw [hF]; rfl
      rw [hAfterEq] at hJWideNext
      cases is32 with
      | true =>
        simp only [w, ↓reduceIte, beq_self_eq_true]
        let vs1 : List ((t : Ty) × Val t) := [⟨.bool, decide (stride ≤ rem)⟩]
        cases isTwo with
        | true =>
          simp only [↓reduceIte]
          change wp Γ Q X (denote Val Cont _ (vs1 ++ pushTup ivs (vsPre ++ vsOuter)) _) m
          rw [wp_let_op1, denoteArg_ivVarIdx (vsLocal := vs1) 32 true ivs 1 rfl 0]
          dsimp only [OpCode.wp, arg_val_var, pushTup]
          rw [← List.cons_append, wp_let_op1,
            denoteArg_ivVarIdx (vsLocal := ⟨i64, _⟩ :: vs1) 32 true ivs 2 rfl 1]
          dsimp only [OpCode.wp, arg_val_var, pushTup]
          rw [← List.cons_append]
          exact emitWideCopySingle32B_wp rfl ho ⟨Or.inl rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩
            hEv hbs32 hdstOk hJWideNext
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          change wp Γ Q X (denote Val Cont _ (vs1 ++ pushTup ivs (vsPre ++ vsOuter)) _) m
          rw [wp_let_op1, denoteArg_ivVarIdx (vsLocal := vs1) 32 false ivs 1 rfl 0]
          dsimp only [OpCode.wp, arg_val_var, pushTup]
          rw [← List.cons_append]
          exact emitWideCopySingle32B_wp rfl ho ⟨Or.inl rfl, fun _ => ⟨rfl, fun h => by cases h⟩⟩
            hEv hbs32 hdstOk hJWideNext
      | false =>
        simp only [w, Bool.false_eq_true, ↓reduceIte, show (64 == 32) = false from rfl]
        let vs1 : List ((t : Ty) × Val t) := [⟨.bool, decide (stride ≤ rem)⟩]
        change wp Γ Q X (denote Val Cont _ (vs1 ++ pushTup ivs (vsPre ++ vsOuter)) _) m
        exact emitWideCopySingle32B_wp rfl ho
          ⟨Or.inr rfl, fun h => by cases h⟩
          hEv hbs32 hdstOk hJWideNext
    · intro _
      exact mkTailJump_wp (vsLocal := [⟨.bool, decide (stride ≤ rem)⟩])
        (vsInner := vsPre ++ vsOuter) rfl hJLoop

/-- Multi-stream 2x wide copy loop body WP (pairwise disjointness, `poison? = none`,
precomputed `limit = bound - 2`). -/
private theorem mkCopyWideBody_multi_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {cfg : CopyWidenConfig} (hVec : cfg.useVec16 = true)
    {vsGuard vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 isTwo isLt : Bool} {ivIdx outerShift : Nat}
    {body : TFlat rs} {bnd : Arg K (.bits (if is32 then 32 else 64))}
    {bndA : Arg Val (.bits (if is32 then 32 else 64))}
    {streams : List CopyStream} {cAll : List ConcCopyStream}
    {JLoop JWide : Cont (ivSig (if is32 then 32 else 64) isTwo)}
    (hMulti : ∀ st, streams ≠ [st])
    (ho : (⟨.bits (if is32 then 32 else 64),
      bndA.val - BitVec.ofNat (if is32 then 32 else 64) 2⟩ :: vsGuard).length = outerShift)
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hEv : evalCopyStreams vsOuter streams = some cAll)
    (hm : matchCopyBody is32 isTwo #[] body = some (mkCopyBound is32 isLt ivIdx bnd, streams, none))
    (h2Bnd : 2 ≤ bndA.val.toNat)
    (hJLoopUnfold : ∀ ivs m, JLoop ivs m →
      wp Γ Q X (denote Val Cont body (pushTup ivs vsOuter)
        (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m)
    (hJWideUnfold : ∀ ivs m,
      wp Γ Q X (denote Val Cont
        (mkCopyWideBody cfg (if is32 then 32 else 64) isTwo ivIdx outerShift streams none)
        (pushTup ivs (⟨.bits (if is32 then 32 else 64),
          bndA.val - BitVec.ofNat (if is32 then 32 else 64) 2⟩ :: vsGuard ++ vsOuter))
        (⟨ivSig (if is32 then 32 else 64) isTwo, JWide⟩ ::
         ⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m →
      JWide ivs m) :
    let w := if is32 then 32 else 64
    ∀ (rem : Nat) (ivs : Tup Val (ivSig w isTwo)) (m : Mem 64),
      (bndA.val - ivTupVal w isTwo ivs ivIdx).toNat = rem →
      ivTupVal w isTwo ivs ivIdx ≤ bndA.val →
      CopyDisjInv w isTwo ivs rem cAll →
      JLoop ivs m →
      JWide ivs m := by
  intro w
  let limVal : BitVec w := bndA.val - BitVec.ofNat w 2
  let vsPre : List ((t : Ty) × Val t) := ⟨.bits w, limVal⟩ :: vsGuard
  have h2lt : 2 < 2 ^ w := by dsimp [w]; cases is32 <;> decide
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro ivs m hrem hle hinv hJLoop
    apply hJWideUnfold ivs m
    change wp Γ Q X (denote Val Cont (mkCopyWideBody cfg w isTwo ivIdx outerShift streams none)
      (pushTup ivs (vsPre ++ vsOuter))
      (⟨ivSig w isTwo, JWide⟩ :: ⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m
    rw [mkCopyWideBody_multi_eq _ _ _ _ _ hMulti]
    rw [wp_let_op2]
    have hiv0 := denoteArg_ivVarIdx (vsLocal := []) (vsInner := vsPre ++ vsOuter) w isTwo ivs 0
      rfl ivIdx
    simp only [List.nil_append] at hiv0
    have hlim0 := denoteArg_limit (w := w) (isTwo := isTwo) (ivs := ivs) (lim := limVal)
      (vsRest := vsGuard ++ vsOuter)
    rw [hiv0, show vsPre ++ vsOuter = ⟨.bits w, limVal⟩ :: (vsGuard ++ vsOuter) from rfl, hlim0]
    dsimp only [OpCode.wp, arg_val_var, liftCmp, evalBits_ule, pushTup]
    rw [denote_jnz_eq, denoteArg_var0]
    dsimp only [wp, arg_val_var]
    rw [ule_limit_iff h2lt h2Bnd hle hrem]
    constructor
    · intro hgeB
      have hge : 2 ≤ rem := of_decide_eq_true hgeB
      have hleNat : (ivTupVal w isTwo ivs ivIdx).toNat ≤ bndA.val.toNat := BitVec.le_def.mp hle
      have hsubNat : (bndA.val - ivTupVal w isTwo ivs ivIdx).toNat =
          bndA.val.toNat - (ivTupVal w isTwo ivs ivIdx).toNat := BitVec.toNat_sub_of_le hle
      have hlt0 : ivTupVal w isTwo ivs ivIdx < bndA.val := by rw [BitVec.lt_def]; omega
      have hCond0 : (if isLt then decide (ivTupVal w isTwo ivs ivIdx < bndA.val)
                     else decide (ivTupVal w isTwo ivs ivIdx ≤ bndA.val)) = true := by
        cases isLt <;> simp [hlt0, hle]
      have hDisj0 : ∀ s ∈ cAll, RangeDisjFrom (stepDstRanges w isTwo ivs cAll)
          (s.srcPtr w isTwo ivs) s.elemBytes := by
        have h := stepDisj_of_copyDisjInv hinv (by omega : 0 < rem)
        simpa [BitVec.ofNat_eq_ofNat, ivTupAdd_zero] using h
      have hStep0 := matchCopyBody_spec (vsLocal := []) (env := #[]) hBnd hCond0 hDisj0
        symEnvMatch_empty hEv hm (hJLoopUnfold ivs m hJLoop)
      rw [applyCopyPoisonBytes_none] at hStep0
      let ivs1 := ivTupAdd w isTwo ivs (BitVec.ofNat w 1)
      let m1 := applyCopyBytes w isTwo ivs m cAll m
      have h1lt : 1 < 2 ^ w := by dsimp [w]; cases is32 <;> decide
      have hBndLt : bndA.val.toNat < 2 ^ w := bndA.val.isLt
      have hiv1Nat : (ivTupVal w isTwo ivs1 ivIdx).toNat =
          (ivTupVal w isTwo ivs ivIdx).toNat + 1 := by
        rw [ivTupVal_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt,
          Nat.mod_eq_of_lt (by omega)]
      have hlt1 : ivTupVal w isTwo ivs1 ivIdx < bndA.val := by rw [BitVec.lt_def]; omega
      have hle1 : ivTupVal w isTwo ivs1 ivIdx ≤ bndA.val := BitVec.le_of_lt hlt1
      have hCond1 : (if isLt then decide (ivTupVal w isTwo ivs1 ivIdx < bndA.val)
                     else decide (ivTupVal w isTwo ivs1 ivIdx ≤ bndA.val)) = true := by
        cases isLt <;> simp [hlt1, hle1]
      have hDisj1 := stepDisj_of_copyDisjInv hinv (by omega : 1 < rem)
      have hStep1 := matchCopyBody_spec (vsLocal := []) (env := #[]) hBnd hCond1 hDisj1
        symEnvMatch_empty hEv hm (hJLoopUnfold ivs1 m1 hStep0.2)
      rw [applyCopyPoisonBytes_none] at hStep1
      have hm1Props : (∀ q, (m1.get? q).isSome = (m.get? q).isSome) ∧
          MemAgreesOutside (stepDstRanges w isTwo ivs cAll) m m1 := by
        have hgo : ∀ (xs : List ConcCopyStream) (mc : Mem 64),
            (∀ s ∈ xs, s ∈ cAll) → Step1Ok w isTwo ivs m xs →
            (∀ q, (mc.get? q).isSome = (m.get? q).isSome) →
            MemAgreesOutside (stepDstRanges w isTwo ivs cAll) m mc →
            (∀ q, ((applyCopyBytes w isTwo ivs m xs mc).get? q).isSome = (m.get? q).isSome) ∧
            MemAgreesOutside (stepDstRanges w isTwo ivs cAll) m
              (applyCopyBytes w isTwo ivs m xs mc) := by
          intro xs
          induction xs with
          | nil => intro mc _ _ hd ha; exact ⟨hd, ha⟩
          | cons s xs ih' =>
            intro mc hsub hokX hdm hag
            have hsIn := hsub s (List.mem_cons_self ..)
            have hsOk := hokX s (List.mem_cons_self ..)
            obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hsOk.1
            have hlen := loadBytes_length hbs
            dsimp only [applyCopyBytes]; rw [hbs]
            refine ih' _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
              (fun x hx => hokX x (List.mem_cons_of_mem _ hx)) ?_ ?_
            · intro q; rw [storeBytes_preserves_dom mc _ bs (fun j hj => by
                rw [hdm]; exact hsOk.2 j (hlen ▸ hj)), hdm]
            · exact memAgreesOutside_storeBytes hag
                (by rw [hlen]; exact List.mem_map.mpr ⟨s, hsIn, rfl⟩)
        exact hgo cAll m (fun _ h => h) hStep0.1 (fun _ => rfl) (fun _ _ => rfl)
      have hSrc1Agr : ∀ s ∈ cAll, m1.loadBytes (s.srcPtr w isTwo ivs1) s.elemBytes =
          m.loadBytes (s.srcPtr w isTwo ivs1) s.elemBytes := by
        intro s hs
        apply loadBytes_eq_of_agreesOutside hm1Props.2
        rcases hinv with ⟨hnw, _, hst, hsd, _⟩
        intro p hp i hi j hj
        rw [stepDstRanges, List.mem_map] at hp
        rcases hp with ⟨s2, hs2, rfl⟩
        have ⟨hsi1, hdi1, hsnw1, _⟩ := hst s hs
        have ⟨_, _, _, hdnw2⟩ := hst s2 hs2
        have ⟨hps1, _⟩ := ptr_add_step hnw (by omega : 1 < rem) hsi1 hdi1
        rw [hps1]
        have hsub1 : 1 * s.elemBytes + s.elemBytes ≤ rem * s.elemBytes := by
          have := Nat.mul_le_mul_right s.elemBytes hge; omega
        have hsub2 : 0 + s2.elemBytes ≤ rem * s2.elemBytes := by
          have := Nat.mul_le_mul_right s2.elemBytes (by omega : 1 ≤ rem); omega
        simpa using interval_sub_addr_ne hsnw1 hdnw2 (hsd s hs s2 hs2) hsub1 hsub2 hi hj
      have hStep2Ok : CopyStep2Ok w isTwo ivs m cAll := by
        intro s hs
        have ⟨hsi, hdi, _, _⟩ := hinv.2.2.1 s hs
        have ⟨hps1, hpd1⟩ := ptr_add_step hinv.1 (by omega : 1 < rem) hsi hdi
        simp only [Nat.one_mul] at hps1 hpd1
        have h0 := hStep0.1 s hs
        have h1 := hStep1.1 s hs
        constructor
        · obtain ⟨bs0, hbs0⟩ := Option.isSome_iff_exists.mp h0.1
          have h1m : (m.loadBytes (s.srcPtr w isTwo ivs1) s.elemBytes).isSome = true := by
            rw [← hSrc1Agr s hs]; exact h1.1
          obtain ⟨bs1, hbs1⟩ := Option.isSome_iff_exists.mp h1m
          rw [hps1] at hbs1
          rw [Nat.two_mul, loadBytes_add, hbs0, Option.bind_some, hbs1]; rfl
        · intro j hj
          by_cases hj0 : j < s.elemBytes
          · exact h0.2 j hj0
          · have hj1 : j - s.elemBytes < s.elemBytes := by omega
            have hget1 := h1.2 (j - s.elemBytes) hj1
            rw [hm1Props.1, hpd1, BitVec.add_assoc, ← BitVec.ofNat_add,
              Nat.add_sub_of_le (by omega)] at hget1
            exact hget1
      have hm2Eq : applyCopyBytes w isTwo ivs1 m1 cAll m1 =
          applyCopyBytes w isTwo ivs1 m cAll m1 := by
        have hgo : ∀ (xs : List ConcCopyStream) (mc : Mem 64), (∀ s ∈ xs, s ∈ cAll) →
            applyCopyBytes w isTwo ivs1 m1 xs mc = applyCopyBytes w isTwo ivs1 m xs mc := by
          intro xs
          induction xs with
          | nil => intro _ _; rfl
          | cons s xs ih' =>
            intro mc hsub
            dsimp only [applyCopyBytes]
            rw [hSrc1Agr s (hsub s (List.mem_cons_self ..))]
            cases m.loadBytes (s.srcPtr w isTwo ivs1) s.elemBytes <;>
              exact ih' _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        exact hgo cAll m1 (fun _ h => h)
      have hWideEq : applyWideCopyBytes w isTwo ivs m cAll m =
          applyCopyBytes w isTwo ivs1 m1 cAll m1 := by
        rw [hm2Eq]; exact wideStep_eq_two_scalarSteps hinv hge hStep2Ok
      have hJLoop2 : JLoop (ivTupAdd w isTwo ivs (BitVec.ofNat w 2))
          (applyWideCopyBytes w isTwo ivs m cAll m) := by
        rw [hWideEq]
        have hadd2 : ivTupAdd w isTwo ivs1 (BitVec.ofNat w 1) =
            ivTupAdd w isTwo ivs (BitVec.ofNat w 2) := by
          dsimp only [ivs1]; rw [ivTupAdd_add]; congr 1; simp [← BitVec.ofNat_add]
        rw [← hadd2]; exact hStep1.2
      have hrem2 : (bndA.val -
          ivTupVal w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) ivIdx).toNat = rem - 2 := by
        rw [ivTupVal_add]
        have hiv2Nat : (ivTupVal w isTwo ivs ivIdx + BitVec.ofNat w 2).toNat =
            (ivTupVal w isTwo ivs ivIdx).toNat + 2 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2lt,
            Nat.mod_eq_of_lt (by omega)]
        have hle2 : ivTupVal w isTwo ivs ivIdx + BitVec.ofNat w 2 ≤ bndA.val := by
          rw [BitVec.le_def, hiv2Nat]; omega
        rw [BitVec.toNat_sub_of_le hle2, hiv2Nat]; omega
      have hle2 : ivTupVal w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w 2)) ivIdx ≤ bndA.val := by
        rw [ivTupVal_add, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h2lt, Nat.mod_eq_of_lt (by omega)]
        omega
      have hJWide2 : JWide (ivTupAdd w isTwo ivs (BitVec.ofNat w 2))
          (applyWideCopyBytes w isTwo ivs m cAll m) :=
        ih (rem - 2) (by omega) _ _ hrem2 hle2 (copyDisjInv_step2 hinv hge) hJLoop2
      have hWideDisj := wideDisj_of_copyDisjInv hinv hge
      cases is32 with
      | true =>
        simp only [w, ↓reduceIte, beq_self_eq_true]
        let vs1 : List ((t : Ty) × Val t) := [⟨.bool, decide (2 ≤ rem)⟩]
        cases isTwo with
        | true =>
          simp only [↓reduceIte]
          change wp Γ Q X (denote Val Cont _ (vs1 ++ pushTup ivs (vsPre ++ vsOuter)) _) m
          rw [wp_let_op1, denoteArg_ivVarIdx (vsLocal := vs1) 32 true ivs 1 rfl 0]
          dsimp only [OpCode.wp, arg_val_var, pushTup]
          rw [← List.cons_append, wp_let_op1,
            denoteArg_ivVarIdx (vsLocal := ⟨i64, _⟩ :: vs1) 32 true ivs 2 rfl 1]
          dsimp only [OpCode.wp, arg_val_var, pushTup]
          rw [← List.cons_append, hVec]; simp only [↓reduceIte]
          exact emitWideCopyStreams_wp ho hWideDisj rfl
            ⟨Or.inl rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩ hEv (fun _ h => h) hStep2Ok
            (fun _ _ => rfl) (fun _ => rfl) hJWide2
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          change wp Γ Q X (denote Val Cont _ (vs1 ++ pushTup ivs (vsPre ++ vsOuter)) _) m
          rw [wp_let_op1, denoteArg_ivVarIdx (vsLocal := vs1) 32 false ivs 1 rfl 0]
          dsimp only [OpCode.wp, arg_val_var, pushTup]
          rw [← List.cons_append, hVec]; simp only [↓reduceIte]
          exact emitWideCopyStreams_wp ho hWideDisj rfl
            ⟨Or.inl rfl, fun _ => ⟨rfl, fun h => by cases h⟩⟩ hEv (fun _ h => h) hStep2Ok
            (fun _ _ => rfl) (fun _ => rfl) hJWide2
      | false =>
        simp only [w, Bool.false_eq_true, ↓reduceIte, show (64 == 32) = false from rfl]
        let vs1 : List ((t : Ty) × Val t) := [⟨.bool, decide (2 ≤ rem)⟩]
        change wp Γ Q X (denote Val Cont _ (vs1 ++ pushTup ivs (vsPre ++ vsOuter)) _) m
        rw [hVec]; simp only [↓reduceIte]
        exact emitWideCopyStreams_wp ho hWideDisj rfl
          ⟨Or.inr rfl, fun h => by simp [w] at h⟩ hEv (fun _ h => h) hStep2Ok
          (fun _ _ => rfl) (fun _ => rfl) hJWide2
    · intro _
      exact mkTailJump_wp (vsLocal := [⟨.bool, decide (2 ≤ rem)⟩])
        (vsInner := vsPre ++ vsOuter) rfl hJLoop

/-! ## Section 2: Sunk Wide-Entry Leaf & Runtime Guard WP -/

/-- Entry invariant required at the wide-loop leaf: `SingleCopyInv` for single-stream,
`CopyDisjInv` for multi-stream. -/
private def WideEntryInv (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (rem : Nat) (cAll : List ConcCopyStream) : Prop :=
  match cAll with
  | [cs] => SingleCopyInv w isTwo ivs rem cs
  | _ => CopyDisjInv w isTwo ivs rem cAll

/-- Sunk wide-entry leaf WP: computes `limit = bound - stride`, unfolds the inner `.group`,
and discharges `JWide` via `mkCopyWideBody_single_wp` or `mkCopyWideBody_multi_wp`. -/
private theorem mkWideEntryLeaf_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {cfg : CopyWidenConfig}
    {vsGuard vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 isTwo isLt : Bool} {ivIdx d rem : Nat}
    {body : TFlat rs}
    {JLoop : Cont (ivSig (if is32 then 32 else 64) isTwo)}
    {initArgs : Tup (Arg K) (ivSig (if is32 then 32 else 64) isTwo)}
    {initVals : Tup (Arg Val) (ivSig (if is32 then 32 else 64) isTwo)}
    {bnd : Arg K (.bits (if is32 then 32 else 64))}
    {bndA : Arg Val (.bits (if is32 then 32 else 64))}
    {streams : List CopyStream} {cAll : List ConcCopyStream} {poison? : Option (BitVec 32)}
    {m : Mem 64}
    (hd : vsGuard.length = d)
    (hInit : denoteArgs vsOuter initArgs = some initVals)
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hEv : evalCopyStreams vsOuter streams = some cAll)
    (hm : matchCopyBody is32 isTwo #[] body =
      some (mkCopyBound is32 isLt ivIdx bnd, streams, poison?))
    (hPoisonWf : poison?.isSome = true → ∃ st, streams = [st] ∧ st.is64 = false)
    (hUnfL : ∀ ivs' m', JLoop ivs' m' →
      wp Γ Q X (denote Val Cont body (pushTup ivs' vsOuter)
        (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m')
    (hrem : (bndA.val - ivTupVal (if is32 then 32 else 64) isTwo (vals initVals) ivIdx).toNat = rem)
    (hle : ivTupVal (if is32 then 32 else 64) isTwo (vals initVals) ivIdx ≤ bndA.val)
    (hStBnd : copyStrideFor cfg.useVec16 streams ≤ bndA.val.toNat)
    (hInv : WideEntryInv (if is32 then 32 else 64) isTwo (vals initVals) rem cAll)
    (hJInit : JLoop (vals initVals) m) :
    wp Γ Q X (denote Val Cont
      (mkWideEntryLeaf cfg (if is32 then 32 else 64) isTwo ivIdx initArgs bnd streams poison? d)
      (vsGuard ++ vsOuter)
      (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m := by
  let w := if is32 then 32 else 64
  let stride := copyStrideFor cfg.useVec16 streams
  let wb := mkCopyWideBody (rs := rs) cfg w isTwo ivIdx (d + 1) streams poison?
  dsimp only [mkWideEntryLeaf]
  rw [wp_let_op2, denoteArg_tArgShift_len bnd d hd hBnd]
  dsimp only [denoteArg, OpCode.wp, arg_val_imm, lift2, pushTup]
  let vsPre : List ((t : Ty) × Val t) := ⟨.bits w, bndA.val - BitVec.ofNat w stride⟩ :: vsGuard
  let ls1 := ⟨ivSig w isTwo, JLoop⟩ :: lsOuter
  change wp Γ Q X (denote Val Cont (.group (sig := [ivSig w isTwo]) (.cons wb .nil)
    (.jump (ts := ivSig w isTwo) 0 (shiftTupAbove 0 (d + 1) initArgs)))
    (vsPre ++ vsOuter) ls1) m
  rw [denote_group_eq]
  have hG := ctx_diagV_of_vs (vs := vsPre ++ vsOuter)
  have hD1 := ctx_monoD_of_ls (ls := ls1)
  have hRelV := ctxRel_refl_vs (vs := vsPre ++ vsOuter)
  have hRelL1 := ctxRel_refl_ls (ls := ls1)
  let wbBodies : Tup Cont [ivSig w isTwo] → Blocks Val Cont rs [ivSig w isTwo] := fun Js =>
    denoteB Val Cont (.cons (ts := ivSig w isTwo) wb .nil) (vsPre ++ vsOuter) (pushTup Js ls1)
  have hWfW (Js₁ Js₂ : Tup Cont [ivSig w isTwo]) :
      WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) (vsPre ++ vsOuter))
        (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls1)
        (wbBodies Js₁) (wbBodies Js₂) :=
    denoteB_wf (.cons (ts := ivSig w isTwo) wb .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL1)
  rw [wp_group_iff hG hD1 hWfW (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := ivSig w isTwo) 0 (shiftTupAbove 0 (d + 1) initArgs))
      hRelV (ctxRel_pushTup Js₁ Js₂ hRelL1))]
  let JWide : Cont (ivSig w isTwo) := (lfp Γ Q X wbBodies).fst
  have hPushJW : pushTup (lfp Γ Q X wbBodies) ls1 = ⟨ivSig w isTwo, JWide⟩ :: ls1 := by
    cases hEq : lfp Γ Q X wbBodies with | mk jw u => cases u; dsimp only [JWide]; rw [hEq]; rfl
  rw [hPushJW, denote_jump_eq, lookupL_0,
    denoteArgs_shiftTupAbove_len (vsLocal := vsPre) initArgs (d + 1) (by simp [vsPre, hd]) hInit]
  have hUnfW : ∀ ivs' m',
      wp Γ Q X (denote Val Cont wb (pushTup ivs' (vsPre ++ vsOuter))
        (⟨ivSig w isTwo, JWide⟩ :: ⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m' → JWide ivs' m' := by
    intro ivs' m' hwb
    have hcl := (closed_iff Γ Q X _ _).1 (lfp_closed hG hD1 hWfW) .here ivs' m'
    dsimp only [wbBodies, Blocks.get, Tup.get] at hcl
    rw [hPushJW, denoteB_cons_eq] at hcl
    exact hcl hwb
  cases streams with
  | nil =>
    cases hEv
    have hPoNone : poison? = none := by
      cases hpo : poison? with
      | none => rfl
      | some c =>
        obtain ⟨_, heq, _⟩ := hPoisonWf (by rw [hpo]; rfl); cases heq
    subst hPoNone
    cases hVec : cfg.useVec16 with
    | true =>
      have hSt2 : stride = 2 := by change (if cfg.useVec16 then 2 else 4) = 2; rw [hVec]; rfl
      exact mkCopyWideBody_multi_wp (vsGuard := vsGuard) (outerShift := d + 1) hVec
        (fun _ h => by cases h) (by simp [hd]) hBnd rfl hm
        (hSt2 ▸ hStBnd) hUnfL (fun ivs' m' h => hUnfW ivs' m' (by simpa [vsPre, hSt2] using h))
        rem (vals initVals) m hrem hle hInv hJInit
    | false =>
      have hSt4 : stride = 4 := by change (if cfg.useVec16 then 2 else 4) = 4; rw [hVec]; rfl
      exact mkCopyWideBody_multi4_wp (vsGuard := vsGuard) (outerShift := d + 1) hVec
        (fun _ h => by cases h) (by simp [hd]) hBnd rfl hm
        (hSt4 ▸ hStBnd) hUnfL (fun ivs' m' h => hUnfW ivs' m' (by simpa [vsPre, hSt4] using h))
        rem (vals initVals) m hrem hle hInv hJInit
  | cons st rest =>
    cases rest with
    | nil =>
      cases cAll with
      | nil =>
        dsimp only [evalCopyStreams] at hEv
        cases h1 : evalCopyStream vsOuter st <;> simp [h1] at hEv
      | cons cs cRest =>
        cases cRest with
        | cons _ _ =>
          dsimp only [evalCopyStreams] at hEv
          cases h1 : evalCopyStream vsOuter st <;> simp [h1] at hEv
        | nil =>
          have hIs64 : cs.is64 = st.is64 := evalCopyStreams_singleton_is64 hEv
          have hpU32 : poison?.isSome = true → cs.is64 = false := by
            intro hp
            obtain ⟨st', hEq, hF⟩ := hPoisonWf hp
            cases hEq; rw [hIs64]; exact hF
          have hStEq : stride = (if cs.is64 then 4 else 8) := by
            rw [hIs64]; rfl
          have hStBnd' : (if cs.is64 then 4 else 8) ≤ bndA.val.toNat := hStEq ▸ hStBnd
          have hUnfW' : ∀ ivs' m',
              wp Γ Q X (denote Val Cont
                (mkCopyWideBody cfg w isTwo ivIdx (d + 1) [st] poison?)
                (pushTup ivs' (⟨.bits w, bndA.val - BitVec.ofNat w (if cs.is64 then 4 else 8)⟩ ::
                  vsGuard ++ vsOuter))
                (⟨ivSig w isTwo, JWide⟩ :: ⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m' →
              JWide ivs' m' := by
            intro ivs' m' h; rw [← hStEq] at h; exact hUnfW ivs' m' h
          exact mkCopyWideBody_single_wp (by simp [hd]) hBnd hEv hm hpU32 hStBnd'
            hUnfL hUnfW' rem (vals initVals) m hrem hle hInv hJInit
    | cons st2 rest2 =>
      have hMulti : ∀ s, st :: st2 :: rest2 ≠ [s] := fun _ h => by cases h
      have hPoNone : poison? = none := by
        cases hpo : poison? with
        | none => rfl
        | some c =>
          obtain ⟨_, heq, _⟩ := hPoisonWf (by rw [hpo]; rfl); cases heq
      subst hPoNone
      have hNotSingC : ∀ c, cAll ≠ [c] := by
        intro c hEq; subst hEq
        dsimp only [evalCopyStreams] at hEv
        cases h1 : evalCopyStream vsOuter st with
        | none => simp [h1] at hEv
        | some _ =>
          rw [h1] at hEv; simp only [Option.bind_eq_bind, Option.bind_some] at hEv
          cases h2 : evalCopyStream vsOuter st2 with
          | none => simp [h2] at hEv
          | some _ =>
            rw [h2] at hEv; simp only [Option.bind_some] at hEv
            cases h3 : evalCopyStreams vsOuter rest2 <;> simp [h3] at hEv
      have hDisjInv : CopyDisjInv w isTwo (vals initVals) rem cAll := by
        cases hc : cAll with
        | nil => rw [hc] at hInv; exact hInv
        | cons c0 cr =>
          cases cr with
          | nil => exact absurd hc (hNotSingC c0)
          | cons _ _ => rw [hc] at hInv; exact hInv
      cases hVec : cfg.useVec16 with
      | true =>
        have hSt2 : stride = 2 := by change (if cfg.useVec16 then 2 else 4) = 2; rw [hVec]; rfl
        exact mkCopyWideBody_multi_wp (vsGuard := vsGuard) (outerShift := d + 1) hVec hMulti
          (by simp [hd]) hBnd hEv hm (hSt2 ▸ hStBnd)
          hUnfL (fun ivs' m' h => hUnfW ivs' m' (by simpa [vsPre, hSt2] using h))
          rem (vals initVals) m hrem hle hDisjInv hJInit
      | false =>
        have hSt4 : stride = 4 := by change (if cfg.useVec16 then 2 else 4) = 4; rw [hVec]; rfl
        exact mkCopyWideBody_multi4_wp (vsGuard := vsGuard) (outerShift := d + 1) hVec hMulti
          (by simp [hd]) hBnd hEv hm (hSt4 ▸ hStBnd)
          hUnfL (fun ivs' m' h => hUnfW ivs' m' (by simpa [vsPre, hSt4] using h))
          rem (vals initVals) m hrem hle hDisjInv hJInit

private theorem mkPairChecksTup_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo : Bool} {JLoop : Cont (ivSig w isTwo)}
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {initVals : Tup (Arg Val) (ivSig w isTwo)}
    {onPass : Nat → TFlat rs} {m : Mem 64}
    (hInit : denoteArgs vsOuter initArgs = some initVals)
    (hFall : JLoop (vals initVals) m) :
    ∀ (pairs : List ((Nat × Nat) × (Nat × Nat)))
      (vsLocal : List ((t : Ty) × Val t)) (d : Nat),
      vsLocal.length = d →
      (∀ p ∈ pairs,
        ∃ loA hiA loB hiB : BitVec 64,
          vsLocal.reverse[p.1.1]? = some ⟨i64, loA⟩ ∧
          vsLocal.reverse[p.1.2]? = some ⟨i64, hiA⟩ ∧
          vsLocal.reverse[p.2.1]? = some ⟨i64, loB⟩ ∧
          vsLocal.reverse[p.2.2]? = some ⟨i64, hiB⟩) →
      (∀ (vsEnd : List ((t : Ty) × Val t)) (dEnd : Nat),
        vsEnd.length = dEnd →
        (∀ p ∈ pairs, ∀ loA hiA loB hiB : BitVec 64,
          vsLocal.reverse[p.1.1]? = some ⟨i64, loA⟩ →
          vsLocal.reverse[p.1.2]? = some ⟨i64, hiA⟩ →
          vsLocal.reverse[p.2.1]? = some ⟨i64, loB⟩ →
          vsLocal.reverse[p.2.2]? = some ⟨i64, hiB⟩ →
          hiA ≤ loB ∨ hiB ≤ loA) →
        wp Γ Q X (denote Val Cont (onPass dEnd) (vsEnd ++ vsOuter)
          (⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m) →
      wp Γ Q X (denote Val Cont (mkPairChecksTup w isTwo initArgs onPass pairs d)
        (vsLocal ++ vsOuter) (⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m
  | [], vsLocal, d, hd, _, hPass => by
    dsimp only [mkPairChecksTup]
    exact hPass vsLocal d hd (fun _ h => by cases h)
  | ((loA, hiA), (loB, hiB)) :: rest, vsLocal, d, hd, hEx, hPass => by
    obtain ⟨vLoA, vHiA, vLoB, vHiB, h1, h2, h3, h4⟩ := hEx _ (List.mem_cons_self ..)
    dsimp only [mkPairChecksTup]
    rw [wp_let_op2, denoteArg_lvl hd h2, denoteArg_lvl hd h3]
    dsimp only [OpCode.wp, arg_val_var, liftCmp, evalBits_ule, pushTup]
    have h4' := denoteArg_lvl (vsLocal := ⟨.bool, vHiA.ule vLoB⟩ :: vsLocal) (vsRest := vsOuter)
      (d := d + 1) (by simp [hd]) (rev_getElem?_cons h4)
    have h1' := denoteArg_lvl (vsLocal := ⟨.bool, vHiA.ule vLoB⟩ :: vsLocal) (vsRest := vsOuter)
      (d := d + 1) (by simp [hd]) (rev_getElem?_cons h1)
    rw [Nat.add_sub_cancel] at h4' h1'
    rw [← List.cons_append, wp_let_op2, h4', h1']
    dsimp only [OpCode.wp, arg_val_var, liftCmp, evalBits_ule, pushTup]
    rw [wp_let_op2, denoteArg_var1_app, denoteArg_var0]
    dsimp only [OpCode.wp, arg_val_var, lift2, pushTup]
    rw [denote_jnz_eq, denoteArg_var0]
    dsimp only [wp, arg_val_var]
    constructor
    · intro hOr
      have hDisj0 : vHiA ≤ vLoB ∨ vHiB ≤ vLoA := by
        rw [Bool.or_eq_true] at hOr
        rcases hOr with h | h
        · left; exact BitVec.le_def.mpr (of_decide_eq_true h)
        · right; exact BitVec.le_def.mpr (of_decide_eq_true h)
      let vs3 := ⟨.bool, vHiA.ule vLoB || vHiB.ule vLoA⟩ :: ⟨.bool, vHiB.ule vLoA⟩ ::
        ⟨.bool, vHiA.ule vLoB⟩ :: vsLocal
      have hExR : ∀ p ∈ rest, ∃ a b c e : BitVec 64,
          vs3.reverse[p.1.1]? = some ⟨i64, a⟩ ∧ vs3.reverse[p.1.2]? = some ⟨i64, b⟩ ∧
          vs3.reverse[p.2.1]? = some ⟨i64, c⟩ ∧ vs3.reverse[p.2.2]? = some ⟨i64, e⟩ := by
        intro p hp
        obtain ⟨a, b, c, e, ha, hb, hc, he⟩ := hEx p (List.mem_cons_of_mem _ hp)
        exact ⟨a, b, c, e, rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons ha)),
          rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons hb)),
          rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons hc)),
          rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons he))⟩
      rw [← List.cons_append, ← List.cons_append]
      refine mkPairChecksTup_wp hInit hFall rest vs3 (d + 3) (by simp [vs3, hd]) hExR
        (fun vsEnd dEnd hdEnd hR => hPass vsEnd dEnd hdEnd ?_)
      intro p hp a b c e ha hb hc he
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · rw [h1] at ha; rw [h2] at hb; rw [h3] at hc; rw [h4] at he
        have ea := sigma_val_eq (Option.some.inj ha)
        have eb := sigma_val_eq (Option.some.inj hb)
        have ec := sigma_val_eq (Option.some.inj hc)
        have ee := sigma_val_eq (Option.some.inj he)
        subst ea eb ec ee; exact hDisj0
      · exact hR p hp a b c e
          (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons ha)))
          (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons hb)))
          (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons hc)))
          (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons he)))
    · intro _
      rw [← List.cons_append, ← List.cons_append, denote_jump_eq, lookupL_0,
        denoteArgs_shiftTupAbove_len (vsLocal := ⟨.bool, _⟩ :: ⟨.bool, _⟩ :: ⟨.bool, _⟩ :: vsLocal)
          initArgs (d + 3) (by simp [hd]) hInit]
      exact hFall

private theorem emitGuardInterval_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsLocal vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo : Bool} {JLoop : Cont (ivSig w isTwo)}
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {initVals : Tup (Arg Val) (ivSig w isTwo)}
    {rem64Lvl init64Lvl0 init64Lvl1 : Nat} {remVal : Nat}
    {addr : AddrSpec} {sb so : BitVec 64} {sh d : Nat} {m : Mem 64}
    {cont : Nat → Nat → Nat → TFlat rs}
    (hd : vsLocal.length = d)
    (hInit : denoteArgs vsOuter initArgs = some initVals)
    (hFall : JLoop (vals initVals) m)
    (hRem : vsLocal.reverse[rem64Lvl]? = some ⟨i64, BitVec.ofNat 64 remVal⟩)
    (hRem60 : remVal < 2 ^ 60)
    (hi0 : vsLocal.reverse[init64Lvl0]? = some ⟨i64, ivTupVal64 w isTwo (vals initVals) 0⟩)
    (hi1 : isTwo = true → vsLocal.reverse[init64Lvl1]? = some ⟨i64,
      ivTupVal64 w isTwo (vals initVals) 1⟩)
    (hEv : evalAddrSpec vsOuter addr = some (sb, so))
    (hsh : sh = 2 ∨ sh = 3)
    (hcont : ∀ (vs' : List ((t : Ty) × Val t)) (loLvl hiLvl d' : Nat),
      let lo := sb + ((ivTupVal64 w isTwo (vals initVals) addr.ivIdx + so) <<< sh)
      let len := remVal * 2 ^ sh
      vs'.length = d' →
      vs'.reverse[loLvl]? = some ⟨i64, lo⟩ →
      vs'.reverse[hiLvl]? = some ⟨i64, lo + BitVec.ofNat 64 len⟩ →
      IntervalNoWrap lo len →
      (∀ (lvl : Nat) (x : (t : Ty) × Val t),
        vsLocal.reverse[lvl]? = some x → vs'.reverse[lvl]? = some x) →
      wp Γ Q X (denote Val Cont (cont loLvl hiLvl d') (vs' ++ vsOuter)
        (⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m) :
    wp Γ Q X (denote Val Cont
      (emitGuardInterval w isTwo initArgs rem64Lvl init64Lvl0 init64Lvl1 addr sh d cont)
      (vsLocal ++ vsOuter) (⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m := by
  dsimp only [evalAddrSpec] at hEv
  cases hdb : denoteArg vsOuter addr.base with
  | none => simp [hdb] at hEv
  | some baseA =>
    rw [hdb] at hEv; simp only [Option.bind_eq_bind, Option.bind_some] at hEv
    have hsh64 : sh < 64 := by rcases hsh with rfl | rfl <;> omega
    have hmod : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt hsh64]
    have hlenLt : remVal * 2 ^ sh < 2 ^ 64 := by rcases hsh with rfl | rfl <;> omega
    have hshMul : BitVec.ofNat 64 remVal <<< sh = BitVec.ofNat 64 (remVal * 2 ^ sh) := by
      rw [bv64_ofNat_shl]
    have hinitLvl : vsLocal.reverse[if (isTwo && addr.ivIdx != 0) = true then init64Lvl1 else
        init64Lvl0]? =
        some ⟨i64, ivTupVal64 w isTwo (vals initVals) addr.ivIdx⟩ := by
      by_cases hc : (isTwo && addr.ivIdx != 0) = true
      · simp only [hc, ↓reduceIte]
        have ⟨ht, hne⟩ := Bool.and_eq_true_iff.mp hc
        have h0 : (addr.ivIdx == 0) = false := by cases h0' : (addr.ivIdx == 0) <;> simp_all
        have heq : ivTupVal64 w isTwo (vals initVals) 1 =
            ivTupVal64 w isTwo (vals initVals) addr.ivIdx := by
          subst ht
          cases vals initVals with | mk v0 r =>
          cases r with | mk v1 u =>
          cases u; dsimp only [ivTupVal64, ivTupVal]
          simp only [h0, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [← heq]; exact hi1 ht
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have heq : ivTupVal64 w isTwo (vals initVals) 0 =
            ivTupVal64 w isTwo (vals initVals) addr.ivIdx := by
          cases isTwo with
          | false => rfl
          | true =>
            have h0 : (addr.ivIdx == 0) = true := by cases h0' : (addr.ivIdx == 0) <;> simp_all
            cases vals initVals with | mk v0 r =>
            cases r with | mk v1 u =>
            cases u; dsimp only [ivTupVal64, ivTupVal]
            simp only [h0, beq_self_eq_true, ↓reduceIte]
        rw [← heq]; exact hi0
    have hsb : baseA.val = sb := by
      cases hoff : addr.off? with
      | none => rw [hoff] at hEv; simp at hEv; exact hEv.1
      | some o =>
        rw [hoff] at hEv
        cases hdo : denoteArg vsOuter o with
        | none => simp [hdo] at hEv
        | some oA => simp [hdo] at hEv; exact hEv.1
    have hwith : ∀ (vs1 : List ((t : Ty) × Val t)) (d1 : Nat) (idxVar : Arg K i64)
        (idxVal : BitVec 64),
        vs1.length = d1 →
        (∀ (lvl : Nat) (x : (t : Ty) × Val t),
          vsLocal.reverse[lvl]? = some x → vs1.reverse[lvl]? = some x) →
        denoteArg (vs1 ++ vsOuter) idxVar = some (.var idxVal) →
        idxVal = ivTupVal64 w isTwo (vals initVals) addr.ivIdx + so →
        wp Γ Q X (denote Val Cont
          (.let_ (op2 (.shl i64) idxVar (.imm (BitVec.ofNat 64 sh)))
            (.let_ (op2 (.add i64) (tArgShift (d1 + 1) addr.base) (.var 0))
              (.let_ (op2 (.shl i64) (.var (d1 + 2 - 1 - rem64Lvl)) (.imm (BitVec.ofNat 64 sh)))
                (.let_ (op2 (.add i64) (.var (d1 + 2 - (d1 + 1))) (.var 0))
                  (.let_ (op2 (.cmp .ule i64 .bool rfl) (.var (d1 + 4 - 1 - (d1 + 1))) (.var 0))
                    (.jnz (.var 0)
                      (cont (d1 + 1) (d1 + 3) (d1 + 5))
                      (.jump (ts := ivSig w isTwo) 0 (shiftTupAbove 0 (d1 + 5) initArgs))))))))
          (vs1 ++ vsOuter) (⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m := by
      intro vs1 d1 idxVar idxVal hd1 hext1 hidx hidxEq
      let lo := sb + ((ivTupVal64 w isTwo (vals initVals) addr.ivIdx + so) <<< sh)
      let tot := BitVec.ofNat 64 (remVal * 2 ^ sh)
      rw [wp_let_op2, hidx]
      dsimp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, lift2, pushTup]
      rw [hmod, hidxEq, ← List.cons_append]
      rw [wp_let_op2,
        denoteArg_tArgShift_len (vsLocal := ⟨i64, _⟩ :: vs1) addr.base (d1 + 1) (by simp [hd1]) hdb,
        denoteArg_var0_app]
      dsimp only [OpCode.wp, arg_val_var, lift2, pushTup]
      rw [hsb, ← List.cons_append]
      let vs3 := ⟨i64, lo⟩ :: ⟨i64,
        (ivTupVal64 w isTwo (vals initVals) addr.ivIdx + so) <<< sh⟩ :: vs1
      have hrem3 : vs3.reverse[rem64Lvl]? = some ⟨i64, BitVec.ofNat 64 remVal⟩ :=
        rev_getElem?_cons (rev_getElem?_cons (hext1 rem64Lvl _ hRem))
      rw [wp_let_op2,
        denoteArg_lvl (vsLocal := vs3) (d := d1 + 2) (by simp [vs3, hd1]) hrem3]
      dsimp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, lift2, pushTup]
      rw [hmod, hshMul, ← List.cons_append]
      let vs4 := ⟨i64, tot⟩ :: vs3
      have hlo3 : vs3.reverse[d1 + 1]? = some ⟨i64, lo⟩ := by simp [vs3, List.reverse_cons, hd1]
      have hloArg4 := denoteArg_lvl (vsLocal := vs4) (vsRest := vsOuter) (d := d1 + 3)
        (by simp [vs4, vs3, hd1]) (rev_getElem?_cons hlo3)
      have heqIdx4 : d1 + 3 - 1 - (d1 + 1) = d1 + 2 - (d1 + 1) := by omega
      rw [heqIdx4] at hloArg4
      rw [wp_let_op2, hloArg4, denoteArg_var0_app]
      dsimp only [OpCode.wp, arg_val_var, lift2, pushTup]
      rw [← List.cons_append]
      let vs5 := ⟨i64, lo + tot⟩ :: vs4
      have hlo5 : vs5.reverse[d1 + 1]? = some ⟨i64, lo⟩ :=
        rev_getElem?_cons (rev_getElem?_cons hlo3)
      have hhi5 : vs5.reverse[d1 + 3]? = some ⟨i64, lo + tot⟩ := by
        simp [vs5, vs4, vs3, List.reverse_cons, hd1]
      rw [wp_let_op2,
        denoteArg_lvl (vsLocal := vs5) (d := d1 + 4) (by simp [vs5, vs4, vs3, hd1]) hlo5,
        denoteArg_var0_app]
      dsimp only [OpCode.wp, arg_val_var, liftCmp, evalBits_ule, pushTup]
      rw [denote_jnz_eq, denoteArg_var0]
      dsimp only [wp, arg_val_var]
      constructor
      · intro hule
        have hNW : IntervalNoWrap lo (remVal * 2 ^ sh) :=
          intervalNoWrap_of_ule hlenLt (BitVec.le_def.mpr (of_decide_eq_true hule))
        rw [← List.cons_append]
        exact hcont (⟨.bool, lo.ule (lo + tot)⟩ :: vs5) (d1 + 1) (d1 + 3) (d1 + 5)
          (by simp [vs5, vs4, vs3, hd1]) (rev_getElem?_cons hlo5) (rev_getElem?_cons hhi5) hNW
          (fun lvl x h => rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons
            (rev_getElem?_cons (rev_getElem?_cons (hext1 lvl x h))))))
      · intro _
        rw [← List.cons_append, denote_jump_eq, lookupL_0,
          denoteArgs_shiftTupAbove_len (vsLocal := ⟨.bool, lo.ule (lo + tot)⟩ :: vs5)
            initArgs (d1 + 5) (by simp [vs5, vs4, vs3, hd1]) hInit]
        exact hFall
    dsimp only [emitGuardInterval]
    cases hoff : addr.off? with
    | none =>
      rw [hoff] at hEv; simp at hEv
      exact hwith vsLocal d _ _ hd (fun _ _ h => h)
        (denoteArg_lvl hd (by simpa [Bool.and_eq_true] using hinitLvl))
        (by rw [← hEv.2, BitVec.add_zero])
    | some o =>
      rw [hoff] at hEv
      cases hdo : denoteArg vsOuter o with
      | none => simp [hdo] at hEv
      | some oA =>
        simp [hdo] at hEv
        rw [wp_let_op2,
          denoteArg_lvl hd (by simpa [Bool.and_eq_true] using hinitLvl),
          denoteArg_tArgShift_len (vsLocal := vsLocal) o d hd hdo]
        dsimp only [OpCode.wp, arg_val_var, lift2, pushTup]
        rw [← List.cons_append]
        exact hwith (⟨i64,
          ivTupVal64 w isTwo (vals initVals) addr.ivIdx + oA.val⟩ :: vsLocal) (d + 1)
          (.var 0) _ (by simp [hd]) (fun _ _ h => rev_getElem?_cons h) denoteArg_var0 (by
            rw [hEv.2])

private theorem allIdxPairs_of_lt {α : Type} : ∀ {xs : List α} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length), i < j → (xs[i], xs[j]) ∈ allIdxPairs xs
  | [], _, _, hi, _, _ => by cases hi
  | x :: xs, i, j, hi, hj, hlt => by
    dsimp only [allIdxPairs]
    rw [List.mem_append]
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        left; exact List.mem_map.mpr ⟨xs[j']'(by simpa using hj), List.getElem_mem _, rfl⟩
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        right
        exact allIdxPairs_of_lt (by simpa using hi) (by simpa using hj) (by omega)

/-- Record for an interval `(loLvl, hiLvl)` matching a concrete `(ptr, len)` in `vsLocal`. -/
private def IvRecMatch (vsLocal : List ((t : Ty) × Val t)) (iv : Nat × Nat)
    (lo : BitVec 64) (len : Nat) : Prop :=
  vsLocal.reverse[iv.1]? = some ⟨i64, lo⟩ ∧
  vsLocal.reverse[iv.2]? = some ⟨i64, lo + BitVec.ofNat 64 len⟩ ∧
  IntervalNoWrap lo len

private def SeenOk (vsLocal vsOuter : List ((t : Ty) × Val t))
    (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo)) (remVal : Nat)
    (seen : List ((AddrSpec × Nat) × (Nat × Nat))) : Prop :=
  ∀ (addr : AddrSpec) (sh loLvl hiLvl : Nat),
    ((addr, sh), (loLvl, hiLvl)) ∈ seen →
    ∃ sb so : BitVec 64,
      evalAddrSpec vsOuter addr = some (sb, so) ∧
      IvRecMatch vsLocal (loLvl, hiLvl)
        (sb + ((ivTupVal64 w isTwo ivs addr.ivIdx + so) <<< sh))
        (remVal * 2 ^ sh)

private theorem lookupGuardInterval_mem {addr : AddrSpec} {sh : Nat} :
    ∀ {seen : List ((AddrSpec × Nat) × (Nat × Nat))} {lo hi : Nat},
      lookupGuardInterval addr sh seen = some (lo, hi) →
      ((addr, sh), (lo, hi)) ∈ seen
  | [], _, _, h => by cases h
  | (k, v) :: rest, lo, hi, h => by
    dsimp only [lookupGuardInterval] at h
    split at h
    · next hEq =>
      cases h
      have hk : k = (addr, sh) := beq_iff_eq.mp hEq
      subst hk; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookupGuardInterval_mem h)

private theorem emitGuardIntervalCached_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsLocal vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo : Bool} {JLoop : Cont (ivSig w isTwo)}
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {initVals : Tup (Arg Val) (ivSig w isTwo)}
    {rem64Lvl init64Lvl0 init64Lvl1 remVal : Nat}
    {addr : AddrSpec} {sb so : BitVec 64} {sh d : Nat}
    {seen : List ((AddrSpec × Nat) × (Nat × Nat))} {m : Mem 64}
    {cont : Nat → Nat → Nat → List ((AddrSpec × Nat) × (Nat × Nat)) → TFlat rs}
    (hd : vsLocal.length = d)
    (hInit : denoteArgs vsOuter initArgs = some initVals)
    (hFall : JLoop (vals initVals) m)
    (hRem : vsLocal.reverse[rem64Lvl]? = some ⟨i64, BitVec.ofNat 64 remVal⟩)
    (hRem60 : remVal < 2 ^ 60)
    (hi0 : vsLocal.reverse[init64Lvl0]? = some ⟨i64, ivTupVal64 w isTwo (vals initVals) 0⟩)
    (hi1 : isTwo = true → vsLocal.reverse[init64Lvl1]? = some ⟨i64,
      ivTupVal64 w isTwo (vals initVals) 1⟩)
    (hSeen : SeenOk vsLocal vsOuter w isTwo (vals initVals) remVal seen)
    (hEv : evalAddrSpec vsOuter addr = some (sb, so))
    (hsh : sh = 2 ∨ sh = 3)
    (hcont : ∀ (vs' : List ((t : Ty) × Val t)) (loLvl hiLvl d' : Nat)
        (seen' : List ((AddrSpec × Nat) × (Nat × Nat))),
      let lo := sb + ((ivTupVal64 w isTwo (vals initVals) addr.ivIdx + so) <<< sh)
      let len := remVal * 2 ^ sh
      vs'.length = d' →
      vs'.reverse[loLvl]? = some ⟨i64, lo⟩ →
      vs'.reverse[hiLvl]? = some ⟨i64, lo + BitVec.ofNat 64 len⟩ →
      IntervalNoWrap lo len →
      SeenOk vs' vsOuter w isTwo (vals initVals) remVal seen' →
      (∀ (lvl : Nat) (x : (t : Ty) × Val t),
        vsLocal.reverse[lvl]? = some x → vs'.reverse[lvl]? = some x) →
      wp Γ Q X (denote Val Cont (cont loLvl hiLvl d' seen') (vs' ++ vsOuter)
        (⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m) :
    wp Γ Q X (denote Val Cont
      (emitGuardIntervalCached w isTwo initArgs rem64Lvl init64Lvl0 init64Lvl1
        addr sh d seen cont)
      (vsLocal ++ vsOuter) (⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m := by
  dsimp only [emitGuardIntervalCached]
  cases hlu : lookupGuardInterval addr sh seen with
  | some p =>
    rcases p with ⟨loLvl, hiLvl⟩
    have hmem := lookupGuardInterval_mem hlu
    obtain ⟨sb', so', hEv', hRec⟩ := hSeen addr sh loLvl hiLvl hmem
    rw [hEv] at hEv'; cases hEv'
    exact hcont vsLocal loLvl hiLvl d seen hd hRec.1 hRec.2.1 hRec.2.2 hSeen (fun _ _ h => h)
  | none =>
    refine emitGuardInterval_wp hd hInit hFall hRem hRem60 hi0 hi1 hEv hsh
      fun vs' loLvl hiLvl d' hd' hlo hhi hnw hext => ?_
    refine hcont vs' loLvl hiLvl d' (((addr, sh), (loLvl, hiLvl)) :: seen) hd' hlo hhi hnw ?_ hext
    intro a s lo' hi' hmem
    rw [List.mem_cons] at hmem
    rcases hmem with hEq | hOld
    · cases hEq; exact ⟨sb, so, hEv, hlo, hhi, hnw⟩
    · obtain ⟨sb', so', hEv', hR⟩ := hSeen a s lo' hi' hOld
      exact ⟨sb', so', hEv', hext _ _ hR.1, hext _ _ hR.2.1, hR.2.2⟩

private theorem mem_dedupIntervalPairs_subset {xs : List ((Nat × Nat) × (Nat × Nat))}
    {p : (Nat × Nat) × (Nat × Nat)} (h : p ∈ dedupIntervalPairs xs) : p ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    dsimp only [dedupIntervalPairs] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rw [List.mem_cons] at h ⊢
      rcases h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (ih h')

private theorem mkCopyBoundsMulti_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo : Bool} {JLoop : Cont (ivSig w isTwo)}
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {initVals : Tup (Arg Val) (ivSig w isTwo)}
    {onPass : Nat → TFlat rs} {rem64Lvl init64Lvl0 init64Lvl1 remVal : Nat} {m : Mem 64}
    (hInit : denoteArgs vsOuter initArgs = some initVals)
    (hFall : JLoop (vals initVals) m)
    (hNwIv : IvNoWrap w isTwo (vals initVals) remVal)
    (hRem60 : remVal < 2 ^ 60) :
    ∀ (streams : List CopyStream) (csts cAcc : List ConcCopyStream)
      (vsLocal : List ((t : Ty) × Val t)) (d : Nat)
      (seen : List ((AddrSpec × Nat) × (Nat × Nat)))
      (srcIvs dstIvs : List (Nat × Nat)),
      vsLocal.length = d →
      vsLocal.reverse[rem64Lvl]? = some ⟨i64, BitVec.ofNat 64 remVal⟩ →
      vsLocal.reverse[init64Lvl0]? = some ⟨i64, ivTupVal64 w isTwo (vals initVals) 0⟩ →
      (isTwo = true → vsLocal.reverse[init64Lvl1]? = some ⟨i64,
        ivTupVal64 w isTwo (vals initVals) 1⟩) →
      SeenOk vsLocal vsOuter w isTwo (vals initVals) remVal seen →
      evalCopyStreams vsOuter streams = some csts →
      (∀ s ∈ csts, s.srcIvIdx < numIVs isTwo ∧ s.dstIvIdx < numIVs isTwo) →
      (∀ s ∈ cAcc, s.srcIvIdx < numIVs isTwo ∧ s.dstIvIdx < numIVs isTwo) →
      (hLenS : srcIvs.length = cAcc.length) →
      (hLenD : dstIvs.length = cAcc.length) →
      (∀ k (hk : k < cAcc.length),
        IvRecMatch vsLocal (srcIvs[k]'(hLenS.symm ▸ hk)) (cAcc[k].srcPtr w isTwo (vals initVals))
          (remVal * cAcc[k].elemBytes) ∧
        IvRecMatch vsLocal (dstIvs[k]'(hLenD.symm ▸ hk)) (cAcc[k].dstPtr w isTwo (vals initVals))
          (remVal * cAcc[k].elemBytes)) →
      (∀ (vsEnd : List ((t : Ty) × Val t)) (dEnd : Nat),
        vsEnd.length = dEnd →
        CopyDisjInv w isTwo (vals initVals) remVal (cAcc.reverse ++ csts) →
        wp Γ Q X (denote Val Cont (onPass dEnd) (vsEnd ++ vsOuter)
          (⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m) →
      wp Γ Q X (denote Val Cont
        (mkCopyBoundsMulti w isTwo initArgs onPass rem64Lvl init64Lvl0 init64Lvl1
          streams d seen srcIvs dstIvs)
        (vsLocal ++ vsOuter) (⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m
  | [], csts, cAcc, vsLocal, d, _, srcIvs, dstIvs, hd, _, _, _, _, hev, _, hAccIv,
      hLenS, hLenD, hRec, hPass => by
    cases hev
    dsimp only [mkCopyBoundsMulti]
    let allPairs := (srcIvs.flatMap fun s => dstIvs.map (s, ·)) ++ allIdxPairs dstIvs
    have hExAll : ∀ p ∈ allPairs,
        ∃ loA hiA loB hiB : BitVec 64,
          vsLocal.reverse[p.1.1]? = some ⟨i64, loA⟩ ∧ vsLocal.reverse[p.1.2]? = some ⟨i64, hiA⟩ ∧
          vsLocal.reverse[p.2.1]? = some ⟨i64, loB⟩ ∧
          vsLocal.reverse[p.2.2]? = some ⟨i64, hiB⟩ := by
      intro p hp
      rw [List.mem_append] at hp
      rcases hp with hsd | hdd
      · rw [List.mem_flatMap] at hsd
        rcases hsd with ⟨s, hs, hdm⟩
        rw [List.mem_map] at hdm
        rcases hdm with ⟨dst, hd', rfl⟩
        obtain ⟨ks, hks, rfl⟩ := List.getElem_of_mem hs
        obtain ⟨kd, hkd, rfl⟩ := List.getElem_of_mem hd'
        have rS := (hRec ks (by omega)).1
        have rD := (hRec kd (by omega)).2
        exact ⟨_, _, _, _, rS.1, rS.2.1, rD.1, rD.2.1⟩
      · have ⟨hp1, hp2⟩ := allIdxPairs_mem hdd
        obtain ⟨k1, hk1, h1eq⟩ := List.getElem_of_mem hp1
        obtain ⟨k2, hk2, h2eq⟩ := List.getElem_of_mem hp2
        have r1 := (hRec k1 (by omega)).2
        have r2 := (hRec k2 (by omega)).2
        rw [← h1eq, ← h2eq]
        exact ⟨_, _, _, _, r1.1, r1.2.1, r2.1, r2.2.1⟩
    have hEx : ∀ p ∈ dedupIntervalPairs allPairs,
        ∃ loA hiA loB hiB : BitVec 64,
          vsLocal.reverse[p.1.1]? = some ⟨i64, loA⟩ ∧ vsLocal.reverse[p.1.2]? = some ⟨i64, hiA⟩ ∧
          vsLocal.reverse[p.2.1]? = some ⟨i64, loB⟩ ∧ vsLocal.reverse[p.2.2]? = some ⟨i64, hiB⟩ :=
      fun p hp => hExAll p (mem_dedupIntervalPairs_subset hp)
    refine mkPairChecksTup_wp hInit hFall _ vsLocal d hd hEx fun vsEnd dEnd hdEnd hDedup =>
      hPass vsEnd dEnd hdEnd ?_
    have hAll : ∀ p ∈ allPairs, ∀ loA hiA loB hiB : BitVec 64,
        vsLocal.reverse[p.1.1]? = some ⟨i64, loA⟩ →
        vsLocal.reverse[p.1.2]? = some ⟨i64, hiA⟩ →
        vsLocal.reverse[p.2.1]? = some ⟨i64, loB⟩ →
        vsLocal.reverse[p.2.2]? = some ⟨i64, hiB⟩ →
        hiA ≤ loB ∨ hiB ≤ loA := by
      intro p hp loA hiA loB hiB h1 h2 h3 h4
      rcases mem_dedupIntervalPairs_symm hp with hd1 | hd2
      · exact hDedup p hd1 loA hiA loB hiB h1 h2 h3 h4
      · exact (hDedup (p.2, p.1) hd2 loB hiB loA hiA h3 h4 h1 h2).symm
    rw [List.append_nil]
    refine ⟨hNwIv, hRem60, ?_, ?_, ?_⟩
    · intro s hs
      have hs' := List.mem_reverse.mp hs
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs'
      have ⟨hsi, hdi⟩ := hAccIv _ (List.getElem_mem hk)
      exact ⟨hsi, hdi, (hRec k hk).1.2.2, (hRec k hk).2.2.2⟩
    · intro s1 hs1 s2 hs2
      obtain ⟨k1, hk1, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hs1)
      obtain ⟨k2, hk2, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hs2)
      have r1 := (hRec k1 hk1).1
      have r2 := (hRec k2 hk2).2
      have hmem : (srcIvs[k1]'(by omega), dstIvs[k2]'(by omega)) ∈ allPairs :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨srcIvs[k1]'(by omega), List.getElem_mem _,
          List.mem_map.mpr ⟨dstIvs[k2]'(by omega), List.getElem_mem _, rfl⟩⟩)
      exact intervalsDisj_of_or_ule r1.2.2 r2.2.2 (hAll _ hmem _ _ _ _ r1.1 r1.2.1 r2.1 r2.2.1)
    · intro i j hi hj hne
      have hi' : cAcc.length - 1 - i < cAcc.length := by rw [List.length_reverse] at hi; omega
      have hj' : cAcc.length - 1 - j < cAcc.length := by rw [List.length_reverse] at hj; omega
      have hri : cAcc.reverse[i] = cAcc[cAcc.length - 1 - i] := List.getElem_reverse hi
      have hrj : cAcc.reverse[j] = cAcc[cAcc.length - 1 - j] := List.getElem_reverse hj
      rw [hri, hrj]
      have r1 := (hRec (cAcc.length - 1 - i) hi').2
      have r2 := (hRec (cAcc.length - 1 - j) hj').2
      have hne' : cAcc.length - 1 - i ≠ cAcc.length - 1 - j := by
        rw [List.length_reverse] at hi hj; omega
      by_cases hlt : cAcc.length - 1 - i < cAcc.length - 1 - j
      · have hmem :
            (dstIvs[cAcc.length - 1 - i]'(by omega), dstIvs[cAcc.length - 1 - j]'(by omega)) ∈
            allPairs :=
          List.mem_append_right _ (allIdxPairs_of_lt (by omega) (by omega) hlt)
        exact intervalsDisj_of_or_ule r1.2.2 r2.2.2 (hAll _ hmem _ _ _ _ r1.1 r1.2.1 r2.1 r2.2.1)
      · have hgt : cAcc.length - 1 - j < cAcc.length - 1 - i := by omega
        have hmem :
            (dstIvs[cAcc.length - 1 - j]'(by omega), dstIvs[cAcc.length - 1 - i]'(by omega)) ∈
            allPairs :=
          List.mem_append_right _ (allIdxPairs_of_lt (by omega) (by omega) hgt)
        exact (intervalsDisj_of_or_ule r2.2.2 r1.2.2
          (hAll _ hmem _ _ _ _ r2.1 r2.2.1 r1.1 r1.2.1)).symm
  | st :: rest, csts, cAcc, vsLocal, d, seen, srcIvs, dstIvs, hd, hRem, hi0, hi1,
      hSeen, hev, hStsIv, hAccIv, hLenS, hLenD, hRec, hPass => by
    dsimp only [evalCopyStreams] at hev
    cases hcs : evalCopyStream vsOuter st with
    | none => simp [hcs] at hev
    | some cs =>
      rw [hcs] at hev; simp only [Option.bind_eq_bind, Option.bind_some] at hev
      cases hcr : evalCopyStreams vsOuter rest with
      | none => simp [hcr] at hev
      | some cr =>
        rw [hcr] at hev; simp only [Option.bind_some, Option.some.injEq] at hev
        subst hev
        dsimp only [evalCopyStream] at hcs
        cases hsrcEv : evalAddrSpec vsOuter st.src with
        | none => simp [hsrcEv] at hcs
        | some sp =>
          rcases sp with ⟨sb, so⟩
          rw [hsrcEv] at hcs; simp only [Option.bind_eq_bind, Option.bind_some] at hcs
          cases hdstEv : evalAddrSpec vsOuter st.dst with
          | none => simp [hdstEv] at hcs
          | some dp =>
            rcases dp with ⟨db, doff⟩
            rw [hdstEv] at hcs; simp only [Option.bind_some, Option.some.injEq] at hcs
            subst hcs
            dsimp only [mkCopyBoundsMulti]
            have hsh : st.shift = 2 ∨ st.shift = 3 := by
              dsimp [CopyStream.shift]; cases st.is64 <;> simp
            have hpow : (2 : Nat) ^ st.shift = (if st.is64 then 8 else 4) := by
              dsimp [CopyStream.shift]; cases st.is64 <;> decide
            refine emitGuardIntervalCached_wp hd hInit hFall hRem hRem60 hi0 hi1 hSeen hsrcEv hsh
              fun vs1 sLo sHi d1 seen1 hd1 hsLo hsHi hsNW hSeen1 hext1 => ?_
            refine emitGuardIntervalCached_wp hd1 hInit hFall (hext1 _ _ hRem) hRem60
              (hext1 _ _ hi0) (fun ht => hext1 _ _ (hi1 ht)) hSeen1 hdstEv hsh
              fun vs2 dLo dHi d2 seen2 hd2 hdLo hdHi hdNW hSeen2 hext2 => ?_
            let cst : ConcCopyStream :=
              { is64 := st.is64, srcBase := sb, srcOff := so, srcIvIdx := st.src.ivIdx,
                dstBase := db, dstOff := doff, dstIvIdx := st.dst.ivIdx }
            refine mkCopyBoundsMulti_wp hInit hFall hNwIv hRem60 rest cr (cst :: cAcc) vs2 d2
              seen2 ((sLo, sHi) :: srcIvs) ((dLo, dHi) :: dstIvs) hd2
              (hext2 _ _ (hext1 _ _ hRem)) (hext2 _ _ (hext1 _ _ hi0))
              (fun ht => hext2 _ _ (hext1 _ _ (hi1 ht))) hSeen2 hcr
              (fun s hs => hStsIv s (List.mem_cons_of_mem _ hs))
              (fun s hs => by
                rw [List.mem_cons] at hs
                rcases hs with rfl | hs
                · exact hStsIv cst (List.mem_cons_self ..)
                · exact hAccIv s hs)
              (by simp [hLenS]) (by simp [hLenD]) ?_ ?_
            · intro k hk
              cases k with
              | zero =>
                refine ⟨⟨hext2 _ _ hsLo, ?_, ?_⟩, ⟨hdLo, ?_, ?_⟩⟩
                · have h := hext2 _ _ hsHi
                  simp only [cst, ConcCopyStream.srcPtr, ConcCopyStream.shift, CopyStream.shift,
                    ConcCopyStream.elemBytes, hpow] at h ⊢; exact h
                · simp only [cst, ConcCopyStream.srcPtr, ConcCopyStream.shift, CopyStream.shift,
                    ConcCopyStream.elemBytes, hpow] at hsNW ⊢; exact hsNW
                · simp only [cst, ConcCopyStream.dstPtr, ConcCopyStream.shift, CopyStream.shift,
                    ConcCopyStream.elemBytes, hpow] at hdHi ⊢; exact hdHi
                · simp only [cst, ConcCopyStream.dstPtr, ConcCopyStream.shift, CopyStream.shift,
                    ConcCopyStream.elemBytes, hpow] at hdNW ⊢; exact hdNW
              | succ k' =>
                have ⟨rS, rD⟩ := hRec k' (by simpa using hk)
                exact ⟨⟨hext2 _ _ (hext1 _ _ rS.1), hext2 _ _ (hext1 _ _ rS.2.1), rS.2.2⟩,
                  ⟨hext2 _ _ (hext1 _ _ rD.1), hext2 _ _ (hext1 _ _ rD.2.1), rD.2.2⟩⟩
            · intro vsEnd dEnd hdEnd hinv'
              have hEq : (cst :: cAcc).reverse ++ cr = cAcc.reverse ++ cst :: cr := by
                simp [List.reverse_cons, List.append_assoc]
              rw [hEq] at hinv'
              exact hPass vsEnd dEnd hdEnd hinv'

private theorem mkCopyBounds_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsLocal vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo : Bool} {JLoop : Cont (ivSig w isTwo)}
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {initVals : Tup (Arg Val) (ivSig w isTwo)}
    {onPass : Nat → TFlat rs} {rem64Lvl init64Lvl0 init64Lvl1 remVal d : Nat}
    {streams : List CopyStream} {cAll : List ConcCopyStream} {m : Mem 64}
    (hd : vsLocal.length = d)
    (hInit : denoteArgs vsOuter initArgs = some initVals)
    (hFall : JLoop (vals initVals) m)
    (hNwIv : IvNoWrap w isTwo (vals initVals) remVal)
    (hRem60 : remVal < 2 ^ 60)
    (hRemGe : ∀ useVec16, copyStrideFor useVec16 streams ≤ remVal)
    (hRem : vsLocal.reverse[rem64Lvl]? = some ⟨i64, BitVec.ofNat 64 remVal⟩)
    (hi0 : vsLocal.reverse[init64Lvl0]? = some ⟨i64, ivTupVal64 w isTwo (vals initVals) 0⟩)
    (hi1 : isTwo = true → vsLocal.reverse[init64Lvl1]? = some ⟨i64,
      ivTupVal64 w isTwo (vals initVals) 1⟩)
    (hEv : evalCopyStreams vsOuter streams = some cAll)
    (hStsIv : ∀ s ∈ cAll, s.srcIvIdx < numIVs isTwo ∧ s.dstIvIdx < numIVs isTwo)
    (hPass : ∀ (vsEnd : List ((t : Ty) × Val t)) (dEnd : Nat),
      vsEnd.length = dEnd →
      WideEntryInv w isTwo (vals initVals) remVal cAll →
      wp Γ Q X (denote Val Cont (onPass dEnd) (vsEnd ++ vsOuter)
        (⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m) :
    wp Γ Q X (denote Val Cont
      (mkCopyBounds w isTwo initArgs onPass rem64Lvl init64Lvl0 init64Lvl1 streams d)
      (vsLocal ++ vsOuter) (⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m := by
  cases streams with
  | nil =>
    cases hEv
    dsimp only [mkCopyBounds]
    exact mkCopyBoundsMulti_wp hInit hFall hNwIv hRem60 [] [] [] vsLocal d [] [] [] hd
      hRem hi0 hi1 (fun _ _ _ _ h => by cases h) rfl hStsIv (fun _ h => by cases h)
      rfl rfl (fun _ hk => by cases hk) hPass
  | cons st rest =>
    cases rest with
    | nil =>
      dsimp only [evalCopyStreams] at hEv
      cases hcs : evalCopyStream vsOuter st with
      | none => simp [hcs] at hEv
      | some cs =>
        rw [hcs] at hEv; simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hEv
        subst hEv
        dsimp only [evalCopyStream] at hcs
        cases hsrcEv : evalAddrSpec vsOuter st.src with
        | none => simp [hsrcEv] at hcs
        | some sp =>
          rcases sp with ⟨sb, so⟩
          rw [hsrcEv] at hcs; simp only [Option.bind_eq_bind, Option.bind_some] at hcs
          cases hdstEv : evalAddrSpec vsOuter st.dst with
          | none => simp [hdstEv] at hcs
          | some dp =>
            rcases dp with ⟨db, doff⟩
            rw [hdstEv] at hcs; simp only [Option.bind_some, Option.some.injEq] at hcs
            subst hcs
            dsimp only [mkCopyBounds]
            have hsh : st.shift = 2 ∨ st.shift = 3 := by
              dsimp [CopyStream.shift]; cases st.is64 <;> simp
            have hpow : (2 : Nat) ^ st.shift = (if st.is64 then 8 else 4) := by
              dsimp [CopyStream.shift]; cases st.is64 <;> decide
            have h32 : 32 ≤ remVal * 2 ^ st.shift := by
              have hGe : (if st.is64 then 4 else 8) ≤ remVal := hRemGe true
              rw [hpow]; cases h64 : st.is64 <;> simp [h64] at hGe ⊢ <;> omega
            refine emitGuardInterval_wp hd hInit hFall hRem hRem60 hi0 hi1 hsrcEv hsh
              fun vs1 sLo sHi d1 hd1 hsLo hsHi hsNW hext1 => ?_
            refine emitGuardInterval_wp hd1 hInit hFall (hext1 _ _ hRem) hRem60 (hext1 _ _ hi0)
              (fun ht => hext1 _ _ (hi1 ht)) hdstEv hsh
              fun vs2 dLo dHi d2 hd2 hdLo _ hdNW hext2 => ?_
            refine mkForwardCheckTup_wp hd2 hInit hFall h32 hsNW hdNW (hext2 _ _ hsLo)
              (hext2 _ _ hsHi) hdLo fun vs4 hd4 hFS => ?_
            refine hPass vs4 (d2 + 4) hd4 ?_
            have ⟨hsi, hdi⟩ := hStsIv _ (List.mem_cons_self ..)
            refine ⟨hNwIv, hRem60, hsi, hdi, ?_, ?_, Or.inr ?_⟩
            · simpa [ConcCopyStream.srcPtr, ConcCopyStream.shift, CopyStream.shift,
                ConcCopyStream.elemBytes, hpow] using hsNW
            · simpa [ConcCopyStream.dstPtr, ConcCopyStream.shift, CopyStream.shift,
                ConcCopyStream.elemBytes, hpow] using hdNW
            · simpa [ConcCopyStream.srcPtr, ConcCopyStream.dstPtr, ConcCopyStream.shift,
                CopyStream.shift, ConcCopyStream.elemBytes, hpow] using hFS
    | cons st2 rest2 =>
      dsimp only [mkCopyBounds]
      have hNotSing : ∀ c, cAll ≠ [c] := by
        intro c hEq; subst hEq
        dsimp only [evalCopyStreams] at hEv
        cases h1 : evalCopyStream vsOuter st with
        | none => simp [h1] at hEv
        | some _ =>
          rw [h1] at hEv; simp only [Option.bind_eq_bind, Option.bind_some] at hEv
          cases h2 : evalCopyStream vsOuter st2 with
          | none => simp [h2] at hEv
          | some _ =>
            rw [h2] at hEv; simp only [Option.bind_some] at hEv
            cases h3 : evalCopyStreams vsOuter rest2 <;> simp [h3] at hEv
      refine mkCopyBoundsMulti_wp hInit hFall hNwIv hRem60 (st :: st2 :: rest2) cAll [] vsLocal d
        [] [] [] hd hRem hi0 hi1 (fun _ _ _ _ h => by cases h) hEv hStsIv
        (fun _ h => by cases h) rfl rfl (fun _ hk => by cases hk)
        fun vsEnd dEnd hdEnd hInv => hPass vsEnd dEnd hdEnd ?_
      cases hc : cAll with
      | nil => rw [hc] at hInv; exact hInv
      | cons c0 cr =>
        cases cr with
        | nil => exact absurd hc (hNotSing c0)
        | cons _ _ => rw [hc] at hInv; exact hInv

private theorem copyStrideFor_le_minTrip (useVec16 : Bool) (streams : List CopyStream)
    (hNe : streams ≠ []) :
    copyStrideFor useVec16 streams ≤ copyMinTrip streams := by
  cases streams with
  | nil => exact absurd rfl hNe
  | cons st rest =>
    cases rest with
    | nil => exact Nat.le_refl _
    | cons _ rest2 =>
      cases rest2 with
      | nil => change (if useVec16 then 2 else 4) ≤ 16; cases useVec16 <;> decide
      | cons _ _ => change (if useVec16 then 2 else 4) ≤ 32; cases useVec16 <;> decide

private theorem copyMinTrip_lt_pow32 (streams : List CopyStream) :
    copyMinTrip streams < 2 ^ 32 := by
  cases streams with
  | nil => decide
  | cons st rest =>
    cases rest with
    | nil =>
      change (if st.is64 then 4 else 8) < 2 ^ 32
      cases st.is64 <;> decide
    | cons _ rest2 =>
      cases rest2 with
      | nil => change 16 < 2 ^ 32; decide
      | cons _ _ => change 32 < 2 ^ 32; decide

private theorem mkCopyWideWrapper_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {cfg : CopyWidenConfig}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 isTwo isLt : Bool} {ivIdx : Nat}
    {body : TFlat rs}
    {JLoop : Cont (ivSig (if is32 then 32 else 64) isTwo)}
    {initArgs : Tup (Arg K) (ivSig (if is32 then 32 else 64) isTwo)}
    {initVals : Tup (Arg Val) (ivSig (if is32 then 32 else 64) isTwo)}
    {bnd : Arg K (.bits (if is32 then 32 else 64))}
    {bndA : Arg Val (.bits (if is32 then 32 else 64))}
    {streams : List CopyStream} {cAll : List ConcCopyStream} {poison? : Option (BitVec 32)}
    {m : Mem 64}
    (hNe : streams ≠ [])
    (hivIdx : ivIdx < numIVs isTwo)
    (hInit : denoteArgs vsOuter initArgs = some initVals)
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hEv : evalCopyStreams vsOuter streams = some cAll)
    (hm : matchCopyBody is32 isTwo #[] body =
      some (mkCopyBound is32 isLt ivIdx bnd, streams, poison?))
    (hPoisonWf : poison?.isSome = true → ∃ st, streams = [st] ∧ st.is64 = false)
    (hStsIv : ∀ s ∈ cAll, s.srcIvIdx < numIVs isTwo ∧ s.dstIvIdx < numIVs isTwo)
    (hUnfL : ∀ ivs' m', JLoop ivs' m' →
      wp Γ Q X (denote Val Cont body (pushTup ivs' vsOuter)
        (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m')
    (hFall : JLoop (vals initVals) m) :
    wp Γ Q X (denote Val Cont
      (mkCopyWideWrapper cfg (if is32 then 32 else 64) isTwo isLt ivIdx initArgs bnd streams
        poison?)
      vsOuter (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m := by
  let w := if is32 then 32 else 64
  let minTrip := copyMinTrip streams
  have hMinW : minTrip < 2 ^ w := by
    have h32 := copyMinTrip_lt_pow32 streams
    dsimp [w]; cases is32 <;> simp <;> omega
  obtain ⟨initCA, hdInitC, hvInitC⟩ := denoteArg_getIVArg w isTwo hInit ivIdx
  let cmpB : Bool := (if isLt then CmpOp.ult else CmpOp.ule).evalBits initCA.val bndA.val
  dsimp only [mkCopyWideWrapper]
  rw [wp_let_op2, hdInitC, hBnd]
  dsimp only [OpCode.wp, liftCmp, pushTup]
  rw [denote_jnz_eq, denoteArg_var0]
  dsimp only [wp, arg_val_var]
  constructor
  · intro hCmp
    have hLe : ivTupVal w isTwo (vals initVals) ivIdx ≤ bndA.val := by
      rw [← hvInitC]
      cases isLt with
      | true =>
        change initCA.val.ult bndA.val = true at hCmp
        exact BitVec.le_of_lt (BitVec.lt_def.mpr (of_decide_eq_true hCmp))
      | false =>
        change initCA.val.ule bndA.val = true at hCmp
        exact BitVec.le_def.mpr (of_decide_eq_true hCmp)
    rw [wp_let_op2, denoteArg_tArgShift_1 bnd hBnd, denoteArg_tArgShift_1 _ hdInitC]
    dsimp only [OpCode.wp, lift2, pushTup]
    let remBv : BitVec w := bndA.val - initCA.val
    have hremEq : remBv = bndA.val - ivTupVal w isTwo (vals initVals) ivIdx := by
      dsimp only [remBv]; rw [hvInitC]
    rw [wp_let_op2, denoteArg_var0]
    dsimp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, liftCmp, evalBits_ule, pushTup]
    rw [denote_jnz_eq, denoteArg_var0]
    dsimp only [wp, arg_val_var]
    constructor
    · intro hStep
      have hMinLeRem : minTrip ≤ remBv.toNat := by
        have h := of_decide_eq_true hStep
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMinW] at h
        exact h
      have hStLeRem : ∀ u, copyStrideFor u streams ≤ remBv.toNat := fun u =>
        Nat.le_trans (copyStrideFor_le_minTrip u streams hNe) hMinLeRem
      have hStLeBnd : copyStrideFor cfg.useVec16 streams ≤ bndA.val.toNat := by
        have hsub : remBv.toNat = bndA.val.toNat - (ivTupVal w isTwo (vals initVals) ivIdx).toNat :=
          by rw [hremEq, BitVec.toNat_sub_of_le hLe]
        have := hStLeRem cfg.useVec16
        omega
      obtain ⟨init0A, hdInit0, hvInit0⟩ := denoteArg_getIVArg w isTwo hInit 0
      cases is32 with
      | true =>
        simp only [↓reduceIte, ↓reduceDIte]
        rw [wp_let_op1, denoteArg_var1]
        dsimp only [OpCode.wp, arg_val_var, pushTup]
        let vs4 : List ((t : Ty) × Val t) :=
          [⟨i64, remBv.setWidth 64⟩, ⟨.bool, (BitVec.ofNat 32 minTrip).ule remBv⟩,
           ⟨i32, remBv⟩, ⟨.bool, cmpB⟩]
        change wp Γ Q X (denote Val Cont _ (vs4 ++ vsOuter) _) m
        rw [wp_let_op1, denoteArg_tArgShift_len (vsLocal := vs4) _ 4 rfl hdInit0]
        dsimp only [OpCode.wp, pushTup]
        have hremLt32 : remBv.toNat < 2 ^ 32 := remBv.isLt
        have hbndLt32 : bndA.val.toNat < 2 ^ 32 := bndA.val.isLt
        have hrem64 : remBv.setWidth 64 = BitVec.ofNat 64 remBv.toNat := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have hrem60 : remBv.toNat < 2 ^ 60 := by omega
        have hremC : (ivTupVal 32 isTwo (vals initVals) ivIdx).toNat + remBv.toNat ≤ 2 ^ 32 := by
          have hsub : remBv.toNat = bndA.val.toNat -
              (ivTupVal 32 isTwo (vals initVals) ivIdx).toNat := by
            rw [hremEq, BitVec.toNat_sub_of_le hLe]; rfl
          have hleN : (ivTupVal 32 isTwo (vals initVals) ivIdx).toNat ≤ bndA.val.toNat :=
            BitVec.le_def.mp hLe
          omega
        cases isTwo with
        | true =>
          simp only [↓reduceIte]
          obtain ⟨init1A, hdInit1, hvInit1⟩ := denoteArg_getIVArg w true hInit 1
          rw [← List.cons_append, wp_let_op1,
            denoteArg_tArgShift_len (vsLocal := ⟨i64, init0A.val.setWidth 64⟩ :: vs4) _ 5 rfl
              hdInit1]
          dsimp only [OpCode.wp, pushTup]
          rw [← List.cons_append]
          let vs6 : List ((t : Ty) × Val t) :=
            ⟨i64, init1A.val.setWidth 64⟩ :: ⟨i64, init0A.val.setWidth 64⟩ :: vs4
          let otherIdx := if ivIdx == 0 then 1 else 0
          have hOtherVal : vs6.reverse[if ivIdx == 0 then 5 else 4]? =
              some ⟨i64, (ivTupVal 32 true (vals initVals) otherIdx).setWidth 64⟩ := by
            by_cases h0 : (ivIdx == 0) = true
            · simp only [otherIdx, h0, ↓reduceIte, vs6, vs4, List.reverse_cons, hvInit1]; rfl
            · simp only [otherIdx, h0, Bool.false_eq_true, ↓reduceIte, vs6, vs4, List.reverse_cons,
                hvInit0]; rfl
          have hOtherArg := denoteArg_lvl (vsLocal := vs6) (vsRest := vsOuter) (d := 6) rfl
            hOtherVal
          have hRemArg := denoteArg_lvl (vsLocal := vs6) (vsRest := vsOuter) (d := 6) rfl
            (lvl := 3) (v := remBv.setWidth 64) (by dsimp [vs6, vs4]; rfl)
          rw [wp_let_op2, hOtherArg, hRemArg]
          dsimp only [OpCode.wp, arg_val_var, lift2, pushTup]
          rw [wp_let_op2, denoteArg_var0]
          dsimp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, liftCmp, evalBits_ule,
            pushTup]
          rw [denote_jnz_eq, denoteArg_var0]
          dsimp only [wp, arg_val_var]
          constructor
          · intro hNoWrap
            have hOtherLe : (ivTupVal 32 true (vals initVals) otherIdx).toNat + remBv.toNat ≤
                2 ^ 32 := by
              have hle64 := BitVec.le_def.mpr (of_decide_eq_true hNoWrap)
              rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
                BitVec.toNat_ofNat] at hle64
              have h1 := (ivTupVal 32 true (vals initVals) otherIdx).isLt
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by decide : 2 ^ 32 < 2 ^ 64)] at hle64
              exact hle64
            have hIvNw : IvNoWrap 32 true (vals initVals) remBv.toNat := by
              refine ⟨Or.inl rfl, fun _ idx hidx => ?_⟩
              dsimp [numIVs] at hidx hivIdx
              have hcases : idx = ivIdx ∨ idx = otherIdx := by
                dsimp [otherIdx]; by_cases h0 : ivIdx = 0 <;> simp [h0] <;> omega
              rcases hcases with rfl | rfl
              · exact hremC
              · exact hOtherLe
            rw [← List.cons_append, ← List.cons_append]
            refine mkCopyBounds_wp (vsLocal := ⟨.bool, _⟩ :: ⟨i64, _⟩ :: vs6) rfl hInit hFall hIvNw
              hrem60 hStLeRem
              (by dsimp [vs6, vs4]; rw [hrem64]; rfl)
              (by dsimp [vs6, vs4, ivTupVal64]; rw [hvInit0]; rfl)
              (fun _ => by dsimp [vs6, vs4, ivTupVal64]; rw [hvInit1]; rfl)
              hEv hStsIv
              fun vsEnd dEnd hdEnd hInv =>
                mkWideEntryLeaf_wp hdEnd hInit hBnd hEv hm hPoisonWf hUnfL
                  (by rw [← hremEq]) hLe hStLeBnd hInv hFall
          · intro _
            rw [← List.cons_append, ← List.cons_append, denote_jump_eq, lookupL_0,
              denoteArgs_shiftTupAbove_len (vsLocal := ⟨.bool, _⟩ :: ⟨i64, _⟩ :: vs6)
                initArgs 8 rfl hInit]
            exact hFall
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hIvNw : IvNoWrap 32 false (vals initVals) remBv.toNat := by
            refine ⟨Or.inl rfl, fun _ idx hidx => ?_⟩
            dsimp [numIVs] at hidx hivIdx
            have heq : idx = ivIdx := by omega
            rw [heq]; exact hremC
          rw [← List.cons_append]
          let vs5 : List ((t : Ty) × Val t) := ⟨i64, init0A.val.setWidth 64⟩ :: vs4
          refine mkCopyBounds_wp (vsLocal := vs5) rfl hInit hFall hIvNw hrem60 hStLeRem
            (by dsimp [vs5, vs4]; rw [hrem64]; rfl)
            (by dsimp [vs5, vs4, ivTupVal64]; rw [hvInit0]; rfl)
            (fun h => by cases h) hEv hStsIv
            fun vsEnd dEnd hdEnd hInv =>
              mkWideEntryLeaf_wp hdEnd hInit hBnd hEv hm hPoisonWf hUnfL
                (by rw [← hremEq]) hLe hStLeBnd hInv hFall
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, show (64 = 32) ↔ False by decide, ↓reduceDIte]
        rw [wp_let_op2, denoteArg_var1]
        dsimp only [denoteArg, OpCode.wp, arg_val_var, arg_val_imm, liftCmp, evalBits_ule,
          pushTup]
        rw [denote_jnz_eq, denoteArg_var0]
        dsimp only [wp, arg_val_var]
        constructor
        · intro hRemOk
          have hrem60 : remBv.toNat < 2 ^ 60 := by
            have h : remBv.toNat ≤ (BitVec.ofNat 64 (2 ^ 60 - 1)).toNat := of_decide_eq_true hRemOk
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2 ^ 60 - 1 < 2 ^ 64)] at h
            omega
          have hremOfNat : remBv = BitVec.ofNat 64 remBv.toNat := by
            apply BitVec.eq_of_toNat_eq
            have hlt64 : remBv.toNat < 2 ^ 64 := remBv.isLt
            exact (Nat.mod_eq_of_lt hlt64).symm
          have hIvNw : IvNoWrap 64 isTwo (vals initVals) remBv.toNat :=
            ⟨Or.inr rfl, fun h => by omega⟩
          let vs4 : List ((t : Ty) × Val t) :=
            [⟨.bool, remBv.ule (BitVec.ofNat 64 (2 ^ 60 - 1))⟩,
             ⟨.bool, (BitVec.ofNat 64 minTrip).ule remBv⟩, ⟨i64, remBv⟩, ⟨.bool, cmpB⟩]
          change wp Γ Q X (denote Val Cont _ (vs4 ++ vsOuter) _) m
          rw [wp_let_op1, denoteArg_tArgShift_len (vsLocal := vs4) _ 4 rfl hdInit0]
          dsimp only [OpCode.wp, pushTup]
          cases isTwo with
          | true =>
            simp only [↓reduceIte]
            obtain ⟨init1A, hdInit1, hvInit1⟩ := denoteArg_getIVArg w true hInit 1
            rw [← List.cons_append, wp_let_op1,
              denoteArg_tArgShift_len (vsLocal := ⟨i64, init0A.val⟩ :: vs4) _ 5 rfl hdInit1]
            dsimp only [OpCode.wp, pushTup]
            rw [← List.cons_append]
            let vs6 : List ((t : Ty) × Val t) := ⟨i64, init1A.val⟩ :: ⟨i64, init0A.val⟩ :: vs4
            refine mkCopyBounds_wp (vsLocal := vs6) rfl hInit hFall hIvNw hrem60 hStLeRem
              (by dsimp [vs6, vs4]; rw [← hremOfNat]; rfl)
              (by dsimp [vs6, vs4, ivTupVal64]; rw [hvInit0, BitVec.setWidth_eq]; rfl)
              (fun _ => by dsimp [vs6, vs4, ivTupVal64]; rw [hvInit1, BitVec.setWidth_eq]; rfl)
              hEv hStsIv
              fun vsEnd dEnd hdEnd hInv =>
                mkWideEntryLeaf_wp hdEnd hInit hBnd hEv hm hPoisonWf hUnfL
                  (by rw [← hremEq]) hLe hStLeBnd hInv hFall
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← List.cons_append]
            let vs5 : List ((t : Ty) × Val t) := ⟨i64, init0A.val⟩ :: vs4
            refine mkCopyBounds_wp (vsLocal := vs5) rfl hInit hFall hIvNw hrem60 hStLeRem
              (by dsimp [vs5, vs4]; rw [← hremOfNat]; rfl)
              (by dsimp [vs5, vs4, ivTupVal64]; rw [hvInit0, BitVec.setWidth_eq]; rfl)
              (fun h => by cases h) hEv hStsIv
              fun vsEnd dEnd hdEnd hInv =>
                mkWideEntryLeaf_wp hdEnd hInit hBnd hEv hm hPoisonWf hUnfL
                  (by rw [← hremEq]) hLe hStLeBnd hInv hFall
        · intro _
          let vs4 : List ((t : Ty) × Val t) :=
            [⟨.bool, remBv.ule (BitVec.ofNat 64 (2 ^ 60 - 1))⟩,
             ⟨.bool, (BitVec.ofNat 64 minTrip).ule remBv⟩, ⟨i64, remBv⟩, ⟨.bool, cmpB⟩]
          change wp Γ Q X (denote Val Cont _ (vs4 ++ vsOuter) _) m
          rw [denote_jump_eq, lookupL_0,
            denoteArgs_shiftTupAbove_len (vsLocal := vs4) initArgs 4 rfl hInit]
          exact hFall
    · intro _
      let vs3 : List ((t : Ty) × Val t) :=
        [⟨.bool, (BitVec.ofNat w minTrip).ule remBv⟩, ⟨.bits w, remBv⟩, ⟨.bool, cmpB⟩]
      change wp Γ Q X (denote Val Cont _ (vs3 ++ vsOuter) _) m
      rw [denote_jump_eq, lookupL_0,
        denoteArgs_shiftTupAbove_len (vsLocal := vs3) initArgs 3 rfl hInit]
      exact hFall
  · intro _
    rw [denote_jump_eq, lookupL_0, denoteArgs_shiftTupAbove_1 initArgs hInit]
    exact hFall

private theorem widenCopySingle_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {cfg : CopyWidenConfig} {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv}
    {ts0 : List Ty} {body k g : TFlat rs} {m : Mem 64}
    (hCtxV : CtxTypes GOuter vs)
    (hC : ZeroPeel.ConstEnvMatch vs cenv)
    (hB : BaseOffEnvMatch vs benv)
    (hwfB : body.wfCheck (pushTypes ts0 GOuter) (ts0 :: DOuter) = true)
    (hwfK : k.wfCheck GOuter (ts0 :: DOuter) = true)
    (h : widenCopySingle cfg ts0 body k cenv benv = some g)
    (hwp : wp Γ Q X (denote Val Cont (.group (sig := [ts0]) (.cons body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont g vs ls) m := by
  obtain ⟨is32, isTwo, isLt, ivIdx, hts, initArgs, bnd, streams, poison?, hk, hm, hCase⟩ :=
    widenCopySingle_eq_some h
  subst hts; subst hk
  let w := if is32 then 32 else 64
  have hG := ctx_diagV_of_vs (vs := vs); have hD := ctx_monoD_of_ls (ls := ls)
  have hRelV := ctxRel_refl_vs (vs := vs); have hRelL := ctxRel_refl_ls (ls := ls)
  rw [wfCheck_jump_eq, Bool.and_eq_true] at hwfK
  have hmWf := matchCopyBody_wf (GOuter := GOuter) (D := ivSig w isTwo :: DOuter)
    (is32 := is32) (isTwo := isTwo) symEnvWf_empty (by simpa [w] using hwfB) hm
  rcases hCase with ⟨hTwo, st, rfl, rfl, hSmall⟩ | ⟨hLen1, _, rfl⟩
  · subst hTwo
    rcases initArgs with ⟨initArg, ⟨⟩⟩
    have hStWf := hmWf.2.1 st (List.mem_cons_self ..)
    exact trySmallDisjointCopy_wp hCtxV hC hB hStWf.1.1 hStWf.2.1 hm hSmall hwp
  · have hivIdx : ivIdx < numIVs isTwo := by cases is32 <;> exact hmWf.1.2.1
    have hbndWf : checkArg GOuter (.bits w) bnd = true := by cases is32 <;> exact hmWf.1.2.2
    obtain ⟨initVals, hInit⟩ :=
      Option.isSome_iff_exists.mp (denoteArgs_isSome_of_checkArgs hCtxV hwfK.2)
    obtain ⟨bndA, hBnd⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hbndWf)
    obtain ⟨cAll, hEv⟩ := evalCopyStreams_isSome_of_wf hCtxV hmWf.2.1
    have hStsIv : ∀ s ∈ cAll, s.srcIvIdx < numIVs isTwo ∧ s.dstIvIdx < numIVs isTwo := by
      have hgo : ∀ (ss : List CopyStream) (cs : List ConcCopyStream),
          (∀ st ∈ ss, st.Wf GOuter (numIVs isTwo)) →
          evalCopyStreams vs ss = some cs →
          ∀ c ∈ cs, c.srcIvIdx < numIVs isTwo ∧ c.dstIvIdx < numIVs isTwo := by
        intro ss
        induction ss with
        | nil => intro cs _ he c hc; cases he; cases hc
        | cons st ss ih =>
          intro cs hwf he c hc
          dsimp only [evalCopyStreams] at he
          cases h1 : evalCopyStream vs st with
          | none => simp [h1] at he
          | some c1 =>
            rw [h1] at he; simp only [Option.bind_eq_bind, Option.bind_some] at he
            cases h2 : evalCopyStreams vs ss with
            | none => simp [h2] at he
            | some c2 =>
              rw [h2] at he; simp only [Option.bind_some, Option.some.injEq] at he
              subst he; rw [List.mem_cons] at hc
              rcases hc with rfl | hc
              · dsimp only [evalCopyStream] at h1
                cases hs1 : evalAddrSpec vs st.src with
                | none => simp [hs1] at h1
                | some _ =>
                  rw [hs1] at h1; simp only [Option.bind_eq_bind, Option.bind_some] at h1
                  cases hd1 : evalAddrSpec vs st.dst with
                  | none => simp [hd1] at h1
                  | some _ =>
                    rw [hd1] at h1; simp only [Option.bind_some, Option.some.injEq] at h1
                    subst h1
                    have hwst := hwf st (List.mem_cons_self ..)
                    exact ⟨hwst.1.2.2, hwst.2.2.2⟩
              · exact ih c2 (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) h2 c hc
      exact hgo streams cAll hmWf.2.1 hEv
    let bodies : Tup Cont [ivSig w isTwo] → Blocks Val Cont rs [ivSig w isTwo] := fun Js =>
      denoteB Val Cont (.cons (ts := ivSig w isTwo) body .nil) vs (pushTup Js ls)
    have hWfB (Js₁ Js₂ : Tup Cont [ivSig w isTwo]) :
        WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
          (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls) (bodies Js₁) (bodies Js₂) :=
      denoteB_wf (.cons (ts := ivSig w isTwo) body .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
    rw [denote_group_eq] at hwp ⊢
    rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
      denote_wf (.jump (ts := ivSig w isTwo) 0 initArgs)
        hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))] at hwp
    rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
      denote_wf (mkCopyWideWrapper cfg w isTwo isLt ivIdx initArgs bnd streams poison?)
        hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))]
    let JLoop : Cont (ivSig w isTwo) := (lfp Γ Q X bodies).fst
    have hPushJs : pushTup (lfp Γ Q X bodies) ls = ⟨ivSig w isTwo, JLoop⟩ :: ls := by
      cases hEq : lfp Γ Q X bodies with | mk jl u => cases u; dsimp only [JLoop]; rw [hEq]; rfl
    have hJInit : JLoop (vals initVals) m := by
      rw [hPushJs, denote_jump_eq, lookupL_0, hInit] at hwp; exact hwp
    rw [hPushJs]
    have hUnfL : ∀ ivs' m', JLoop ivs' m' →
        wp Γ Q X (denote Val Cont body (pushTup ivs' vs) (⟨ivSig w isTwo, JLoop⟩ :: ls)) m' := by
      intro ivs' m' hj
      have hu := lfp_unroll_single hG hD hWfB ivs' m' hj
      dsimp only [bodies] at hu; rw [hPushJs, denoteB_cons_eq] at hu; exact hu
    have hNe : streams ≠ [] := by intro hNil; subst hNil; simp at hLen1
    exact mkCopyWideWrapper_wp hNe hivIdx hInit hBnd hEv hm hmWf.2.2 hStsIv hUnfL hJInit

/-! ## Section 3: Bottom-Up Pass Soundness (`copyWidenTF_wp`) & Public API -/

private theorem CtxTypes_pushTup {α : Type} {f : α → Type} :
    ∀ {ts : List α} (xs : Tup f ts) {G : List α} {vs : List ((x : α) × f x)},
      CtxTypes G vs → CtxTypes (pushTypes ts G) (pushTup xs vs)
  | [], (), _, _, h => h
  | _ :: _, (_, xs), _, _, h => CtxTypes_pushTup xs (.cons h)

private def LabelLe (ls₁ ls₂ : List ((ts : List Ty) × Cont ts)) : Prop :=
  ∀ (j : Nat) (ts : List Ty) (l₁ : Cont ts),
    lookupL ls₁ ts j = some l₁ →
    ∃ l₂ : Cont ts, lookupL ls₂ ts j = some l₂ ∧ ∀ xs m, l₁ xs m → l₂ xs m

private theorem labelLe_cons {ts : List Ty} {l₁ l₂ : Cont ts}
    {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)}
    (hl : ∀ xs m, l₁ xs m → l₂ xs m) (hrest : LabelLe ls₁ ls₂) :
    LabelLe (⟨ts, l₁⟩ :: ls₁) (⟨ts, l₂⟩ :: ls₂) := by
  intro j ts' c₁ h1
  cases j with
  | zero =>
    dsimp only [lookupL, listGet?, castListTy] at h1 ⊢
    cases hdec : listTyDecEq ts ts' with
    | isFalse _ => rw [hdec] at h1; cases h1
    | isTrue heq =>
      rw [hdec] at h1; cases h1
      subst heq
      exact ⟨l₂, rfl, hl⟩
  | succ j' => exact hrest j' ts' c₁ h1

private theorem labelLe_pushTup2 :
    ∀ {sig : List (List Ty)} {Js₁ Js₂ : Tup Cont sig} {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)},
      (∀ {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) (m : Mem 64),
        Js₁.get i xs m → Js₂.get i xs m) →
      LabelLe ls₁ ls₂ →
      LabelLe (pushTup Js₁ ls₁) (pushTup Js₂ ls₂)
  | [], (), (), _, _, _, h => h
  | _ :: _, (_, Js₁), (_, Js₂), _, _, hJs, h =>
    labelLe_pushTup2 (Js₁ := Js₁) (Js₂ := Js₂) (fun i => hJs (.there i))
      (labelLe_cons (hJs .here) h)

private theorem labelLe_pushTup {sig : List (List Ty)} (Js : Tup Cont sig)
    {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)} (h : LabelLe ls₁ ls₂) :
    LabelLe (pushTup Js ls₁) (pushTup Js ls₂) :=
  labelLe_pushTup2 (fun _ _ _ hx => hx) h

mutual
private theorem copyWidenTFAux_wp (cfg : CopyWidenConfig) {Γ : Env} {rs : List Ty} :
    ∀ (cenv : ZeroPeel.ConstEnv) (benv : BaseOffEnv) (tf : TFlat rs)
      (G : List Ty) (D : List (List Ty)),
      BaseOffEnvWf G benv → tf.wfCheck G D = true →
      ∀ (Q : Post rs) (X : XPost)
        (vs : List ((t : Ty) × Val t)) (ls₁ ls₂ : List ((ts : List Ty) × Cont ts)),
        CtxTypes G vs → ZeroPeel.ConstEnvMatch vs cenv → BaseOffEnvMatch vs benv →
        CtxTypes D ls₁ → CtxTypes D ls₂ → LabelLe ls₁ ls₂ →
        ∀ {m : Mem 64},
          wp Γ Q X (denote Val Cont tf vs ls₁) m →
          wp Γ Q X (denote Val Cont (copyWidenTFAux cfg cenv benv tf) vs ls₂) m
  | cenv, benv, .let_ (ts := ts) op k, G, D, hBenvWf, hwf, Q, X, vs, ls₁, ls₂,
      hCtxV, hC, hB, hD₁, hD₂, hLe, m, hwp => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at hwf
    rw [denote_let_eq] at hwp
    dsimp only [copyWidenTFAux]; rw [denote_let_eq]
    cases hd : denoteArgs vs op.args with
    | none => rw [hd] at hwp; exact hwp
    | some vargs =>
      rw [hd] at hwp
      have hStep1 : Op.wp ⟨op.code, vargs⟩ (fun xs =>
          ZeroPeel.ConstEnvMatch (pushTup xs vs) (cenv ++ (ZeroPeel.evalConstOp cenv op).toArray) ∧
          wp Γ Q X (denote Val Cont k (pushTup xs vs) ls₁) m) :=
        ZeroPeel.evalConstOp_wp hC op hd (fun xs hC' hx => ⟨hC', hx⟩) hwp
      exact evalBaseOffOp_wp hB op hd (fun xs hB' ⟨hC', hx⟩ =>
        copyWidenTFAux_wp cfg _ _ k (pushTypes ts G) D (evalBaseOffOp_wf hBenvWf op hwf.1) hwf.2
          Q X (pushTup xs vs) ls₁ ls₂ (CtxTypes_pushTup xs hCtxV) hC' hB' hD₁ hD₂ hLe hx) hStep1
  | _, _, .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwp => by
    rw [denote_roAddr_eq] at hwp
    exact False.elim hwp
  | cenv, benv, .load t a k, G, D, hBenvWf, hwf, Q, X, vs, ls₁, ls₂,
      hCtxV, hC, hB, hD₁, hD₂, hLe, m, hwp => by
    rw [wfCheck_load_eq, Bool.and_eq_true] at hwf
    rw [denote_load_eq] at hwp
    dsimp only [copyWidenTFAux]; rw [denote_load_eq]
    cases hd : denoteArg vs a with
    | none => rw [hd] at hwp; exact hwp
    | some va =>
      rw [hd] at hwp; dsimp only [wp] at hwp ⊢
      obtain ⟨v, hlv, hk⟩ := hwp
      refine ⟨v, hlv, copyWidenTFAux_wp cfg _ _ k (t :: G) D
        (baseOffEnvWf_push hBenvWf t none fun _ _ h => by cases h) hwf.2
        Q X (⟨t, v⟩ :: vs) ls₁ ls₂ (.cons hCtxV)
        (by
          rw [Array.push_eq_append]
          exact ZeroPeel.constEnvMatch_push hC v none fun _ _ h => by cases h)
        (baseOffEnvMatch_push hB v none fun _ _ h => by cases h)
        hD₁ hD₂ hLe hk⟩
  | cenv, benv, .store v a k, G, D, hBenvWf, hwf, Q, X, vs, ls₁, ls₂,
      hCtxV, hC, hB, hD₁, hD₂, hLe, m, hwp => by
    rw [wfCheck_store_eq, Bool.and_eq_true] at hwf
    rw [denote_store_eq] at hwp
    dsimp only [copyWidenTFAux]; rw [denote_store_eq]
    cases hv : denoteArg vs v with
    | none => rw [hv] at hwp; exact hwp
    | some vv =>
      cases ha : denoteArg vs a with
      | none => rw [hv, ha] at hwp; exact hwp
      | some va =>
        rw [hv, ha] at hwp; dsimp only [wp] at hwp ⊢
        exact ⟨hwp.1, copyWidenTFAux_wp cfg cenv benv k G D hBenvWf hwf.2 Q X vs ls₁ ls₂
          hCtxV hC hB hD₁ hD₂ hLe hwp.2⟩
  | cenv, benv, .call f bs args k _, G, D, hBenvWf, hwf, Q, X, vs, ls₁, ls₂,
      hCtxV, hC, hB, hD₁, hD₂, hLe, m, hwp => by
    rw [wfCheck_call_eq, Bool.and_eq_true] at hwf
    rw [denote_call_eq] at hwp
    dsimp only [copyWidenTFAux]; rw [denote_call_eq]
    cases hd : denoteArgs vs args with
    | none => rw [hd] at hwp; exact hwp
    | some vargs =>
      rw [hd] at hwp; dsimp only [wp] at hwp ⊢
      obtain ⟨P, E, hcall, hP, hE⟩ := hwp
      exact ⟨P, E, hcall, fun xs m' hx =>
        copyWidenTFAux_wp cfg _ _ k (pushTypes bs G) D (baseOffEnvWf_push_nones hBenvWf bs) hwf.2
          Q X (pushTup xs vs) ls₁ ls₂ (CtxTypes_pushTup xs hCtxV)
          (ZeroPeel.constEnvMatch_push_nones hC xs) (baseOffEnvMatch_push_nones hB xs)
          hD₁ hD₂ hLe (hP xs m' hx), hE⟩
  | cenv, benv, .callTable tbl bs idx args k, G, D, hBenvWf, hwf, Q, X, vs, ls₁, ls₂,
      hCtxV, hC, hB, hD₁, hD₂, hLe, m, hwp => by
    rw [wfCheck_callTable_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf
    rw [denote_callTable_eq] at hwp
    dsimp only [copyWidenTFAux]; rw [denote_callTable_eq]
    cases hi : denoteArg vs idx with
    | none => rw [hi] at hwp; exact hwp
    | some vidx =>
      cases hd : denoteArgs vs args with
      | none => rw [hi, hd] at hwp; exact hwp
      | some vargs =>
        rw [hi, hd] at hwp; dsimp only [wp] at hwp ⊢
        obtain ⟨f, hf, P, E, hcall, hP, hE⟩ := hwp
        exact ⟨f, hf, P, E, hcall, fun xs m' hx =>
          copyWidenTFAux_wp cfg _ _ k (pushTypes bs G) D (baseOffEnvWf_push_nones hBenvWf bs) hwf.2
            Q X (pushTup xs vs) ls₁ ls₂ (CtxTypes_pushTup xs hCtxV)
            (ZeroPeel.constEnvMatch_push_nones hC xs) (baseOffEnvMatch_push_nones hB xs)
            hD₁ hD₂ hLe (hP xs m' hx), hE⟩
  | cenv, benv, .stackalloc size align ts body k, G, D, hBenvWf, hwf, Q, X, vs, ls₁, ls₂,
      hCtxV, hC, hB, hD₁, hD₂, hLe, m, hwp => by
    rw [wfCheck_stackalloc_eq, Bool.and_eq_true] at hwf
    rw [denote_stackalloc_eq] at hwp
    dsimp only [copyWidenTFAux]; rw [denote_stackalloc_eq]
    dsimp only [wp] at hwp ⊢
    refine ⟨hwp.1, fun p bs hal hlen m_all hm done hdone => ?_⟩
    have hdone₁ : ∀ res m_out,
        (∃ m', (Eq m' ⋆ region p size) m_out ∧
          wp Γ Q X (denote Val Cont k (pushTup res vs) ls₁) m') →
        done res m_out :=
      fun res m_out ⟨m', hm', hkr⟩ =>
        hdone res m_out ⟨m', hm',
          copyWidenTFAux_wp cfg _ _ k (pushTypes ts G) D (baseOffEnvWf_push_nones hBenvWf ts) hwf.2
            Q X (pushTup res vs) ls₁ ls₂ (CtxTypes_pushTup res hCtxV)
            (ZeroPeel.constEnvMatch_push_nones hC res) (baseOffEnvMatch_push_nones hB res)
            hD₁ hD₂ hLe hkr⟩
    have hLeDone : LabelLe [⟨ts, done⟩] [⟨ts, done⟩] :=
      labelLe_cons (fun _ _ h => h)
        (fun j _ _ hj => by cases j <;> simp [lookupL, listGet?] at hj)
    exact copyWidenTFAux_wp cfg _ _ body (i64 :: G) [ts]
      (baseOffEnvWf_push hBenvWf i64 none fun _ _ h => by cases h) hwf.1
      (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region p size) m_out)
      (⟨i64, p⟩ :: vs) [⟨ts, done⟩] [⟨ts, done⟩] (.cons hCtxV)
      (by
        rw [Array.push_eq_append]
        exact ZeroPeel.constEnvMatch_push hC (t := i64) p none fun _ _ h => by cases h)
      (baseOffEnvMatch_push hB (t := i64) p none fun _ _ h => by cases h)
      (.cons .nil) (.cons .nil) hLeDone
      (hwp.2 p bs hal hlen m_all hm done hdone₁)
  | cenv, benv, .jnz c t e, G, D, hBenvWf, hwf, Q, X, vs, ls₁, ls₂,
      hCtxV, hC, hB, hD₁, hD₂, hLe, m, hwp => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf
    rw [denote_jnz_eq] at hwp
    dsimp only [copyWidenTFAux]; rw [denote_jnz_eq]
    cases hc : denoteArg vs c with
    | none => rw [hc] at hwp; exact hwp
    | some vc =>
      rw [hc] at hwp; dsimp only [wp] at hwp ⊢
      exact ⟨fun ht => copyWidenTFAux_wp cfg cenv benv t G D hBenvWf hwf.1.2 Q X vs ls₁ ls₂
          hCtxV hC hB hD₁ hD₂ hLe (hwp.1 ht),
        fun he => copyWidenTFAux_wp cfg cenv benv e G D hBenvWf hwf.2 Q X vs ls₁ ls₂
          hCtxV hC hB hD₁ hD₂ hLe (hwp.2 he)⟩
  | _, _, .jump (ts := ts) j args, _, _, _, _, _, _, vs, ls₁, ls₂, _, _, _, _, _, hLe, m, hwp => by
    dsimp only [copyWidenTFAux]
    rw [denote_jump_eq] at hwp ⊢
    cases hl₁ : lookupL ls₁ ts j with
    | none => rw [hl₁] at hwp; exact False.elim (wp_hlt_false hwp)
    | some l₁ =>
      rw [hl₁] at hwp
      cases hda : denoteArgs vs args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some vargs =>
        rw [hda] at hwp
        obtain ⟨l₂, hl₂, himp⟩ := hLe j ts l₁ hl₁
        rw [hl₂]; exact himp _ _ hwp
  | _, _, .ret _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwp => hwp
  | _, _, .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwp => hwp
  | _, _, .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwp => hwp
  | cenv, benv, .group (sig := sig) bs k, G, D, hBenvWf, hwf, Q, X, vs, ls₁, ls₂,
      hCtxV, hC, hB, hD₁, hD₂, hLe, m, hwp => by
    rw [wfCheck_group_eq, Bool.and_eq_true] at hwf
    have hG := ctx_diagV_of_vs (vs := vs)
    have hD1 := ctx_monoD_of_ls (ls := ls₁); have hD2 := ctx_monoD_of_ls (ls := ls₂)
    have hRelV := ctxRel_refl_vs (vs := vs)
    have hRelL1 := ctxRel_refl_ls (ls := ls₁); have hRelL2 := ctxRel_refl_ls (ls := ls₂)
    let bodies₁ : Tup Cont sig → Blocks Val Cont rs sig := fun Js =>
      denoteB Val Cont bs vs (pushTup Js ls₁)
    let bodies₂ : Tup Cont sig → Blocks Val Cont rs sig := fun Js =>
      denoteB Val Cont (copyWidenBsAux cfg cenv benv bs) vs (pushTup Js ls₂)
    have hWfB₁ (Js₁ Js₂ : Tup Cont sig) :=
      denoteB_wf bs hRelV (ctxRel_pushTup Js₁ Js₂ hRelL1)
    have hWfB₂ (Js₁ Js₂ : Tup Cont sig) :=
      denoteB_wf (copyWidenBsAux cfg cenv benv bs) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL2)
    have hGroupStep : wp Γ Q X
        (denote Val Cont (.group (copyWidenBsAux cfg cenv benv bs)
          (copyWidenTFAux cfg cenv benv k)) vs ls₂) m := by
      rw [denote_group_eq] at hwp ⊢
      rw [wp_group_iff hG hD1 hWfB₁ (fun Js₁ Js₂ =>
        denote_wf k hRelV (ctxRel_pushTup Js₁ Js₂ hRelL1))] at hwp
      rw [wp_group_iff hG hD2 hWfB₂ (fun Js₁ Js₂ =>
        denote_wf (copyWidenTFAux cfg cenv benv k) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL2))]
      let L₁ := lfp Γ Q X bodies₁
      let L₂ := lfp Γ Q X bodies₂
      have hCl₁ : Closed Γ Q X (bodies₁ L₂) L₂ := by
        rw [closed_iff]; intro ts' i xs m' hbi
        exact (closed_iff Γ Q X (bodies₂ L₂) L₂).mp (lfp_closed hG hD2 hWfB₂) i xs m'
          (copyWidenBsAux_wp cfg cenv benv bs G (pushTypes sig D) hBenvWf hwf.1 Q X vs
            (pushTup L₂ ls₁) (pushTup L₂ ls₂) hCtxV hC hB (CtxTypes_pushTup L₂ hD₁)
            (CtxTypes_pushTup L₂ hD₂) (labelLe_pushTup L₂ hLe) i xs m' hbi)
      exact copyWidenTFAux_wp cfg cenv benv k G (pushTypes sig D) hBenvWf hwf.2 Q X vs
        (pushTup L₁ ls₁) (pushTup L₂ ls₂) hCtxV hC hB (CtxTypes_pushTup L₁ hD₁)
        (CtxTypes_pushTup L₂ hD₂)
        (labelLe_pushTup2 (fun i xs m' h => lfp_le hCl₁ i xs m' h) hLe) hwp
    cases sig with
    | nil => dsimp only [copyWidenTFAux]; exact hGroupStep
    | cons ts0 sig' =>
      cases sig' with
      | cons _ _ => dsimp only [copyWidenTFAux]; exact hGroupStep
      | nil =>
        cases bs with
        | cons body rest =>
          cases rest with
          | nil =>
            rw [copyWidenTFAux_group_single]; dsimp only
            dsimp only [copyWidenBsAux] at hGroupStep
            let b' := copyWidenTFAux cfg (cenv ++ (ts0.map fun _ => none).toArray)
              (benv ++ (ts0.map fun _ => none).toArray) body
            let k' := copyWidenTFAux cfg cenv benv k
            have hwfB' : b'.wfCheck (pushTypes ts0 G) (ts0 :: D) = true :=
              wfCheck_copyWidenTFAux cfg _ _ body (pushTypes ts0 G) (ts0 :: D)
                (baseOffEnvWf_push_nones hBenvWf ts0)
                (by rw [wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true] at hwf; exact hwf.1)
            have hwfK' : k'.wfCheck G (ts0 :: D) = true :=
              wfCheck_copyWidenTFAux cfg cenv benv k G (ts0 :: D) hBenvWf hwf.2
            have hGrpWf :
                TFlat.wfCheck G D (.group (@TBlocks.cons rs ts0 [] b' .nil) k') = true := by
              rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true,
                Bool.and_eq_true]
              exact ⟨hwfB', hwfK'⟩
            cases hw : widenCopySingle cfg ts0 b' k' cenv benv with
            | some g => exact widenCopySingle_wp hCtxV hC hB hwfB' hwfK' hw hGroupStep
            | none =>
              cases hf : widenFillVec16Single cfg ts0 b' k' with
              | some g => exact widenFillVec16Single_wp hf hGroupStep
              | none =>
                cases hn : tryNormSmallFillSingle cenv benv ts0 b' k' with
                | some g => exact tryNormSmallFillSingle_wp hCtxV hC hB hGrpWf hn hGroupStep
                | none =>
                  cases hs : ZeroPeel.trySmallConstFillSingle 8 cenv ts0 b' k' with
                  | some g =>
                    exact ZeroPeel.trySmallConstFillSingle_wp hCtxV hD₂ hC hGrpWf hs hGroupStep
                  | none => exact hGroupStep

private theorem copyWidenBsAux_wp (cfg : CopyWidenConfig) {Γ : Env} {rs : List Ty} :
    ∀ (cenv : ZeroPeel.ConstEnv) (benv : BaseOffEnv)
      {sig : List (List Ty)} (bs : TBlocks rs sig) (G : List Ty) (D : List (List Ty)),
      BaseOffEnvWf G benv → bs.wfCheck G D = true →
      ∀ (Q : Post rs) (X : XPost)
        (vs : List ((t : Ty) × Val t)) (ls₁ ls₂ : List ((ts : List Ty) × Cont ts)),
        CtxTypes G vs → ZeroPeel.ConstEnvMatch vs cenv → BaseOffEnvMatch vs benv →
        CtxTypes D ls₁ → CtxTypes D ls₂ → LabelLe ls₁ ls₂ →
        ∀ {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) (m : Mem 64),
          wp Γ Q X ((denoteB Val Cont bs vs ls₁).get i xs) m →
          wp Γ Q X ((denoteB Val Cont (copyWidenBsAux cfg cenv benv bs) vs ls₂).get i xs) m
  | _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i, _, _, _ => nomatch i
  | cenv, benv, ts :: _, .cons b bs, G, D, hBenvWf, hwf, Q, X, vs, ls₁, ls₂,
      hCtxV, hC, hB, hD₁, hD₂, hLe, _, .here, xs, m, hwp => by
    rw [wfCheckB_cons_eq, Bool.and_eq_true] at hwf
    dsimp only [copyWidenBsAux]; rw [denoteB_cons_eq]; rw [denoteB_cons_eq] at hwp
    exact copyWidenTFAux_wp cfg _ _ b (pushTypes ts G) D (baseOffEnvWf_push_nones hBenvWf ts) hwf.1
      Q X (pushTup xs vs) ls₁ ls₂ (CtxTypes_pushTup xs hCtxV)
      (ZeroPeel.constEnvMatch_push_nones hC xs) (baseOffEnvMatch_push_nones hB xs)
      hD₁ hD₂ hLe hwp
  | cenv, benv, _ :: _, .cons b bs, G, D, hBenvWf, hwf, Q, X, vs, ls₁, ls₂,
      hCtxV, hC, hB, hD₁, hD₂, hLe, _, .there i, xs, m, hwp => by
    rw [wfCheckB_cons_eq, Bool.and_eq_true] at hwf
    dsimp only [copyWidenBsAux]; rw [denoteB_cons_eq]; rw [denoteB_cons_eq] at hwp
    exact copyWidenBsAux_wp cfg cenv benv bs G D hBenvWf hwf.2 Q X vs ls₁ ls₂
      hCtxV hC hB hD₁ hD₂ hLe i xs m hwp
end

private theorem copyWidenTF_wp (cfg : CopyWidenConfig) {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} (tf : TFlat rs) (G : List Ty) (D : List (List Ty))
    (hwf : tf.wfCheck G D = true) (vs : List ((t : Ty) × Val t))
    (ls₁ ls₂ : List ((ts : List Ty) × Cont ts))
    (hCtxV : CtxTypes G vs) (hD₁ : CtxTypes D ls₁) (hD₂ : CtxTypes D ls₂) (hLe : LabelLe ls₁ ls₂)
    {m : Mem 64} (hwp : wp Γ Q X (denote Val Cont tf vs ls₁) m) :
    wp Γ Q X (denote Val Cont (copyWidenTF cfg tf) vs ls₂) m :=
  copyWidenTFAux_wp cfg #[] #[] tf G D baseOffEnvWf_empty hwf Q X vs ls₁ ls₂
    hCtxV ZeroPeel.constEnvMatch_empty baseOffEnvMatch_empty hD₁ hD₂ hLe hwp

end CopyWiden

/-! ## Section 4: Public Top-Level Correctness Theorems -/

/-- Weakest-precondition semantic refinement for `Func.copyWidenWith`. -/
public theorem Func.copyWidenWith_spec (cfg : CopyWidenConfig := {}) {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (f.copyWidenWith cfg) xs m Q X := by
  dsimp only [Func.copyWidenWith]
  split
  · rename_i hcond
    rw [Bool.and_eq_true] at hcond
    have hRen := Func.renorm_spec hf h
    exact CopyWiden.copyWidenTF_wp cfg (reifyFunc f) (pushTypes as []) [] hcond.1
      (pushTup xs []) [] [] (CopyWiden.CtxTypes_pushTup xs .nil) .nil .nil
      (fun j _ _ hj => by cases j <;> simp [lookupL, listGet?] at hj) hRen
  · exact h

/-- Closed-function relational well-formedness preservation for `Func.copyWiden`. -/
public theorem Func.copyWiden_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (cfg : CopyWidenConfig := {}) : (f.copyWiden cfg).Wf :=
  Func.copyWidenWith_wf cfg hf

/-- Closed-function WP semantic refinement for `Func.copyWiden`. -/
public theorem Func.copyWiden_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (cfg : CopyWidenConfig := {}) {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (f.copyWiden cfg) xs m Q X :=
  Func.copyWidenWith_spec cfg hf h

/-- Closed-function call-closure preservation for `Func.copyWiden`. -/
public theorem Func.copyWiden_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits)
    (cfg : CopyWidenConfig := {}) :
    ((f.copyWiden cfg) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits :=
  Func.copyWidenWith_callsOk cfg hf hc

/-- Named-function well-formedness preservation for `Fn.copyWiden`. -/
public theorem Fn.copyWiden_wf {fn : Fn} (hfn : fn.Wf) (cfg : CopyWidenConfig := {}) :
    (fn.copyWiden cfg).Wf := Func.copyWiden_wf hfn cfg

/-- Named-function WP semantic refinement for `Fn.copyWiden`. -/
public theorem Fn.copyWiden_spec (fn : Fn) (hfn : fn.Wf) (cfg : CopyWidenConfig := {})
    {Γ : Env} {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Func.spec Γ fn.body xs m Q X) :
    Func.spec Γ (fn.copyWiden cfg).body xs m Q X := Func.copyWiden_spec hfn cfg h

/-- Named-function call-closure preservation for `Fn.copyWiden`. -/
public theorem Fn.copyWiden_callsOk {allowed : List SigEntry} {exits : List Sym}
    {fn : Fn} (hfn : fn.Wf) (hc : fn.callsOk allowed exits) (cfg : CopyWidenConfig := {}) :
    (fn.copyWiden cfg).callsOk allowed exits := Func.copyWiden_callsOk hfn hc cfg

/-- Whole-module soundness preservation under `Fn.copyWiden`. -/
public theorem Module.copyWiden_ok {Γ : Env} {M : Module} (hM : ModuleOk Γ M)
    (cfg : CopyWidenConfig := {}) :
    ModuleOk Γ { M with fns := M.fns.map (Fn.copyWiden · cfg) } := by
  refine ⟨?_, ?_⟩
  · have hNames : (M.fns.map (Fn.copyWiden · cfg)).map Fn.name = M.fns.map Fn.name := by
      rw [List.map_map]; exact List.map_congr_left fun _ _ => rfl
    dsimp only [Module.namesNodup, Module.names] at *; rw [hNames]; exact hM.nodup
  · intro pre fn' post hsplit; dsimp only at hsplit
    obtain ⟨pre₀, l₂, hMsplit, rfl, hl₂⟩ :=
      PassFlatKit.map_eq_append_split (Fn.copyWiden · cfg) hsplit
    cases l₂ with
    | nil => cases hl₂
    | cons fn post₀ =>
      simp only [List.map_cons, List.cons.injEq] at hl₂; obtain ⟨rfl, rfl⟩ := hl₂
      obtain ⟨hWf, hCalls, hSpec⟩ := hM.fnsOk pre₀ fn post₀ hMsplit
      have hSigPre : (pre₀.map (Fn.copyWiden · cfg)).map Fn.sig = pre₀.map Fn.sig := by
        rw [List.map_map]; exact List.map_congr_left fun _ _ => rfl
      exact ⟨Fn.copyWiden_wf hWf cfg, hSigPre ▸ Fn.copyWiden_callsOk hWf hCalls cfg,
        fun xs m Q X hPre => Fn.copyWiden_spec fn hWf cfg (hSpec xs m Q X hPre)⟩

end LeanQbe.T
