module

public import LeanQbe.T.CopyWiden
public import LeanQbe.T.CopyWidenLemmas0b
public import LeanQbe.T.Wf
import LeanQbe.T.FlatLemmas
import LeanQbe.T.TFlatShiftKitLemmas
import LeanQbe.T.ZeroPeelLemmas1
import LeanQbe.T.PassFlatKit
import LeanQbe.T.StepSimp
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas

/-!
# Soundness Helpers for `LeanQbe.T.CopyWiden` (Part 0: WF & `CallsOk`)

Proves:
1. Generic IV-tuple and de Bruijn level helpers + `widenCopySingle_eq_some`.
2. Width-parametric symbolic matcher WF (`matchCopyBody_wf`).
3. Builder WF (`wfCheck_mkCopyWideWrapper`, `wfCheck_widenCopySingle`) via `StepSimp` and shared
   load/store chunk helpers (`emitCopyOne`, `emitCopyPairAt`, `emitCopyQuad64`).
4. Static call-closure preservation (`callsOkTF_copyWidenTF`) via `PassFlatKit.callsOkTF`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open TFlatShiftKit
open ZeroPeel

namespace CopyWiden

/-! ## Section 1: Generic IV Tuple, Level & `widenCopySingle` Inversion Helpers -/

@[expose] public def ivTupVal (w : Nat) : (isTwo : Bool) → Tup Val (ivSig w isTwo) → Nat → BitVec w
  | false, (v0, ()), _ => v0
  | true, (v0, v1, ()), idx => if idx == 0 then v0 else v1

@[expose] public def ivTupAdd (w : Nat) : (isTwo : Bool) → Tup Val (ivSig w isTwo) → BitVec w →
    Tup Val (ivSig w isTwo)
  | false, (v0, ()), k => (v0 + k, ())
  | true, (v0, v1, ()), k => (v0 + k, v1 + k, ())

@[expose] public def ivTupVal64 (w : Nat) (isTwo : Bool) (vs : Tup Val (ivSig w isTwo))
    (idx : Nat) : BitVec 64 :=
  (ivTupVal w isTwo vs idx).setWidth 64

public theorem ivTupVal_add (w : Nat) (isTwo : Bool) (vs : Tup Val (ivSig w isTwo))
    (k : BitVec w) (idx : Nat) :
    ivTupVal w isTwo (ivTupAdd w isTwo vs k) idx = ivTupVal w isTwo vs idx + k := by
  cases isTwo with
  | false => rcases vs with ⟨v0, ⟨⟩⟩; rfl
  | true =>
    rcases vs with ⟨v0, v1, ⟨⟩⟩; dsimp only [ivTupVal, ivTupAdd]
    by_cases h0 : (idx == 0) = true <;> simp only [h0, ↓reduceIte, Bool.false_eq_true]

public theorem ivTupAdd_zero (w : Nat) (isTwo : Bool) (vs : Tup Val (ivSig w isTwo)) :
    ivTupAdd w isTwo vs 0#w = vs := by
  cases isTwo with
  | false => rcases vs with ⟨v0, ⟨⟩⟩; dsimp only [ivTupAdd]; rw [BitVec.add_zero]
  | true =>
    rcases vs with ⟨v0, v1, ⟨⟩⟩; dsimp only [ivTupAdd]; rw [BitVec.add_zero, BitVec.add_zero]

public theorem ivTupAdd_add (w : Nat) (isTwo : Bool) (vs : Tup Val (ivSig w isTwo))
    (a b : BitVec w) :
    ivTupAdd w isTwo (ivTupAdd w isTwo vs a) b = ivTupAdd w isTwo vs (a + b) := by
  cases isTwo with
  | false => rcases vs with ⟨v0, ⟨⟩⟩; dsimp only [ivTupAdd]; rw [BitVec.add_assoc]
  | true =>
    rcases vs with ⟨v0, v1, ⟨⟩⟩; dsimp only [ivTupAdd]; rw [BitVec.add_assoc, BitVec.add_assoc]

public theorem rev_getElem?_cons {α : Type} {l : List α} {lvl : Nat} {x y : α}
    (h : l.reverse[lvl]? = some x) : (y :: l).reverse[lvl]? = some x := by
  have hlt := (List.getElem?_eq_some_iff.mp h).1
  rw [List.reverse_cons, List.getElem?_append_left hlt]; exact h

private theorem checkArg_var_append_left {GLocal GRest : List Ty} {t : Ty} {idx : Nat}
    (h : idx < GLocal.length) (hc : checkArg GLocal t (.var idx) = true) :
    checkArg (GLocal ++ GRest) t (.var idx) = true := by
  dsimp only [checkArg] at hc ⊢
  rw [listGet?_eq_getElem?, List.getElem?_append_left h, ← listGet?_eq_getElem?]
  exact hc

private theorem checkArg_tArgShift_len {GLocal GOuter : List Ty} {t : Ty} (a : Arg K t)
    (d : Nat) (hd : GLocal.length = d) (ha : checkArg GOuter t a = true) :
    checkArg (GLocal ++ GOuter) t (tArgShift d a) = true := by
  subst hd; exact (wfCheck_tArgShift GLocal GOuter a).trans ha

private theorem checkArgs_shiftTupAbove_len {GLocal GOuter : List Ty} {ts : List Ty}
    (args : Tup (Arg K) ts) (d : Nat) (hd : GLocal.length = d)
    (ha : checkArgs GOuter args = true) :
    checkArgs (GLocal ++ GOuter) (shiftTupAbove 0 d args) = true := by
  subst hd
  simpa using (checkArgs_shiftTupAbove [] GLocal GOuter args).trans ha

private theorem checkArg_getIVArg {G : List Ty} (w : Nat) (isTwo : Bool)
    {args : Tup (Arg K) (ivSig w isTwo)} (h : checkArgs G args = true) (idx : Nat) :
    checkArg G (.bits w) (getIVArg w isTwo args idx) = true := by
  cases isTwo with
  | false =>
    rcases args with ⟨a0, ⟨⟩⟩; dsimp only [getIVArg, ivSig, checkArgs] at h ⊢
    exact (Bool.and_eq_true_iff.mp h).1
  | true =>
    rcases args with ⟨a0, a1, ⟨⟩⟩; rw [checkArgs_pair_eq, Bool.and_eq_true] at h
    dsimp only [getIVArg]
    by_cases hidx : idx == 0
    · rw [ite_eq_left hidx]; exact h.1
    · rw [ite_eq_right hidx]; exact h.2

private theorem checkArg_ivVarIdx {GLocal GOuter : List Ty} (w : Nat) (isTwo : Bool)
    (d : Nat) (hd : GLocal.length = d) (idx : Nat) :
    checkArg (GLocal ++ pushTypes (ivSig w isTwo) GOuter) (.bits w)
      (.var (ivVarIdx d isTwo idx)) = true := by
  apply PassFlatKit.checkArg_var_of_listGet?
  cases isTwo with
  | false =>
    change listGet? (GLocal ++ .bits w :: GOuter) d = some (.bits w)
    rw [listGet?_eq_getElem?, List.getElem?_append_right (by omega),
      show d - GLocal.length = 0 by omega]; rfl
  | true =>
    by_cases hidx : idx == 0 <;>
      · change listGet? (GLocal ++ .bits w :: .bits w :: GOuter)
          (if idx == 0 then d + 1 else d) = some (.bits w)
        simp only [hidx, ↓reduceIte, Bool.false_eq_true]
        rw [listGet?_eq_getElem?, List.getElem?_append_right (by omega)]
        simp [show d + 1 - GLocal.length = 1 by omega, show d - GLocal.length = 0 by omega]

private theorem checkArg_lvl {GLocal GRest : List Ty} {lvl d : Nat} {t : Ty}
    (hd : GLocal.length = d) (h : GLocal.reverse[lvl]? = some t) :
    checkArg (GLocal ++ GRest) t (.var (d - 1 - lvl)) = true := by
  have hlt : lvl < GLocal.length := by simpa using (List.getElem?_eq_some_iff.mp h).1
  apply checkArg_var_append_left (by omega)
  apply PassFlatKit.checkArg_var_of_listGet?
  subst hd; exact PassFlatKit.listGet?_lvl h

/-- Inversion theorem for `widenCopySingle`. -/
public theorem widenCopySingle_eq_some {cfg : CopyWidenConfig} {rs : List Ty} {ts0 : List Ty}
    {body k g : TFlat rs} {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv}
    (h : widenCopySingle cfg ts0 body k cenv benv = some g) :
    ∃ (is32 isTwo : Bool)
      (_hts : ts0 = ivSig (ivW is32) isTwo)
      (initArgs : Tup (Arg K) (ivSig (ivW is32) isTwo))
      (bnd : CopyBound (ivW is32))
      (streams : List CopyStream) (poison? : Option (BitVec 32)),
      k = .jump (ts := ivSig (ivW is32) isTwo) 0 initArgs ∧
      matchCopyBody is32 isTwo #[] body = some (bnd, streams, poison?) ∧
      ((isTwo = false ∧ ∃ st, streams = [st] ∧ poison? = none ∧
          trySmallDisjointCopy cenv benv (ivW is32) bnd.isLt
            (getIVArg (ivW is32) isTwo initArgs 0) bnd.bnd st body = some g) ∨
       (1 ≤ streams.length ∧ streams.length ≤ 4 ∧
        g = .group (sig := [ivSig (ivW is32) isTwo]) (.cons body .nil)
          (mkCopyWideWrapper cfg (ivW is32) isTwo bnd.isLt bnd.ivIdx initArgs bnd.bnd streams
            poison?))) := by
  dsimp only [widenCopySingle] at h
  cases hIv : matchIvShape ts0 with
  | none => rw [hIv] at h; cases h
  | some p =>
    rcases p with ⟨is32, isTwo⟩
    rw [hIv] at h; dsimp only at h
    have hts := matchIvShape_eq_some hIv
    cases hJ : matchJump0As (ivSig (ivW is32) isTwo) k with
    | none => rw [hJ] at h; cases h
    | some initArgs =>
      cases hm : matchCopyBody is32 isTwo #[] body with
      | none => rw [hJ, hm] at h; cases h
      | some trip =>
        rcases trip with ⟨bnd, sts, p?⟩
        rw [hJ, hm] at h; dsimp only at h
        have hk := matchJump0As_eq_some hJ
        have hTail : (if 1 ≤ sts.length && sts.length ≤ 4 then
            some (.group (sig := [ivSig (ivW is32) isTwo]) (.cons body .nil)
              (mkCopyWideWrapper cfg (ivW is32) isTwo bnd.isLt bnd.ivIdx initArgs bnd.bnd sts p?))
          else none) = some g →
            1 ≤ sts.length ∧ sts.length ≤ 4 ∧
            g = .group (sig := [ivSig (ivW is32) isTwo]) (.cons body .nil)
              (mkCopyWideWrapper cfg (ivW is32) isTwo bnd.isLt bnd.ivIdx initArgs bnd.bnd sts
                p?) := by
          intro ht
          by_cases hlen : (1 ≤ sts.length && sts.length ≤ 4) = true
          · rw [ite_eq_left hlen] at ht; cases ht
            have ⟨h1, h4⟩ := Bool.and_eq_true_iff.mp hlen
            exact ⟨of_decide_eq_true h1, of_decide_eq_true h4, rfl⟩
          · rw [ite_eq_right hlen] at ht; cases ht
        cases isTwo with
        | true =>
          exact ⟨is32, true, hts, initArgs, bnd, sts, p?, hk, hm, Or.inr (hTail h)⟩
        | false =>
          cases sts with
          | nil => exact ⟨is32, false, hts, initArgs, bnd, [], p?, hk, hm, Or.inr (hTail h)⟩
          | cons st rest =>
            cases rest with
            | cons _ _ =>
              exact ⟨is32, false, hts, initArgs, bnd, _, p?, hk, hm, Or.inr (hTail h)⟩
            | nil =>
              cases p? with
              | some pv =>
                exact ⟨is32, false, hts, initArgs, bnd, [st], some pv, hk, hm, Or.inr (hTail h)⟩
              | none =>
                dsimp only at h
                cases hs : trySmallDisjointCopy cenv benv (ivW is32) bnd.isLt
                    (getIVArg (ivW is32) false initArgs 0) bnd.bnd st body with
                | some g' =>
                  rw [hs] at h; cases h
                  exact ⟨is32, false, hts, initArgs, bnd, [st], none, hk, hm,
                    Or.inl ⟨rfl, st, rfl, rfl, hs⟩⟩
                | none =>
                  rw [hs] at h
                  exact ⟨is32, false, hts, initArgs, bnd, [st], none, hk, hm, Or.inr (hTail h)⟩

/-! ## Section 2: Width-Parametric Symbolic Matcher WF (`matchCopyBody_wf`) -/

@[expose] public def AddrSpec.Wf (GOuter : List Ty) (nIV : Nat) (a : AddrSpec) : Prop :=
  checkArg GOuter i64 a.base = true ∧
  a.off?.all (checkArg GOuter i64) = true ∧
  a.ivIdx < nIV

@[expose] public def CopyStream.Wf (GOuter : List Ty) (nIV : Nat) (s : CopyStream) : Prop :=
  s.src.Wf GOuter nIV ∧ s.dst.Wf GOuter nIV

private def SymOuterOk (GOuter : List Ty) (nIV : Nat) : SymCopy → Prop
  | .iv k | .ivZext k => k < nIV
  | .outer w idx0 => checkArg GOuter (.bits w) (.var idx0) = true
  | .const _ _ | .other => True
  | .add _ a b => SymOuterOk GOuter nIV a ∧ SymOuterOk GOuter nIV b
  | .shlConst64 a _ => SymOuterOk GOuter nIV a
  | .cmpU w _ k bnd => k < nIV ∧ checkArg GOuter (.bits w) bnd = true
  | .loaded _ addr => addr.Wf GOuter nIV

public def SymEnvWf (GOuter GLocal : List Ty) (nIV : Nat) (env : Array SymCopy) : Prop :=
  env.size = GLocal.length ∧ ∀ s ∈ env.toList, SymOuterOk GOuter nIV s

public theorem symEnvWf_empty {GOuter : List Ty} {nIV : Nat} :
    SymEnvWf GOuter [] nIV #[] := ⟨rfl, fun _ h => by cases h⟩

private theorem symToOuter_wf {GOuter : List Ty} {nIV w : Nat} {s : SymCopy}
    {a : Arg K (.bits w)} (hs : SymOuterOk GOuter nIV s)
    (hm : symToOuter w s = some a) :
    checkArg GOuter (.bits w) a = true := by
  cases s with
  | outer w' idx0 =>
    dsimp only [symToOuter] at hm
    by_cases hw : (w' == w) = true
    · rw [ite_eq_left hw] at hm; cases hm; obtain rfl := beq_iff_eq.mp hw; exact hs
    · rw [ite_eq_right hw] at hm; cases hm
  | const w' v =>
    dsimp only [symToOuter] at hm
    by_cases hw : w' = w
    · subst hw; rw [dite_eq_left rfl] at hm; cases hm; rfl
    · rw [dite_eq_right hw] at hm; cases hm
  | _ => cases hm

private theorem matchLoopIdx64_wf {GOuter : List Ty} {nIV : Nat} {is32 : Bool}
    {s : SymCopy} {k : Nat} (hs : SymOuterOk GOuter nIV s)
    (hm : matchLoopIdx64 is32 s = some k) : k < nIV := by
  cases s with
  | ivZext _ =>
    dsimp only [matchLoopIdx64] at hm
    cases is32 <;> simp at hm; subst hm; exact hs
  | iv _ =>
    dsimp only [matchLoopIdx64] at hm
    cases is32 <;> simp at hm; subst hm; exact hs
  | _ => cases hm

private theorem matchOffLoop_wf {GOuter : List Ty} {nIV : Nat} {is32 : Bool}
    {s : SymCopy} {k : Nat} {off? : Option (Arg K i64)}
    (hs : SymOuterOk GOuter nIV s) (hm : matchOffLoop is32 s = some (k, off?)) :
    k < nIV ∧ off?.all (checkArg GOuter i64) = true := by
  cases s with
  | add w a b =>
    dsimp only [SymOuterOk] at hs
    dsimp only [matchOffLoop] at hm
    by_cases hw : (w == 64) = true
    · rw [ite_eq_left hw] at hm
      cases ha : matchLoopIdx64 is32 a with
      | some ka =>
        rw [ha] at hm
        rcases Option.map_eq_some_iff.mp hm with ⟨arg, harg, heq⟩; cases heq
        exact ⟨matchLoopIdx64_wf hs.1 ha, by rw [Option.all_some]; exact symToOuter_wf hs.2 harg⟩
      | none =>
        rw [ha] at hm
        cases hb : matchLoopIdx64 is32 b with
        | some kb =>
          rw [hb] at hm
          rcases Option.map_eq_some_iff.mp hm with ⟨arg, harg, heq⟩; cases heq
          exact ⟨matchLoopIdx64_wf hs.2 hb, by rw [Option.all_some]; exact symToOuter_wf hs.1 harg⟩
        | none => rw [hb] at hm; cases hm
    · rw [ite_eq_right hw] at hm; cases hm
  | _ =>
    dsimp only [matchOffLoop] at hm
    rcases Option.map_eq_some_iff.mp hm with ⟨k', hk', heq⟩; cases heq
    exact ⟨matchLoopIdx64_wf hs hk', rfl⟩

private theorem matchAddr_wf {GOuter : List Ty} {nIV : Nat} {is32 : Bool}
    {s : SymCopy} {sh : Nat} {addr : AddrSpec}
    (hs : SymOuterOk GOuter nIV s) (hm : matchAddr is32 sh s = some addr) :
    addr.Wf GOuter nIV := by
  cases s with
  | add w x y =>
    dsimp only [SymOuterOk] at hs
    dsimp only [matchAddr] at hm
    by_cases hw : (w == 64) = true
    · rw [ite_eq_left hw] at hm
      have hchk : ∀ p idx : SymCopy, SymOuterOk GOuter nIV p → SymOuterOk GOuter nIV idx →
          (match symToOuter 64 p, idx with
            | some base, .shlConst64 inner sc =>
              if sc == sh then
                (matchOffLoop is32 inner).map fun (ivIdx, off?) => { base, off?, ivIdx }
              else none
            | _, _ => none) = some addr →
          addr.Wf GOuter nIV := by
        intro p idx hp hidx hc
        cases hp' : symToOuter 64 p with
        | none => rw [hp'] at hc; cases hc
        | some base =>
          rw [hp'] at hc
          cases idx with
          | shlConst64 inner sc =>
            dsimp only [SymOuterOk] at hidx; dsimp only at hc
            by_cases hsc : (sc == sh) = true
            · rw [ite_eq_left hsc] at hc
              rcases Option.map_eq_some_iff.mp hc with ⟨⟨ivIdx, off?⟩, hm', rfl⟩
              have ⟨hiv, hoff⟩ := matchOffLoop_wf hidx hm'
              exact ⟨symToOuter_wf hp hp', hoff, hiv⟩
            · rw [ite_eq_right hsc] at hc; cases hc
          | _ => cases hc
      cases hx : symToOuter 64 x with
      | none => rw [hx] at hm; exact hchk y x hs.2 hs.1 hm
      | some base =>
        cases y with
        | shlConst64 inner sc =>
          by_cases hsc : (sc == sh) = true
          · cases hm' : (matchOffLoop is32 inner).map fun (ivIdx, off?) =>
                ({ base, off?, ivIdx } : AddrSpec) with
            | none =>
              rw [hx] at hm; dsimp only at hm; rw [ite_eq_left hsc, hm'] at hm
              exact hchk (.shlConst64 inner sc) x hs.2 hs.1 hm
            | some r =>
              rw [hx] at hm; dsimp only at hm; rw [ite_eq_left hsc, hm'] at hm; cases hm
              exact hchk x (.shlConst64 inner sc) hs.1 hs.2
                (by rw [hx]; dsimp only; rw [ite_eq_left hsc, hm'])
          · rw [hx] at hm; dsimp only at hm; rw [ite_eq_right hsc] at hm
            exact hchk (.shlConst64 inner sc) x hs.2 hs.1 hm
        | _ => rw [hx] at hm; exact hchk _ x hs.2 hs.1 hm
    · rw [ite_eq_right hw] at hm; cases hm
  | _ => cases hm

private theorem argToSym_wf {GOuter GLocal : List Ty} {is32 isTwo : Bool}
    {env : Array SymCopy} {t : Ty} {a : Arg K t}
    (henv : SymEnvWf GOuter GLocal (numIVs isTwo) env)
    (ha : checkArg (GLocal ++ pushTypes (ivSig (ivW is32) isTwo) GOuter) t a = true) :
    SymOuterOk GOuter (numIVs isTwo) (argToSym is32 (numIVs isTwo) env a) := by
  cases a with
  | imm _ => cases t <;> trivial
  | var idx =>
    dsimp only [K] at idx
    dsimp only [argToSym]
    by_cases hlt : idx < env.size
    · simp only [hlt, ↓reduceIte]
      have hidx : env.size - 1 - idx < env.size := by omega
      rw [getElem!_pos env (env.size - 1 - idx) hidx]
      exact henv.2 _ (Array.getElem_mem_toList hidx)
    · simp only [hlt, ↓reduceIte]
      by_cases hlt2 : idx < env.size + numIVs isTwo
      · simp only [hlt2, ↓reduceIte]
        by_cases hcond : (t == .bits (ivW is32)) = true
        · rw [ite_eq_left hcond]; dsimp only [SymOuterOk]; omega
        · rw [ite_eq_right hcond]; trivial
      · simp only [hlt2, ↓reduceIte]
        have hget : listGet? GOuter (idx - (env.size + numIVs isTwo)) = some t := by
          have h0 := PassFlatKit.checkArg_var_iff.mp ha
          rw [listGet?_eq_getElem?] at h0 ⊢
          rw [List.getElem?_append_right (by have := henv.1; omega),
            show idx - GLocal.length = numIVs isTwo + (idx - (env.size + numIVs isTwo)) by
              have := henv.1; omega] at h0
          cases isTwo <;>
            (dsimp only [pushTypes, ivSig, numIVs] at h0 ⊢; rw [Nat.add_comm] at h0; exact h0)
        by_cases ht64 : (t == i64) = true
        · rw [ite_eq_left ht64]; obtain rfl := beq_iff_eq.mp ht64
          exact PassFlatKit.checkArg_var_of_listGet? hget
        · rw [ite_eq_right ht64]
          by_cases ht32 : (t == i32) = true
          · rw [ite_eq_left ht32]; obtain rfl := beq_iff_eq.mp ht32
            exact PassFlatKit.checkArg_var_of_listGet? hget
          · rw [ite_eq_right ht32]; trivial

private theorem evalSymOp_len (is32 : Bool) (nIV : Nat) (env : Array SymCopy)
    {ts : List Ty} (op : Op K ts) : (evalSymOp is32 nIV env op).length = ts.length := by
  dsimp only [evalSymOp]
  cases ts with
  | nil => rfl
  | cons _ ts' =>
    cases ts' with
    | nil => cases evalSymOp1 is32 nIV env op <;> rfl
    | cons _ _ => simp

private theorem symEnvWf_append {GOuter GLocal : List Ty} {nIV : Nat}
    {env : Array SymCopy} {ts : List Ty} {xs : List SymCopy}
    (henv : SymEnvWf GOuter GLocal nIV env) (hlen : xs.length = ts.length)
    (hok : ∀ s ∈ xs, SymOuterOk GOuter nIV s) :
    SymEnvWf GOuter (pushTypes ts GLocal) nIV (env ++ xs.toArray) := by
  refine ⟨?_, fun s hs => ?_⟩
  · have hsz := henv.1
    rw [Array.size_append, List.size_toArray, pushTypes_length]
    change env.size + xs.length = GLocal.length + ts.length; omega
  · rw [Array.toList_append, List.mem_append] at hs
    rcases hs with h1 | h2
    · exact henv.2 s h1
    · exact hok s (by simpa using h2)

private theorem evalSymCmp_wf {GOuter : List Ty} {nIV w : Nat} {o : CmpOp} {sa sb : SymCopy}
    (ha : SymOuterOk GOuter nIV sa) (hb : SymOuterOk GOuter nIV sb) :
    SymOuterOk GOuter nIV (evalSymCmp w o sa sb) := by
  have hMap : ∀ {isLt : Bool} {k : Nat} {s : SymCopy},
      k < nIV → SymOuterOk GOuter nIV s →
      SymOuterOk GOuter nIV (((symToOuter w s).map (SymCopy.cmpU w isLt k)).getD .other) := by
    intro isLt k s hk hs
    cases hso : symToOuter w s with
    | none => trivial
    | some bnd => exact ⟨hk, symToOuter_wf hs hso⟩
  dsimp only [evalSymCmp]
  cases o with
  | ult | ule =>
    cases sa with
    | iv k => exact hMap ha hb
    | _ => trivial
  | ugt | uge =>
    cases sb with
    | iv k => exact hMap hb ha
    | _ => trivial
  | _ => trivial

private theorem evalSymOp_wf {GOuter GLocal : List Ty} {is32 isTwo : Bool}
    {env : Array SymCopy} {ts : List Ty} {op : Op K ts}
    (henv : SymEnvWf GOuter GLocal (numIVs isTwo) env)
    (hargs : checkArgs (GLocal ++ pushTypes (ivSig (ivW is32) isTwo) GOuter) op.args = true) :
    ∀ s ∈ evalSymOp is32 (numIVs isTwo) env op, SymOuterOk GOuter (numIVs isTwo) s := by
  intro s hs
  dsimp only [evalSymOp] at hs
  cases ts with
  | nil => cases hs
  | cons t ts' =>
    cases ts' with
    | cons _ _ =>
      rw [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; trivial
    | nil =>
      cases h1 : evalSymOp1 is32 (numIVs isTwo) env op with
      | none =>
        rw [h1] at hs; dsimp only [List.map] at hs
        rw [List.mem_singleton] at hs; subst hs; trivial
      | some sv =>
        rw [h1] at hs; dsimp only at hs; rw [List.mem_singleton] at hs; subst hs
        rcases op with ⟨code, args⟩
        dsimp only at hargs
        dsimp only [evalSymOp1] at h1
        cases code with
        | copy _ =>
          rcases args with ⟨a, ⟨⟩⟩
          dsimp only [checkArgs] at hargs h1; rw [Bool.and_true] at hargs
          split at h1 <;> cases h1
          exact argToSym_wf henv hargs
        | zext m n =>
          rcases args with ⟨a, ⟨⟩⟩
          dsimp only [checkArgs] at hargs h1; rw [Bool.and_true] at hargs
          split at h1
          · cases harg : argToSym is32 (numIVs isTwo) env a with
            | iv k =>
              rw [harg] at h1; cases h1
              have hwf := argToSym_wf henv hargs; rw [harg] at hwf; exact hwf
            | _ => rw [harg] at h1; cases h1
          · cases h1
        | add _ =>
          rcases args with ⟨a, b, ⟨⟩⟩
          dsimp only [checkArgs] at hargs h1
          rw [Bool.and_true, Bool.and_eq_true] at hargs
          cases t with
          | bits w =>
            dsimp only at h1; split at h1 <;> cases h1
            exact ⟨argToSym_wf henv hargs.1, argToSym_wf henv hargs.2⟩
          | _ => cases h1
        | shl _ =>
          rcases args with ⟨a, b, ⟨⟩⟩
          dsimp only [checkArgs] at hargs h1
          rw [Bool.and_true, Bool.and_eq_true] at hargs
          split at h1 <;> cases h1
          cases argToSym is32 (numIVs isTwo) env b with
          | const w' v =>
            dsimp only
            by_cases hw : w' = 64
            · subst hw; rw [dite_eq_left rfl]; exact argToSym_wf henv hargs.1
            · rw [dite_eq_right hw]; trivial
          | _ => trivial
        | cmp o _ _ _ =>
          rcases args with ⟨a, b, ⟨⟩⟩
          dsimp only [checkArgs] at hargs h1
          rw [Bool.and_true, Bool.and_eq_true] at hargs
          split at h1 <;> cases h1
          exact evalSymCmp_wf (argToSym_wf henv hargs.1) (argToSym_wf henv hargs.2)
        | _ => cases h1

private theorem symEnvWf_push_loaded {GOuter GLocal : List Ty} {nIV : Nat}
    {env : Array SymCopy} {t : Ty} {is64 : Bool} {addr : AddrSpec}
    (henv : SymEnvWf GOuter GLocal nIV env) (haddr : addr.Wf GOuter nIV) :
    SymEnvWf GOuter (t :: GLocal) nIV (env.push (.loaded is64 addr)) := by
  refine ⟨by simp [henv.1], fun s hs => ?_⟩
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hs
  rcases hs with h1 | rfl <;> first | exact henv.2 s h1 | exact haddr

private theorem matchCopyTail_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {is32 isTwo : Bool} :
    ∀ {GLocal : List Ty} {env : Array SymCopy} {acc : List CopyStream}
      {pIn : Option (BitVec 32)} {tf : TFlat rs}
      {streams : List CopyStream} {pOut : Option (BitVec 32)},
      SymEnvWf GOuter GLocal (numIVs isTwo) env →
      (∀ st ∈ acc, st.Wf GOuter (numIVs isTwo)) →
      (pIn.isSome = true → ∃ st, acc = [st] ∧ st.is64 = false) →
      tf.wfCheck (GLocal ++ pushTypes (ivSig (ivW is32) isTwo) GOuter) D = true →
      matchCopyTail is32 isTwo env acc pIn tf = some (streams, pOut) →
      (∀ st ∈ streams, st.Wf GOuter (numIVs isTwo)) ∧
      (pOut.isSome = true → ∃ st, streams = [st] ∧ st.is64 = false)
  | GLocal, env, acc, pIn, .let_ (ts := ts) op k, _, _, henv, hacc, hpIn, hwf, hm => by
    simp only [t_step_simp] at hwf
    dsimp only [matchCopyTail] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm
      exact matchCopyTail_wf
        (symEnvWf_append henv (evalSymOp_len is32 (numIVs isTwo) env op) (evalSymOp_wf henv hwf.1))
        hacc hpIn (by rw [← pushTypes_append]; exact hwf.2) hm
    · rw [ite_eq_right hpure] at hm; cases hm
  | GLocal, env, acc, pIn, .load t a k, _, _, henv, hacc, _, hwf, hm => by
    simp only [t_step_simp] at hwf
    dsimp only [matchCopyTail] at hm
    by_cases hpoi : pIn.isSome = true
    · rw [ite_eq_left hpoi] at hm; cases hm
    · rw [ite_eq_right hpoi] at hm
      cases helem : elemIs64? t with
      | none => rw [helem] at hm; cases hm
      | some is64 =>
        rw [helem] at hm; dsimp only at hm
        cases hma : matchAddr is32 (if is64 then 3 else 2)
            (argToSym is32 (numIVs isTwo) env a) with
        | none => rw [hma] at hm; cases hm
        | some addr =>
          rw [hma] at hm
          exact matchCopyTail_wf
            (symEnvWf_push_loaded henv (matchAddr_wf (argToSym_wf henv hwf.1) hma))
            hacc (fun h => by cases h) hwf.2 hm
  | GLocal, env, acc, pIn, .store (t := t) v a k, _, _, henv, hacc, _, hwf, hm => by
    simp only [t_step_simp] at hwf
    dsimp only [matchCopyTail] at hm
    by_cases hpoi : pIn.isSome = true
    · rw [ite_eq_left hpoi] at hm; cases hm
    · rw [ite_eq_right hpoi] at hm
      cases hv : argToSym is32 (numIVs isTwo) env v with
      | loaded is64 srcAddr =>
        rw [hv] at hm; dsimp only at hm
        by_cases hlen : acc.length ≥ 4
        · simp only [hlen, ↓reduceIte] at hm; cases hm
        · simp only [hlen, ↓reduceIte] at hm
          by_cases ht : (t == if is64 then i64 else i32) = true
          · simp only [ht, ↓reduceIte] at hm
            cases hma : matchAddr is32 (if is64 then 3 else 2)
                (argToSym is32 (numIVs isTwo) env a) with
            | none => rw [hma] at hm; cases hm
            | some dstAddr =>
              rw [hma] at hm
              have hsrc : srcAddr.Wf GOuter (numIVs isTwo) := by
                have h := argToSym_wf henv hwf.1; rw [hv] at h; exact h
              have hdst := matchAddr_wf (argToSym_wf henv hwf.2.1) hma
              refine matchCopyTail_wf henv (fun st hst => ?_) (fun h => by cases h) hwf.2.2 hm
              rcases List.mem_cons.mp hst with rfl | hst
              · exact ⟨hsrc, hdst⟩
              · exact hacc st hst
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
      | const w' c =>
        rw [hv] at hm; dsimp only at hm
        by_cases hw32 : w' = 32
        · subst hw32; rw [dite_eq_left rfl] at hm
          by_cases ht : (t == i32) = true
          · simp only [ht, ↓reduceIte] at hm
            cases acc with
            | nil => cases hm
            | cons st rest =>
              cases rest with
              | cons _ _ => cases hm
              | nil =>
                dsimp only at hm
                by_cases his : (!st.is64) = true
                · simp only [his, ↓reduceIte] at hm
                  have hisF : st.is64 = false := by cases h : st.is64 <;> simp [h] at his ⊢
                  cases hma : matchAddr is32 2 (argToSym is32 (numIVs isTwo) env a) with
                  | none => rw [hma] at hm; cases hm
                  | some pAddr =>
                    rw [hma] at hm; dsimp only at hm
                    by_cases hp : (pAddr == st.src) = true
                    · simp only [hp, ↓reduceIte] at hm
                      exact matchCopyTail_wf henv hacc (fun _ => ⟨st, rfl, hisF⟩) hwf.2.2 hm
                    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
                · simp only [his, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
        · rw [dite_eq_right hw32] at hm; cases hm
      | _ => rw [hv] at hm; cases hm
  | _, env, acc, pIn, .jump j args, _, _, _, hacc, hpIn, _, hm => by
    dsimp only [matchCopyTail] at hm
    by_cases hc : (j == 0 && !acc.isEmpty && checkJump0Inc is32 isTwo env args) = true
    · rw [ite_eq_left hc] at hm; cases hm
      refine ⟨fun st hst => hacc st (List.mem_reverse.mp hst), fun hp => ?_⟩
      obtain ⟨st, rfl, his⟩ := hpIn hp
      exact ⟨st, rfl, his⟩
    · rw [ite_eq_right hc] at hm; cases hm
  | _, _, _, _, .roAddr .., _, _, _, _, _, _, hm | _, _, _, _, .fnAddr .., _, _, _, _, _, _, hm
  | _, _, _, _, .call .., _, _, _, _, _, _, hm | _, _, _, _, .callTable .., _, _, _, _, _, _, hm
  | _, _, _, _, .callInd .., _, _, _, _, _, _, hm
  | _, _, _, _, .stackalloc .., _, _, _, _, _, _, hm
  | _, _, _, _, .jnz .., _, _, _, _, _, _, hm | _, _, _, _, .ret _, _, _, _, _, _, _, hm
  | _, _, _, _, .exit .., _, _, _, _, _, _, hm | _, _, _, _, .hlt, _, _, _, _, _, _, hm
  | _, _, _, _, .group .., _, _, _, _, _, _, hm => by cases hm

public theorem matchCopyBody_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {is32 isTwo : Bool} :
    ∀ {GLocal : List Ty} {env : Array SymCopy} {tf : TFlat rs}
      {bnd : CopyBound (ivW is32)} {streams : List CopyStream} {poison? : Option (BitVec 32)},
      SymEnvWf GOuter GLocal (numIVs isTwo) env →
      tf.wfCheck (GLocal ++ pushTypes (ivSig (ivW is32) isTwo) GOuter) D = true →
      matchCopyBody is32 isTwo env tf = some (bnd, streams, poison?) →
      (bnd.ivIdx < numIVs isTwo ∧ checkArg GOuter (.bits (ivW is32)) bnd.bnd = true) ∧
      (∀ st ∈ streams, st.Wf GOuter (numIVs isTwo)) ∧
      (poison?.isSome = true → ∃ st, streams = [st] ∧ st.is64 = false)
  | GLocal, env, .let_ (ts := ts) op k, _, _, _, henv, hwf, hm => by
    simp only [t_step_simp] at hwf
    dsimp only [matchCopyBody] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm
      exact matchCopyBody_wf
        (symEnvWf_append henv (evalSymOp_len is32 (numIVs isTwo) env op) (evalSymOp_wf henv hwf.1))
        (by rw [← pushTypes_append]; exact hwf.2) hm
    · rw [ite_eq_right hpure] at hm; cases hm
  | _, env, .jnz c t _, _, _, _, henv, hwf, hm => by
    simp only [t_step_simp] at hwf
    dsimp only [matchCopyBody] at hm
    have hwc := argToSym_wf henv hwf.1
    cases hc : argToSym is32 (numIVs isTwo) env c with
    | cmpU w isLt ivIdx b =>
      rw [hc] at hm hwc; dsimp only at hm
      by_cases hw : w = ivW is32
      · subst hw; rw [dite_eq_left rfl] at hm
        by_cases hiv : ivIdx < numIVs isTwo
        · rw [ite_eq_left hiv] at hm
          rcases Option.map_eq_some_iff.mp hm with ⟨⟨sts, p?⟩, htail, heq⟩; cases heq
          have ⟨hwS, hpS⟩ := matchCopyTail_wf henv (fun _ h => by cases h) (fun h => by cases h)
            hwf.2.1 htail
          exact ⟨⟨hiv, hwc.2⟩, hwS, hpS⟩
        · rw [ite_eq_right hiv] at hm; cases hm
      · rw [dite_eq_right hw] at hm; cases hm
    | _ => rw [hc] at hm; cases hm
  | _, _, .roAddr .., _, _, _, _, _, hm | _, _, .fnAddr .., _, _, _, _, _, hm
  | _, _, .load .., _, _, _, _, _, hm | _, _, .store .., _, _, _, _, _, hm
  | _, _, .call .., _, _, _, _, _, hm | _, _, .callTable .., _, _, _, _, _, hm
  | _, _, .callInd .., _, _, _, _, _, hm | _, _, .stackalloc .., _, _, _, _, _, hm
  | _, _, .jump .., _, _, _, _, _, hm | _, _, .ret _, _, _, _, _, _, hm
  | _, _, .exit .., _, _, _, _, _, hm | _, _, .hlt, _, _, _, _, _, hm
  | _, _, .group .., _, _, _, _, _, hm => by cases hm

/-! ## Section 3: Builder WF (`wfCheck_mkCopyWideWrapper`, `wfCheck_widenCopySingle`) -/

private theorem wfCheck_mkStepJump {rs : List Ty} {GLocal GOuter : List Ty}
    {DOuter : List (List Ty)} (w : Nat) (isTwo : Bool) (d step : Nat) (hd : GLocal.length = d) :
    (mkStepJump (rs := rs) w isTwo d step).wfCheck
      (GLocal ++ pushTypes (ivSig w isTwo) GOuter)
      (ivSig w isTwo :: ivSig w isTwo :: DOuter) = true := by
  cases isTwo with
  | false =>
    dsimp only [mkStepJump, ivSig]
    have h0 := checkArg_ivVarIdx (GLocal := GLocal) (GOuter := GOuter) w false d hd 0
    simp only [ivVarIdx, ivSig, Bool.false_eq_true, ↓reduceIte, t_step_simp, eq_self, true_and,
      and_true] at h0 ⊢
    exact ⟨h0, StepSimp.checkArgs_cons_eq_true _ _ _ |>.mpr ⟨by simp [t_step_simp], rfl⟩⟩
  | true =>
    dsimp only [mkStepJump, ivSig]
    have h0 := checkArg_ivVarIdx (GLocal := GLocal) (GOuter := GOuter) w true d hd 0
    have h1 := checkArg_ivVarIdx (GLocal := .bits w :: GLocal) (GOuter := GOuter) w true (d + 1)
      (by simp [hd]) 1
    simp only [ivVarIdx, ivSig, ↓reduceIte, beq_self_eq_true, show (1 == 0) = false from rfl,
      Bool.false_eq_true, List.cons_append, t_step_simp, eq_self, true_and, and_true] at h0 h1 ⊢
    refine ⟨h0, h1, StepSimp.checkArgs_cons_eq_true _ _ _ |>.mpr ⟨by simp [t_step_simp],
      StepSimp.checkArgs_cons_eq_true _ _ _ |>.mpr ⟨by simp [t_step_simp], rfl⟩⟩⟩

private theorem wfCheck_mkTailJump {rs : List Ty} {GLocal GOuter : List Ty}
    {DOuter : List (List Ty)} (w : Nat) (isTwo : Bool) (d : Nat) (hd : GLocal.length = d) :
    (mkTailJump (rs := rs) w isTwo d).wfCheck
      (GLocal ++ pushTypes (ivSig w isTwo) GOuter)
      (ivSig w isTwo :: ivSig w isTwo :: DOuter) = true := by
  cases isTwo with
  | false =>
    dsimp only [mkTailJump, ivSig]
    have h0 := checkArg_ivVarIdx (GLocal := GLocal) (GOuter := GOuter) w false d hd 0
    simp only [ivVarIdx, ivSig, Bool.false_eq_true, ↓reduceIte, t_step_simp, eq_self,
      true_and] at h0 ⊢
    exact StepSimp.checkArgs_cons_eq_true _ _ _ |>.mpr ⟨h0, rfl⟩
  | true =>
    dsimp only [mkTailJump, ivSig]
    have h0 := checkArg_ivVarIdx (GLocal := GLocal) (GOuter := GOuter) w true d hd 0
    have h1 := checkArg_ivVarIdx (GLocal := GLocal) (GOuter := GOuter) w true d hd 1
    simp only [ivVarIdx, ivSig, ↓reduceIte, beq_self_eq_true, show (1 == 0) = false from rfl,
      Bool.false_eq_true, t_step_simp, eq_self, true_and] at h0 h1 ⊢
    exact StepSimp.checkArgs_cons_eq_true _ _ _ |>.mpr
      ⟨h0, StepSimp.checkArgs_cons_eq_true _ _ _ |>.mpr ⟨h1, rfl⟩⟩

private def BodyIv64Ok (w : Nat) (isTwo : Bool) (GLocal : List Ty) : Prop :=
  (w = 32 ∨ w = 64) ∧
  (w = 32 →
    GLocal.reverse[1]? = some i64 ∧
    (isTwo = true → GLocal.reverse[2]? = some i64))

private theorem bodyIv64Ok_cons {w : Nat} {isTwo : Bool} {GLocal : List Ty} {t : Ty}
    (h : BodyIv64Ok w isTwo GLocal) : BodyIv64Ok w isTwo (t :: GLocal) :=
  ⟨h.1, fun hw => ⟨rev_getElem?_cons (h.2 hw).1, fun ht => rev_getElem?_cons ((h.2 hw).2 ht)⟩⟩

private theorem checkArg_bodyIv64Arg {w : Nat} {isTwo : Bool} {GLocal GInner : List Ty}
    {d : Nat} (hd : GLocal.length = d) (hok : BodyIv64Ok w isTwo GLocal) (idx : Nat) :
    checkArg (GLocal ++ pushTypes (ivSig w isTwo) GInner) i64 (bodyIv64Arg w isTwo d idx) = true :=
      by
  dsimp only [bodyIv64Arg]
  split
  · next hw32 =>
    have ⟨h1, h2⟩ := hok.2 (beq_iff_eq.mp hw32)
    split
    · next hc => exact checkArg_lvl hd (h2 (Bool.and_eq_true_iff.mp hc).1)
    · exact checkArg_lvl hd h1
  · next hne =>
    have hw64 : w = 64 := hok.1.resolve_left fun h => hne (beq_iff_eq.mpr h)
    subst hw64
    exact checkArg_ivVarIdx 64 isTwo d hd idx

private theorem checkArg_tArgShift_body {GLocal GPre GOuter : List Ty} {w : Nat} {isTwo : Bool}
    {t : Ty} (a : Arg K t) (d outerShift : Nat) (hd : GLocal.length = d)
    (ho : GPre.length = outerShift) (ha : checkArg GOuter t a = true) :
    checkArg (GLocal ++ pushTypes (ivSig w isTwo) (GPre ++ GOuter)) t
      (tArgShift (d + numIVs isTwo + outerShift) a) = true := by
  have hlen : (GLocal ++ pushTypes (ivSig w isTwo) GPre).length =
      d + numIVs isTwo + outerShift := by
    rw [List.length_append, hd, pushTypes_length, ho]; cases isTwo <;> (simp [ivSig, numIVs]; omega)
  have happ : GLocal ++ pushTypes (ivSig w isTwo) (GPre ++ GOuter) =
      (GLocal ++ pushTypes (ivSig w isTwo) GPre) ++ GOuter := by
    cases isTwo <;> simp [pushTypes, ivSig]
  rw [happ]
  exact checkArg_tArgShift_len a (d + numIVs isTwo + outerShift) hlen ha

private theorem wfCheck_emitBodyAddr {rs : List Ty} {GLocal GPre GOuter : List Ty}
    {D : List (List Ty)} {w : Nat} {isTwo : Bool} {outerShift : Nat} {addr : AddrSpec} {sh d : Nat}
    {cont : Nat → Nat → TFlat rs}
    (hd : GLocal.length = d) (ho : GPre.length = outerShift) (hok : BodyIv64Ok w isTwo GLocal)
    (haddr : addr.Wf GOuter (numIVs isTwo))
    (hcont : ∀ (G' : List Ty) (ptrLvl d' : Nat),
      G'.length = d' → G'.reverse[ptrLvl]? = some i64 →
      (∀ (lvl : Nat) (t : Ty), GLocal.reverse[lvl]? = some t → G'.reverse[lvl]? = some t) →
      BodyIv64Ok w isTwo G' →
      (cont ptrLvl d').wfCheck (G' ++ pushTypes (ivSig w isTwo) (GPre ++ GOuter)) D = true) :
    (emitBodyAddr w isTwo outerShift addr sh d cont).wfCheck
      (GLocal ++ pushTypes (ivSig w isTwo) (GPre ++ GOuter)) D = true := by
  dsimp only [emitBodyAddr]
  have hwith : ∀ (G1 : List Ty) (d1 : Nat) (idxVar : Arg K i64),
      G1.length = d1 → BodyIv64Ok w isTwo G1 →
      (∀ (lvl : Nat) (t : Ty), GLocal.reverse[lvl]? = some t → G1.reverse[lvl]? = some t) →
      checkArg (G1 ++ pushTypes (ivSig w isTwo) (GPre ++ GOuter)) i64 idxVar = true →
      (TFlat.let_ (op2 (.shl i64) idxVar (.imm (BitVec.ofNat 64 sh)))
        (.let_ (op2 (.add i64) (tArgShift (d1 + 1 + numIVs isTwo + outerShift) addr.base) (.var 0))
          (cont (d1 + 1) (d1 + 2)))).wfCheck
        (G1 ++ pushTypes (ivSig w isTwo) (GPre ++ GOuter)) D = true := by
    intro G1 d1 idxVar hd1 hok1 hext1 hidx
    simp only [t_step_simp, eq_self, and_true]
    exact ⟨hidx,
      checkArg_tArgShift_body (GLocal := i64 :: G1) (GPre := GPre) addr.base (d1 + 1) outerShift
        (by simp [hd1]) ho haddr.1,
      hcont (i64 :: i64 :: G1) (d1 + 1) (d1 + 2) (by simp [hd1])
        (by simp [List.reverse_cons, hd1])
        (fun lvl t h => rev_getElem?_cons (rev_getElem?_cons (hext1 lvl t h)))
        (bodyIv64Ok_cons (bodyIv64Ok_cons hok1))⟩
  cases hoff : addr.off? with
  | none =>
    exact hwith GLocal d _ hd hok (fun _ _ h => h) (checkArg_bodyIv64Arg hd hok addr.ivIdx)
  | some off =>
    have hoffWf : checkArg GOuter i64 off = true := by have h := haddr.2.1; rw [hoff] at h; exact h
    rw [StepSimp.wfCheck_let_op2]
    exact ⟨checkArg_bodyIv64Arg hd hok addr.ivIdx,
      checkArg_tArgShift_body (GLocal := GLocal) (GPre := GPre) off d outerShift hd ho hoffWf,
      hwith (i64 :: GLocal) (d + 1) (.var 0) (by simp [hd]) (bodyIv64Ok_cons hok)
        (fun _ _ h => rev_getElem?_cons h) (by simp [t_step_simp])⟩

private theorem rev_getElem?_append_left {GPre G : List Ty} {lvl : Nat} {t : Ty}
    (h : G.reverse[lvl]? = some t) : (GPre ++ G).reverse[lvl]? = some t := by
  have hlt := (List.getElem?_eq_some_iff.mp h).1
  rw [List.reverse_append, List.getElem?_append_left hlt]; exact h

private theorem checkArg_lvl_cons (u : Ty) (GPre : List Ty) {G GRest : List Ty} {d lvl : Nat}
    (hd : G.length = d) (hget : G.reverse[lvl]? = some i64) :
    checkArg ((u :: GPre) ++ (G ++ GRest)) i64 (.var (d + GPre.length - lvl)) = true := by
  rw [← List.append_assoc, show d + GPre.length = ((u :: GPre) ++ G).length - 1 by simp [hd]; omega]
  exact checkArg_lvl (GLocal := (u :: GPre) ++ G) (by simp) (rev_getElem?_append_left hget)

private theorem bodyIv64Ok_append {w : Nat} {isTwo : Bool} {G : List Ty} :
    ∀ (GPre : List Ty), BodyIv64Ok w isTwo G → BodyIv64Ok w isTwo (GPre ++ G)
  | [], h => h
  | _ :: rest, h => bodyIv64Ok_cons (bodyIv64Ok_append rest h)

private theorem wfCheck_emitPoison32B {rs : List Ty} {GLocal GRest : List Ty}
    {D : List (List Ty)} {srcLvl d : Nat} {c : BitVec 32} {cont : Nat → TFlat rs}
    (hd : GLocal.length = d) (hsrc : GLocal.reverse[srcLvl]? = some i64)
    (hcont : (cont (d + 3)).wfCheck (i64 :: i64 :: i64 :: GLocal ++ GRest) D = true) :
    (emitPoison32B srcLvl d c cont).wfCheck (GLocal ++ GRest) D = true := by
  dsimp only [emitPoison32B]
  simp only [t_step_simp, eq_self, true_and, and_true, List.cons_append] at hcont ⊢
  exact ⟨checkArg_lvl hd hsrc, checkArg_lvl hd hsrc,
    checkArg_lvl_cons i64 [] hd hsrc,
    checkArg_lvl_cons i64 [i64] hd hsrc,
    hcont⟩

private theorem wfCheck_emitCopyOne {rs : List Ty} {G2 GRest : List Ty} {D : List (List Ty)}
    {ty : Ty} {srcLvl dstLvl d2 : Nat} {cont : TFlat rs}
    (hd2 : G2.length = d2) (hsrc2 : G2.reverse[srcLvl]? = some i64)
    (hdst2 : G2.reverse[dstLvl]? = some i64)
    (hcont : cont.wfCheck ((ty :: G2) ++ GRest) D = true) :
    (emitCopyOne ty srcLvl dstLvl d2 cont).wfCheck (G2 ++ GRest) D = true := by
  dsimp only [emitCopyOne]
  simp only [t_step_simp, eq_self, true_and, List.cons_append] at hcont ⊢
  exact ⟨checkArg_lvl hd2 hsrc2, checkArg_lvl_cons ty [] hd2 hdst2, hcont⟩

private theorem wfCheck_emitCopyPairAt {rs : List Ty} {G2 GRest : List Ty} {D : List (List Ty)}
    {ty : Ty} {off : BitVec 64} {srcLvl dstLvl d2 : Nat} {cont : TFlat rs}
    (hd2 : G2.length = d2) (hsrc2 : G2.reverse[srcLvl]? = some i64)
    (hdst2 : G2.reverse[dstLvl]? = some i64)
    (hcont : cont.wfCheck (([i64, ty, i64, ty] ++ G2) ++ GRest) D = true) :
    (emitCopyPairAt ty off srcLvl dstLvl d2 cont).wfCheck (G2 ++ GRest) D = true := by
  dsimp only [emitCopyPairAt]
  simp only [t_step_simp, eq_self, true_and, and_true, List.cons_append,
    List.nil_append] at hcont ⊢
  exact ⟨checkArg_lvl hd2 hsrc2,
    checkArg_lvl_cons ty [] hd2 hsrc2,
    checkArg_lvl_cons ty [i64, ty] hd2 hdst2,
    checkArg_lvl_cons ty [i64, ty] hd2 hdst2,
    hcont⟩

private theorem wfCheck_emitCopyQuad64 {rs : List Ty} {G2 GRest : List Ty} {D : List (List Ty)}
    {srcLvl dstLvl d2 : Nat} {cont : TFlat rs}
    (hd2 : G2.length = d2) (hsrc2 : G2.reverse[srcLvl]? = some i64)
    (hdst2 : G2.reverse[dstLvl]? = some i64)
    (hcont : cont.wfCheck ((List.replicate 10 i64 ++ G2) ++ GRest) D = true) :
    (emitCopyQuad64 srcLvl dstLvl d2 cont).wfCheck (G2 ++ GRest) D = true := by
  dsimp only [emitCopyQuad64, List.replicate] at hcont ⊢
  simp only [t_step_simp, eq_self, true_and, and_true, List.cons_append,
    List.nil_append] at hcont ⊢
  exact ⟨checkArg_lvl hd2 hsrc2,
    checkArg_lvl_cons i64 [] hd2 hsrc2,
    checkArg_lvl_cons i64 (List.replicate 2 i64) hd2 hsrc2,
    checkArg_lvl_cons i64 (List.replicate 4 i64) hd2 hsrc2,
    checkArg_lvl_cons i64 (List.replicate 6 i64) hd2 hdst2,
    checkArg_lvl_cons i64 (List.replicate 6 i64) hd2 hdst2,
    checkArg_lvl_cons i64 (List.replicate 7 i64) hd2 hdst2,
    checkArg_lvl_cons i64 (List.replicate 8 i64) hd2 hdst2,
    hcont⟩

private theorem wfCheck_emitWideCopySingle32B {rs : List Ty} {GPre GOuter : List Ty}
    {DOuter : List (List Ty)} (w : Nat) (isTwo useVec : Bool) (outerShift : Nat)
    (st : CopyStream) (poison? : Option (BitVec 32)) (GLocal : List Ty) (d : Nat)
    (hd : GLocal.length = d) (ho : GPre.length = outerShift) (hok : BodyIv64Ok w isTwo GLocal)
    (hst : st.Wf GOuter (numIVs isTwo)) :
    (emitWideCopySingle32B (rs := rs) w isTwo useVec outerShift st poison? d).wfCheck
      (GLocal ++ pushTypes (ivSig w isTwo) (GPre ++ GOuter))
      (ivSig w isTwo :: ivSig w isTwo :: DOuter) = true := by
  dsimp only [emitWideCopySingle32B]
  let stride := if st.is64 then 4 else 8
  refine wfCheck_emitBodyAddr hd ho hok hst.1 fun G1 srcLvl d1 hd1 hsrc1 _ hok1 => ?_
  refine wfCheck_emitBodyAddr hd1 ho hok1 hst.2 fun G2 dstLvl d2 hd2 hdst2 hext2 _ => ?_
  have hsrc2 : G2.reverse[srcLvl]? = some i64 := hext2 srcLvl i64 hsrc1
  have hafter : ∀ (GEnd : List Ty) (dEnd : Nat), GEnd.length = dEnd →
      GEnd.reverse[srcLvl]? = some i64 →
      (match poison? with
        | none => mkStepJump (rs := rs) w isTwo dEnd stride
        | some c => emitPoison32B srcLvl dEnd c (fun dP => mkStepJump w isTwo dP stride)).wfCheck
        (GEnd ++ pushTypes (ivSig w isTwo) (GPre ++ GOuter))
        (ivSig w isTwo :: ivSig w isTwo :: DOuter) = true := by
    intro GEnd dEnd hdE hsE
    cases poison? with
    | none => exact wfCheck_mkStepJump w isTwo dEnd stride hdE
    | some c =>
      exact wfCheck_emitPoison32B hdE hsE
        (wfCheck_mkStepJump w isTwo (dEnd + 3) stride (by simp [hdE]))
  split
  · exact wfCheck_emitCopyPairAt hd2 hsrc2 hdst2
      (hafter ([i64, v4i32, i64, v4i32] ++ G2) (d2 + 4) (by simp [hd2])
        (rev_getElem?_append_left hsrc2))
  · exact wfCheck_emitCopyQuad64 hd2 hsrc2 hdst2
      (hafter (List.replicate 10 i64 ++ G2) (d2 + 10) (by simp [hd2])
        (rev_getElem?_append_left hsrc2))

private theorem wfCheck_emitWideCopyStreams {rs : List Ty} {GPre GOuter : List Ty}
    {DOuter : List (List Ty)} (w : Nat) (isTwo useVec16 : Bool) (outerShift : Nat)
    (ho : GPre.length = outerShift) :
    ∀ (streams : List CopyStream) (GLocal : List Ty) (d : Nat),
      GLocal.length = d → BodyIv64Ok w isTwo GLocal →
      (∀ st ∈ streams, st.Wf GOuter (numIVs isTwo)) →
      (emitWideCopyStreams (rs := rs) w isTwo useVec16 outerShift streams d).wfCheck
        (GLocal ++ pushTypes (ivSig w isTwo) (GPre ++ GOuter))
        (ivSig w isTwo :: ivSig w isTwo :: DOuter) = true
  | [], GLocal, d, hd, _, _ => wfCheck_mkStepJump w isTwo d 2 hd
  | st :: rest, GLocal, d, hd, hok, hsts => by
    dsimp only [emitWideCopyStreams]
    have hst := hsts st (List.mem_cons_self ..)
    have hrest := fun s hs => hsts s (List.mem_cons_of_mem _ hs)
    refine wfCheck_emitBodyAddr hd ho hok hst.1 fun G1 srcLvl d1 hd1 hsrc1 _ hok1 => ?_
    refine wfCheck_emitBodyAddr hd1 ho hok1 hst.2 fun G2 dstLvl d2 hd2 hdst2 hext2 hok2 => ?_
    have hsrc2 := hext2 srcLvl i64 hsrc1
    split
    · exact wfCheck_emitCopyOne hd2 hsrc2 hdst2
        (wfCheck_emitWideCopyStreams w isTwo useVec16 outerShift ho rest (i64 :: G2) (d2 + 1)
          (by simp [hd2]) (bodyIv64Ok_cons hok2) hrest)
    · split
      · exact wfCheck_emitCopyOne hd2 hsrc2 hdst2
          (wfCheck_emitWideCopyStreams w isTwo useVec16 outerShift ho rest (v4i32 :: G2) (d2 + 1)
            (by simp [hd2]) (bodyIv64Ok_cons hok2) hrest)
      · exact wfCheck_emitCopyPairAt hd2 hsrc2 hdst2
          (wfCheck_emitWideCopyStreams w isTwo useVec16 outerShift ho rest
            ([i64, i64, i64, i64] ++ G2) (d2 + 4) (by simp [hd2])
            (bodyIv64Ok_append [i64, i64, i64, i64] hok2) hrest)

private theorem wfCheck_emitWideCopyStreams4 {rs : List Ty} {GPre GOuter : List Ty}
    {DOuter : List (List Ty)} (w : Nat) (isTwo : Bool) (outerShift : Nat)
    (ho : GPre.length = outerShift) :
    ∀ (streams : List CopyStream) (GLocal : List Ty) (d : Nat),
      GLocal.length = d → BodyIv64Ok w isTwo GLocal →
      (∀ st ∈ streams, st.Wf GOuter (numIVs isTwo)) →
      (emitWideCopyStreams4 (rs := rs) w isTwo outerShift streams d).wfCheck
        (GLocal ++ pushTypes (ivSig w isTwo) (GPre ++ GOuter))
        (ivSig w isTwo :: ivSig w isTwo :: DOuter) = true
  | [], GLocal, d, hd, _, _ => wfCheck_mkStepJump w isTwo d 4 hd
  | st :: rest, GLocal, d, hd, hok, hsts => by
    dsimp only [emitWideCopyStreams4]
    have hst := hsts st (List.mem_cons_self ..)
    have hrest := fun s hs => hsts s (List.mem_cons_of_mem _ hs)
    refine wfCheck_emitBodyAddr hd ho hok hst.1 fun G1 srcLvl d1 hd1 hsrc1 _ hok1 => ?_
    refine wfCheck_emitBodyAddr hd1 ho hok1 hst.2 fun G2 dstLvl d2 hd2 hdst2 hext2 hok2 => ?_
    have hsrc2 := hext2 srcLvl i64 hsrc1
    split
    · exact wfCheck_emitCopyPairAt hd2 hsrc2 hdst2
        (wfCheck_emitWideCopyStreams4 w isTwo outerShift ho rest
          ([i64, i64, i64, i64] ++ G2) (d2 + 4) (by simp [hd2])
          (bodyIv64Ok_append [i64, i64, i64, i64] hok2) hrest)
    · exact wfCheck_emitCopyQuad64 hd2 hsrc2 hdst2
        (wfCheck_emitWideCopyStreams4 w isTwo outerShift ho rest
          (List.replicate 10 i64 ++ G2) (d2 + 10) (by simp [hd2])
          (bodyIv64Ok_append (List.replicate 10 i64) hok2) hrest)

private theorem wfCheck_wrapWideBodyZext {rs : List Ty} {GInner : List Ty} {D : List (List Ty)}
    {w : Nat} (hw : w = 32 ∨ w = 64) (isTwo : Bool) {emitCore : Nat → TFlat rs}
    (hCore : ∀ (GLocal : List Ty) (d : Nat), GLocal.length = d → BodyIv64Ok w isTwo GLocal →
      (emitCore d).wfCheck (GLocal ++ pushTypes (ivSig w isTwo) GInner) D = true) :
    (wrapWideBodyZext w isTwo emitCore).wfCheck
      ([Ty.bool] ++ pushTypes (ivSig w isTwo) GInner) D = true := by
  dsimp only [wrapWideBodyZext]
  split
  · next hw32 =>
    obtain rfl := beq_iff_eq.mp hw32
    cases isTwo with
    | true =>
      simp only [↓reduceIte, t_step_simp]
      exact ⟨checkArg_ivVarIdx (GLocal := [Ty.bool]) 32 true 1 rfl 0,
        checkArg_ivVarIdx (GLocal := [i64, Ty.bool]) 32 true 2 rfl 1,
        hCore [i64, i64, Ty.bool] 3 rfl ⟨Or.inl rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, t_step_simp]
      exact ⟨checkArg_ivVarIdx (GLocal := [Ty.bool]) 32 false 1 rfl 0,
        hCore [i64, Ty.bool] 2 rfl ⟨Or.inl rfl, fun _ => ⟨rfl, fun h => by cases h⟩⟩⟩
  · next hne =>
    have hw64 : w = 64 := hw.resolve_left fun h => hne (beq_iff_eq.mpr h)
    subst hw64
    exact hCore [Ty.bool] 1 rfl ⟨Or.inr rfl, fun h => by omega⟩

private theorem wfCheck_mkCopyWideBody {rs : List Ty} {GPre GOuter : List Ty}
    {DOuter : List (List Ty)} (cfg : CopyWidenConfig) {w : Nat} (hw : w = 32 ∨ w = 64)
    (isTwo : Bool) (ivIdx outerShift : Nat) {streams : List CopyStream}
    {poison? : Option (BitVec 32)}
    (ho : (Ty.bits w :: GPre).length = outerShift)
    (hsts : ∀ st ∈ streams, st.Wf GOuter (numIVs isTwo)) :
    (mkCopyWideBody (rs := rs) cfg w isTwo ivIdx outerShift streams poison?).wfCheck
      (pushTypes (ivSig w isTwo) (.bits w :: GPre ++ GOuter))
      (ivSig w isTwo :: ivSig w isTwo :: DOuter) = true := by
  dsimp only [mkCopyWideBody]
  simp only [t_step_simp, eq_self, true_and]
  have hLim : checkArg (pushTypes (ivSig w isTwo) (.bits w :: GPre ++ GOuter)) (.bits w)
      (.var (numIVs isTwo)) = true := by
    cases isTwo <;> exact PassFlatKit.checkArg_var_of_listGet? rfl
  refine ⟨⟨checkArg_ivVarIdx (GLocal := []) (GOuter := .bits w :: GPre ++ GOuter) w isTwo 0 rfl
      ivIdx, hLim⟩,
    wfCheck_wrapWideBodyZext hw isTwo fun GLocal d hd hok => ?_,
    wfCheck_mkTailJump (GLocal := [Ty.bool]) w isTwo 1 rfl⟩
  have hMulti : ∀ sts, (∀ st ∈ sts, st.Wf GOuter (numIVs isTwo)) →
      (if cfg.useVec16 then emitWideCopyStreams (rs := rs) w isTwo true outerShift sts d
       else emitWideCopyStreams4 (rs := rs) w isTwo outerShift sts d).wfCheck
        (GLocal ++ pushTypes (ivSig w isTwo) ((Ty.bits w :: GPre) ++ GOuter))
        (ivSig w isTwo :: ivSig w isTwo :: DOuter) = true := fun sts hs => by
    cases cfg.useVec16
    · exact wfCheck_emitWideCopyStreams4 w isTwo outerShift ho sts GLocal d hd hok hs
    · exact wfCheck_emitWideCopyStreams w isTwo true outerShift ho sts GLocal d hd hok hs
  cases streams with
  | nil => exact hMulti [] hsts
  | cons st rest =>
    cases rest with
    | nil =>
      exact wfCheck_emitWideCopySingle32B w isTwo _ outerShift st poison? GLocal d hd ho hok
        (hsts st (List.mem_cons_self ..))
    | cons _ _ => exact hMulti _ hsts

public theorem dedupIntervalPairs_mem {xs : List ((Nat × Nat) × (Nat × Nat))}
    {p : (Nat × Nat) × (Nat × Nat)} (h : p ∈ dedupIntervalPairs xs) : p ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    dsimp only [dedupIntervalPairs] at h
    by_cases hc : ((dedupIntervalPairs rest).any fun q => normPairKey q == normPairKey x) = true
    · rw [ite_eq_left hc] at h; exact List.mem_cons_of_mem _ (ih h)
    · rw [ite_eq_right hc] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h')

private theorem wfCheck_mkWideEntryLeaf {rs : List Ty} {GLocal GOuter : List Ty}
    {DOuter : List (List Ty)} (cfg : CopyWidenConfig) {w : Nat} (hw : w = 32 ∨ w = 64)
    (isTwo : Bool) (ivIdx d : Nat) {initArgs : Tup (Arg K) (ivSig w isTwo)}
    {bound : Arg K (.bits w)} {streams : List CopyStream} {poison? : Option (BitVec 32)}
    (hd : GLocal.length = d)
    (hinit : checkArgs GOuter initArgs = true)
    (hbnd : checkArg GOuter (.bits w) bound = true)
    (hsts : ∀ st ∈ streams, st.Wf GOuter (numIVs isTwo)) :
    (mkWideEntryLeaf (rs := rs) cfg w isTwo ivIdx initArgs bound streams poison? d).wfCheck
      (GLocal ++ GOuter) (ivSig w isTwo :: DOuter) = true := by
  dsimp only [mkWideEntryLeaf]
  simp only [t_step_simp, eq_self, true_and, and_true]
  exact ⟨checkArg_tArgShift_len bound d hd hbnd,
    wfCheck_mkCopyWideBody (GPre := GLocal) cfg hw isTwo ivIdx (d + 1) (by simp [hd]) hsts,
    checkArgs_shiftTupAbove_len (GLocal := .bits w :: GLocal) initArgs (d + 1) (by simp [hd]) hinit⟩

private theorem wfCheck_mkPairChecksTup {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} (w : Nat) (isTwo : Bool)
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {onPass : Nat → TFlat rs}
    (hinit : checkArgs GOuter initArgs = true)
    (hpass : ∀ (G' : List Ty) (d' : Nat), G'.length = d' →
      (onPass d').wfCheck (G' ++ GOuter) (ivSig w isTwo :: DOuter) = true) :
    ∀ (pairs : List ((Nat × Nat) × (Nat × Nat))) (GLocal : List Ty) (d : Nat),
      GLocal.length = d →
      (∀ p ∈ pairs,
        GLocal.reverse[p.1.1]? = some i64 ∧ GLocal.reverse[p.1.2]? = some i64 ∧
        GLocal.reverse[p.2.1]? = some i64 ∧ GLocal.reverse[p.2.2]? = some i64) →
      (mkPairChecksTup (rs := rs) w isTwo initArgs onPass pairs d).wfCheck
        (GLocal ++ GOuter) (ivSig w isTwo :: DOuter) = true
  | [], GLocal, d, hd, _ => hpass GLocal d hd
  | ((_, _), (_, _)) :: rest, GLocal, d, hd, hpairs => by
    dsimp only [mkPairChecksTup]
    have h0 := hpairs _ (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest,
        (Ty.bool :: Ty.bool :: Ty.bool :: GLocal).reverse[p.1.1]? = some i64 ∧
        (Ty.bool :: Ty.bool :: Ty.bool :: GLocal).reverse[p.1.2]? = some i64 ∧
        (Ty.bool :: Ty.bool :: Ty.bool :: GLocal).reverse[p.2.1]? = some i64 ∧
        (Ty.bool :: Ty.bool :: Ty.bool :: GLocal).reverse[p.2.2]? = some i64 := by
      intro p hp
      have ⟨a, b, c, e⟩ := hpairs p (List.mem_cons_of_mem _ hp)
      exact ⟨rev_getElem?_append_left (GPre := [Ty.bool, Ty.bool, Ty.bool]) a,
        rev_getElem?_append_left (GPre := [Ty.bool, Ty.bool, Ty.bool]) b,
        rev_getElem?_append_left (GPre := [Ty.bool, Ty.bool, Ty.bool]) c,
        rev_getElem?_append_left (GPre := [Ty.bool, Ty.bool, Ty.bool]) e⟩
    simp only [t_step_simp, eq_self, true_and, and_true]
    exact ⟨⟨checkArg_lvl hd h0.2.1, checkArg_lvl hd h0.2.2.1⟩,
      ⟨checkArg_lvl_cons Ty.bool [] hd h0.2.2.2,
       checkArg_lvl_cons Ty.bool [] hd h0.1⟩,
      wfCheck_mkPairChecksTup w isTwo hinit hpass rest (Ty.bool :: Ty.bool :: Ty.bool :: GLocal)
        (d + 3) (by simp [hd]) hrest,
      checkArgs_shiftTupAbove_len (GLocal := Ty.bool :: Ty.bool :: Ty.bool :: GLocal)
        initArgs (d + 3) (by simp [hd]) hinit⟩

private theorem wfCheck_mkForwardCheckTup {rs : List Ty} {GLocal GOuter : List Ty}
    {DOuter : List (List Ty)} (w : Nat) (isTwo : Bool)
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {onPass : Nat → TFlat rs}
    {sLo sHi dLo d : Nat} (hd : GLocal.length = d)
    (hinit : checkArgs GOuter initArgs = true)
    (hsLo : GLocal.reverse[sLo]? = some i64) (hsHi : GLocal.reverse[sHi]? = some i64)
    (hdLo : GLocal.reverse[dLo]? = some i64)
    (hpass : ∀ (G' : List Ty) (d' : Nat), G'.length = d' →
      (onPass d').wfCheck (G' ++ GOuter) (ivSig w isTwo :: DOuter) = true) :
    (mkForwardCheckTup (rs := rs) w isTwo initArgs onPass sLo sHi dLo d).wfCheck
      (GLocal ++ GOuter) (ivSig w isTwo :: DOuter) = true := by
  dsimp only [mkForwardCheckTup]
  simp only [t_step_simp, eq_self, true_and, and_true]
  exact ⟨⟨checkArg_lvl hd hsHi, checkArg_lvl hd hdLo⟩,
    checkArg_lvl_cons Ty.bool [] hd hdLo,
    checkArg_lvl_cons i64 [Ty.bool] hd hsLo,
    hpass (Ty.bool :: Ty.bool :: i64 :: Ty.bool :: GLocal) (d + 4) (by simp [hd]),
    checkArgs_shiftTupAbove_len (GLocal := Ty.bool :: Ty.bool :: i64 :: Ty.bool :: GLocal)
      initArgs (d + 4) (by simp [hd]) hinit⟩

private theorem wfCheck_emitGuardInterval {rs : List Ty} {GLocal GOuter : List Ty}
    {DOuter : List (List Ty)} {w : Nat} {isTwo : Bool}
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {rem64Lvl init64Lvl0 init64Lvl1 : Nat}
    {addr : AddrSpec} {sh d : Nat} {cont : Nat → Nat → Nat → TFlat rs}
    (hd : GLocal.length = d) (hinit : checkArgs GOuter initArgs = true)
    (hrem : GLocal.reverse[rem64Lvl]? = some i64)
    (hi0 : GLocal.reverse[init64Lvl0]? = some i64)
    (hi1 : isTwo = true → GLocal.reverse[init64Lvl1]? = some i64)
    (haddr : addr.Wf GOuter (numIVs isTwo))
    (hcont : ∀ (G' : List Ty) (loLvl hiLvl d' : Nat),
      G'.length = d' → G'.reverse[loLvl]? = some i64 → G'.reverse[hiLvl]? = some i64 →
      (∀ (lvl : Nat) (t : Ty), GLocal.reverse[lvl]? = some t → G'.reverse[lvl]? = some t) →
      (cont loLvl hiLvl d').wfCheck (G' ++ GOuter) (ivSig w isTwo :: DOuter) = true) :
    (emitGuardInterval w isTwo initArgs rem64Lvl init64Lvl0 init64Lvl1 addr sh d cont).wfCheck
      (GLocal ++ GOuter) (ivSig w isTwo :: DOuter) = true := by
  dsimp only [emitGuardInterval]
  have hinitLvl : GLocal.reverse[if (isTwo && addr.ivIdx != 0) = true then init64Lvl1 else
    init64Lvl0]? = some i64 := by
    by_cases hc : (isTwo && addr.ivIdx != 0) = true
    · simp only [hc, ↓reduceIte]; exact hi1 (Bool.and_eq_true_iff.mp hc).1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hi0
  have hwith : ∀ (G1 : List Ty) (d1 : Nat) (idxVar : Arg K i64),
      G1.length = d1 →
      (∀ (lvl : Nat) (t : Ty), GLocal.reverse[lvl]? = some t → G1.reverse[lvl]? = some t) →
      checkArg (G1 ++ GOuter) i64 idxVar = true →
      (TFlat.let_ (op2 (.shl i64) idxVar (.imm (BitVec.ofNat 64 sh)))
        (.let_ (op2 (.add i64) (tArgShift (d1 + 1) addr.base) (.var 0))
          (.let_ (op2 (.shl i64) (.var (d1 + 2 - 1 - rem64Lvl)) (.imm (BitVec.ofNat 64 sh)))
            (.let_ (op2 (.add i64) (.var (d1 + 2 - (d1 + 1))) (.var 0))
              (.let_ (op2 (.cmp .ule i64 .bool rfl) (.var (d1 + 4 - 1 - (d1 + 1))) (.var 0))
                (.jnz (.var 0)
                  (cont (d1 + 1) (d1 + 3) (d1 + 5))
                  (.jump (ts := ivSig w isTwo) 0 (shiftTupAbove 0 (d1 + 5) initArgs)))))))).wfCheck
        (G1 ++ GOuter) (ivSig w isTwo :: DOuter) = true := by
    intro G1 d1 idxVar hd1 hext1 hidx
    simp only [t_step_simp, eq_self, true_and, and_true]
    have hlo2 : (i64 :: i64 :: G1).reverse[d1 + 1]? = some i64 := by simp [List.reverse_cons, hd1]
    have hhi4 : (i64 :: i64 :: i64 :: i64 :: G1).reverse[d1 + 3]? = some i64 := by
      simp [List.reverse_cons, hd1]
    exact ⟨hidx,
      checkArg_tArgShift_len (GLocal := i64 :: G1) addr.base (d1 + 1) (by simp [hd1]) haddr.1,
      checkArg_lvl (d := d1 + 2) (by simp [hd1])
        (rev_getElem?_cons (rev_getElem?_cons (hext1 rem64Lvl i64 hrem))),
      by simpa [show d1 + 3 - 1 - (d1 + 1) = d1 + 2 - (d1 + 1) by omega] using
           checkArg_lvl (GLocal := i64 :: i64 :: i64 :: G1) (GRest := GOuter) (d := d1 + 3)
             (by simp [hd1]) (rev_getElem?_cons hlo2),
      checkArg_lvl (d := d1 + 4) (by simp [hd1]) (rev_getElem?_cons (rev_getElem?_cons hlo2)),
      hcont (Ty.bool :: i64 :: i64 :: i64 :: i64 :: G1) (d1 + 1) (d1 + 3) (d1 + 5) (by simp [hd1])
        (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons hlo2)))
        (rev_getElem?_cons hhi4)
        (fun lvl t h => rev_getElem?_append_left (GPre := [Ty.bool, i64, i64, i64, i64])
          (hext1 lvl t h)),
      checkArgs_shiftTupAbove_len (GLocal := Ty.bool :: i64 :: i64 :: i64 :: i64 :: G1)
        initArgs (d1 + 5) (by simp [hd1]) hinit⟩
  cases hoff : addr.off? with
  | none =>
    exact hwith GLocal d _ hd (fun _ _ h => h)
      (checkArg_lvl hd (by simpa [Bool.and_eq_true] using hinitLvl))
  | some off =>
    have hoffWf : checkArg GOuter i64 off = true := by have h := haddr.2.1; rw [hoff] at h; exact h
    rw [StepSimp.wfCheck_let_op2]
    exact ⟨checkArg_lvl hd (by simpa [Bool.and_eq_true] using hinitLvl),
      checkArg_tArgShift_len off d hd hoffWf,
      hwith (i64 :: GLocal) (d + 1) (.var 0) (by simp [hd])
        (fun _ _ h => rev_getElem?_cons h) (by simp [t_step_simp])⟩

public theorem lookupGuardInterval_mem {addr : AddrSpec} {sh : Nat}
    {seen : List ((AddrSpec × Nat) × (Nat × Nat))} {lo hi : Nat}
    (h : lookupGuardInterval addr sh seen = some (lo, hi)) :
    ((addr, sh), (lo, hi)) ∈ seen := by
  induction seen with
  | nil => cases h
  | cons e rest ih =>
    rcases e with ⟨k, v⟩
    dsimp only [lookupGuardInterval] at h
    by_cases hk : (k == (addr, sh)) = true
    · rw [ite_eq_left hk] at h; cases h
      obtain rfl := beq_iff_eq.mp hk; exact List.mem_cons_self ..
    · rw [ite_eq_right hk] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem wfCheck_emitGuardIntervalCached {rs : List Ty} {GLocal GOuter : List Ty}
    {DOuter : List (List Ty)} {w : Nat} {isTwo : Bool}
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {rem64Lvl init64Lvl0 init64Lvl1 : Nat}
    {addr : AddrSpec} {sh d : Nat} {seen : List ((AddrSpec × Nat) × (Nat × Nat))}
    {cont : Nat → Nat → Nat → List ((AddrSpec × Nat) × (Nat × Nat)) → TFlat rs}
    (hd : GLocal.length = d) (hinit : checkArgs GOuter initArgs = true)
    (hrem : GLocal.reverse[rem64Lvl]? = some i64)
    (hi0 : GLocal.reverse[init64Lvl0]? = some i64)
    (hi1 : isTwo = true → GLocal.reverse[init64Lvl1]? = some i64)
    (hseen : ∀ e ∈ seen, GLocal.reverse[e.2.1]? = some i64 ∧ GLocal.reverse[e.2.2]? = some i64)
    (haddr : addr.Wf GOuter (numIVs isTwo))
    (hcont : ∀ (G' : List Ty) (loLvl hiLvl d' : Nat)
      (seen' : List ((AddrSpec × Nat) × (Nat × Nat))),
      G'.length = d' → G'.reverse[loLvl]? = some i64 → G'.reverse[hiLvl]? = some i64 →
      (∀ e ∈ seen', G'.reverse[e.2.1]? = some i64 ∧ G'.reverse[e.2.2]? = some i64) →
      (∀ (lvl : Nat) (t : Ty), GLocal.reverse[lvl]? = some t → G'.reverse[lvl]? = some t) →
      (cont loLvl hiLvl d' seen').wfCheck (G' ++ GOuter) (ivSig w isTwo :: DOuter) = true) :
    (emitGuardIntervalCached w isTwo initArgs rem64Lvl init64Lvl0 init64Lvl1
      addr sh d seen cont).wfCheck (GLocal ++ GOuter) (ivSig w isTwo :: DOuter) = true := by
  dsimp only [emitGuardIntervalCached]
  cases hlu : lookupGuardInterval addr sh seen with
  | some p =>
    rcases p with ⟨lo, hi⟩
    have ⟨hlo, hhi⟩ := hseen _ (lookupGuardInterval_mem hlu)
    exact hcont GLocal lo hi d seen hd hlo hhi hseen (fun _ _ h => h)
  | none =>
    refine wfCheck_emitGuardInterval hd hinit hrem hi0 hi1 haddr fun G' lo hi d' hd' hlo hhi hext =>
      hcont G' lo hi d' (((addr, sh), (lo, hi)) :: seen) hd' hlo hhi ?_ hext
    intro e he; rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hlo, hhi⟩
    · have ⟨a, b⟩ := hseen e he; exact ⟨hext _ _ a, hext _ _ b⟩

public theorem allIdxPairs_mem {α : Type} {xs : List α} {p : α × α}
    (h : p ∈ allIdxPairs xs) : p.1 ∈ xs ∧ p.2 ∈ xs := by
  induction xs with
  | nil => cases h
  | cons _ _ ih =>
    dsimp only [allIdxPairs] at h
    rcases List.mem_append.mp h with hm | h
    · rcases List.mem_map.mp hm with ⟨y, hy, rfl⟩
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hy⟩
    · have ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

private theorem wfCheck_mkCopyBoundsMulti {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} (w : Nat) (isTwo : Bool)
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {onPass : Nat → TFlat rs}
    (rem64Lvl init64Lvl0 init64Lvl1 : Nat)
    (hinit : checkArgs GOuter initArgs = true)
    (hpass : ∀ (G' : List Ty) (d' : Nat), G'.length = d' →
      (onPass d').wfCheck (G' ++ GOuter) (ivSig w isTwo :: DOuter) = true) :
    ∀ (streams : List CopyStream) (GLocal : List Ty) (d : Nat)
      (seen : List ((AddrSpec × Nat) × (Nat × Nat)))
      (srcIvs dstIvs : List (Nat × Nat)),
      GLocal.length = d →
      GLocal.reverse[rem64Lvl]? = some i64 →
      GLocal.reverse[init64Lvl0]? = some i64 →
      (isTwo = true → GLocal.reverse[init64Lvl1]? = some i64) →
      (∀ e ∈ seen, GLocal.reverse[e.2.1]? = some i64 ∧ GLocal.reverse[e.2.2]? = some i64) →
      (∀ iv ∈ srcIvs, GLocal.reverse[iv.1]? = some i64 ∧ GLocal.reverse[iv.2]? = some i64) →
      (∀ iv ∈ dstIvs, GLocal.reverse[iv.1]? = some i64 ∧ GLocal.reverse[iv.2]? = some i64) →
      (∀ st ∈ streams, st.Wf GOuter (numIVs isTwo)) →
      (mkCopyBoundsMulti (rs := rs) w isTwo initArgs onPass rem64Lvl init64Lvl0 init64Lvl1
        streams d seen srcIvs dstIvs).wfCheck
        (GLocal ++ GOuter) (ivSig w isTwo :: DOuter) = true
  | [], GLocal, d, _, srcIvs, dstIvs, hd, _, _, _, _, hsrc, hdst, _ => by
    dsimp only [mkCopyBoundsMulti]
    refine wfCheck_mkPairChecksTup w isTwo hinit hpass _ GLocal d hd fun p hp => ?_
    rcases List.mem_append.mp (dedupIntervalPairs_mem hp) with hsd | hdd
    · rw [List.mem_flatMap] at hsd; rcases hsd with ⟨s, hs, hdm⟩
      rcases List.mem_map.mp hdm with ⟨dst, hd', rfl⟩
      exact ⟨(hsrc s hs).1, (hsrc s hs).2, (hdst dst hd').1, (hdst dst hd').2⟩
    · have ⟨hp1, hp2⟩ := allIdxPairs_mem hdd
      exact ⟨(hdst p.1 hp1).1, (hdst p.1 hp1).2, (hdst p.2 hp2).1, (hdst p.2 hp2).2⟩
  | st :: rest, GLocal, d, seen, srcIvs, dstIvs, hd, hrem, hi0, hi1, hseen, hsrc, hdst, hsts => by
    dsimp only [mkCopyBoundsMulti]
    have hst := hsts st (List.mem_cons_self ..)
    have hrest := fun s hs => hsts s (List.mem_cons_of_mem _ hs)
    refine wfCheck_emitGuardIntervalCached hd hinit hrem hi0 hi1 hseen hst.1
      fun G1 sLo sHi d1 seen1 hd1 hsLo hsHi hseen1 hext1 => ?_
    refine wfCheck_emitGuardIntervalCached hd1 hinit (hext1 _ _ hrem) (hext1 _ _ hi0)
      (fun ht => hext1 _ _ (hi1 ht)) hseen1 hst.2
      fun G2 dLo dHi d2 seen2 hd2 hdLo hdHi hseen2 hext2 => ?_
    refine wfCheck_mkCopyBoundsMulti w isTwo rem64Lvl init64Lvl0 init64Lvl1 hinit hpass
      rest G2 d2 seen2 ((sLo, sHi) :: srcIvs) ((dLo, dHi) :: dstIvs) hd2
      (hext2 _ _ (hext1 _ _ hrem)) (hext2 _ _ (hext1 _ _ hi0))
      (fun ht => hext2 _ _ (hext1 _ _ (hi1 ht))) hseen2 ?_ ?_ hrest
    · intro iv hiv; rcases List.mem_cons.mp hiv with rfl | hiv
      · exact ⟨hext2 _ _ hsLo, hext2 _ _ hsHi⟩
      · have ⟨a, b⟩ := hsrc iv hiv; exact ⟨hext2 _ _ (hext1 _ _ a), hext2 _ _ (hext1 _ _ b)⟩
    · intro iv hiv; rcases List.mem_cons.mp hiv with rfl | hiv
      · exact ⟨hdLo, hdHi⟩
      · have ⟨a, b⟩ := hdst iv hiv; exact ⟨hext2 _ _ (hext1 _ _ a), hext2 _ _ (hext1 _ _ b)⟩

private theorem wfCheck_mkCopyBounds {rs : List Ty} {GLocal GOuter : List Ty}
    {DOuter : List (List Ty)} (w : Nat) (isTwo : Bool)
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {onPass : Nat → TFlat rs}
    (rem64Lvl init64Lvl0 init64Lvl1 : Nat) (streams : List CopyStream) (d : Nat)
    (hd : GLocal.length = d) (hinit : checkArgs GOuter initArgs = true)
    (hrem : GLocal.reverse[rem64Lvl]? = some i64)
    (hi0 : GLocal.reverse[init64Lvl0]? = some i64)
    (hi1 : isTwo = true → GLocal.reverse[init64Lvl1]? = some i64)
    (hsts : ∀ st ∈ streams, st.Wf GOuter (numIVs isTwo))
    (hpass : ∀ (G' : List Ty) (d' : Nat), G'.length = d' →
      (onPass d').wfCheck (G' ++ GOuter) (ivSig w isTwo :: DOuter) = true) :
    (mkCopyBounds (rs := rs) w isTwo initArgs onPass rem64Lvl init64Lvl0 init64Lvl1
      streams d).wfCheck (GLocal ++ GOuter) (ivSig w isTwo :: DOuter) = true := by
  dsimp only [mkCopyBounds]
  cases streams with
  | cons st rest =>
    cases rest with
    | nil =>
      have hst := hsts st (List.mem_cons_self ..)
      refine wfCheck_emitGuardInterval hd hinit hrem hi0 hi1 hst.1
        fun _ sLo sHi _ hd1 hsLo hsHi hext1 => wfCheck_emitGuardInterval hd1 hinit (hext1 _ _ hrem)
          (hext1 _ _ hi0) (fun ht => hext1 _ _ (hi1 ht)) hst.2 fun _ dLo _ _ hd2 hdLo _ hext2 =>
            wfCheck_mkForwardCheckTup w isTwo hd2 hinit (hext2 _ _ hsLo) (hext2 _ _ hsHi) hdLo hpass
    | cons _ _ =>
      exact wfCheck_mkCopyBoundsMulti w isTwo rem64Lvl init64Lvl0 init64Lvl1 hinit hpass
        _ GLocal d [] [] [] hd hrem hi0 hi1 (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) hsts
  | nil =>
    exact wfCheck_mkCopyBoundsMulti w isTwo rem64Lvl init64Lvl0 init64Lvl1 hinit hpass
      _ GLocal d [] [] [] hd hrem hi0 hi1 (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) hsts

private theorem wfCheck_mkCopyWideWrapper {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} (cfg : CopyWidenConfig) {w : Nat} (hw : w = 32 ∨ w = 64)
    (isTwo isLt : Bool) (ivIdx : Nat) {initArgs : Tup (Arg K) (ivSig w isTwo)}
    {bound : Arg K (.bits w)} {streams : List CopyStream} {poison? : Option (BitVec 32)}
    (hinit : checkArgs GOuter initArgs = true)
    (hbnd : checkArg GOuter (.bits w) bound = true)
    (hsts : ∀ st ∈ streams, st.Wf GOuter (numIVs isTwo)) :
    (mkCopyWideWrapper (rs := rs) cfg w isTwo isLt ivIdx initArgs bound streams poison?).wfCheck
      GOuter (ivSig w isTwo :: DOuter) = true := by
  dsimp only [mkCopyWideWrapper]
  have hpass : ∀ (G' : List Ty) (d' : Nat), G'.length = d' →
      (mkWideEntryLeaf (rs := rs) cfg w isTwo ivIdx initArgs bound streams poison? d').wfCheck
        (G' ++ GOuter) (ivSig w isTwo :: DOuter) = true :=
    fun _ d' hd' => wfCheck_mkWideEntryLeaf cfg hw isTwo ivIdx d' hd' hinit hbnd hsts
  simp only [t_step_simp, and_assoc, eq_self, true_and, and_true]
  refine ⟨checkArg_getIVArg w isTwo hinit ivIdx, hbnd,
    checkArg_tArgShift_len (GLocal := [Ty.bool]) bound 1 rfl hbnd,
    checkArg_tArgShift_len (GLocal := [Ty.bool]) (getIVArg w isTwo initArgs ivIdx) 1 rfl
      (checkArg_getIVArg w isTwo hinit ivIdx),
    ?_,
    checkArgs_shiftTupAbove_len (GLocal := [Ty.bool, .bits w, Ty.bool]) initArgs 3 rfl hinit,
    checkArgs_shiftTupAbove_len (GLocal := [Ty.bool]) initArgs 1 rfl hinit⟩
  by_cases hw32 : w = 32
  · subst hw32; rw [dite_eq_left rfl]; simp only [t_step_simp, eq_self, true_and]
    refine ⟨checkArg_tArgShift_len (GLocal := [i64, Ty.bool, i32, Ty.bool]) _ 4 rfl
        (checkArg_getIVArg 32 isTwo hinit 0), ?_⟩
    cases isTwo with
    | true =>
      simp only [↓reduceIte, t_step_simp, eq_self, true_and, and_true]
      exact ⟨checkArg_tArgShift_len (GLocal := [i64, i64, Ty.bool, i32, Ty.bool]) _ 5 rfl
          (checkArg_getIVArg 32 true hinit 1),
        by
          by_cases hiv0 : (ivIdx == 0) = true
          · rw [ite_eq_left hiv0]; exact PassFlatKit.checkArg_var_of_listGet? rfl
          · rw [ite_eq_right hiv0]; exact PassFlatKit.checkArg_var_of_listGet? rfl,
        wfCheck_mkCopyBounds (GLocal := [Ty.bool, i64, i64, i64, i64, Ty.bool, i32, Ty.bool])
          32 true 3 4 5 streams 8 rfl hinit rfl rfl (fun _ => rfl) hsts hpass,
        checkArgs_shiftTupAbove_len
          (GLocal := [Ty.bool, i64, i64, i64, i64, Ty.bool, i32, Ty.bool]) initArgs 8 rfl hinit⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact wfCheck_mkCopyBounds (GLocal := [i64, i64, Ty.bool, i32, Ty.bool])
        32 false 3 4 4 streams 5 rfl hinit rfl rfl (fun h => by cases h) hsts hpass
  · rw [dite_eq_right hw32]
    by_cases hw64 : w = 64
    · subst hw64; rw [dite_eq_left rfl]; simp only [t_step_simp, eq_self, true_and, and_true]
      refine ⟨⟨checkArg_tArgShift_len (GLocal := [Ty.bool, Ty.bool, i64, Ty.bool]) _ 4 rfl
          (checkArg_getIVArg 64 isTwo hinit 0), ?_⟩,
        checkArgs_shiftTupAbove_len (GLocal := [Ty.bool, Ty.bool, i64, Ty.bool]) initArgs 4 rfl
          hinit⟩
      cases isTwo with
      | true =>
        simp only [↓reduceIte, t_step_simp, eq_self]
        exact ⟨checkArg_tArgShift_len (GLocal := [i64, Ty.bool, Ty.bool, i64, Ty.bool]) _ 5 rfl
            (checkArg_getIVArg 64 true hinit 1),
          wfCheck_mkCopyBounds (GLocal := [i64, i64, Ty.bool, Ty.bool, i64, Ty.bool])
            64 true 1 4 5 streams 6 rfl hinit rfl rfl (fun _ => rfl) hsts hpass⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact wfCheck_mkCopyBounds (GLocal := [i64, Ty.bool, Ty.bool, i64, Ty.bool])
          64 false 1 4 4 streams 5 rfl hinit rfl rfl (fun h => by cases h) hsts hpass
    · exact hw.elim (fun h => absurd h hw32) (fun h => absurd h hw64)

private theorem wfCheck_widenCopySingle {cfg : CopyWidenConfig} {rs : List Ty}
    {G : List Ty} {D : List (List Ty)} {ts0 : List Ty} {body k g : TFlat rs}
    {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv}
    (hBenv : BaseOffEnvWf G benv)
    (hwfB : body.wfCheck (pushTypes ts0 G) (ts0 :: D) = true)
    (hwfK : k.wfCheck G (ts0 :: D) = true)
    (h : widenCopySingle cfg ts0 body k cenv benv = some g) :
    g.wfCheck G D = true := by
  obtain ⟨is32, isTwo, hts, initArgs, bnd, streams, poison?, hk, hm, hCase⟩ :=
    widenCopySingle_eq_some h
  subst hts; subst hk
  have hwEq : ivW is32 = 32 ∨ ivW is32 = 64 := by cases is32 <;> simp [ivW]
  simp only [t_step_simp] at hwfK
  have hmWf := matchCopyBody_wf (GOuter := G) (D := ivSig (ivW is32) isTwo :: D)
    symEnvWf_empty (by simpa using hwfB) hm
  rcases hCase with ⟨rfl, st, rfl, rfl, hSmall⟩ | ⟨_, _, rfl⟩
  · have hSt := hmWf.2.1 st (List.mem_cons_self ..)
    exact wfCheck_trySmallDisjointCopy hBenv (by simpa [pushTypes, ivSig] using hwfB)
      hSt.1.1 hSt.2.1 hSmall
  · simp only [t_step_simp, and_true]
    exact ⟨hwfB, wfCheck_mkCopyWideWrapper cfg hwEq isTwo bnd.isLt bnd.ivIdx hwfK.2 hmWf.1.2
      hmWf.2.1⟩

public theorem copyWidenTFAux_group_single (cfg : CopyWidenConfig) (cenv : ZeroPeel.ConstEnv)
    (benv : BaseOffEnv) {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs) :
    copyWidenTFAux cfg cenv benv (.group (sig := [ts0]) (.cons body .nil) k) =
      let b' := copyWidenTFAux cfg (cenv ++ (ts0.map fun _ => none).toArray)
        (benv ++ (ts0.map fun _ => none).toArray) body
      let k' := copyWidenTFAux cfg cenv benv k
      match widenCopySingle cfg ts0 b' k' cenv benv with
      | some g => g
      | none =>
        match widenFillVec16Single cfg ts0 b' k' with
        | some g => g
        | none =>
          match tryNormSmallFillSingle cenv benv ts0 b' k' with
          | some g => g
          | none =>
            match ZeroPeel.trySmallConstFillSingle 8 cenv ts0 b' k' with
            | some g => g
            | none => .group (sig := [ts0]) (.cons b' .nil) k' := rfl

/-! ## Section 4: Whole-Pass `wfCheck` & Call-Closure (`Func.copyWidenWith_wf` / `callsOk`) -/

section CallsOk
open PassFlatKit (callsOkTF callsOkBs)

private theorem callsOkTF_of_noCallsBool {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} :
    ∀ (tf : TFlat rs), noCallsBool tf = true → callsOkTF allowed exits tf
  | .let_ _ k, h | .roAddr _ k, h | .fnAddr _ k, h | .load _ _ k, h | .store _ _ k, h =>
    callsOkTF_of_noCallsBool k h
  | .jnz _ t e, h => by
    dsimp only [noCallsBool] at h; rw [Bool.and_eq_true] at h
    exact ⟨callsOkTF_of_noCallsBool t h.1, callsOkTF_of_noCallsBool e h.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .call .., h | .callTable .., h | .callInd .., h | .stackalloc .., h | .exit .., h => by
    cases h
  | .group bs k, h => by
    dsimp only [noCallsBool] at h; rw [Bool.and_eq_true] at h
    exact ⟨callsOkBs_of_noCallsBoolB bs h.1, callsOkTF_of_noCallsBool k h.2⟩
where
  callsOkBs_of_noCallsBoolB {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
      ∀ {sig : List (List Ty)} (bs : TBlocks rs sig),
        noCallsBoolB bs = true → callsOkBs allowed exits bs
    | _, .nil, _ => trivial
    | _, .cons b bs, h => by
      dsimp only [noCallsBoolB] at h; rw [Bool.and_eq_true] at h
      exact ⟨callsOkTF_of_noCallsBool b h.1, callsOkBs_of_noCallsBoolB bs h.2⟩

private theorem noCallsBool_mkCopyWideBody {rs : List Ty} (cfg : CopyWidenConfig) (w : Nat)
    (isTwo : Bool) (ivIdx outerShift : Nat) (streams : List CopyStream)
    (poison? : Option (BitVec 32)) :
    noCallsBool (mkCopyWideBody (rs := rs) cfg w isTwo ivIdx outerShift streams poison?) = true :=
      by
  have hStep : ∀ b d s, noCallsBool (mkStepJump (rs := rs) w b d s) = true := by
    intro b _ _; cases b <;> rfl
  have hTail : ∀ b d, noCallsBool (mkTailJump (rs := rs) w b d) = true := by
    intro b _; cases b <;> rfl
  have hAddr : ∀ b addr sh d (cont : Nat → Nat → TFlat rs),
      (∀ p d', noCallsBool (cont p d') = true) →
      noCallsBool (emitBodyAddr w b outerShift addr sh d cont) = true := by
    intro _ addr _ _ _ hc; dsimp only [emitBodyAddr]; cases addr.off? <;> exact hc _ _
  have hSingle : ∀ b useVec st d,
      noCallsBool (emitWideCopySingle32B (rs := rs) w b useVec outerShift st poison? d) = true := by
    intro b useVec st d; dsimp only [emitWideCopySingle32B]
    refine hAddr b _ _ _ _ fun _ _ => hAddr b _ _ _ _ fun _ _ => ?_
    split <;> (dsimp only [emitCopyPairAt, emitCopyQuad64, emitPoison32B, noCallsBool]
               cases poison? <;> exact hStep b _ _)
  have hMulti2 : ∀ b sts d,
      noCallsBool (emitWideCopyStreams (rs := rs) w b true outerShift sts d) = true := by
    intro b sts; induction sts with
    | nil => intro d; exact hStep b d 2
    | cons _ rest ih =>
      intro d; dsimp only [emitWideCopyStreams]
      refine hAddr b _ _ _ _ fun _ _ => hAddr b _ _ _ _ fun _ _ => ?_
      split
      · exact ih _
      · split <;> exact ih _
  have hMulti4 : ∀ b sts d,
      noCallsBool (emitWideCopyStreams4 (rs := rs) w b outerShift sts d) = true := by
    intro b sts; induction sts with
    | nil => intro d; exact hStep b d 4
    | cons _ rest ih =>
      intro d; dsimp only [emitWideCopyStreams4]
      refine hAddr b _ _ _ _ fun _ _ => hAddr b _ _ _ _ fun _ _ => ?_
      split <;> exact ih _
  have hWrap : ∀ (f : Nat → TFlat rs), (∀ d, noCallsBool (f d) = true) →
      noCallsBool (wrapWideBodyZext w isTwo f) = true := by
    intro f hf; dsimp only [wrapWideBodyZext]; split
    · split <;> (dsimp only [noCallsBool]; exact hf _)
    · exact hf 1
  dsimp only [mkCopyWideBody, noCallsBool]
  rw [hTail isTwo 1, Bool.and_true]
  refine hWrap _ fun d => ?_
  cases streams with
  | nil =>
    cases cfg.useVec16
    · exact hMulti4 isTwo [] d
    · exact hMulti2 isTwo [] d
  | cons st rest =>
    cases rest with
    | nil => exact hSingle isTwo _ st d
    | cons _ _ =>
      cases cfg.useVec16
      · exact hMulti4 isTwo _ d
      · exact hMulti2 isTwo _ d

private theorem noCallsBool_mkCopyWideWrapper {rs : List Ty} (cfg : CopyWidenConfig) (w : Nat)
    (isTwo isLt : Bool) (ivIdx : Nat) (initArgs : Tup (Arg K) (ivSig w isTwo))
    (bound : Arg K (.bits w)) (streams : List CopyStream) (poison? : Option (BitVec 32)) :
    noCallsBool
      (mkCopyWideWrapper (rs := rs) cfg w isTwo isLt ivIdx initArgs bound streams poison?) =
      true := by
  let leaf := mkWideEntryLeaf (rs := rs) cfg w isTwo ivIdx initArgs bound streams poison?
  have hLeaf : ∀ d, noCallsBool (leaf d) = true := fun d => by
    dsimp only [leaf, mkWideEntryLeaf, noCallsBool, noCallsBoolB]
    simp [noCallsBool_mkCopyWideBody]
  have hPairs : ∀ pairs d,
      noCallsBool (mkPairChecksTup (rs := rs) w isTwo initArgs leaf pairs d) = true := by
    intro pairs; induction pairs with
    | nil => intro d; exact hLeaf d
    | cons _ rest ih => intro d; dsimp only [mkPairChecksTup, noCallsBool]; simp [ih (d + 3)]
  have hGuard : ∀ r i0 i1 addr sh d (cont : Nat → Nat → Nat → TFlat rs),
      (∀ a b c, noCallsBool (cont a b c) = true) →
      noCallsBool (emitGuardInterval w isTwo initArgs r i0 i1 addr sh d cont) = true := by
    intro _ _ _ addr _ _ _ hc
    dsimp only [emitGuardInterval]; cases addr.off? <;> (dsimp only [noCallsBool]; simp [hc])
  have hCached : ∀ r i0 i1 addr sh d seen
      (cont : Nat → Nat → Nat → List ((AddrSpec × Nat) × (Nat × Nat)) → TFlat rs),
      (∀ a b c s, noCallsBool (cont a b c s) = true) →
      noCallsBool (emitGuardIntervalCached w isTwo initArgs r i0 i1 addr sh d seen cont) = true :=
        by
    intro r i0 i1 addr sh d seen cont hc
    dsimp only [emitGuardIntervalCached]
    cases lookupGuardInterval addr sh seen with
    | some p => exact hc p.1 p.2 d seen
    | none => exact hGuard r i0 i1 addr sh d _ fun a b c => hc a b c _
  have hMulti : ∀ r i0 i1 sts d seen srcIvs dstIvs,
      noCallsBool (mkCopyBoundsMulti (rs := rs) w isTwo initArgs leaf
        r i0 i1 sts d seen srcIvs dstIvs) = true := by
    intro r i0 i1 sts; induction sts with
    | nil => intro d _ _ _; exact hPairs _ d
    | cons _ rest ih =>
      intro d seen srcIvs dstIvs; dsimp only [mkCopyBoundsMulti]
      exact hCached r i0 i1 _ _ d seen _ fun sLo sHi d1 seen1 =>
        hCached r i0 i1 _ _ d1 seen1 _ fun dLo dHi d2 seen2 =>
          ih d2 seen2 ((sLo, sHi) :: srcIvs) ((dLo, dHi) :: dstIvs)
  have hBounds : ∀ r i0 i1 d,
      noCallsBool (mkCopyBounds (rs := rs) w isTwo initArgs leaf r i0 i1 streams d) = true := by
    intro r i0 i1 d; dsimp only [mkCopyBounds]
    cases streams with
    | nil => exact hMulti r i0 i1 [] d [] [] []
    | cons st rest =>
      cases rest with
      | nil =>
        refine hGuard r i0 i1 st.src st.shift d _ fun _ _ d1 =>
          hGuard r i0 i1 st.dst st.shift d1 _ fun _ _ d2 => ?_
        dsimp only [mkForwardCheckTup, noCallsBool]; simp [hLeaf (d2 + 4)]
      | cons _ _ => exact hMulti r i0 i1 _ d [] [] []
  dsimp only [mkCopyWideWrapper, noCallsBool]
  simp only [Bool.and_true]
  by_cases hw32 : w = 32
  · subst hw32; rw [dite_eq_left rfl]
    by_cases h2 : isTwo = true
    · rw [ite_eq_left h2]; dsimp only [noCallsBool]; rw [Bool.and_true]; exact hBounds 3 4 5 8
    · rw [ite_eq_right h2]; exact hBounds 3 4 4 5
  · rw [dite_eq_right hw32]
    by_cases hw64 : w = 64
    · subst hw64; rw [dite_eq_left rfl]; dsimp only [noCallsBool]; rw [Bool.and_true]
      by_cases h2 : isTwo = true
      · rw [ite_eq_left h2]; exact hBounds 1 4 5 6
      · rw [ite_eq_right h2]; exact hBounds 1 4 4 5
    · rw [dite_eq_right hw64]; rfl

private theorem callsOkTF_widenCopySingle {allowed : List SigEntry} {exits : List Sym}
    {cfg : CopyWidenConfig} {rs : List Ty} {ts0 : List Ty} {body k g : TFlat rs}
    {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv}
    (hb : callsOkTF allowed exits body)
    (h : widenCopySingle cfg ts0 body k cenv benv = some g) :
    callsOkTF allowed exits g := by
  obtain ⟨is32, isTwo, hts, initArgs, bnd, streams, poison?, hk, _, hCase⟩ :=
    widenCopySingle_eq_some h
  subst hts; subst hk
  rcases hCase with ⟨_, _, rfl, rfl, hSmall⟩ | ⟨_, _, rfl⟩
  · exact callsOk_trySmallDisjointCopy hb hSmall
  · exact ⟨⟨hb, trivial⟩, callsOkTF_of_noCallsBool _
      (noCallsBool_mkCopyWideWrapper cfg (ivW is32) isTwo bnd.isLt bnd.ivIdx initArgs bnd.bnd
        streams poison?)⟩

private theorem callsOk_letBindTup {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    ∀ {ts : List Ty} (args : Tup (Arg K) ts) (d : Nat) {body : TFlat rs},
      callsOkTF allowed exits body → callsOkTF allowed exits (letBindTup args d body)
  | [], (), _, _, h => h
  | _ :: _, (_, rest), d, _, h => callsOk_letBindTup rest (d + 1) h

private theorem callsOk_mkV4i32StoreChainGo {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (vfill0 ptr0 : Nat) :
    ∀ (m r : Nat) {tail : TFlat rs}, callsOkTF allowed exits tail →
      callsOkTF allowed exits (mkV4i32StoreChainGo vfill0 ptr0 m r tail)
  | _, 0, _, h => h
  | m, r + 1, _, h => callsOk_mkV4i32StoreChainGo vfill0 ptr0 (m + 1) r h

private theorem callsOk_buildFillVec16Prefix {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (sp : FillVec16Spec) (extraDepth : Nat) :
    ∀ (cut : Nat) (t : TFlat rs), callsOkTF allowed exits (buildFillVec16Prefix sp extraDepth cut t)
  | cut, .let_ (ts := ts) _ k => callsOk_buildFillVec16Prefix sp extraDepth (cut + ts.length) k
  | _, .roAddr .. | _, .fnAddr .. | _, .load .. | _, .store .. | _, .call .. | _, .callTable ..
  | _, .callInd ..
  | _, .stackalloc .. | _, .jnz .. | _, .jump .. | _, .ret .. | _, .exit ..
  | _, .hlt | _, .group .. => by
    dsimp only [buildFillVec16Prefix, mkV4i32StoreChain]
    cases sp.halfN with
    | zero => trivial
    | succ r => exact callsOk_mkV4i32StoreChainGo _ _ 1 r trivial

private theorem callsOk_buildFillVec16Body {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {w : Nat} {sp : FillVec16Spec} (extraDepth : Nat) :
    ∀ (cut hdrDepth : Nat) (body : TFlat rs),
      matchFillVec16Header w hdrDepth body = some sp →
      callsOkTF allowed exits (buildFillVec16Body sp extraDepth cut body)
  | cut, hdrDepth, .let_ (ts := ts) _ k, hm => by
    dsimp only [matchFillVec16Header] at hm; split at hm
    · exact callsOk_buildFillVec16Body extraDepth (cut + ts.length) (hdrDepth + ts.length) k hm
    · cases hm
  | cut, _, .jnz _ t e, hm => by
    dsimp only [matchFillVec16Header] at hm; split at hm
    · next hcond =>
      exact ⟨callsOk_buildFillVec16Prefix sp extraDepth cut t,
        callsOk_shiftTFlat cut extraDepth e
          (callsOkTF_of_noCallsBool e (Bool.and_eq_true _ _ |>.mp hcond).2)⟩
    · cases hm
  | _, _, .roAddr .., hm | _, _, .fnAddr .., hm | _, _, .load .., hm | _, _, .store .., hm
  | _, _, .call .., hm | _, _, .callTable .., hm | _, _, .callInd .., hm | _, _, .stackalloc .., hm
  | _, _, .jump .., hm | _, _, .ret .., hm
  | _, _, .exit .., hm | _, _, .hlt, hm | _, _, .group .., hm => by cases hm

private theorem callsOk_buildFillVec16EntryPrefix {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (sp : FillVec16Spec) (initArg : Arg K (.bits sp.w)) (extraDepth : Nat)
    {vecBody : TFlat rs} (hv : callsOkTF allowed exits vecBody) :
    ∀ (t : TFlat rs),
      callsOkTF allowed exits (buildFillVec16EntryPrefix sp initArg vecBody extraDepth t)
  | .let_ _ k => callsOk_buildFillVec16EntryPrefix sp initArg extraDepth hv k
  | .roAddr .. | .fnAddr .. | .load .. | .store .. | .call .. | .callTable .. | .callInd ..
  | .stackalloc ..
  | .jnz .. | .jump .. | .ret .. | .exit .. | .hlt | .group .. => ⟨⟨hv, trivial⟩, trivial⟩

private theorem callsOk_buildFillVec16Entry {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {w : Nat} {sp : FillVec16Spec}
    (initArg : Arg K (.bits sp.w)) (extraDepth : Nat) {vecBody : TFlat rs}
    (hv : callsOkTF allowed exits vecBody) :
    ∀ (hdrDepth : Nat) (body : TFlat rs),
      matchFillVec16Header w hdrDepth body = some sp →
      callsOkTF allowed exits (buildFillVec16Entry sp initArg vecBody extraDepth body)
  | hdrDepth, .let_ (ts := ts) _ k, hm => by
    dsimp only [matchFillVec16Header] at hm; split at hm
    · exact callsOk_buildFillVec16Entry initArg extraDepth hv (hdrDepth + ts.length) k hm
    · cases hm
  | _, .jnz _ t e, hm => by
    dsimp only [matchFillVec16Header] at hm; split at hm
    · next hcond =>
      exact ⟨callsOk_buildFillVec16EntryPrefix sp initArg extraDepth hv t,
        callsOk_unshiftLabelsTFlat 0 e
          (callsOkTF_of_noCallsBool e (Bool.and_eq_true _ _ |>.mp hcond).2)⟩
    · cases hm
  | _, .roAddr .., hm | _, .fnAddr .., hm | _, .load .., hm | _, .store .., hm | _, .call .., hm
  | _, .callTable .., hm | _, .callInd .., hm | _, .stackalloc .., hm | _, .jump .., hm
  | _, .ret .., hm
  | _, .exit .., hm | _, .hlt, hm | _, .group .., hm => by cases hm

private theorem callsOkTF_widenFillVec16Single {allowed : List SigEntry} {exits : List Sym}
    {cfg : CopyWidenConfig} {rs : List Ty} {ts0 : List Ty} {body k g : TFlat rs}
    (h : widenFillVec16Single cfg ts0 body k = some g) :
    callsOkTF allowed exits g := by
  obtain ⟨sp, initArg, hts, hk, hm, rfl⟩ := widenFillVec16Single_eq_some h
  subst hts; subst hk
  have hv := callsOk_buildFillVec16Body (allowed := allowed) (exits := exits)
    (1 + sp.hdrDepth + sp.preDepth + 2) 1 0 body hm
  exact callsOk_letBindTup (ts := [.bits sp.w]) (initArg, ()) 0
    (callsOk_buildFillVec16Entry initArg (1 + sp.hdrDepth + sp.preDepth + 2) hv 0 body hm)

mutual
private theorem callsOkTF_copyWidenTFAux (cfg : CopyWidenConfig)
    {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    ∀ (cenv : ZeroPeel.ConstEnv) (benv : BaseOffEnv) (tf : TFlat rs),
      callsOkTF allowed exits tf →
      callsOkTF allowed exits (copyWidenTFAux cfg cenv benv tf)
  | _, _, .let_ _ k, h | _, _, .roAddr _ k, h | _, _, .fnAddr _ k, h
  | _, _, .load _ _ k, h | _, _, .store _ _ k, h | _, _, .callInd _ _ _ k, h =>
    callsOkTF_copyWidenTFAux cfg _ _ k h
  | _, _, .call _ _ _ k _, h => ⟨h.1, callsOkTF_copyWidenTFAux cfg _ _ k h.2⟩
  | _, _, .callTable _ _ _ _ k, h => ⟨h.1, callsOkTF_copyWidenTFAux cfg _ _ k h.2⟩
  | _, _, .stackalloc _ _ _ body k, h =>
    ⟨callsOkTF_copyWidenTFAux cfg _ _ body h.1, callsOkTF_copyWidenTFAux cfg _ _ k h.2⟩
  | cenv, benv, .jnz _ t e, h =>
    ⟨callsOkTF_copyWidenTFAux cfg cenv benv t h.1, callsOkTF_copyWidenTFAux cfg cenv benv e h.2⟩
  | _, _, .jump _ _, h | _, _, .ret _, h | _, _, .exit _ _, h | _, _, .hlt, h => h
  | cenv, benv, .group (sig := sig) bs k, h => by
    have hbs' := callsOkTF_copyWidenBsAux cfg cenv benv bs h.1
    have hk' := callsOkTF_copyWidenTFAux cfg cenv benv k h.2
    cases sig with
    | nil => exact ⟨hbs', hk'⟩
    | cons ts0 sig' =>
      cases sig' with
      | cons _ _ => exact ⟨hbs', hk'⟩
      | nil =>
        cases bs with
        | cons body rest =>
          cases rest with
          | nil =>
            dsimp only [copyWidenBsAux, callsOkBs] at hbs'
            rw [copyWidenTFAux_group_single]; dsimp only
            cases hw : widenCopySingle cfg ts0 _ _ cenv benv with
            | some _ => exact callsOkTF_widenCopySingle hbs'.1 hw
            | none =>
              cases hf : widenFillVec16Single cfg ts0 _ _ with
              | some _ => exact callsOkTF_widenFillVec16Single hf
              | none =>
                cases hn : tryNormSmallFillSingle cenv benv ts0 _ _ with
                | some _ => exact callsOk_tryNormSmallFillSingle hbs'.1 hn
                | none =>
                  cases hs : ZeroPeel.trySmallConstFillSingle 8 cenv ts0 _ _ with
                  | some _ => exact callsOk_trySmallConstFillSingle hbs'.1 hs
                  | none => exact ⟨⟨hbs'.1, trivial⟩, hk'⟩

private theorem callsOkTF_copyWidenBsAux (cfg : CopyWidenConfig)
    {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    ∀ (cenv : ZeroPeel.ConstEnv) (benv : BaseOffEnv) {sig : List (List Ty)} (bs : TBlocks rs sig),
      callsOkBs allowed exits bs →
      callsOkBs allowed exits (copyWidenBsAux cfg cenv benv bs)
  | _, _, _, .nil, _ => trivial
  | cenv, benv, _, .cons b bs, h =>
    ⟨callsOkTF_copyWidenTFAux cfg _ _ b h.1, callsOkTF_copyWidenBsAux cfg cenv benv bs h.2⟩
end

private theorem callsOkTF_copyWidenTF (cfg : CopyWidenConfig)
    {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} (tf : TFlat rs)
    (h : callsOkTF allowed exits tf) :
    callsOkTF allowed exits (copyWidenTF cfg tf) :=
  callsOkTF_copyWidenTFAux cfg #[] #[] tf h

end CallsOk

mutual
public theorem wfCheck_copyWidenTFAux (cfg : CopyWidenConfig) {rs : List Ty} :
    ∀ (cenv : ZeroPeel.ConstEnv) (benv : BaseOffEnv) (tf : TFlat rs)
      (G : List Ty) (D : List (List Ty)),
      BaseOffEnvWf G benv → tf.wfCheck G D = true →
      (copyWidenTFAux cfg cenv benv tf).wfCheck G D = true
  | cenv, benv, .let_ op k, G, D, hBenv, h => by
    dsimp only [copyWidenTFAux]; simp only [t_step_simp] at h ⊢
    exact ⟨h.1, wfCheck_copyWidenTFAux cfg _ _ k _ D (evalBaseOffOp_wf hBenv op h.1) h.2⟩
  | _, _, .load t _ k, _, D, hBenv, h => by
    dsimp only [copyWidenTFAux]; simp only [t_step_simp] at h ⊢
    exact ⟨h.1, wfCheck_copyWidenTFAux cfg _ _ k _ D
      (baseOffEnvWf_push hBenv t none fun _ _ h0 => by cases h0) h.2⟩
  | _, _, .roAddr _ k, _, D, hBenv, h => by
    dsimp only [copyWidenTFAux]; simp only [t_step_simp] at h ⊢
    exact wfCheck_copyWidenTFAux cfg _ _ k _ D
      (baseOffEnvWf_push hBenv i64 none fun _ _ h0 => by cases h0) h
  | _, _, .fnAddr _ k, _, D, hBenv, h => by
    dsimp only [copyWidenTFAux, TFlat.wfCheck] at h ⊢
    exact wfCheck_copyWidenTFAux cfg _ _ k _ D
      (baseOffEnvWf_push hBenv i64 none fun _ _ h0 => by cases h0) h
  | cenv, benv, .store _ _ k, G, D, hBenv, h => by
    dsimp only [copyWidenTFAux]; simp only [t_step_simp] at h ⊢
    exact ⟨h.1, h.2.1, wfCheck_copyWidenTFAux cfg cenv benv k G D hBenv h.2.2⟩
  | _, _, .call _ bs _ k _, _, D, hBenv, h => by
    dsimp only [copyWidenTFAux]; simp only [t_step_simp] at h ⊢
    exact ⟨h.1, wfCheck_copyWidenTFAux cfg _ _ k _ D (baseOffEnvWf_push_nones hBenv bs) h.2⟩
  | _, _, .callTable _ bs _ _ k, _, D, hBenv, h => by
    dsimp only [copyWidenTFAux]; simp only [t_step_simp] at h ⊢
    exact ⟨h.1, h.2.1, wfCheck_copyWidenTFAux cfg _ _ k _ D
      (baseOffEnvWf_push_nones hBenv bs) h.2.2⟩
  | _, _, .callInd _ bs _ k, _, D, hBenv, h => by
    dsimp only [copyWidenTFAux, TFlat.wfCheck] at h ⊢
    rw [Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, wfCheck_copyWidenTFAux cfg _ _ k _ D (baseOffEnvWf_push_nones hBenv bs) h.2⟩
  | _, _, .stackalloc _ _ ts body k, _, D, hBenv, h => by
    dsimp only [copyWidenTFAux]; simp only [t_step_simp] at h ⊢
    exact ⟨wfCheck_copyWidenTFAux cfg _ _ body _ [ts]
      (baseOffEnvWf_push hBenv i64 none fun _ _ h0 => by cases h0) h.1,
      wfCheck_copyWidenTFAux cfg _ _ k _ D (baseOffEnvWf_push_nones hBenv ts) h.2⟩
  | cenv, benv, .jnz _ t e, G, D, hBenv, h => by
    dsimp only [copyWidenTFAux]; simp only [t_step_simp] at h ⊢
    exact ⟨h.1, wfCheck_copyWidenTFAux cfg cenv benv t G D hBenv h.2.1,
      wfCheck_copyWidenTFAux cfg cenv benv e G D hBenv h.2.2⟩
  | _, _, .jump _ _, _, _, _, h | _, _, .ret _, _, _, _, h
  | _, _, .exit _ _, _, _, _, h | _, _, .hlt, _, _, _, h => h
  | cenv, benv, .group (sig := sig) bs k, G, D, hBenv, h => by
    simp only [t_step_simp] at h
    have hbs' := wfCheck_copyWidenBsAux cfg cenv benv bs G (pushTypes sig D) hBenv h.1
    have hk' := wfCheck_copyWidenTFAux cfg cenv benv k G (pushTypes sig D) hBenv h.2
    cases sig with
    | nil => dsimp only [copyWidenTFAux]; simp only [t_step_simp]; exact ⟨hbs', hk'⟩
    | cons ts0 sig' =>
      cases sig' with
      | cons _ _ => dsimp only [copyWidenTFAux]; simp only [t_step_simp]; exact ⟨hbs', hk'⟩
      | nil =>
        cases bs with
        | cons body rest =>
          cases rest with
          | nil =>
            dsimp only [copyWidenBsAux] at hbs'
            simp only [t_step_simp, and_true] at hbs'
            rw [copyWidenTFAux_group_single]; dsimp only
            let b' := copyWidenTFAux cfg (cenv ++ (ts0.map fun _ => none).toArray)
              (benv ++ (ts0.map fun _ => none).toArray) body
            let k' := copyWidenTFAux cfg cenv benv k
            have hGrp : TFlat.wfCheck G D (.group (@TBlocks.cons rs ts0 [] b' .nil) k') = true := by
              simp only [t_step_simp, and_true]; exact ⟨hbs', hk'⟩
            cases hw : widenCopySingle cfg ts0 _ _ cenv benv with
            | some _ => exact wfCheck_widenCopySingle hBenv hbs' hk' hw
            | none =>
              cases hf : widenFillVec16Single cfg ts0 _ _ with
              | some _ => exact wfCheck_widenFillVec16Single hbs' hk' hf
              | none =>
                cases hn : tryNormSmallFillSingle cenv benv ts0 _ _ with
                | some _ => exact wfCheck_tryNormSmallFillSingle hBenv hGrp hn
                | none =>
                  cases hs : ZeroPeel.trySmallConstFillSingle 8 cenv ts0 _ _ with
                  | some _ => exact wfCheck_trySmallConstFillSingle hGrp hs
                  | none => exact hGrp

private theorem wfCheck_copyWidenBsAux (cfg : CopyWidenConfig) {rs : List Ty} :
    ∀ (cenv : ZeroPeel.ConstEnv) (benv : BaseOffEnv)
      {sig : List (List Ty)} (bs : TBlocks rs sig) (G : List Ty) (D : List (List Ty)),
      BaseOffEnvWf G benv → bs.wfCheck G D = true →
      (copyWidenBsAux cfg cenv benv bs).wfCheck G D = true
  | _, _, _, .nil, _, _, _, _ => rfl
  | cenv, benv, _, .cons (ts := ts) b bs, G, D, hBenv, h => by
    dsimp only [copyWidenBsAux]; simp only [t_step_simp] at h ⊢
    exact ⟨wfCheck_copyWidenTFAux cfg _ _ b _ D (baseOffEnvWf_push_nones hBenv ts) h.1,
      wfCheck_copyWidenBsAux cfg cenv benv bs G D hBenv h.2⟩
end

public theorem wfCheck_copyWidenTF (cfg : CopyWidenConfig) {rs : List Ty}
    (tf : TFlat rs) (G : List Ty) (D : List (List Ty)) (h : tf.wfCheck G D = true) :
    (copyWidenTF cfg tf).wfCheck G D = true :=
  wfCheck_copyWidenTFAux cfg #[] #[] tf G D baseOffEnvWf_empty h

end CopyWiden

/-- Syntactic well-scopedness preservation for `TFlat.copyWidenWith`. -/
public theorem TFlat.wfCheck_copyWidenWith (cfg : CopyWidenConfig := {}) {rs : List Ty}
    {tf : TFlat rs} {G : List Ty} {D : List (List Ty)}
    (h : tf.wfCheck G D = true) : (tf.copyWidenWith cfg).wfCheck G D = true := by
  dsimp only [TFlat.copyWidenWith]
  by_cases he : ZeroPeel.zpSize tf < cfg.maxFnSize
  · rw [ite_eq_left he]; exact CopyWiden.wfCheck_copyWidenTF cfg tf G D h
  · rw [ite_eq_right he]; exact h

/-- Relational PHOAS well-formedness preservation for `Func.copyWidenWith`. -/
public theorem Func.copyWidenWith_wf (cfg : CopyWidenConfig := {}) {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf) : (f.copyWidenWith cfg).Wf := by
  dsimp only [Func.copyWidenWith]
  by_cases he : ((reifyFunc f).wfCheck (pushTypes as []) [] &&
      decide (ZeroPeel.zpSize (reifyFunc f) < cfg.maxFnSize)) = true
  · rw [ite_eq_left he]; exact Func.wf_of_denote (CopyWiden.copyWidenTF cfg (reifyFunc f)) rfl
  · rw [ite_eq_right he]; exact hf

/-- Static call-closure preservation for `Func.copyWidenWith`. -/
public theorem Func.copyWidenWith_callsOk (cfg : CopyWidenConfig := {})
    {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((f.copyWidenWith cfg) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  dsimp only [Func.copyWidenWith]
  by_cases he : ((reifyFunc f).wfCheck (pushTypes as []) [] &&
      decide (ZeroPeel.zpSize (reifyFunc f) < cfg.maxFnSize)) = true
  · rw [ite_eq_left he]; dsimp only [denoteFunc]
    have hSyn := (PassFlatKit.callsOkTF_reify_iff (allowed := allowed) (exits := exits) hf).2 hc
    exact PassFlatKit.callsOkTF_denote _ (CopyWiden.callsOkTF_copyWidenTF cfg _ hSyn) _ _
  · rw [ite_eq_right he]; exact hc

end LeanQbe.T
