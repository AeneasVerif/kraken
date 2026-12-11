module

public import LeanQbe.T.CopyWiden
public import LeanQbe.T.CopyWidenLemmas0b
public import LeanQbe.T.Wf
import LeanQbe.T.FlatLemmas
import LeanQbe.T.TFlatShiftKitLemmas
import LeanQbe.T.ZeroPeelLemmas1
import LeanQbe.T.PassFlatKit
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas

/-!
# Soundness Helpers for `LeanQbe.T.CopyWiden` (Part 0: WF & `CallsOk`)

Proves:
1. Generic IV-tuple and de Bruijn level helpers + `widenCopySingle_eq_some`.
2. Syntactic well-scopedness preservation (`matchCopyBody_wf`, `wfCheck_mkCopyWideWrapper`,
   `wfCheck_widenCopySingle`, `wfCheck_copyWidenTF`, `TFlat.wfCheck_copyWidenWith`,
   `Func.copyWidenWith_wf`).
3. Static call-closure preservation (`callsOk_widenCopySingle`, `callsOk_copyWidenTF`,
   `Func.copyWidenWith_callsOk`).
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
  | false => rcases vs with ⟨v0, ⟨⟩⟩; simp [ivTupAdd]
  | true => rcases vs with ⟨v0, v1, ⟨⟩⟩; simp [ivTupAdd]

public theorem ivTupAdd_add (w : Nat) (isTwo : Bool) (vs : Tup Val (ivSig w isTwo))
    (a b : BitVec w) :
    ivTupAdd w isTwo (ivTupAdd w isTwo vs a) b = ivTupAdd w isTwo vs (a + b) := by
  cases isTwo with
  | false => rcases vs with ⟨v0, ⟨⟩⟩; simp [ivTupAdd, BitVec.add_assoc]
  | true => rcases vs with ⟨v0, v1, ⟨⟩⟩; simp [ivTupAdd, BitVec.add_assoc]

private theorem pushTypes_ivSig (w : Nat) (isTwo : Bool) (G : List Ty) :
    pushTypes (ivSig w isTwo) G =
      if isTwo then .bits w :: .bits w :: G else .bits w :: G := by
  cases isTwo <;> rfl

public theorem listGet?_lvl {α : Type} {l : List α} {lvl : Nat} {x : α}
    (h : l.reverse[lvl]? = some x) : listGet? l (l.length - 1 - lvl) = some x := by
  rw [listGet?_eq_getElem?]
  have hlt : lvl < l.length := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  rw [List.getElem?_reverse (by omega)] at h
  exact h

public theorem rev_getElem?_cons {α : Type} {l : List α} {lvl : Nat} {x y : α}
    (h : l.reverse[lvl]? = some x) : (y :: l).reverse[lvl]? = some x := by
  have hlt := (List.getElem?_eq_some_iff.mp h).1
  rw [List.reverse_cons, List.getElem?_append_left hlt]; exact h

private theorem checkVar_of_listGet? {G : List Ty} {idx : Nat} {t : Ty}
    (h : listGet? G idx = some t) : checkArg G t (.var idx) = true := by
  dsimp only [checkArg]; rw [h]; dsimp only
  cases tyDecEq t t with
  | isTrue _ => rfl
  | isFalse hne => exact absurd rfl hne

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
  have h := checkArgs_shiftTupAbove [] GLocal GOuter args
  simpa using h.trans ha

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
  apply checkVar_of_listGet?
  cases isTwo with
  | false =>
    change listGet? (GLocal ++ .bits w :: GOuter) d = some (.bits w)
    rw [listGet?_eq_getElem?, List.getElem?_append_right (by omega), show d - GLocal.length = 0 by
      omega]; rfl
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
  have hlt : lvl < GLocal.length := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  apply checkArg_var_append_left (by omega)
  apply checkVar_of_listGet?
  subst hd; exact listGet?_lvl h

/-- Constructive `CopyBound` helper indexed by `is32`. -/
@[expose] public def mkCopyBound : (is32 : Bool) → Bool → Nat →
    Arg K (.bits (if is32 then 32 else 64)) → CopyBound
  | true => .b32
  | false => .b64

@[expose] public def ivTupArg0 (w : Nat) :
    (isTwo : Bool) → Tup (Arg K) (ivSig w isTwo) → Arg K (.bits w)
  | false, (a, ()) => a
  | true, (a, _, ()) => a

private theorem tflat_nonjump_hasNotBit {rs : List Ty} (k : TFlat rs)
    (h : ∀ ts j a, k ≠ .jump (ts := ts) j a) : Nat.hasNotBit 256 k.ctorIdx := by
  cases k with
  | @jump ts' j a => exact absurd rfl (h ts' j a)
  | _ => dsimp only [TFlat.ctorIdx, Nat.hasNotBit]; exact Nat.ne_of_beq_eq_false rfl

private theorem tflat_match8_neg {rs : List Ty} (k : TFlat rs)
    (fJump : ∀ {ts : List Ty}, Nat → Tup (Arg K) ts → Option (TFlat rs))
    (hNJ : ∀ ts j a, k ≠ .jump (ts := ts) j a) :
    matchStepTail._sparseCasesOn_8 (motive_1 := fun _ => Option (TFlat rs)) k fJump
      (fun _ => none) = none :=
  @matchStepTail._sparseCasesOn_8.else_eq rs (fun _ => Option (TFlat rs)) k
    (fun {_ts} j a => fJump j a) (fun _ => none) (tflat_nonjump_hasNotBit k hNJ)

private theorem widenCopySingle_match7_pos32_1 {rs : List Ty}
    (f1 : Tup (Arg K) [i32] → Option (TFlat rs)) (f2 : Tup (Arg K) [i32, i32] → Option (TFlat rs))
    (f3 : Tup (Arg K) [i64] → Option (TFlat rs)) (f4 : Tup (Arg K) [i64, i64] → Option (TFlat rs))
    (initArgs : Tup (Arg K) [i32]) :
    widenCopySingle.match_7 (rs := rs) (fun _ _ => Option (TFlat rs))
      [i32] (.jump (ts := [i32]) 0 initArgs) f1 f2 f3 f4 (fun _ _ => none) = f1 initArgs := by
  unfold widenCopySingle.match_7; dsimp only [copyStride._sparseCasesOn_1,
    copyStride._sparseCasesOn_2, argToSym._sparseCasesOn_1, matchStepTail._sparseCasesOn_8]
  rw [dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl]

private theorem widenCopySingle_match7_pos32_2 {rs : List Ty}
    (f1 : Tup (Arg K) [i32] → Option (TFlat rs)) (f2 : Tup (Arg K) [i32, i32] → Option (TFlat rs))
    (f3 : Tup (Arg K) [i64] → Option (TFlat rs)) (f4 : Tup (Arg K) [i64, i64] → Option (TFlat rs))
    (initArgs : Tup (Arg K) [i32, i32]) :
    widenCopySingle.match_7 (rs := rs) (fun _ _ => Option (TFlat rs))
      [i32, i32] (.jump (ts := [i32, i32]) 0 initArgs) f1 f2 f3 f4 (fun _ _ => none) =
      f2 initArgs := by
  unfold widenCopySingle.match_7; dsimp only [copyStride._sparseCasesOn_1,
    copyStride._sparseCasesOn_2, argToSym._sparseCasesOn_1, matchStepTail._sparseCasesOn_8]; rfl

private theorem widenCopySingle_match7_pos64_1 {rs : List Ty}
    (f1 : Tup (Arg K) [i32] → Option (TFlat rs)) (f2 : Tup (Arg K) [i32, i32] → Option (TFlat rs))
    (f3 : Tup (Arg K) [i64] → Option (TFlat rs)) (f4 : Tup (Arg K) [i64, i64] → Option (TFlat rs))
    (initArgs : Tup (Arg K) [i64]) :
    widenCopySingle.match_7 (rs := rs) (fun _ _ => Option (TFlat rs))
      [i64] (.jump (ts := [i64]) 0 initArgs) f1 f2 f3 f4 (fun _ _ => none) = f3 initArgs := by
  unfold widenCopySingle.match_7; dsimp only [copyStride._sparseCasesOn_1,
    copyStride._sparseCasesOn_2, argToSym._sparseCasesOn_1, matchStepTail._sparseCasesOn_8]; rfl

private theorem widenCopySingle_match7_pos64_2 {rs : List Ty}
    (f1 : Tup (Arg K) [i32] → Option (TFlat rs)) (f2 : Tup (Arg K) [i32, i32] → Option (TFlat rs))
    (f3 : Tup (Arg K) [i64] → Option (TFlat rs)) (f4 : Tup (Arg K) [i64, i64] → Option (TFlat rs))
    (initArgs : Tup (Arg K) [i64, i64]) :
    widenCopySingle.match_7 (rs := rs) (fun _ _ => Option (TFlat rs))
      [i64, i64] (.jump (ts := [i64, i64]) 0 initArgs) f1 f2 f3 f4 (fun _ _ => none) =
      f4 initArgs := by
  unfold widenCopySingle.match_7; dsimp only [copyStride._sparseCasesOn_1,
    copyStride._sparseCasesOn_2, argToSym._sparseCasesOn_1, matchStepTail._sparseCasesOn_8]; rfl

private theorem widenCopySingle_match7_neg {rs : List Ty}
    (f1 : Tup (Arg K) [i32] → Option (TFlat rs))
    (f2 : Tup (Arg K) [i32, i32] → Option (TFlat rs))
    (f3 : Tup (Arg K) [i64] → Option (TFlat rs))
    (f4 : Tup (Arg K) [i64, i64] → Option (TFlat rs))
    {ts0 : List Ty} {k : TFlat rs}
    (h1 : ¬∃ a : Tup (Arg K) [i32], ts0 = [i32] ∧ k = .jump (ts := [i32]) 0 a)
    (h2 : ¬∃ a : Tup (Arg K) [i32, i32], ts0 = [i32, i32] ∧ k = .jump (ts := [i32, i32]) 0 a)
    (h3 : ¬∃ a : Tup (Arg K) [i64], ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 a)
    (h4 : ¬∃ a : Tup (Arg K) [i64, i64], ts0 = [i64, i64] ∧ k = .jump (ts := [i64, i64]) 0 a) :
    widenCopySingle.match_7 (rs := rs) (fun _ _ => Option (TFlat rs))
      ts0 k f1 f2 f3 f4 (fun _ _ => none) = none := by
  unfold widenCopySingle.match_7
  cases ts0 with
  | nil => rfl
  | cons t0 tl0 =>
    cases t0 with
    | bool | float _ | pair _ _ => rfl
    | bits w0 =>
      dsimp only [copyStride._sparseCasesOn_1, copyStride._sparseCasesOn_2,
        argToSym._sparseCasesOn_1]
      by_cases hw32 : w0 = 32
      · subst hw32; rw [dite_eq_left rfl]; dsimp only
        cases tl0 with
        | nil =>
          cases k with
          | jump j argsK =>
            dsimp only [matchStepTail._sparseCasesOn_8]
            rename_i tsK; cases tsK with | nil => rfl | cons tK tlK =>
            cases tK <;> dsimp only [copyStride._sparseCasesOn_1, argToSym._sparseCasesOn_1] <;>
              try rfl
            case bits wK =>
              by_cases hk32 : wK = 32
              · subst hk32; rw [dite_eq_left rfl]; dsimp only
                cases tlK with
                | cons _ _ => dsimp only [copyStride._sparseCasesOn_2]; try rfl
                | nil =>
                  dsimp only [copyStride._sparseCasesOn_2]
                  cases j with
                  | zero => exact absurd ⟨argsK, rfl, rfl⟩ h1
                  | succ _ => rw [dite_eq_right (Nat.succ_ne_zero _)]
              · rw [dite_eq_right hk32]
          | _ => exact tflat_match8_neg _ _ fun _ _ _ hh => by cases hh
        | cons t1 tl1 =>
          cases t1 <;> dsimp only [copyStride._sparseCasesOn_1, argToSym._sparseCasesOn_1] <;>
            try rfl
          case bits w1 =>
            by_cases hw1 : w1 = 32
            · subst hw1; rw [dite_eq_left rfl]; dsimp only
              cases tl1 with
              | cons _ _ => dsimp only [copyStride._sparseCasesOn_2]; try rfl
              | nil =>
                dsimp only [copyStride._sparseCasesOn_2]
                cases k with
                | jump j argsK =>
                  dsimp only [matchStepTail._sparseCasesOn_8]
                  rename_i tsK; cases tsK with | nil => rfl | cons tK0 tsK1 =>
                  cases tK0 <;> dsimp only [copyStride._sparseCasesOn_1,
                    argToSym._sparseCasesOn_1] <;> try rfl
                  case bits wK0 =>
                    by_cases hk0 : wK0 = 32
                    · subst hk0; rw [dite_eq_left rfl]; dsimp only
                      cases tsK1 with | nil => rfl | cons tK1 tsK2 =>
                      cases tK1 <;> dsimp only [copyStride._sparseCasesOn_1,
                        argToSym._sparseCasesOn_1] <;> try rfl
                      case bits wK1 =>
                        by_cases hk1 : wK1 = 32
                        · subst hk1; rw [dite_eq_left rfl]; dsimp only
                          cases tsK2 with
                          | cons _ _ => dsimp only [copyStride._sparseCasesOn_2]; try rfl
                          | nil => dsimp only [copyStride._sparseCasesOn_2]; cases j with
                            | zero => exact absurd ⟨argsK, rfl, rfl⟩ h2
                            | succ _ => rw [dite_eq_right (Nat.succ_ne_zero _)]
                        · rw [dite_eq_right hk1]
                    · rw [dite_eq_right hk0]
                | _ => exact tflat_match8_neg _ _ fun _ _ _ hh => by cases hh
            · rw [dite_eq_right hw1]
      · by_cases hw64 : w0 = 64
        · subst hw64; rw [dite_eq_right (by decide : 64 ≠ 32), dite_eq_left rfl]; dsimp only
          cases tl0 with
          | nil =>
            cases k with
            | jump j argsK =>
              dsimp only [matchStepTail._sparseCasesOn_8]
              rename_i tsK; cases tsK with | nil => rfl | cons tK tlK =>
              cases tK <;> dsimp only [copyStride._sparseCasesOn_1, argToSym._sparseCasesOn_1] <;>
                try rfl
              case bits wK =>
                by_cases hk64 : wK = 64
                · subst hk64; rw [dite_eq_left rfl]; dsimp only
                  cases tlK with
                  | cons _ _ => dsimp only [copyStride._sparseCasesOn_2]; try rfl
                  | nil =>
                    dsimp only [copyStride._sparseCasesOn_2]
                    cases j with
                    | zero => exact absurd ⟨argsK, rfl, rfl⟩ h3
                    | succ _ => rw [dite_eq_right (Nat.succ_ne_zero _)]
                · rw [dite_eq_right hk64]
            | _ => exact tflat_match8_neg _ _ fun _ _ _ hh => by cases hh
          | cons t1 tl1 =>
            cases t1 <;> dsimp only [copyStride._sparseCasesOn_1, argToSym._sparseCasesOn_1] <;>
              try rfl
            case bits w1 =>
              by_cases hw1 : w1 = 64
              · subst hw1; rw [dite_eq_left rfl]; dsimp only
                cases tl1 with
                | cons _ _ => dsimp only [copyStride._sparseCasesOn_2]; try rfl
                | nil =>
                  dsimp only [copyStride._sparseCasesOn_2]
                  cases k with
                  | jump j argsK =>
                    dsimp only [matchStepTail._sparseCasesOn_8]
                    rename_i tsK; cases tsK with | nil => rfl | cons tK0 tsK1 =>
                    cases tK0 <;> dsimp only [copyStride._sparseCasesOn_1,
                      argToSym._sparseCasesOn_1] <;> try rfl
                    case bits wK0 =>
                      by_cases hk0 : wK0 = 64
                      · subst hk0; rw [dite_eq_left rfl]; dsimp only
                        cases tsK1 with | nil => rfl | cons tK1 tsK2 =>
                        cases tK1 <;> dsimp only [copyStride._sparseCasesOn_1,
                          argToSym._sparseCasesOn_1] <;> try rfl
                        case bits wK1 =>
                          by_cases hk1 : wK1 = 64
                          · subst hk1; rw [dite_eq_left rfl]; dsimp only
                            cases tsK2 with
                            | cons _ _ => dsimp only [copyStride._sparseCasesOn_2]; try rfl
                            | nil => dsimp only [copyStride._sparseCasesOn_2]; cases j with
                              | zero => exact absurd ⟨argsK, rfl, rfl⟩ h4
                              | succ _ => rw [dite_eq_right (Nat.succ_ne_zero _)]
                          · rw [dite_eq_right hk1]
                      · rw [dite_eq_right hk0]
                  | _ => exact tflat_match8_neg _ _ fun _ _ _ hh => by cases hh
              · rw [dite_eq_right hw1]
        · cases tl0 <;> dsimp only [copyStride._sparseCasesOn_2] <;>
            rw [dite_eq_right hw32, dite_eq_right hw64]

private theorem widenCopySingle_arm1 {cfg : CopyWidenConfig} {rs : List Ty}
    {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv} (is32 isLt : Bool) (ivIdx : Nat)
    (initArgs : Tup (Arg K) (ivSig (if is32 then 32 else 64) false))
    (bnd : Arg K (.bits (if is32 then 32 else 64)))
    (sts : List CopyStream) (p? : Option (BitVec 32)) (body g : TFlat rs)
    (h : (match match sts, p? with
          | [st], none =>
            trySmallDisjointCopy cenv benv (if is32 then 32 else 64) isLt initArgs.1 bnd st body
          | _, _ => none with
        | some g' => some g'
        | none =>
          if 1 ≤ sts.length && sts.length ≤ 4 then
            some (.group (sig := [ivSig (if is32 then 32 else 64) false]) (.cons body .nil)
              (mkCopyWideWrapper cfg (if is32 then 32 else 64) false isLt ivIdx initArgs bnd sts
                p?))
          else none) = some g) :
    (∃ st, sts = [st] ∧ p? = none ∧
      trySmallDisjointCopy cenv benv (if is32 then 32 else 64) isLt initArgs.1 bnd st body =
        some g) ∨
    (1 ≤ sts.length ∧ sts.length ≤ 4 ∧
      g = .group (sig := [ivSig (if is32 then 32 else 64) false]) (.cons body .nil)
        (mkCopyWideWrapper cfg (if is32 then 32 else 64) false isLt ivIdx initArgs
          bnd sts p?)) := by
  cases sts with
  | nil => cases h
  | cons st rest =>
    cases rest with
    | cons st1 rest1 =>
      dsimp only at h
      by_cases hlen : (1 ≤ (st :: st1 :: rest1).length && (st :: st1 :: rest1).length ≤ 4) = true
      · rw [ite_eq_left hlen] at h; cases h
        have ⟨h1, h4⟩ := Bool.and_eq_true_iff.mp hlen
        exact Or.inr ⟨of_decide_eq_true h1, of_decide_eq_true h4, rfl⟩
      · rw [ite_eq_right hlen] at h; cases h
    | nil =>
      cases p? with
      | some pv => dsimp only at h; cases h; exact Or.inr ⟨by simp, by simp, rfl⟩
      | none =>
        dsimp only at h
        cases hs : trySmallDisjointCopy cenv benv (if is32 then 32 else 64) isLt initArgs.1 bnd
            st body with
        | some g' => rw [hs] at h; cases h; exact Or.inl ⟨st, rfl, rfl, hs⟩
        | none => rw [hs] at h; cases h; exact Or.inr ⟨by simp, by simp, rfl⟩

private theorem widenCopySingle_arm2 {cfg : CopyWidenConfig} {rs : List Ty}
    (is32 isLt : Bool) (ivIdx : Nat)
    (initArgs : Tup (Arg K) (ivSig (if is32 then 32 else 64) true))
    (bnd : Arg K (.bits (if is32 then 32 else 64)))
    (sts : List CopyStream) (p? : Option (BitVec 32)) (body g : TFlat rs)
    (h : (if 1 ≤ sts.length && sts.length ≤ 4 then
            some (.group (sig := [ivSig (if is32 then 32 else 64) true]) (.cons body .nil)
              (mkCopyWideWrapper cfg (if is32 then 32 else 64) true isLt ivIdx initArgs bnd sts p?))
          else none) = some g) :
    1 ≤ sts.length ∧ sts.length ≤ 4 ∧
      g = .group (sig := [ivSig (if is32 then 32 else 64) true]) (.cons body .nil)
        (mkCopyWideWrapper cfg (if is32 then 32 else 64) true isLt ivIdx initArgs bnd sts p?) := by
  by_cases hlen : (1 ≤ sts.length && sts.length ≤ 4) = true
  · rw [ite_eq_left hlen] at h; cases h
    have ⟨h1, h4⟩ := Bool.and_eq_true_iff.mp hlen
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h4, rfl⟩
  · rw [ite_eq_right hlen] at h; cases h

/-- Inversion theorem for `widenCopySingle`, avoiding 4-way case duplication in WF/`CallsOk`/WP. -/
public theorem widenCopySingle_eq_some {cfg : CopyWidenConfig} {rs : List Ty} {ts0 : List Ty}
    {body k g : TFlat rs} {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv}
    (h : widenCopySingle cfg ts0 body k cenv benv = some g) :
    ∃ (is32 isTwo isLt : Bool) (ivIdx : Nat)
      (_hts : ts0 = ivSig (if is32 then 32 else 64) isTwo)
      (initArgs : Tup (Arg K) (ivSig (if is32 then 32 else 64) isTwo))
      (bnd : Arg K (.bits (if is32 then 32 else 64)))
      (streams : List CopyStream) (poison? : Option (BitVec 32)),
      k = .jump (ts := ivSig (if is32 then 32 else 64) isTwo) 0 initArgs ∧
      matchCopyBody is32 isTwo #[] body =
        some (mkCopyBound is32 isLt ivIdx bnd, streams, poison?) ∧
      ((isTwo = false ∧ ∃ st, streams = [st] ∧ poison? = none ∧
          trySmallDisjointCopy cenv benv (if is32 then 32 else 64) isLt
            (ivTupArg0 (if is32 then 32 else 64) isTwo initArgs) bnd st body = some g) ∨
       (1 ≤ streams.length ∧ streams.length ≤ 4 ∧
        g = .group (sig := [ivSig (if is32 then 32 else 64) isTwo]) (.cons body .nil)
          (mkCopyWideWrapper cfg (if is32 then 32 else 64) isTwo isLt ivIdx initArgs bnd streams
            poison?))) := by
  by_cases h32_1 : ∃ initArgs : Tup (Arg K) [i32], ts0 = [i32] ∧ k = .jump (ts := [i32]) 0 initArgs
  · rcases h32_1 with ⟨initArgs, rfl, rfl⟩
    unfold widenCopySingle at h; rw [widenCopySingle_match7_pos32_1] at h
    cases hm : matchCopyBody true false #[] body with
    | none => rw [hm] at h; cases h
    | some trip =>
      rcases trip with ⟨bnd, sts, p?⟩; rw [hm] at h
      cases bnd with
      | b64 _ _ _ => cases h
      | b32 isLt ivIdx b =>
        dsimp only at h
        rcases widenCopySingle_arm1 true isLt ivIdx initArgs b sts p? body g h with hr | hr
        · exact ⟨true, false, isLt, ivIdx, rfl, initArgs, b, sts, p?, rfl, hm, Or.inl ⟨rfl, hr⟩⟩
        · exact ⟨true, false, isLt, ivIdx, rfl, initArgs, b, sts, p?, rfl, hm, Or.inr hr⟩
  · by_cases h32_2 : ∃ initArgs : Tup (Arg K) [i32, i32],
        ts0 = [i32, i32] ∧ k = .jump (ts := [i32, i32]) 0 initArgs
    · rcases h32_2 with ⟨initArgs, rfl, rfl⟩
      unfold widenCopySingle at h; rw [widenCopySingle_match7_pos32_2] at h
      cases hm : matchCopyBody true true #[] body with
      | none => rw [hm] at h; cases h
      | some trip =>
        rcases trip with ⟨bnd, sts, p?⟩; rw [hm] at h
        cases bnd with
        | b64 _ _ _ => cases h
        | b32 isLt ivIdx b =>
          dsimp only at h
          exact ⟨true, true, isLt, ivIdx, rfl, initArgs, b, sts, p?, rfl, hm,
            Or.inr (widenCopySingle_arm2 true isLt ivIdx initArgs b sts p? body g h)⟩
    · by_cases h64_1 : ∃ initArgs : Tup (Arg K) [i64],
          ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 initArgs
      · rcases h64_1 with ⟨initArgs, rfl, rfl⟩
        unfold widenCopySingle at h; rw [widenCopySingle_match7_pos64_1] at h
        cases hm : matchCopyBody false false #[] body with
        | none => rw [hm] at h; cases h
        | some trip =>
          rcases trip with ⟨bnd, sts, p?⟩; rw [hm] at h
          cases bnd with
          | b32 _ _ _ => cases h
          | b64 isLt ivIdx b =>
            dsimp only at h
            rcases widenCopySingle_arm1 false isLt ivIdx initArgs b sts p? body g h with hr | hr
            · exact ⟨false, false, isLt, ivIdx, rfl, initArgs, b, sts, p?, rfl, hm,
                Or.inl ⟨rfl, hr⟩⟩
            · exact ⟨false, false, isLt, ivIdx, rfl, initArgs, b, sts, p?, rfl, hm, Or.inr hr⟩
      · by_cases h64_2 : ∃ initArgs : Tup (Arg K) [i64, i64],
            ts0 = [i64, i64] ∧ k = .jump (ts := [i64, i64]) 0 initArgs
        · rcases h64_2 with ⟨initArgs, rfl, rfl⟩
          unfold widenCopySingle at h; rw [widenCopySingle_match7_pos64_2] at h
          cases hm : matchCopyBody false true #[] body with
          | none => rw [hm] at h; cases h
          | some trip =>
            rcases trip with ⟨bnd, sts, p?⟩; rw [hm] at h
            cases bnd with
            | b32 _ _ _ => cases h
            | b64 isLt ivIdx b =>
              dsimp only at h
              exact ⟨false, true, isLt, ivIdx, rfl, initArgs, b, sts, p?, rfl, hm,
                Or.inr (widenCopySingle_arm2 false isLt ivIdx initArgs b sts p? body g h)⟩
        · unfold widenCopySingle at h
          rw [widenCopySingle_match7_neg _ _ _ _ h32_1 h32_2 h64_1 h64_2] at h
          cases h

/-! ## Section 2: Symbolic Matcher WF (`matchCopyBody_wf`) -/

@[expose] public def AddrSpec.Wf (GOuter : List Ty) (nIV : Nat) (a : AddrSpec) : Prop :=
  checkArg GOuter i64 a.base = true ∧
  a.off?.all (checkArg GOuter i64) = true ∧
  a.ivIdx < nIV

@[expose] public def CopyStream.Wf (GOuter : List Ty) (nIV : Nat) (s : CopyStream) : Prop :=
  s.src.Wf GOuter nIV ∧ s.dst.Wf GOuter nIV

private def SymOuterOk (GOuter : List Ty) (nIV : Nat) : SymCopy → Prop
  | .iv k => k < nIV
  | .ivZext k => k < nIV
  | .outer64 idx0 => checkArg GOuter i64 (.var idx0) = true
  | .outer32 idx0 => checkArg GOuter i32 (.var idx0) = true
  | .const64 _ => True
  | .const32 _ => True
  | .add64 a b => SymOuterOk GOuter nIV a ∧ SymOuterOk GOuter nIV b
  | .add32 a b => SymOuterOk GOuter nIV a ∧ SymOuterOk GOuter nIV b
  | .shlConst64 a _ => SymOuterOk GOuter nIV a
  | .cmpU32 _ k bnd => k < nIV ∧ checkArg GOuter i32 bnd = true
  | .cmpU64 _ k bnd => k < nIV ∧ checkArg GOuter i64 bnd = true
  | .loaded _ addr => addr.Wf GOuter nIV
  | .other => True

public def SymEnvWf (GOuter GLocal : List Ty) (nIV : Nat) (env : Array SymCopy) : Prop :=
  env.size = GLocal.length ∧ ∀ s ∈ env.toList, SymOuterOk GOuter nIV s

public theorem symEnvWf_empty {GOuter : List Ty} {nIV : Nat} :
    SymEnvWf GOuter [] nIV #[] := ⟨rfl, fun _ h => by cases h⟩

public theorem argToSym_var (is32 : Bool) (nIV : Nat) (env : Array SymCopy) {t : Ty} (idx : K t) :
    argToSym is32 nIV env (.var idx) =
      let d := env.size
      if idx < d then env[d - 1 - idx]!
      else if idx < d + nIV then
        if (is32 && t == i32) || (!is32 && t == i64) then .iv (d + nIV - 1 - idx)
        else .other
      else if t == i64 then .outer64 (idx - (d + nIV))
      else if t == i32 then .outer32 (idx - (d + nIV))
      else .other := by
  cases t with
  | bool => rfl
  | float _ => rfl
  | pair _ _ => rfl
  | bits n =>
    by_cases h64 : n = 64
    · subst h64; rfl
    · by_cases h32 : n = 32
      · subst h32; rfl
      · unfold argToSym argToSym.match_1
        dsimp only [argToSym._sparseCasesOn_1]
        rw [dite_eq_right (by intro heq; exact h64 (by omega)),
            dite_eq_right (by intro heq; exact h32 (by omega))]

private theorem symToOuter64_wf {GOuter : List Ty} {nIV : Nat} {s : SymCopy} {a : Arg K i64}
    (hs : SymOuterOk GOuter nIV s) (hm : symToOuter64 s = some a) :
    checkArg GOuter i64 a = true := by
  cases s with
  | outer64 _ => dsimp only [symToOuter64] at hm; cases hm; exact hs
  | const64 _ => dsimp only [symToOuter64] at hm; cases hm; rfl
  | _ => dsimp only [symToOuter64] at hm; cases hm

private theorem symToOuter32_wf {GOuter : List Ty} {nIV : Nat} {s : SymCopy} {a : Arg K i32}
    (hs : SymOuterOk GOuter nIV s) (hm : symToOuter32 s = some a) :
    checkArg GOuter i32 a = true := by
  cases s with
  | outer32 _ => dsimp only [symToOuter32] at hm; cases hm; exact hs
  | const32 _ => dsimp only [symToOuter32] at hm; cases hm; rfl
  | _ => dsimp only [symToOuter32] at hm; cases hm

private theorem matchLoopIdx64_wf {GOuter : List Ty} {nIV : Nat} {is32 : Bool}
    {s : SymCopy} {k : Nat} (hs : SymOuterOk GOuter nIV s)
    (hm : matchLoopIdx64 is32 s = some k) : k < nIV := by
  cases s with
  | ivZext j =>
    dsimp only [matchLoopIdx64] at hm
    by_cases his : is32 = true
    · rw [ite_eq_left his] at hm; cases hm; exact hs
    · rw [ite_eq_right his] at hm; cases hm
  | iv j =>
    dsimp only [matchLoopIdx64] at hm
    by_cases his : is32 = false
    · rw [ite_eq_left (by simp [his])] at hm; cases hm; exact hs
    · rw [ite_eq_right (by simp [his])] at hm; cases hm
  | _ => dsimp only [matchLoopIdx64] at hm; cases hm

private theorem matchOffLoop_wf {GOuter : List Ty} {nIV : Nat} {is32 : Bool}
    {s : SymCopy} {k : Nat} {off? : Option (Arg K i64)}
    (hs : SymOuterOk GOuter nIV s) (hm : matchOffLoop is32 s = some (k, off?)) :
    k < nIV ∧ off?.all (checkArg GOuter i64) = true := by
  cases s with
  | add64 a b =>
    dsimp only [SymOuterOk] at hs
    dsimp only [matchOffLoop] at hm
    cases ha : matchLoopIdx64 is32 a with
    | some ka =>
      rw [ha] at hm
      rcases Option.map_eq_some_iff.mp hm with ⟨arg, harg, heq⟩
      cases heq
      exact ⟨matchLoopIdx64_wf hs.1 ha, by rw [Option.all_some]; exact symToOuter64_wf hs.2 harg⟩
    | none =>
      rw [ha] at hm
      cases hb : matchLoopIdx64 is32 b with
      | some kb =>
        rw [hb] at hm
        rcases Option.map_eq_some_iff.mp hm with ⟨arg, harg, heq⟩
        cases heq
        exact ⟨matchLoopIdx64_wf hs.2 hb, by rw [Option.all_some]; exact symToOuter64_wf hs.1 harg⟩
      | none => rw [hb] at hm; cases hm
  | _ =>
    dsimp only [matchOffLoop] at hm
    rcases Option.map_eq_some_iff.mp hm with ⟨k', hk', heq⟩
    cases heq
    exact ⟨matchLoopIdx64_wf hs hk', rfl⟩

private theorem matchAddr_wf {GOuter : List Ty} {nIV : Nat} {is32 : Bool}
    {s : SymCopy} {sh : Nat} {addr : AddrSpec}
    (hs : SymOuterOk GOuter nIV s) (hm : matchAddr is32 sh s = some addr) :
    addr.Wf GOuter nIV := by
  cases s with
  | add64 x y =>
    dsimp only [SymOuterOk] at hs
    unfold matchAddr at hm
    dsimp only at hm
    have hchk : ∀ p idx : SymCopy, SymOuterOk GOuter nIV p → SymOuterOk GOuter nIV idx →
        (match symToOuter64 p, idx with
          | some base, .shlConst64 inner sc =>
            if sc == sh then
              (matchOffLoop is32 inner).map fun (ivIdx, off?) => { base, off?, ivIdx }
            else none
          | _, _ => none) = some addr →
        addr.Wf GOuter nIV := by
      intro p idx hp hidx hc
      cases hp' : symToOuter64 p with
      | none => rw [hp'] at hc; cases hc
      | some base =>
        rw [hp'] at hc
        cases idx with
        | shlConst64 inner sc =>
          dsimp only [SymOuterOk] at hidx
          dsimp only at hc
          by_cases hsc : (sc == sh) = true
          · rw [ite_eq_left hsc] at hc
            rcases Option.map_eq_some_iff.mp hc with ⟨⟨ivIdx, off?⟩, hm', rfl⟩
            have ⟨hiv, hoff⟩ := matchOffLoop_wf hidx hm'
            exact ⟨symToOuter64_wf hp hp', hoff, hiv⟩
          · rw [ite_eq_right hsc] at hc; cases hc
        | _ => cases hc
    cases hx : symToOuter64 x with
    | none => rw [hx] at hm; exact hchk y x hs.2 hs.1 hm
    | some base =>
      cases y with
      | shlConst64 inner sc =>
        by_cases hsc : (sc == sh) = true
        · cases hm' : (matchOffLoop is32 inner).map fun (ivIdx, off?) =>
              ({ base, off?, ivIdx } : AddrSpec) with
          | none =>
            rw [hx] at hm; dsimp only at hm; rw [ite_eq_left hsc, hm'] at hm; dsimp only at hm
            exact hchk (.shlConst64 inner sc) x hs.2 hs.1 hm
          | some r =>
            rw [hx] at hm; dsimp only at hm; rw [ite_eq_left hsc, hm'] at hm; cases hm
            exact hchk x (.shlConst64 inner sc) hs.1 hs.2
              (by rw [hx]; dsimp only; rw [ite_eq_left hsc, hm'])
        · rw [hx] at hm; dsimp only at hm; rw [ite_eq_right hsc] at hm; dsimp only at hm
          exact hchk (.shlConst64 inner sc) x hs.2 hs.1 hm
      | _ =>
        rw [hx] at hm; dsimp only at hm; exact hchk _ x hs.2 hs.1 hm
  | _ => dsimp only [matchAddr] at hm; cases hm

private theorem argToSym_wf {GOuter GLocal : List Ty} {is32 isTwo : Bool}
    {env : Array SymCopy} {t : Ty} {a : Arg K t}
    (henv : SymEnvWf GOuter GLocal (numIVs isTwo) env)
    (ha : checkArg (GLocal ++ pushTypes (ivSig (if is32 then 32 else 64) isTwo) GOuter) t a =
      true) :
    SymOuterOk GOuter (numIVs isTwo) (argToSym is32 (numIVs isTwo) env a) := by
  cases a with
  | imm v =>
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; trivial
      · by_cases h32 : n = 32
        · subst h32; trivial
        · unfold argToSym argToSym.match_1
          dsimp only [argToSym._sparseCasesOn_1]
          rw [dite_eq_right (by intro heq; exact h64 (by omega)),
              dite_eq_right (by intro heq; exact h32 (by omega))]
          trivial
    | _ => trivial
  | var idx =>
    dsimp only [K] at idx
    rw [argToSym_var]
    dsimp only
    by_cases hlt : idx < env.size
    · simp only [hlt, ↓reduceIte]
      have hidx : env.size - 1 - idx < env.size := by omega
      have hmem : env[env.size - 1 - idx]! ∈ env.toList := by
        rw [getElem!_pos env (env.size - 1 - idx) hidx]
        exact Array.getElem_mem_toList hidx
      exact henv.2 _ hmem
    · simp only [hlt, ↓reduceIte]
      by_cases hlt2 : idx < env.size + numIVs isTwo
      · simp only [hlt2, ↓reduceIte]
        by_cases hcond : ((is32 && t == i32) || (!is32 && t == i64)) = true
        · rw [ite_eq_left hcond]; dsimp only [SymOuterOk]; omega
        · rw [ite_eq_right hcond]; trivial
      · simp only [hlt2, ↓reduceIte]
        have hget : listGet? GOuter (idx - (env.size + numIVs isTwo)) = some t := by
          dsimp only [checkArg] at ha
          rw [listGet?_eq_getElem?] at ha ⊢
          rw [List.getElem?_append_right (by have := henv.1; omega)] at ha
          have hsub : idx - GLocal.length = numIVs isTwo + (idx - (env.size + numIVs isTwo)) := by
            have := henv.1; omega
          rw [hsub] at ha
          have hget2 : (pushTypes (ivSig (if is32 then 32 else 64) isTwo) GOuter)[
              numIVs isTwo + (idx - (env.size + numIVs isTwo))]? =
              GOuter[idx - (env.size + numIVs isTwo)]? := by
            cases isTwo with
            | false =>
              change (.bits (if is32 then 32 else 64) :: GOuter)[1 + (idx - (env.size + 1))]? = _
              rw [Nat.add_comm]; rfl
            | true =>
              change (.bits (if is32 then 32 else 64) :: .bits (if is32 then 32 else 64) :: GOuter)[
                2 + (idx - (env.size + 2))]? = _
              rw [Nat.add_comm]; rfl
          rw [hget2] at ha
          cases hgo : GOuter[idx - (env.size + numIVs isTwo)]? with
          | none => rw [hgo] at ha; cases ha
          | some t' =>
            rw [hgo] at ha; dsimp only at ha
            cases hdec : tyDecEq t' t with
            | isTrue heq => subst heq; rfl
            | isFalse _ => rw [hdec] at ha; cases ha
        by_cases ht64 : (t == i64) = true
        · rw [ite_eq_left ht64]
          have hteq : t = i64 := beq_iff_eq.mp ht64
          subst hteq; exact checkVar_of_listGet? hget
        · rw [ite_eq_right ht64]
          by_cases ht32 : (t == i32) = true
          · rw [ite_eq_left ht32]
            have hteq : t = i32 := beq_iff_eq.mp ht32
            subst hteq; exact checkVar_of_listGet? hget
          · rw [ite_eq_right ht32]; trivial

private theorem evalSymOp_len (is32 : Bool) (nIV : Nat) (env : Array SymCopy)
    {ts : List Ty} (op : Op K ts) : (evalSymOp is32 nIV env op).length = ts.length := by
  unfold evalSymOp
  cases ts with
  | nil => rfl
  | cons t ts' =>
    cases ts' with
    | nil => cases evalSymOp1 is32 nIV env op <;> rfl
    | cons _ _ => simp

private theorem symEnvWf_append {GOuter GLocal : List Ty} {nIV : Nat}
    {env : Array SymCopy} {ts : List Ty} {xs : List SymCopy}
    (henv : SymEnvWf GOuter GLocal nIV env) (hlen : xs.length = ts.length)
    (hok : ∀ s ∈ xs, SymOuterOk GOuter nIV s) :
    SymEnvWf GOuter (pushTypes ts GLocal) nIV (env ++ xs.toArray) := by
  refine ⟨?_, ?_⟩
  · have hsz := henv.1
    rw [Array.size_append, List.size_toArray, pushTypes_length]
    change env.size + xs.length = GLocal.length + ts.length
    omega
  · intro s hs
    rw [Array.toList_append, List.mem_append] at hs
    rcases hs with h1 | h2
    · exact henv.2 s h1
    · exact hok s (by simpa using h2)

private theorem evalSymOp_wf {GOuter GLocal : List Ty} {is32 isTwo : Bool}
    {env : Array SymCopy} {ts : List Ty} {op : Op K ts}
    (henv : SymEnvWf GOuter GLocal (numIVs isTwo) env)
    (hargs : checkArgs (GLocal ++ pushTypes (ivSig (if is32 then 32 else 64) isTwo) GOuter)
      op.args = true) :
    ∀ s ∈ evalSymOp is32 (numIVs isTwo) env op, SymOuterOk GOuter (numIVs isTwo) s := by
  intro s hs
  unfold evalSymOp at hs
  cases ts with
  | nil => simp at hs
  | cons t ts' =>
    cases ts' with
    | cons _ _ =>
      simp only [List.mem_map] at hs; rcases hs with ⟨_, _, rfl⟩; trivial
    | nil =>
      cases h1 : evalSymOp1 is32 (numIVs isTwo) env op with
      | none =>
        rw [h1] at hs; simp only [List.mem_map] at hs
        rcases hs with ⟨_, _, rfl⟩; trivial
      | some sv =>
        rw [h1] at hs; simp only [List.mem_singleton] at hs; subst hs
        rcases op with ⟨code, args⟩
        dsimp only at hargs
        dsimp only [evalSymOp1] at h1
        cases code with
        | copy _ =>
          dsimp only at h1; simp only [checkArgs, Bool.and_eq_true] at hargs
          by_cases hu64 : t = i64
          · subst hu64; rw [dite_eq_left rfl] at h1; cases h1; exact argToSym_wf henv hargs.1
          · rw [dite_eq_right hu64] at h1
            by_cases hu32 : t = i32
            · subst hu32; rw [dite_eq_left rfl] at h1; cases h1; exact argToSym_wf henv hargs.1
            · rw [dite_eq_right hu32] at h1; cases h1
        | zext m n =>
          dsimp only at h1
          by_cases hm : m = 32
          · subst hm; rw [dite_eq_left rfl] at h1
            by_cases hn64 : (n == 64) = true
            · rw [ite_eq_left hn64] at h1
              cases harg : argToSym is32 (numIVs isTwo) env args.1 with
              | iv _ =>
                rw [harg] at h1; cases his : is32 <;> simp [his] at h1; subst h1
                simp only [checkArgs, Bool.and_eq_true] at hargs
                have hwf := argToSym_wf (is32 := true) henv (by simpa [his] using hargs.1)
                rw [his] at harg; rw [harg] at hwf; exact hwf
              | _ => rw [harg] at h1; cases h1
            · rw [ite_eq_right hn64] at h1; cases h1
          · rw [dite_eq_right hm] at h1; cases h1
        | add _ =>
          dsimp only at h1; rcases args with ⟨a, b, ⟨⟩⟩
          simp only [checkArgs, Bool.and_eq_true] at hargs
          by_cases hu64 : t = i64
          · subst hu64; rw [dite_eq_left rfl] at h1; cases h1
            exact ⟨argToSym_wf henv hargs.1, argToSym_wf henv hargs.2.1⟩
          · rw [dite_eq_right hu64] at h1
            by_cases hu32 : t = i32
            · subst hu32; rw [dite_eq_left rfl] at h1; cases h1
              exact ⟨argToSym_wf henv hargs.1, argToSym_wf henv hargs.2.1⟩
            · rw [dite_eq_right hu32] at h1; cases h1
        | shl _ =>
          dsimp only at h1; rcases args with ⟨a, b, ⟨⟩⟩
          by_cases hu64 : t = i64
          · subst hu64; rw [dite_eq_left rfl] at h1; cases h1
            simp only [checkArgs, Bool.and_eq_true] at hargs
            cases argToSym is32 (numIVs isTwo) env b <;>
              first | trivial | exact argToSym_wf henv hargs.1
          · rw [dite_eq_right hu64] at h1; cases h1
        | cmp o u _ _ =>
          dsimp only at h1; rcases args with ⟨a, b, ⟨⟩⟩
          simp only [checkArgs, Bool.and_eq_true] at hargs
          by_cases hu64 : u = i64
          · subst hu64; rw [dite_eq_left rfl] at h1
            by_cases his32 : is32 = true
            · rw [ite_eq_left his32] at h1; cases h1
            · rw [ite_eq_right his32] at h1; cases h1
              have hisF : is32 = false := Bool.eq_false_iff.mpr his32; subst hisF
              have hwa := argToSym_wf (is32 := false) henv hargs.1
              have hwb := argToSym_wf (is32 := false) henv hargs.2.1
              cases o <;> dsimp only
              all_goals
                first
                | trivial
                | (cases ha' : argToSym false (numIVs isTwo) env a <;>
                   cases hb' : argToSym false (numIVs isTwo) env b <;> dsimp only
                   all_goals
                     first
                     | trivial
                     | (cases hso : symToOuter64 _ with
                        | none => trivial
                        | some bnd =>
                          rw [ha'] at hwa; rw [hb'] at hwb
                          first
                          | exact ⟨hwa, symToOuter64_wf hwb hso⟩
                          | exact ⟨hwb, symToOuter64_wf hwa hso⟩))
          · rw [dite_eq_right hu64] at h1
            by_cases hu32 : u = i32
            · subst hu32; rw [dite_eq_left rfl] at h1
              by_cases hn32 : (!is32) = true
              · rw [ite_eq_left hn32] at h1; cases h1
              · rw [ite_eq_right hn32] at h1; cases h1
                have hisT : is32 = true := by cases is32 <;> simp_all
                subst hisT
                have hwa := argToSym_wf (is32 := true) henv hargs.1
                have hwb := argToSym_wf (is32 := true) henv hargs.2.1
                cases o <;> dsimp only
                all_goals
                  first
                  | trivial
                  | (cases ha' : argToSym true (numIVs isTwo) env a <;>
                     cases hb' : argToSym true (numIVs isTwo) env b <;> dsimp only
                     all_goals
                       first
                       | trivial
                       | (cases hso : symToOuter32 _ with
                          | none => trivial
                          | some bnd =>
                            rw [ha'] at hwa; rw [hb'] at hwb
                            first
                            | exact ⟨hwa, symToOuter32_wf hwb hso⟩
                            | exact ⟨hwb, symToOuter32_wf hwa hso⟩))
            · rw [dite_eq_right hu32] at h1; cases h1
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
      tf.wfCheck (GLocal ++ pushTypes (ivSig (if is32 then 32 else 64) isTwo) GOuter) D = true →
      matchCopyTail is32 isTwo env acc pIn tf = some (streams, pOut) →
      (∀ st ∈ streams, st.Wf GOuter (numIVs isTwo)) ∧
      (pOut.isSome = true → ∃ st, streams = [st] ∧ st.is64 = false)
  | GLocal, env, acc, pIn, .let_ (ts := ts) op k, streams, pOut, henv, hacc, hpIn, hwf, hm => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at hwf
    dsimp only [matchCopyTail] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm
      have henv' := symEnvWf_append henv (evalSymOp_len is32 (numIVs isTwo) env op)
        (evalSymOp_wf henv hwf.1)
      have hwf' : k.wfCheck (pushTypes ts GLocal ++
          pushTypes (ivSig (if is32 then 32 else 64) isTwo) GOuter) D = true := by
        rw [← pushTypes_append]; exact hwf.2
      exact matchCopyTail_wf henv' hacc hpIn hwf' hm
    · rw [ite_eq_right hpure] at hm; cases hm
  | GLocal, env, acc, pIn, .load t a k, streams, pOut, henv, hacc, _, hwf, hm => by
    rw [wfCheck_load_eq, Bool.and_eq_true] at hwf
    dsimp only [matchCopyTail] at hm
    by_cases hpoi : pIn.isSome = true
    · rw [ite_eq_left hpoi] at hm; cases hm
    · rw [ite_eq_right hpoi] at hm
      have hwa := argToSym_wf henv hwf.1
      by_cases ht32 : (t == i32) = true
      · rw [ite_eq_left ht32] at hm
        cases hma : matchAddr is32 2 (argToSym is32 (numIVs isTwo) env a) with
        | none => rw [hma] at hm; cases hm
        | some addr =>
          rw [hma] at hm
          exact matchCopyTail_wf (symEnvWf_push_loaded henv (matchAddr_wf hwa hma))
            hacc (fun h => by cases h) hwf.2 hm
      · rw [ite_eq_right ht32] at hm
        by_cases ht64 : (t == i64) = true
        · rw [ite_eq_left ht64] at hm
          cases hma : matchAddr is32 3 (argToSym is32 (numIVs isTwo) env a) with
          | none => rw [hma] at hm; cases hm
          | some addr =>
            rw [hma] at hm
            exact matchCopyTail_wf (symEnvWf_push_loaded henv (matchAddr_wf hwa hma))
              hacc (fun h => by cases h) hwf.2 hm
        · rw [ite_eq_right ht64] at hm; cases hm
  | GLocal, env, acc, pIn, .store (t := t) v a k, streams, pOut, henv, hacc, _, hwf, hm => by
    rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf
    unfold matchCopyTail at hm
    dsimp only at hm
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
            cases hma : matchAddr is32 (if is64 then 3 else
              2) (argToSym is32 (numIVs isTwo) env a) with
            | none => rw [hma] at hm; cases hm
            | some dstAddr =>
              rw [hma] at hm
              have hsrc : srcAddr.Wf GOuter (numIVs isTwo) := by
                have h := argToSym_wf henv hwf.1.1; rw [hv] at h; exact h
              have hdst : dstAddr.Wf GOuter (numIVs isTwo) :=
                matchAddr_wf (argToSym_wf henv hwf.1.2) hma
              have hacc' : ∀ st ∈ ({ is64, src := srcAddr, dst := dstAddr } :: acc),
                  st.Wf GOuter (numIVs isTwo) := by
                intro st hst; rw [List.mem_cons] at hst
                rcases hst with rfl | hst
                · exact ⟨hsrc, hdst⟩
                · exact hacc st hst
              exact matchCopyTail_wf henv hacc' (fun h => by cases h) hwf.2 hm
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
      | const32 c =>
        rw [hv] at hm; dsimp only at hm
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
                    exact matchCopyTail_wf henv hacc (fun _ => ⟨st, rfl, hisF⟩) hwf.2 hm
                  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
              · simp only [his, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
        · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
      | _ => rw [hv] at hm; cases hm
  | _, env, acc, pIn, .jump j args, streams, pOut, _, hacc, hpIn, _, hm => by
    cases j with
    | zero =>
      unfold matchCopyTail at hm
      by_cases hemp : acc.isEmpty = true
      · simp only [hemp, ↓reduceIte] at hm; cases hm
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hm
        by_cases hinc : checkJump0Inc is32 isTwo env args = true
        · simp only [hinc, ↓reduceIte] at hm; cases hm
          refine ⟨fun st hst => hacc st (List.mem_reverse.mp hst), fun hp => ?_⟩
          obtain ⟨st, rfl, his⟩ := hpIn hp
          exact ⟨st, rfl, his⟩
        · simp only [hinc, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
    | succ _ => unfold matchCopyTail at hm; cases hm
  | _, _, _, _, .call .., _, _, _, _, _, _, hm | _, _, _, _, .stackalloc .., _, _, _, _, _, _, hm
  | _, _, _, _, .jnz .., _, _, _, _, _, _, hm | _, _, _, _, .ret _, _, _, _, _, _, _, hm
  | _, _, _, _, .exit .., _, _, _, _, _, _, hm | _, _, _, _, .hlt, _, _, _, _, _, _, hm
  | _, _, _, _, .group .., _, _, _, _, _, _, hm => by unfold matchCopyTail at hm; cases hm

public theorem matchCopyBody_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {is32 isTwo : Bool} :
    ∀ {GLocal : List Ty} {env : Array SymCopy} {tf : TFlat rs}
      {bnd : CopyBound} {streams : List CopyStream} {poison? : Option (BitVec 32)},
      SymEnvWf GOuter GLocal (numIVs isTwo) env →
      tf.wfCheck (GLocal ++ pushTypes (ivSig (if is32 then 32 else 64) isTwo) GOuter) D = true →
      matchCopyBody is32 isTwo env tf = some (bnd, streams, poison?) →
      (match bnd with
        | .b32 _ ivIdx b => is32 = true ∧ ivIdx < numIVs isTwo ∧ checkArg GOuter i32 b = true
        | .b64 _ ivIdx b => is32 = false ∧ ivIdx < numIVs isTwo ∧ checkArg GOuter i64 b = true) ∧
      (∀ st ∈ streams, st.Wf GOuter (numIVs isTwo)) ∧
      (poison?.isSome = true → ∃ st, streams = [st] ∧ st.is64 = false)
  | GLocal, env, .let_ (ts := ts) op k, bnd, streams, poison?, henv, hwf, hm => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at hwf
    dsimp only [matchCopyBody] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm
      have henv' := symEnvWf_append henv (evalSymOp_len is32 (numIVs isTwo) env op)
        (evalSymOp_wf henv hwf.1)
      have hwf' : k.wfCheck (pushTypes ts GLocal ++
          pushTypes (ivSig (if is32 then 32 else 64) isTwo) GOuter) D = true := by
        rw [← pushTypes_append]; exact hwf.2
      exact matchCopyBody_wf henv' hwf' hm
    · rw [ite_eq_right hpure] at hm; cases hm
  | GLocal, env, .jnz c t e, bnd, streams, poison?, henv, hwf, hm => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hwf
    dsimp only [matchCopyBody] at hm
    have hwc := argToSym_wf henv hwf.1.1
    cases hc : argToSym is32 (numIVs isTwo) env c with
    | cmpU32 isLt ivIdx b =>
      rw [hc] at hm hwc; dsimp only at hm
      by_cases hcond : (is32 && decide (ivIdx < numIVs isTwo)) = true
      · simp only [hcond, ↓reduceIte] at hm
        have ⟨his32, hiv⟩ := Bool.and_eq_true_iff.mp hcond
        subst his32
        rcases Option.map_eq_some_iff.mp hm with ⟨⟨sts, p?⟩, htail, heq⟩
        cases heq
        have ⟨hwS, hpS⟩ := matchCopyTail_wf henv (fun _ h => by cases h) (fun h => by cases h)
          hwf.1.2 htail
        exact ⟨⟨rfl, of_decide_eq_true hiv, hwc.2⟩, hwS, hpS⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
    | cmpU64 isLt ivIdx b =>
      rw [hc] at hm hwc; dsimp only at hm
      by_cases hcond : (!is32 && decide (ivIdx < numIVs isTwo)) = true
      · simp only [hcond, ↓reduceIte] at hm
        have ⟨his32, hiv⟩ := Bool.and_eq_true_iff.mp hcond
        have hisF : is32 = false := by cases is32 <;> simp_all
        subst hisF
        rcases Option.map_eq_some_iff.mp hm with ⟨⟨sts, p?⟩, htail, heq⟩
        cases heq
        have ⟨hwS, hpS⟩ := matchCopyTail_wf henv (fun _ h => by cases h) (fun h => by cases h)
          hwf.1.2 htail
        exact ⟨⟨rfl, of_decide_eq_true hiv, hwc.2⟩, hwS, hpS⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
    | _ => rw [hc] at hm; cases hm
  | _, _, .load .., _, _, _, _, _, hm | _, _, .store .., _, _, _, _, _, hm
  | _, _, .call .., _, _, _, _, _, hm | _, _, .stackalloc .., _, _, _, _, _, hm
  | _, _, .jump .., _, _, _, _, _, hm | _, _, .ret _, _, _, _, _, _, hm
  | _, _, .exit .., _, _, _, _, _, hm | _, _, .hlt, _, _, _, _, _, hm
  | _, _, .group .., _, _, _, _, _, hm => by unfold matchCopyBody at hm; cases hm

/-! ## Section 3: Builder WF (`wfCheck_mkCopyWideWrapper`, `wfCheck_copyWidenTF`) -/

private theorem wfCheck_jump_0 {rs ts : List Ty} (G : List Ty) (D : List (List Ty))
    (args : Tup (Arg K) ts) :
    (TFlat.jump (rs := rs) 0 args).wfCheck G (ts :: D) = checkArgs G args := by
  rw [wfCheck_jump_eq]; dsimp only [listGet?]
  cases listTyDecEq ts ts with
  | isTrue _ => exact Bool.true_and _
  | isFalse h => exact absurd rfl h

private theorem wfCheck_jump_1 {rs ts0 ts1 : List Ty} (G : List Ty) (D : List (List Ty))
    (args : Tup (Arg K) ts1) :
    (TFlat.jump (rs := rs) 1 args).wfCheck G (ts0 :: ts1 :: D) = checkArgs G args := by
  rw [wfCheck_jump_eq]; dsimp only [listGet?]
  cases listTyDecEq ts1 ts1 with
  | isTrue _ => exact Bool.true_and _
  | isFalse h => exact absurd rfl h

private theorem wfCheck_mkStepJump {rs : List Ty} {GLocal GOuter : List Ty}
    {DOuter : List (List Ty)} (w : Nat) (isTwo : Bool) (d step : Nat) (hd : GLocal.length = d) :
    (mkStepJump (rs := rs) w isTwo d step).wfCheck
      (GLocal ++ pushTypes (ivSig w isTwo) GOuter)
      (ivSig w isTwo :: ivSig w isTwo :: DOuter) = true := by
  cases isTwo with
  | false =>
    dsimp only [mkStepJump]
    rw [wfCheck_let_eq, wfCheck_jump_0]
    have h0 := checkArg_ivVarIdx (GLocal := GLocal) (GOuter := GOuter) w false d hd 0
    simp only [ivVarIdx, ivSig, Bool.false_eq_true, ↓reduceIte, op2, pushTypes,
      Bool.and_eq_true] at h0 ⊢
    refine ⟨?_, ?_⟩
    · rw [checkArgs_pair_eq, Bool.and_eq_true]; exact ⟨h0, rfl⟩
    · exact Bool.and_eq_true_iff.mpr ⟨checkVar_of_listGet? rfl, rfl⟩
  | true =>
    dsimp only [mkStepJump]
    rw [wfCheck_let_eq, wfCheck_let_eq, wfCheck_jump_0]
    have h0 := checkArg_ivVarIdx (GLocal := GLocal) (GOuter := GOuter) w true d hd 0
    have h1 := checkArg_ivVarIdx (GLocal := .bits w :: GLocal) (GOuter := GOuter) w true (d + 1)
      (by simp [hd]) 1
    simp only [ivVarIdx, ivSig, ↓reduceIte, beq_self_eq_true, show (1 == 0) = false from rfl,
      Bool.false_eq_true, op2, pushTypes, Bool.and_eq_true] at h0 h1 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [checkArgs_pair_eq, Bool.and_eq_true]; exact ⟨h0, rfl⟩
    · rw [checkArgs_pair_eq, Bool.and_eq_true]; exact ⟨h1, rfl⟩
    · rw [checkArgs_pair_eq, Bool.and_eq_true]
      exact ⟨checkVar_of_listGet? rfl, checkVar_of_listGet? rfl⟩

private theorem wfCheck_mkTailJump {rs : List Ty} {GLocal GOuter : List Ty}
    {DOuter : List (List Ty)} (w : Nat) (isTwo : Bool) (d : Nat) (hd : GLocal.length = d) :
    (mkTailJump (rs := rs) w isTwo d).wfCheck
      (GLocal ++ pushTypes (ivSig w isTwo) GOuter)
      (ivSig w isTwo :: ivSig w isTwo :: DOuter) = true := by
  cases isTwo with
  | false =>
    dsimp only [mkTailJump]; rw [wfCheck_jump_1]
    have h0 := checkArg_ivVarIdx (GLocal := GLocal) (GOuter := GOuter) w false d hd 0
    simp only [ivVarIdx, ivSig, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    exact Bool.and_eq_true_iff.mpr ⟨h0, rfl⟩
  | true =>
    dsimp only [mkTailJump]; rw [wfCheck_jump_1]
    have h0 := checkArg_ivVarIdx (GLocal := GLocal) (GOuter := GOuter) w true d hd 0
    have h1 := checkArg_ivVarIdx (GLocal := GLocal) (GOuter := GOuter) w true d hd 1
    simp only [ivVarIdx, ivSig, ↓reduceIte, beq_self_eq_true, show (1 == 0) = false from rfl,
      Bool.false_eq_true] at h0 h1 ⊢
    rw [checkArgs_pair_eq, Bool.and_eq_true]
    exact ⟨h0, h1⟩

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
    have hw64 : w = 64 := by
      rcases hok.1 with h | h
      · exact absurd (beq_iff_eq.mpr h) hne
      · exact h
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
    rw [wfCheck_let_eq, wfCheck_let_eq]
    simp only [op2, checkArgs, pushTypes, Bool.and_eq_true, and_true]
    refine ⟨⟨hidx, rfl⟩,
      ⟨checkArg_tArgShift_body (GLocal := i64 :: G1) (GPre := GPre) addr.base (d1 + 1) outerShift
        (by simp [hd1]) ho haddr.1,
       checkVar_of_listGet? rfl⟩, ?_⟩
    exact hcont (i64 :: i64 :: G1) (d1 + 1) (d1 + 2) (by simp [hd1])
      (by simp [List.reverse_cons, hd1])
      (fun lvl t h => rev_getElem?_cons (rev_getElem?_cons (hext1 lvl t h)))
      (bodyIv64Ok_cons (bodyIv64Ok_cons hok1))
  cases hoff : addr.off? with
  | none =>
    exact hwith GLocal d _ hd hok (fun _ _ h => h) (checkArg_bodyIv64Arg hd hok addr.ivIdx)
  | some off =>
    have hoffWf : checkArg GOuter i64 off = true := by
      have h := haddr.2.1; rw [hoff] at h; exact h
    rw [wfCheck_let_eq]
    simp only [op2, checkArgs, pushTypes, Bool.and_eq_true, and_true]
    refine ⟨⟨checkArg_bodyIv64Arg hd hok addr.ivIdx,
      checkArg_tArgShift_body (GLocal := GLocal) (GPre := GPre) off d outerShift hd ho hoffWf⟩, ?_⟩
    exact hwith (i64 :: GLocal) (d + 1) (.var 0) (by simp [hd]) (bodyIv64Ok_cons hok)
      (fun _ _ h => rev_getElem?_cons h) (checkVar_of_listGet? rfl)

private theorem wfCheck_emitPoison32B {rs : List Ty} {GLocal GRest : List Ty}
    {D : List (List Ty)} {srcLvl d : Nat} {c : BitVec 32} {cont : Nat → TFlat rs}
    (hd : GLocal.length = d) (hsrc : GLocal.reverse[srcLvl]? = some i64)
    (hcont : (cont (d + 3)).wfCheck (i64 :: i64 :: i64 :: GLocal ++ GRest) D = true) :
    (emitPoison32B srcLvl d c cont).wfCheck (GLocal ++ GRest) D = true := by
  dsimp only [emitPoison32B]
  rw [wfCheck_store_eq, wfCheck_let_eq, wfCheck_store_eq, wfCheck_let_eq, wfCheck_store_eq,
    wfCheck_let_eq, wfCheck_store_eq]
  simp only [op2, checkArgs, pushTypes, Bool.and_eq_true, and_true]
  have h0 : checkArg (GLocal ++ GRest) i64 (.var (d - 1 - srcLvl)) = true :=
    checkArg_lvl hd hsrc
  have h1 : checkArg (i64 :: GLocal ++ GRest) i64 (.var (d - srcLvl)) = true := by
    have h := checkArg_lvl (GLocal := i64 :: GLocal) (GRest := GRest) (d := d + 1)
      (by simp [hd]) (rev_getElem?_cons hsrc)
    simpa [Nat.add_sub_cancel] using h
  have h2 : checkArg (i64 :: i64 :: GLocal ++ GRest) i64 (.var (d + 1 - srcLvl)) = true := by
    have h := checkArg_lvl (GLocal := i64 :: i64 :: GLocal) (GRest := GRest) (d := d + 2)
      (by simp [hd]) (rev_getElem?_cons (rev_getElem?_cons hsrc))
    simpa [Nat.add_sub_cancel] using h
  refine ⟨⟨rfl, h0⟩, ⟨h0, rfl⟩, ⟨rfl, checkVar_of_listGet? rfl⟩, ⟨h1, rfl⟩,
    ⟨rfl, checkVar_of_listGet? rfl⟩, ⟨h2, rfl⟩, ⟨rfl, checkVar_of_listGet? rfl⟩, hcont⟩

private theorem rev_getElem?_rep_i64 {G : List Ty} {lvl : Nat} :
    ∀ (k : Nat), G.reverse[lvl]? = some i64 → (List.replicate k i64 ++ G).reverse[lvl]? = some i64
  | 0, h => h
  | k + 1, h => rev_getElem?_cons (rev_getElem?_rep_i64 k h)

private theorem checkArg_lvl_rep_i64 {G GRest : List Ty} {d : Nat} (hd : G.length = d)
    (k off lvl : Nat) (hget : G.reverse[lvl]? = some i64) (heq : d + k - 1 - lvl = off) :
    checkArg ((List.replicate k i64 ++ G) ++ GRest) i64 (.var off) = true := by
  rw [← heq]
  exact checkArg_lvl (GLocal := List.replicate k i64 ++ G) (by simp [hd]; omega)
    (rev_getElem?_rep_i64 k hget)

private theorem bodyIv64Ok_rep_i64 {w : Nat} {isTwo : Bool} {G : List Ty} :
    ∀ (k : Nat), BodyIv64Ok w isTwo G → BodyIv64Ok w isTwo (List.replicate k i64 ++ G)
  | 0, h => h
  | k + 1, h => bodyIv64Ok_cons (bodyIv64Ok_rep_i64 k h)

private theorem wfCheck_copy32B_scalar4 {rs : List Ty} {G2 GOuter : List Ty} {D : List (List Ty)}
    {srcLvl dstLvl d2 : Nat} {cont : TFlat rs}
    (hd2 : G2.length = d2) (hsrc2 : G2.reverse[srcLvl]? = some i64)
    (hdst2 : G2.reverse[dstLvl]? = some i64)
    (hcont : cont.wfCheck ((List.replicate 10 i64 ++ G2) ++ GOuter) D = true) :
    (TFlat.load i64 (.var (d2 - 1 - srcLvl))
      (.let_ (op2 (.add i64) (.var (d2 - srcLvl)) (.imm 8#64))
      (.load i64 (.var 0) (.let_ (op2 (.add i64) (.var (d2 + 2 - srcLvl)) (.imm 16#64))
        (.load i64 (.var 0) (.let_ (op2 (.add i64) (.var (d2 + 4 - srcLvl)) (.imm 24#64))
          (.load i64 (.var 0) (.store (t := i64) (.var 6) (.var (d2 + 6 - dstLvl))
            (.let_ (op2 (.add i64) (.var (d2 + 6 - dstLvl)) (.imm 8#64))
              (.store (t := i64) (.var 5) (.var 0)
                (.let_ (op2 (.add i64) (.var (d2 + 7 - dstLvl)) (.imm 16#64))
                  (.store (t := i64) (.var 4) (.var 0)
                    (.let_ (op2 (.add i64) (.var (d2 + 8 - dstLvl)) (.imm 24#64))
                      (.store (t := i64) (.var 3) (.var 0) cont)))))))))))))).wfCheck
      (G2 ++ GOuter) D = true := by
  rw [wfCheck_load_eq, wfCheck_let_eq, wfCheck_load_eq, wfCheck_let_eq, wfCheck_load_eq,
    wfCheck_let_eq, wfCheck_load_eq, wfCheck_store_eq, wfCheck_let_eq, wfCheck_store_eq,
    wfCheck_let_eq, wfCheck_store_eq, wfCheck_let_eq, wfCheck_store_eq]
  simp only [op2, checkArgs, pushTypes, Bool.and_eq_true, and_true]
  exact ⟨checkArg_lvl hd2 hsrc2,
    ⟨checkArg_lvl_rep_i64 hd2 1 (d2 - srcLvl) srcLvl hsrc2 (by omega), rfl⟩,
    checkVar_of_listGet? rfl,
    ⟨checkArg_lvl_rep_i64 hd2 3 (d2 + 2 - srcLvl) srcLvl hsrc2 (by omega), rfl⟩,
    checkVar_of_listGet? rfl,
    ⟨checkArg_lvl_rep_i64 hd2 5 (d2 + 4 - srcLvl) srcLvl hsrc2 (by omega), rfl⟩,
    checkVar_of_listGet? rfl, ⟨checkVar_of_listGet? rfl,
      checkArg_lvl_rep_i64 hd2 7 (d2 + 6 - dstLvl) dstLvl hdst2 (by omega)⟩,
    ⟨checkArg_lvl_rep_i64 hd2 7 (d2 + 6 - dstLvl) dstLvl hdst2 (by omega), rfl⟩,
    ⟨checkVar_of_listGet? rfl, checkVar_of_listGet? rfl⟩,
    ⟨checkArg_lvl_rep_i64 hd2 8 (d2 + 7 - dstLvl) dstLvl hdst2 (by omega), rfl⟩,
    ⟨checkVar_of_listGet? rfl, checkVar_of_listGet? rfl⟩,
    ⟨checkArg_lvl_rep_i64 hd2 9 (d2 + 8 - dstLvl) dstLvl hdst2 (by omega), rfl⟩,
    ⟨checkVar_of_listGet? rfl, checkVar_of_listGet? rfl⟩, hcont⟩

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
  have hLvl : ∀ (G' : List Ty) (n : Nat) (lvl : Nat) (t : Ty),
      G'.length = d2 + n → G'.reverse[lvl]? = some t →
      checkArg (G' ++ pushTypes (ivSig w isTwo) (GPre ++ GOuter)) t
        (.var (d2 + n - 1 - lvl)) = true := fun G' n lvl t hlen hget =>
    checkArg_lvl hlen hget
  split
  · rw [wfCheck_load_eq, wfCheck_let_eq, wfCheck_load_eq, wfCheck_store_eq,
      wfCheck_let_eq, wfCheck_store_eq]
    simp only [op2, checkArgs, pushTypes, Bool.and_eq_true, and_true]
    have hs1 := rev_getElem?_cons (y := v4i32) hsrc2
    have hs4 := rev_getElem?_cons (y := i64) (rev_getElem?_cons (y := v4i32)
      (rev_getElem?_cons (y := i64) hs1))
    have hd3 := rev_getElem?_cons (y := v4i32) (rev_getElem?_cons (y := i64)
      (rev_getElem?_cons (y := v4i32) hdst2))
    refine ⟨checkArg_lvl hd2 hsrc2,
      ⟨by simpa [Nat.add_sub_cancel] using hLvl (v4i32 :: G2) 1 srcLvl i64 (by simp [hd2]) hs1,
       rfl⟩,
      checkVar_of_listGet? rfl,
      ⟨checkVar_of_listGet? rfl,
       by have h := hLvl (v4i32 :: i64 :: v4i32 :: G2) 3 dstLvl i64 (by simp [hd2]) hd3
          have heq : d2 + 3 - 1 - dstLvl = d2 + 2 - dstLvl := by omega
          simpa [heq] using h⟩,
      ⟨by have h := hLvl (v4i32 :: i64 :: v4i32 :: G2) 3 dstLvl i64 (by simp [hd2]) hd3
          have heq : d2 + 3 - 1 - dstLvl = d2 + 2 - dstLvl := by omega
          simpa [heq] using h, rfl⟩,
      ⟨checkVar_of_listGet? rfl, checkVar_of_listGet? rfl⟩,
      hafter (i64 :: v4i32 :: i64 :: v4i32 :: G2) (d2 + 4) (by simp [hd2]) hs4⟩
  · exact wfCheck_copy32B_scalar4 hd2 hsrc2 hdst2 (hafter (List.replicate 10 i64 ++ G2) (d2 + 10)
      (by rw [List.length_append, List.length_replicate, hd2]; omega)
      (rev_getElem?_rep_i64 10 hsrc2))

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
    have hrest : ∀ s ∈ rest, s.Wf GOuter (numIVs isTwo) :=
      fun s hs => hsts s (List.mem_cons_of_mem _ hs)
    refine wfCheck_emitBodyAddr hd ho hok hst.1 fun G1 srcLvl d1 hd1 hsrc1 _ hok1 => ?_
    refine wfCheck_emitBodyAddr hd1 ho hok1 hst.2 fun G2 dstLvl d2 hd2 hdst2 hext2 hok2 => ?_
    have hsrc2 : G2.reverse[srcLvl]? = some i64 := hext2 srcLvl i64 hsrc1
    split
    · rw [wfCheck_load_eq, wfCheck_store_eq]; simp only [Bool.and_eq_true]
      refine ⟨checkArg_lvl hd2 hsrc2, ⟨checkVar_of_listGet? rfl, by
        simpa [Nat.add_sub_cancel] using checkArg_lvl (GLocal := i64 :: G2)
          (GRest := pushTypes (ivSig w isTwo) (GPre ++ GOuter))
          (d := d2 + 1) (by simp [hd2]) (rev_getElem?_cons hdst2)⟩,
        wfCheck_emitWideCopyStreams w isTwo useVec16 outerShift ho rest (i64 :: G2) (d2 + 1)
          (by simp [hd2]) (bodyIv64Ok_cons hok2) hrest⟩
    · split
      · rw [wfCheck_load_eq, wfCheck_store_eq]; simp only [Bool.and_eq_true]
        refine ⟨checkArg_lvl hd2 hsrc2, ⟨checkVar_of_listGet? rfl, by
          simpa [Nat.add_sub_cancel] using checkArg_lvl (GLocal := v4i32 :: G2)
            (GRest := pushTypes (ivSig w isTwo) (GPre ++ GOuter))
            (d := d2 + 1) (by simp [hd2]) (rev_getElem?_cons hdst2)⟩,
          wfCheck_emitWideCopyStreams w isTwo useVec16 outerShift ho rest (v4i32 :: G2) (d2 + 1)
            (by simp [hd2]) (bodyIv64Ok_cons hok2) hrest⟩
      · rw [wfCheck_load_eq, wfCheck_let_eq, wfCheck_load_eq, wfCheck_store_eq,
          wfCheck_let_eq, wfCheck_store_eq]
        simp only [op2, checkArgs, pushTypes, Bool.and_eq_true, and_true]
        have hsrc3 : (i64 :: G2).reverse[srcLvl]? = some i64 := rev_getElem?_cons hsrc2
        have hv0_5 : (i64 :: i64 :: i64 :: G2).reverse[d2]? = some i64 :=
          rev_getElem?_cons (rev_getElem?_cons (by simp [List.reverse_cons, hd2]))
        have hdst_5 : (i64 :: i64 :: i64 :: G2).reverse[dstLvl]? = some i64 :=
          rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons hdst2))
        have hv1_6 : (i64 :: i64 :: i64 :: i64 :: G2).reverse[d2 + 2]? = some i64 :=
          rev_getElem?_cons (by simp [List.reverse_cons, hd2])
        refine ⟨checkArg_lvl hd2 hsrc2, ⟨checkArg_lvl (by simp [hd2]) hsrc3, rfl⟩,
          checkVar_of_listGet? rfl,
          ⟨checkArg_lvl (d := d2 + 3) (by simp [hd2]) hv0_5,
           checkArg_lvl (d := d2 + 3) (by simp [hd2]) hdst_5⟩,
          ⟨checkArg_lvl (d := d2 + 3) (by simp [hd2]) hdst_5, rfl⟩,
          ⟨by
            have h := checkArg_lvl (GLocal := i64 :: i64 :: i64 :: i64 :: G2)
              (GRest := pushTypes (ivSig w isTwo) (GPre ++ GOuter)) (d := d2 + 4) (by simp [hd2])
              hv1_6
            have heq : d2 + 4 - 1 - (d2 + 2) = d2 + 1 + 2 - (d2 + 1 + 1) := by omega
            simpa [heq] using h,
           checkVar_of_listGet? rfl⟩,
          wfCheck_emitWideCopyStreams w isTwo useVec16 outerShift ho rest
            (i64 :: i64 :: i64 :: i64 :: G2) (d2 + 4) (by simp [hd2])
            (bodyIv64Ok_cons (bodyIv64Ok_cons (bodyIv64Ok_cons (bodyIv64Ok_cons hok2)))) hrest⟩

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
    have hrest : ∀ s ∈ rest, s.Wf GOuter (numIVs isTwo) :=
      fun s hs => hsts s (List.mem_cons_of_mem _ hs)
    refine wfCheck_emitBodyAddr hd ho hok hst.1 fun G1 srcLvl d1 hd1 hsrc1 _ hok1 => ?_
    refine wfCheck_emitBodyAddr hd1 ho hok1 hst.2 fun G2 dstLvl d2 hd2 hdst2 hext2 hok2 => ?_
    have hsrc2 : G2.reverse[srcLvl]? = some i64 := hext2 srcLvl i64 hsrc1
    split
    · rw [wfCheck_load_eq, wfCheck_let_eq, wfCheck_load_eq, wfCheck_store_eq,
        wfCheck_let_eq, wfCheck_store_eq]
      simp only [op2, checkArgs, pushTypes, Bool.and_eq_true, and_true]
      refine ⟨checkArg_lvl hd2 hsrc2,
        ⟨checkArg_lvl_rep_i64 hd2 1 (d2 - srcLvl) srcLvl hsrc2 (by omega), rfl⟩,
        checkVar_of_listGet? rfl,
        ⟨checkVar_of_listGet? rfl,
         checkArg_lvl_rep_i64 hd2 3 (d2 + 2 - dstLvl) dstLvl hdst2 (by omega)⟩,
        ⟨checkArg_lvl_rep_i64 hd2 3 (d2 + 2 - dstLvl) dstLvl hdst2 (by omega), rfl⟩,
        ⟨checkVar_of_listGet? rfl, checkVar_of_listGet? rfl⟩,
        wfCheck_emitWideCopyStreams4 w isTwo outerShift ho rest
          (List.replicate 4 i64 ++ G2) (d2 + 4)
          (by rw [List.length_append, List.length_replicate, hd2]; omega)
          (bodyIv64Ok_rep_i64 4 hok2) hrest⟩
    · exact wfCheck_copy32B_scalar4 hd2 hsrc2 hdst2 (wfCheck_emitWideCopyStreams4 w isTwo outerShift
        ho rest (List.replicate 10 i64 ++ G2) (d2 + 10)
        (by rw [List.length_append, List.length_replicate, hd2]; omega)
        (bodyIv64Ok_rep_i64 10 hok2) hrest)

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
  rw [wfCheck_let_eq, wfCheck_jnz_eq]
  simp only [op2, checkArgs, pushTypes, Bool.and_eq_true, and_true]
  have hLim : checkArg (pushTypes (ivSig w isTwo) (.bits w :: GPre ++ GOuter)) (.bits w)
      (.var (numIVs isTwo)) = true := by
    cases isTwo <;> exact checkVar_of_listGet? rfl
  have hCore : ∀ (GLocal : List Ty) (d : Nat), GLocal.length = d → BodyIv64Ok w isTwo GLocal →
      (match streams with
        | [st] =>
          emitWideCopySingle32B (rs := rs) w isTwo
            (cfg.useVec16 && (st.is64 || cfg.useVec16U32)) outerShift st poison? d
        | _ =>
          if cfg.useVec16 then emitWideCopyStreams w isTwo true outerShift streams d
          else emitWideCopyStreams4 w isTwo outerShift streams d).wfCheck
        (GLocal ++ pushTypes (ivSig w isTwo) ((Ty.bits w :: GPre) ++ GOuter))
        (ivSig w isTwo :: ivSig w isTwo :: DOuter) = true := by
    intro GLocal d hd hok
    cases streams with
    | nil =>
      cases cfg.useVec16
      · exact wfCheck_emitWideCopyStreams4 w isTwo outerShift ho [] GLocal d hd hok hsts
      · exact wfCheck_emitWideCopyStreams w isTwo true outerShift ho [] GLocal d hd hok hsts
    | cons st rest =>
      cases rest with
      | nil =>
        exact wfCheck_emitWideCopySingle32B w isTwo _ outerShift st poison? GLocal d hd ho hok
          (hsts st (List.mem_cons_self ..))
      | cons _ _ =>
        cases cfg.useVec16
        · exact wfCheck_emitWideCopyStreams4 w isTwo outerShift ho _ GLocal d hd hok hsts
        · exact wfCheck_emitWideCopyStreams w isTwo true outerShift ho _ GLocal d hd hok hsts
  refine ⟨⟨?_, hLim⟩, ⟨checkVar_of_listGet? rfl, ?_⟩, ?_⟩
  · simpa using checkArg_ivVarIdx (GLocal := []) (GOuter := .bits w :: GPre ++ GOuter) w isTwo 0
      rfl ivIdx
  · split
    · next hw32 =>
      have hwEq : w = 32 := beq_iff_eq.mp hw32
      subst hwEq
      cases isTwo with
      | true =>
        simp only [↓reduceIte]
        rw [wfCheck_let_eq, wfCheck_let_eq]
        simp only [op1, checkArgs, pushTypes, Bool.and_eq_true, and_true]
        refine ⟨checkArg_ivVarIdx (GLocal := [Ty.bool]) 32 true 1 rfl 0,
          checkArg_ivVarIdx (GLocal := [i64, Ty.bool]) 32 true 2 rfl 1, ?_⟩
        exact hCore [i64, i64, Ty.bool] 3 rfl ⟨Or.inl rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [wfCheck_let_eq]
        simp only [op1, checkArgs, pushTypes, Bool.and_eq_true, and_true]
        refine ⟨checkArg_ivVarIdx (GLocal := [Ty.bool]) 32 false 1 rfl 0, ?_⟩
        exact hCore [i64, Ty.bool] 2 rfl ⟨Or.inl rfl, fun _ => ⟨rfl, fun h => by cases h⟩⟩
    · next hne =>
      have hw64 : w = 64 := by
        rcases hw with h | h
        · exact absurd (beq_iff_eq.mpr h) hne
        · exact h
      subst hw64
      exact hCore [Ty.bool] 1 rfl ⟨Or.inr rfl, fun h => by omega⟩
  · exact wfCheck_mkTailJump (GLocal := [Ty.bool]) w isTwo 1 rfl

private theorem dedupIntervalPairs_mem {xs : List ((Nat × Nat) × (Nat × Nat))}
    {p : (Nat × Nat) × (Nat × Nat)} (h : p ∈ dedupIntervalPairs xs) : p ∈ xs := by
  induction xs with
  | nil => simp [dedupIntervalPairs] at h
  | cons x rest ih =>
    dsimp only [dedupIntervalPairs] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rw [List.mem_cons] at h
      rcases h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h')

private theorem wfCheck_mkWideEntryLeaf {rs : List Ty} {GLocal GOuter : List Ty}
    {DOuter : List (List Ty)} (cfg : CopyWidenConfig) {w : Nat} (hw : w = 32 ∨ w = 64)
    (isTwo : Bool) (ivIdx d : Nat) {initArgs : Tup (Arg K) (ivSig w isTwo)}
    {bound : Arg K (.bits w)} {streams : List CopyStream} {poison? : Option (BitVec 32)}
    (hd : GLocal.length = d) (hinit : checkArgs GOuter initArgs = true)
    (hbnd : checkArg GOuter (.bits w) bound = true)
    (hsts : ∀ st ∈ streams, st.Wf GOuter (numIVs isTwo)) :
    (mkWideEntryLeaf (rs := rs) cfg w isTwo ivIdx initArgs bound streams poison? d).wfCheck
      (GLocal ++ GOuter) (ivSig w isTwo :: DOuter) = true := by
  dsimp only [mkWideEntryLeaf]
  rw [wfCheck_let_eq, wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq]
  simp only [op2, checkArgs, pushTypes, Bool.and_eq_true, and_true]
  rw [wfCheck_jump_0]
  refine ⟨⟨checkArg_tArgShift_len bound d hd hbnd, rfl⟩,
    wfCheck_mkCopyWideBody cfg hw isTwo ivIdx (d + 1) (by simp [hd]) hsts,
    checkArgs_shiftTupAbove_len (GLocal := Ty.bits w :: GLocal) initArgs (d + 1) (by simp [hd])
      hinit⟩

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
  | [], GLocal, d, hd, _ => by
    dsimp only [mkPairChecksTup]; exact hpass GLocal d hd
  | ((loA, hiA), (loB, hiB)) :: rest, GLocal, d, hd, hp => by
    dsimp only [mkPairChecksTup]
    rw [wfCheck_let_eq, wfCheck_let_eq, wfCheck_let_eq, wfCheck_jnz_eq, wfCheck_jump_0]
    simp only [op2, checkArgs, pushTypes, Bool.and_eq_true, and_true]
    have h0 := hp ((loA, hiA), (loB, hiB)) (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest,
        (Ty.bool :: Ty.bool :: Ty.bool :: GLocal).reverse[p.1.1]? = some i64 ∧
        (Ty.bool :: Ty.bool :: Ty.bool :: GLocal).reverse[p.1.2]? = some i64 ∧
        (Ty.bool :: Ty.bool :: Ty.bool :: GLocal).reverse[p.2.1]? = some i64 ∧
        (Ty.bool :: Ty.bool :: Ty.bool :: GLocal).reverse[p.2.2]? = some i64 := fun p hp' =>
      let ⟨a, b, c, d⟩ := hp p (List.mem_cons_of_mem _ hp')
      ⟨rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons a)),
       rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons b)),
       rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons c)),
       rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons d))⟩
    refine ⟨⟨checkArg_lvl hd h0.2.1, checkArg_lvl hd h0.2.2.1⟩,
      ⟨by simpa [Nat.add_sub_cancel] using checkArg_lvl (GLocal := Ty.bool :: GLocal)
            (GRest := GOuter) (d := d + 1) (by simp [hd]) (rev_getElem?_cons h0.2.2.2),
       by simpa [Nat.add_sub_cancel] using checkArg_lvl (GLocal := Ty.bool :: GLocal)
            (GRest := GOuter) (d := d + 1) (by simp [hd]) (rev_getElem?_cons h0.1)⟩,
      ⟨checkVar_of_listGet? rfl, checkVar_of_listGet? rfl⟩,
      ⟨checkVar_of_listGet? rfl,
       wfCheck_mkPairChecksTup w isTwo hinit hpass rest (Ty.bool :: Ty.bool :: Ty.bool :: GLocal)
         (d + 3) (by simp [hd]) hrest⟩,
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
  rw [wfCheck_let_eq, wfCheck_let_eq, wfCheck_let_eq, wfCheck_let_eq, wfCheck_jnz_eq,
    wfCheck_jump_0]
  simp only [op2, checkArgs, pushTypes, Bool.and_eq_true, and_true]
  have hdLo1 := checkArg_lvl (GLocal := Ty.bool :: GLocal) (GRest := GOuter) (d := d + 1)
    (by simp [hd]) (rev_getElem?_cons hdLo)
  have hsLo2 := checkArg_lvl (GLocal := i64 :: Ty.bool :: GLocal) (GRest := GOuter) (d := d + 2)
    (by simp [hd]) (rev_getElem?_cons (rev_getElem?_cons hsLo))
  rw [Nat.add_sub_cancel] at hdLo1
  have heq2 : d + 2 - 1 - sLo = d + 1 - sLo := by omega
  rw [heq2] at hsLo2
  refine ⟨⟨checkArg_lvl hd hsHi, checkArg_lvl hd hdLo⟩, ⟨hdLo1, rfl⟩,
    ⟨checkVar_of_listGet? rfl, hsLo2⟩, ⟨checkVar_of_listGet? rfl, checkVar_of_listGet? rfl⟩,
    ⟨checkVar_of_listGet? rfl,
     hpass (Ty.bool :: Ty.bool :: i64 :: Ty.bool :: GLocal) (d + 4) (by simp [hd])⟩,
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
    rw [wfCheck_let_eq, wfCheck_let_eq, wfCheck_let_eq, wfCheck_let_eq, wfCheck_let_eq,
      wfCheck_jnz_eq, wfCheck_jump_0]
    simp only [op2, checkArgs, pushTypes, Bool.and_eq_true, and_true]
    have hrem2 : (i64 :: i64 :: G1).reverse[rem64Lvl]? = some i64 :=
      rev_getElem?_cons (rev_getElem?_cons (hext1 rem64Lvl i64 hrem))
    have hlo2 : (i64 :: i64 :: G1).reverse[d1 + 1]? = some i64 := by
      simp [List.reverse_cons, hd1]
    have hlo4 : (i64 :: i64 :: i64 :: i64 :: G1).reverse[d1 + 1]? = some i64 :=
      rev_getElem?_cons (rev_getElem?_cons hlo2)
    have hhi4 : (i64 :: i64 :: i64 :: i64 :: G1).reverse[d1 + 3]? = some i64 := by
      simp [List.reverse_cons, hd1]
    refine ⟨⟨hidx, rfl⟩,
      ⟨checkArg_tArgShift_len (GLocal := i64 :: G1) addr.base (d1 + 1) (by simp [hd1]) haddr.1,
       checkVar_of_listGet? rfl⟩,
      ⟨checkArg_lvl (d := d1 + 2) (by simp [hd1]) hrem2, rfl⟩,
      ⟨?_, checkVar_of_listGet? rfl⟩,
      ⟨checkArg_lvl (d := d1 + 4) (by simp [hd1]) hlo4, checkVar_of_listGet? rfl⟩,
      ⟨checkVar_of_listGet? rfl,
       hcont (Ty.bool :: i64 :: i64 :: i64 :: i64 :: G1) (d1 + 1) (d1 + 3) (d1 + 5) (by simp [hd1])
         (rev_getElem?_cons hlo4) (rev_getElem?_cons hhi4)
         (fun lvl t h => rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons
           (rev_getElem?_cons (rev_getElem?_cons (hext1 lvl t h))))))⟩,
      checkArgs_shiftTupAbove_len (GLocal := Ty.bool :: i64 :: i64 :: i64 :: i64 :: G1)
        initArgs (d1 + 5) (by simp [hd1]) hinit⟩
    · have h := checkArg_lvl (GLocal := i64 :: i64 :: i64 :: G1) (GRest := GOuter)
        (d := d1 + 3) (by simp [hd1]) (rev_getElem?_cons hlo2)
      have heq : d1 + 3 - 1 - (d1 + 1) = d1 + 2 - (d1 + 1) := by omega
      simpa [heq] using h
  cases hoff : addr.off? with
  | none =>
    exact hwith GLocal d _ hd (fun _ _ h => h) (checkArg_lvl hd (by
      simpa [Bool.and_eq_true] using hinitLvl))
  | some off =>
    have hoffWf : checkArg GOuter i64 off = true := by
      have h := haddr.2.1; rw [hoff] at h; exact h
    rw [wfCheck_let_eq]
    simp only [op2, checkArgs, pushTypes, Bool.and_eq_true, and_true]
    refine ⟨⟨checkArg_lvl hd (by simpa [Bool.and_eq_true] using hinitLvl),
      checkArg_tArgShift_len off d hd hoffWf⟩, ?_⟩
    exact hwith (i64 :: GLocal) (d + 1) (.var 0) (by simp [hd])
      (fun _ _ h => rev_getElem?_cons h) (checkVar_of_listGet? rfl)

private theorem lookupGuardInterval_mem {addr : AddrSpec} {sh : Nat}
    {seen : List ((AddrSpec × Nat) × (Nat × Nat))} {lo hi : Nat}
    (h : lookupGuardInterval addr sh seen = some (lo, hi)) :
    ((addr, sh), (lo, hi)) ∈ seen := by
  induction seen with
  | nil => cases h
  | cons e rest ih =>
    rcases e with ⟨k, v⟩
    dsimp only [lookupGuardInterval] at h
    split at h
    · next hk =>
      cases h
      have heq : k = (addr, sh) := beq_iff_eq.mp hk
      subst heq; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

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
    intro e he; rw [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨hlo, hhi⟩
    · have ⟨a, b⟩ := hseen e he; exact ⟨hext _ _ a, hext _ _ b⟩

public theorem allIdxPairs_mem {α : Type} {xs : List α} {p : α × α}
    (h : p ∈ allIdxPairs xs) : p.1 ∈ xs ∧ p.2 ∈ xs := by
  induction xs with
  | nil => simp [allIdxPairs] at h
  | cons x xs ih =>
    simp only [allIdxPairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨y, hy, rfl⟩ | h
    · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hy⟩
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
      rw [List.mem_map] at hdm; rcases hdm with ⟨dst, hd', rfl⟩
      have ⟨hs1, hs2⟩ := hsrc s hs; have ⟨hd1, hd2⟩ := hdst dst hd'
      exact ⟨hs1, hs2, hd1, hd2⟩
    · have ⟨hp1, hp2⟩ := allIdxPairs_mem hdd
      exact ⟨(hdst p.1 hp1).1, (hdst p.1 hp1).2, (hdst p.2 hp2).1, (hdst p.2 hp2).2⟩
  | st :: rest, GLocal, d, seen, srcIvs, dstIvs, hd, hrem, hi0, hi1, hseen, hsrc, hdst, hsts => by
    dsimp only [mkCopyBoundsMulti]
    have hst := hsts st (List.mem_cons_self ..)
    have hrest : ∀ s ∈ rest, s.Wf GOuter (numIVs isTwo) :=
      fun s hs => hsts s (List.mem_cons_of_mem _ hs)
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
    fun G' d' hd' => wfCheck_mkWideEntryLeaf cfg hw isTwo ivIdx d' hd' hinit hbnd hsts
  rw [wfCheck_let_eq, wfCheck_jnz_eq, wfCheck_let_eq, wfCheck_let_eq, wfCheck_jnz_eq,
    wfCheck_jump_0, wfCheck_jump_0]
  simp only [op2, checkArgs, pushTypes, Bool.and_eq_true, and_true]
  refine ⟨⟨checkArg_getIVArg w isTwo hinit ivIdx, hbnd⟩,
    ⟨checkVar_of_listGet? rfl,
     ⟨checkArg_tArgShift_len (GLocal := [Ty.bool]) bound 1 rfl hbnd,
      checkArg_tArgShift_len (GLocal := [Ty.bool]) (getIVArg w isTwo initArgs ivIdx) 1 rfl
        (checkArg_getIVArg w isTwo hinit ivIdx)⟩,
     ⟨checkVar_of_listGet? rfl, rfl⟩,
     ⟨checkVar_of_listGet? rfl, ?_⟩,
     checkArgs_shiftTupAbove_len (GLocal := [Ty.bool, .bits w, Ty.bool]) initArgs 3 rfl hinit⟩,
    checkArgs_shiftTupAbove_len (GLocal := [Ty.bool]) initArgs 1 rfl hinit⟩
  split
  · next hw32 =>
    subst hw32; rw [wfCheck_let_eq, wfCheck_let_eq]
    simp only [op1, checkArgs, pushTypes, Bool.and_eq_true, and_true]
    refine ⟨checkVar_of_listGet? rfl, checkArg_tArgShift_len
      (GLocal := [i64, Ty.bool, i32, Ty.bool]) _ 4 rfl (checkArg_getIVArg 32 isTwo hinit 0), ?_⟩
    cases isTwo with
    | true =>
      simp only [↓reduceIte]
      rw [wfCheck_let_eq, wfCheck_let_eq, wfCheck_let_eq, wfCheck_jnz_eq, wfCheck_jump_0]
      simp only [checkArgs, pushTypes, Bool.and_eq_true, and_true]
      refine ⟨checkArg_tArgShift_len (GLocal := [i64, i64, Ty.bool, i32, Ty.bool]) _ 5 rfl
          (checkArg_getIVArg 32 true hinit 1),
        ⟨by split <;> exact checkVar_of_listGet? rfl, checkVar_of_listGet? rfl⟩,
        ⟨checkVar_of_listGet? rfl, rfl⟩,
        ⟨checkVar_of_listGet? rfl, wfCheck_mkCopyBounds
          (GLocal := [Ty.bool, i64, i64, i64, i64, Ty.bool, i32, Ty.bool])
          32 true 3 4 5 streams 8 rfl hinit rfl rfl (fun _ => rfl) hsts hpass⟩,
        checkArgs_shiftTupAbove_len
          (GLocal := [Ty.bool, i64, i64, i64, i64, Ty.bool, i32, Ty.bool]) initArgs 8 rfl hinit⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact wfCheck_mkCopyBounds (GLocal := [i64, i64, Ty.bool, i32, Ty.bool])
        32 false 3 4 4 streams 5 rfl hinit rfl rfl (fun h => by cases h) hsts hpass
  · split
    · next hw64 =>
      subst hw64; rw [wfCheck_let_eq, wfCheck_jnz_eq, wfCheck_let_eq, wfCheck_jump_0]
      simp only [op1, checkArgs, pushTypes, Bool.and_eq_true, and_true]
      refine ⟨⟨checkVar_of_listGet? rfl, rfl⟩, ⟨checkVar_of_listGet? rfl,
        checkArg_tArgShift_len (GLocal := [Ty.bool, Ty.bool, i64, Ty.bool]) _ 4 rfl
          (checkArg_getIVArg 64 isTwo hinit 0), ?_⟩,
        checkArgs_shiftTupAbove_len
          (GLocal := [Ty.bool, Ty.bool, i64, Ty.bool]) initArgs 4 rfl hinit⟩
      cases isTwo with
      | true =>
        simp only [↓reduceIte]; rw [wfCheck_let_eq]
        simp only [checkArgs, pushTypes, Bool.and_eq_true, and_true]
        refine ⟨checkArg_tArgShift_len (GLocal := [i64, Ty.bool, Ty.bool, i64, Ty.bool]) _ 5 rfl
            (checkArg_getIVArg 64 true hinit 1),
          wfCheck_mkCopyBounds (GLocal := [i64, i64, Ty.bool, Ty.bool, i64, Ty.bool])
            64 true 1 4 5 streams 6 rfl hinit rfl rfl (fun _ => rfl) hsts hpass⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact wfCheck_mkCopyBounds (GLocal := [i64, Ty.bool, Ty.bool, i64, Ty.bool])
          64 false 1 4 4 streams 5 rfl hinit rfl rfl (fun h => by cases h) hsts hpass
    · rw [wfCheck_jump_0]
      exact checkArgs_shiftTupAbove_len (GLocal := [Ty.bool, .bits w, Ty.bool]) initArgs 3 rfl hinit

public theorem wfCheck_widenCopySingle {cfg : CopyWidenConfig} {rs : List Ty}
    {G : List Ty} {D : List (List Ty)} {ts0 : List Ty} {body k g : TFlat rs}
    {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv}
    (hBenv : BaseOffEnvWf G benv)
    (hwfB : body.wfCheck (pushTypes ts0 G) (ts0 :: D) = true)
    (hwfK : k.wfCheck G (ts0 :: D) = true)
    (h : widenCopySingle cfg ts0 body k cenv benv = some g) :
    g.wfCheck G D = true := by
  obtain ⟨is32, isTwo, isLt, ivIdx, hts, initArgs, bnd, streams, poison?, hk, hm, hCase⟩ :=
    widenCopySingle_eq_some h
  subst hts; subst hk
  have hwEq : (if is32 then 32 else 64) = 32 ∨ (if is32 then 32 else 64) = 64 := by
    cases is32 <;> simp
  rw [wfCheck_jump_eq, Bool.and_eq_true] at hwfK
  have hEmpty : SymEnvWf G [] (numIVs isTwo) #[] := ⟨rfl, fun _ h => by cases h⟩
  have hmWf := matchCopyBody_wf (GOuter := G)
    (D := ivSig (if is32 then 32 else 64) isTwo :: D) (is32 := is32) (isTwo := isTwo)
    hEmpty (by simpa using hwfB) hm
  rcases hCase with ⟨hTwo, st, rfl, rfl, hSmall⟩ | ⟨_, _, rfl⟩
  · subst hTwo
    have hSt := hmWf.2.1 st (List.mem_cons_self ..)
    exact wfCheck_trySmallDisjointCopy hBenv (by simpa [pushTypes, ivSig] using hwfB)
      hSt.1.1 hSt.2.1 hSmall
  · have hbndWf : checkArg G (.bits (if is32 then 32 else 64)) bnd = true := by
      cases is32 <;> exact hmWf.1.2.2
    rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq]
    simp only [pushTypes, Bool.and_true, Bool.and_eq_true]
    exact ⟨hwfB, wfCheck_mkCopyWideWrapper cfg hwEq isTwo isLt ivIdx hwfK.2 hbndWf hmWf.2.1⟩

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

/-! ## Section 4: Static Call-Closure Helpers (`NoCalls`, `callsOk_widenCopySingle`) -/

private def NoCalls {rs : List Ty} : TFlat rs → Prop
  | .let_ _ k | .roAddr _ k | .load _ _ k | .store _ _ k => NoCalls k
  | .jnz _ t e => NoCalls t ∧ NoCalls e
  | .jump _ _ | .ret _ | .hlt => True
  | .call .. | .callTable .. | .stackalloc .. | .exit .. => False
  | .group bs k => NoCallsB bs ∧ NoCalls k
where
  NoCallsB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Prop
    | _, .nil => True
    | _, .cons b bs => NoCalls b ∧ NoCallsB bs

private theorem callsOkTF_of_noCalls {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    ∀ (tf : TFlat rs), NoCalls tf → PassFlatKit.callsOkTF allowed exits tf
  | .let_ _ k, h | .roAddr _ k, h | .load _ _ k, h | .store _ _ k, h => callsOkTF_of_noCalls k h
  | .jnz _ t e, ⟨ht, he⟩ => ⟨callsOkTF_of_noCalls t ht, callsOkTF_of_noCalls e he⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .call .., h | .callTable .., h | .stackalloc .., h | .exit .., h => False.elim h
  | .group bs k, ⟨hbs, hk⟩ => ⟨callsOkBs_of_noCalls bs hbs, callsOkTF_of_noCalls k hk⟩
where
  callsOkBs_of_noCalls {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
      ∀ {sig : List (List Ty)} (bs : TBlocks rs sig),
        NoCalls.NoCallsB bs → PassFlatKit.callsOkBs allowed exits bs
    | _, .nil, _ => trivial
    | _, .cons b bs, h =>
      ⟨callsOkTF_of_noCalls b h.1, callsOkBs_of_noCalls bs h.2⟩

private theorem noCalls_mkStepJump {rs : List Ty} (w : Nat) (isTwo : Bool) (d step : Nat) :
    NoCalls (mkStepJump (rs := rs) w isTwo d step) := by cases isTwo <;> trivial

private theorem noCalls_mkTailJump {rs : List Ty} (w : Nat) (isTwo : Bool) (d : Nat) :
    NoCalls (mkTailJump (rs := rs) w isTwo d) := by cases isTwo <;> trivial

private theorem noCalls_emitBodyAddr {rs : List Ty} (w : Nat) (isTwo : Bool) (outerShift : Nat)
    (addr : AddrSpec) (sh d : Nat) {cont : Nat → Nat → TFlat rs}
    (hc : ∀ p d', NoCalls (cont p d')) :
    NoCalls (emitBodyAddr w isTwo outerShift addr sh d cont) := by
  dsimp only [emitBodyAddr]
  cases addr.off? <;> exact hc _ _

private theorem noCalls_emitPoison32B {rs : List Ty} (srcLvl d : Nat) (c : BitVec 32)
    {cont : Nat → TFlat rs} (hc : NoCalls (cont (d + 3))) :
    NoCalls (emitPoison32B srcLvl d c cont) := hc

private theorem noCalls_emitWideCopySingle32B {rs : List Ty} (w : Nat) (isTwo useVec : Bool)
    (outerShift : Nat) (st : CopyStream) (poison? : Option (BitVec 32)) (d : Nat) :
    NoCalls (emitWideCopySingle32B (rs := rs) w isTwo useVec outerShift st poison? d) := by
  dsimp only [emitWideCopySingle32B]
  refine noCalls_emitBodyAddr _ _ _ _ _ _ fun _ _ => noCalls_emitBodyAddr _ _ _ _ _ _ fun _ _ => ?_
  split <;> (dsimp only [NoCalls]; cases poison? with
    | none => exact noCalls_mkStepJump w isTwo _ _
    | some c => exact noCalls_emitPoison32B _ _ c (noCalls_mkStepJump w isTwo _ _))

private theorem noCalls_emitWideCopyStreams {rs : List Ty} (w : Nat) (isTwo useVec16 : Bool)
    (outerShift : Nat) :
    ∀ (streams : List CopyStream) (d : Nat),
      NoCalls (emitWideCopyStreams (rs := rs) w isTwo useVec16 outerShift streams d)
  | [], d => noCalls_mkStepJump w isTwo d 2
  | st :: rest, d => by
    dsimp only [emitWideCopyStreams]
    refine noCalls_emitBodyAddr _ _ _ _ _ _ fun _ _ =>
      noCalls_emitBodyAddr _ _ _ _ _ _ fun _ _ => ?_
    split
    · exact noCalls_emitWideCopyStreams w isTwo useVec16 outerShift rest _
    · split <;> exact noCalls_emitWideCopyStreams w isTwo useVec16 outerShift rest _

private theorem noCalls_emitWideCopyStreams4 {rs : List Ty} (w : Nat) (isTwo : Bool)
    (outerShift : Nat) :
    ∀ (streams : List CopyStream) (d : Nat),
      NoCalls (emitWideCopyStreams4 (rs := rs) w isTwo outerShift streams d)
  | [], d => noCalls_mkStepJump w isTwo d 4
  | st :: rest, d => by
    dsimp only [emitWideCopyStreams4]
    refine noCalls_emitBodyAddr _ _ _ _ _ _ fun _ _ =>
      noCalls_emitBodyAddr _ _ _ _ _ _ fun _ _ => ?_
    split <;> exact noCalls_emitWideCopyStreams4 w isTwo outerShift rest _

private theorem noCalls_mkCopyWideBody {rs : List Ty} (cfg : CopyWidenConfig) (w : Nat)
    (isTwo : Bool) (ivIdx outerShift : Nat) (streams : List CopyStream)
    (poison? : Option (BitVec 32)) :
    NoCalls (mkCopyWideBody (rs := rs) cfg w isTwo ivIdx outerShift streams poison?) := by
  have hArms : ∀ (b : Bool) (d : Nat),
      NoCalls (match streams with
        | [st] => emitWideCopySingle32B (rs := rs) w b
            (cfg.useVec16 && (st.is64 || cfg.useVec16U32)) outerShift st poison? d
        | _ => if cfg.useVec16 then emitWideCopyStreams (rs := rs) w b true outerShift streams d
          else emitWideCopyStreams4 (rs := rs) w b outerShift streams d) := by
    intro b d
    have hGen : ∀ sts, NoCalls (if cfg.useVec16 then
        emitWideCopyStreams (rs := rs) w b true outerShift sts d
      else emitWideCopyStreams4 (rs := rs) w b outerShift sts d) := fun sts => by
      cases h : cfg.useVec16 with
      | false =>
        rw [ite_eq_right (by simp)]; exact noCalls_emitWideCopyStreams4 w b outerShift sts d
      | true =>
        rw [ite_eq_left (by simp)]; exact noCalls_emitWideCopyStreams w b true outerShift sts d
    cases streams with
    | nil => exact hGen []
    | cons st rest => cases rest with
      | nil => exact noCalls_emitWideCopySingle32B w b _ outerShift st poison? d
      | cons _ _ => exact hGen _
  dsimp only [mkCopyWideBody]
  refine ⟨?_, noCalls_mkTailJump w isTwo 1⟩
  split
  · cases isTwo with
    | false => exact hArms false _
    | true => exact hArms true _
  · exact hArms isTwo 1

private theorem noCalls_mkWideEntryLeaf {rs : List Ty} (cfg : CopyWidenConfig) (w : Nat)
    (isTwo : Bool) (ivIdx : Nat) (initArgs : Tup (Arg K) (ivSig w isTwo))
    (bound : Arg K (.bits w)) (streams : List CopyStream) (poison? : Option (BitVec 32))
    (d : Nat) :
    NoCalls (mkWideEntryLeaf (rs := rs) cfg w isTwo ivIdx initArgs bound streams poison? d) :=
  ⟨⟨noCalls_mkCopyWideBody cfg w isTwo ivIdx (d + 1) streams poison?, trivial⟩, trivial⟩

private theorem noCalls_mkPairChecksTup {rs : List Ty} (w : Nat) (isTwo : Bool)
    (initArgs : Tup (Arg K) (ivSig w isTwo)) {onPass : Nat → TFlat rs}
    (hp : ∀ d, NoCalls (onPass d)) :
    ∀ (pairs : List ((Nat × Nat) × (Nat × Nat))) (d : Nat),
      NoCalls (mkPairChecksTup (rs := rs) w isTwo initArgs onPass pairs d)
  | [], d => hp d
  | _ :: rest, d => ⟨noCalls_mkPairChecksTup w isTwo initArgs hp rest (d + 3), trivial⟩

private theorem noCalls_mkForwardCheckTup {rs : List Ty} (w : Nat) (isTwo : Bool)
    (initArgs : Tup (Arg K) (ivSig w isTwo)) {onPass : Nat → TFlat rs}
    (hp : ∀ d, NoCalls (onPass d)) (sLo sHi dLo d : Nat) :
    NoCalls (mkForwardCheckTup (rs := rs) w isTwo initArgs onPass sLo sHi dLo d) :=
  ⟨hp (d + 4), trivial⟩

private theorem noCalls_emitGuardInterval {rs : List Ty} (w : Nat) (isTwo : Bool)
    (initArgs : Tup (Arg K) (ivSig w isTwo)) (r i0 i1 : Nat) (addr : AddrSpec) (sh d : Nat)
    {cont : Nat → Nat → Nat → TFlat rs} (hc : ∀ a b c, NoCalls (cont a b c)) :
    NoCalls (emitGuardInterval w isTwo initArgs r i0 i1 addr sh d cont) := by
  dsimp only [emitGuardInterval]
  cases addr.off? <;> exact ⟨hc _ _ _, trivial⟩

private theorem noCalls_emitGuardIntervalCached {rs : List Ty} (w : Nat) (isTwo : Bool)
    (initArgs : Tup (Arg K) (ivSig w isTwo)) (r i0 i1 : Nat) (addr : AddrSpec) (sh d : Nat)
    (seen : List ((AddrSpec × Nat) × (Nat × Nat)))
    {cont : Nat → Nat → Nat → List ((AddrSpec × Nat) × (Nat × Nat)) → TFlat rs}
    (hc : ∀ a b c s, NoCalls (cont a b c s)) :
    NoCalls (emitGuardIntervalCached w isTwo initArgs r i0 i1 addr sh d seen cont) := by
  dsimp only [emitGuardIntervalCached]
  cases lookupGuardInterval addr sh seen with
  | some p => exact hc p.1 p.2 d seen
  | none => exact noCalls_emitGuardInterval _ _ _ _ _ _ _ _ _ fun a b c => hc a b c _

private theorem noCalls_mkCopyBoundsMulti {rs : List Ty} (w : Nat) (isTwo : Bool)
    (initArgs : Tup (Arg K) (ivSig w isTwo)) {onPass : Nat → TFlat rs}
    (hp : ∀ d, NoCalls (onPass d)) (r i0 i1 : Nat) :
    ∀ (streams : List CopyStream) (d : Nat) (seen : List ((AddrSpec × Nat) × (Nat × Nat)))
      (srcIvs dstIvs : List (Nat × Nat)),
      NoCalls (mkCopyBoundsMulti (rs := rs) w isTwo initArgs onPass r i0 i1
        streams d seen srcIvs dstIvs)
  | [], d, _, _, _ => noCalls_mkPairChecksTup w isTwo initArgs hp _ d
  | _ :: rest, _d, seen, srcIvs, dstIvs =>
    noCalls_emitGuardIntervalCached _ _ _ _ _ _ _ _ _ seen fun sLo sHi _ seen1 =>
    noCalls_emitGuardIntervalCached _ _ _ _ _ _ _ _ _ seen1 fun dLo dHi d2 seen2 =>
      noCalls_mkCopyBoundsMulti w isTwo initArgs hp r i0 i1 rest d2 seen2
        ((sLo, sHi) :: srcIvs) ((dLo, dHi) :: dstIvs)

private theorem noCalls_mkCopyBounds {rs : List Ty} (w : Nat) (isTwo : Bool)
    (initArgs : Tup (Arg K) (ivSig w isTwo)) {onPass : Nat → TFlat rs}
    (hp : ∀ d, NoCalls (onPass d)) (r i0 i1 : Nat) (streams : List CopyStream) (d : Nat) :
    NoCalls (mkCopyBounds (rs := rs) w isTwo initArgs onPass r i0 i1 streams d) := by
  dsimp only [mkCopyBounds]
  cases streams with
  | nil => exact noCalls_mkCopyBoundsMulti w isTwo initArgs hp r i0 i1 [] d [] [] []
  | cons st rest => cases rest with
    | nil =>
      exact noCalls_emitGuardInterval _ _ _ _ _ _ _ _ _ fun sLo sHi _ =>
        noCalls_emitGuardInterval _ _ _ _ _ _ _ _ _ fun dLo _ d2 =>
          noCalls_mkForwardCheckTup w isTwo initArgs hp sLo sHi dLo d2
    | cons _ _ => exact noCalls_mkCopyBoundsMulti w isTwo initArgs hp r i0 i1 _ d [] [] []

private theorem noCalls_mkCopyWideWrapper {rs : List Ty} (cfg : CopyWidenConfig) (w : Nat)
    (isTwo isLt : Bool) (ivIdx : Nat) (initArgs : Tup (Arg K) (ivSig w isTwo))
    (bound : Arg K (.bits w)) (streams : List CopyStream) (poison? : Option (BitVec 32)) :
    NoCalls
      (mkCopyWideWrapper (rs := rs) cfg w isTwo isLt ivIdx initArgs bound streams poison?) := by
  dsimp only [mkCopyWideWrapper]
  have hp := noCalls_mkWideEntryLeaf (rs := rs) cfg w isTwo ivIdx initArgs bound streams poison?
  refine ⟨⟨?_, trivial⟩, trivial⟩
  split
  · cases isTwo
    · exact noCalls_mkCopyBounds _ _ _ hp _ _ _ _ _
    · exact ⟨noCalls_mkCopyBounds _ _ _ hp _ _ _ _ _, trivial⟩
  · split
    · refine ⟨?_, trivial⟩
      cases isTwo <;> exact noCalls_mkCopyBounds _ _ _ hp _ _ _ _ _
    · trivial

private theorem callsOkTF_widenCopySingle {allowed : List SigEntry} {exits : List Sym}
    {cfg : CopyWidenConfig} {rs : List Ty} {ts0 : List Ty} {body k g : TFlat rs}
    {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv}
    (hb : PassFlatKit.callsOkTF allowed exits body)
    (h : widenCopySingle cfg ts0 body k cenv benv = some g) :
    PassFlatKit.callsOkTF allowed exits g := by
  obtain ⟨is32, isTwo, isLt, ivIdx, hts, initArgs, bnd, streams, poison?, hk, _, hCase⟩ :=
    widenCopySingle_eq_some h
  subst hts; subst hk
  rcases hCase with ⟨_, st, rfl, rfl, hSmall⟩ | ⟨_, _, rfl⟩
  · exact callsOk_trySmallDisjointCopy hb hSmall
  · exact ⟨⟨hb, trivial⟩, callsOkTF_of_noCalls _
      (noCalls_mkCopyWideWrapper cfg (if is32 then 32 else 64) isTwo isLt ivIdx initArgs bnd
        streams poison?)⟩

public theorem widenFillVec16Single_eq_some {cfg : CopyWidenConfig} {rs : List Ty}
    {ts0 : List Ty} {body k g : TFlat rs}
    (h : widenFillVec16Single cfg ts0 body k = some g) :
    ∃ (sp : FillVec16Spec) (initArg : Arg K (.bits sp.w)),
      ts0 = [.bits sp.w] ∧ k = .jump (ts := [.bits sp.w]) 0 (initArg, ()) ∧
      matchFillVec16Header sp.w 0 body = some sp ∧
      g = letBindTup (ts := [.bits sp.w]) (initArg, ()) 0
        (buildFillVec16Entry sp initArg
          (buildFillVec16Body sp (1 + sp.hdrDepth + sp.preDepth + 2) 1 body)
          (1 + sp.hdrDepth + sp.preDepth + 2) body) := by
  dsimp only [widenFillVec16Single] at h
  by_cases hnv : (!cfg.useVec16) = true
  · rw [ite_eq_left hnv] at h; cases h
  · rw [ite_eq_right hnv] at h; unfold widenFillVec16Single.match_3 at h
    cases ts0 with
    | nil => dsimp only [copyStride._sparseCasesOn_2] at h; cases h
    | cons t0 tl0 =>
      cases t0 <;> cases tl0 <;> dsimp only [copyStride._sparseCasesOn_1,
        copyStride._sparseCasesOn_2, argToSym._sparseCasesOn_1] at h <;> first | cases h | skip
      case bits.nil w =>
        cases k with
        | jump j argsK =>
          dsimp only [matchStepTail._sparseCasesOn_8] at h
          rename_i tsK
          cases tsK with
          | nil => dsimp only [copyStride._sparseCasesOn_1] at h; cases h
          | cons tK tlK =>
            cases tK <;> cases tlK <;> dsimp only [copyStride._sparseCasesOn_1,
              copyStride._sparseCasesOn_2, argToSym._sparseCasesOn_1] at h <;> first
              | cases h | skip
            case bits.nil w' =>
              cases j with
              | succ _ => rw [dite_eq_right (Nat.succ_ne_zero _)] at h; cases h
              | zero =>
                rcases argsK with ⟨initArg, ⟨⟩⟩
                rw [dite_eq_left rfl] at h; dsimp only at h
                by_cases hwCond : ((w == 32 || w == 64) && w' == w) = true
                · rw [dite_eq_left hwCond] at h
                  have hw : w' = w := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hwCond |>.2)
                  subst hw
                  cases hm : matchFillVec16Header w' 0 body with
                  | none => rw [hm] at h; cases h
                  | some sp =>
                    rw [hm] at h; dsimp only at h
                    by_cases hsp : sp.w = w'
                    · rw [dite_eq_left hsp] at h
                      cases sp with
                      | mk w0 hd pd pi f64 hn ii st =>
                        dsimp only at hsp; subst hsp; cases h
                        exact ⟨⟨w0, hd, pd, pi, f64, hn, ii, st⟩, initArg, rfl, rfl, hm, rfl⟩
                    · rw [dite_eq_right hsp] at h; cases h
                · rw [dite_eq_right hwCond] at h; cases h
        | _ =>
          rw [matchStepTail._sparseCasesOn_8.else_eq _ _ _
            (by dsimp only [TFlat.ctorIdx, Nat.hasNotBit]; exact Nat.ne_of_beq_eq_false rfl)] at h
          cases h

private theorem noCalls_of_noCallsBool {rs : List Ty} :
    ∀ (tf : TFlat rs), noCallsBool tf = true → NoCalls tf
  | .let_ _ k, h | .roAddr _ k, h | .load _ _ k, h | .store _ _ k, h =>
    noCalls_of_noCallsBool k h
  | .jnz _ t e, h => by
    dsimp only [noCallsBool] at h; rw [Bool.and_eq_true] at h
    exact ⟨noCalls_of_noCallsBool t h.1, noCalls_of_noCallsBool e h.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .call .., h | .callTable .., h | .stackalloc .., h | .exit .., h => by cases h
  | .group bs k, h => by
    dsimp only [noCallsBool] at h; rw [Bool.and_eq_true] at h
    exact ⟨noCallsB_of_noCallsBoolB bs h.1, noCalls_of_noCallsBool k h.2⟩
where
  noCallsB_of_noCallsBoolB {rs : List Ty} :
      ∀ {sig : List (List Ty)} (bs : TBlocks rs sig), noCallsBoolB bs = true → NoCalls.NoCallsB bs
    | _, .nil, _ => trivial
    | _, .cons b bs, h => by
      dsimp only [noCallsBoolB] at h; rw [Bool.and_eq_true] at h
      exact ⟨noCalls_of_noCallsBool b h.1, noCallsB_of_noCallsBoolB bs h.2⟩

private theorem noCalls_shiftTFlat {rs : List Ty} (cut k : Nat) :
    ∀ (tf : TFlat rs), NoCalls tf → NoCalls (shiftTFlat cut k tf)
  | .let_ (ts := ts) _ c, h => by
    unfold shiftTFlat; exact noCalls_shiftTFlat (cut + ts.length) k c h
  | .roAddr _ c, h => by unfold shiftTFlat; exact noCalls_shiftTFlat (cut + 1) k c h
  | .load _ _ c, h => by unfold shiftTFlat; exact noCalls_shiftTFlat (cut + 1) k c h
  | .store _ _ c, h => by unfold shiftTFlat; exact noCalls_shiftTFlat cut k c h
  | .jnz _ t e, h => by
    unfold shiftTFlat; exact ⟨noCalls_shiftTFlat cut k t h.1, noCalls_shiftTFlat cut k e h.2⟩
  | .jump _ _, _ => by unfold shiftTFlat; trivial
  | .ret _, _ => by unfold shiftTFlat; trivial
  | .hlt, _ => by unfold shiftTFlat; trivial
  | .call .., h | .callTable .., h | .stackalloc .., h => False.elim h
  | .exit .., h => False.elim h
  | .group bs c, h => by
    unfold shiftTFlat; exact ⟨noCallsB_shiftTBlocks cut k bs h.1, noCalls_shiftTFlat cut k c h.2⟩
where
  noCallsB_shiftTBlocks {rs : List Ty} (cut k : Nat) :
      ∀ {sig : List (List Ty)} (bs : TBlocks rs sig),
        NoCalls.NoCallsB bs → NoCalls.NoCallsB (shiftTBlocks cut k bs)
    | _, .nil, _ => by unfold shiftTBlocks; trivial
    | _, .cons (ts := ts) b bs, h => by
      unfold shiftTBlocks; dsimp only [NoCalls.NoCallsB] at h ⊢
      exact ⟨noCalls_shiftTFlat (cut + ts.length) k b h.1, noCallsB_shiftTBlocks cut k bs h.2⟩

private theorem noCalls_unshiftLabelsTFlat {rs : List Ty} (dl : Nat) :
    ∀ (tf : TFlat rs), NoCalls tf → NoCalls (unshiftLabelsTFlat dl tf)
  | .let_ _ c, h => by unfold unshiftLabelsTFlat; exact noCalls_unshiftLabelsTFlat dl c h
  | .roAddr _ c, h => by unfold unshiftLabelsTFlat; exact noCalls_unshiftLabelsTFlat dl c h
  | .load _ _ c, h => by unfold unshiftLabelsTFlat; exact noCalls_unshiftLabelsTFlat dl c h
  | .store _ _ c, h => by unfold unshiftLabelsTFlat; exact noCalls_unshiftLabelsTFlat dl c h
  | .jnz _ t e, h => by
    unfold unshiftLabelsTFlat
    exact ⟨noCalls_unshiftLabelsTFlat dl t h.1, noCalls_unshiftLabelsTFlat dl e h.2⟩
  | .jump _ _, _ => by unfold unshiftLabelsTFlat; trivial
  | .ret _, _ => by unfold unshiftLabelsTFlat; trivial
  | .hlt, _ => by unfold unshiftLabelsTFlat; trivial
  | .call .., h | .callTable .., h | .stackalloc .., h => False.elim h
  | .exit .., h => False.elim h
  | .group (sig := sig) bs c, h => by
    unfold unshiftLabelsTFlat
    exact ⟨noCallsB_unshiftLabelsTBlocks (dl + sig.length) bs h.1,
      noCalls_unshiftLabelsTFlat (dl + sig.length) c h.2⟩
where
  noCallsB_unshiftLabelsTBlocks {rs : List Ty} (dl : Nat) :
      ∀ {sig : List (List Ty)} (bs : TBlocks rs sig),
        NoCalls.NoCallsB bs → NoCalls.NoCallsB (unshiftLabelsTBlocks dl bs)
    | _, .nil, _ => by unfold unshiftLabelsTBlocks; trivial
    | _, .cons b bs, h => by
      unfold unshiftLabelsTBlocks; dsimp only [NoCalls.NoCallsB] at h ⊢
      exact ⟨noCalls_unshiftLabelsTFlat dl b h.1, noCallsB_unshiftLabelsTBlocks dl bs h.2⟩

private theorem noCalls_letBindTup {rs : List Ty} :
    ∀ {ts : List Ty} (args : Tup (Arg K) ts) (d : Nat) {body : TFlat rs},
      NoCalls body → NoCalls (letBindTup args d body)
  | [], (), _, _, h => h
  | _ :: _, (_, rest), d, _, h => noCalls_letBindTup rest (d + 1) h

private theorem noCalls_mkV4i32StoreChainGo {rs : List Ty} (vfill0 ptr0 : Nat) :
    ∀ (m r : Nat) {tail : TFlat rs}, NoCalls tail →
      NoCalls (mkV4i32StoreChainGo vfill0 ptr0 m r tail)
  | _, 0, _, h => h
  | m, r + 1, _, h => noCalls_mkV4i32StoreChainGo vfill0 ptr0 (m + 1) r h

private theorem noCalls_mkV4i32StoreChain {rs : List Ty} (vfill0 ptr0 halfN : Nat)
    {tail : TFlat rs} (h : NoCalls tail) :
    NoCalls (mkV4i32StoreChain vfill0 ptr0 halfN tail) := by
  cases halfN with | zero => trivial | succ r => exact noCalls_mkV4i32StoreChainGo vfill0 ptr0 1 r h

private theorem noCalls_buildFillVec16Prefix {rs : List Ty} (sp : FillVec16Spec)
    (extraDepth : Nat) :
    ∀ (cut : Nat) (t : TFlat rs), NoCalls (buildFillVec16Prefix sp extraDepth cut t)
  | cut, .let_ (ts := ts) _ k => noCalls_buildFillVec16Prefix sp extraDepth (cut + ts.length) k
  | cut, .roAddr .. | cut, .load .. | cut, .store .. | cut, .call .. | cut, .callTable ..
  | cut, .stackalloc .. | cut, .jnz .. | cut, .jump .. | cut, .ret .. | cut, .exit ..
  | cut, .hlt | cut, .group .. =>
    noCalls_mkV4i32StoreChain cut sp.ptrIdx sp.halfN trivial

private theorem noCalls_buildFillVec16Body {rs : List Ty} {w : Nat} {sp : FillVec16Spec}
    (extraDepth : Nat) :
    ∀ (cut hdrDepth : Nat) (body : TFlat rs),
      matchFillVec16Header w hdrDepth body = some sp →
      NoCalls (buildFillVec16Body sp extraDepth cut body)
  | cut, hdrDepth, .let_ (ts := ts) _ k, hm => by
    dsimp only [matchFillVec16Header] at hm; split at hm
    · exact noCalls_buildFillVec16Body extraDepth (cut + ts.length) (hdrDepth + ts.length) k hm
    · cases hm
  | cut, _, .jnz _ t e, hm => by
    dsimp only [matchFillVec16Header] at hm; split at hm
    · next hcond =>
      exact ⟨noCalls_buildFillVec16Prefix sp extraDepth cut t,
        noCalls_shiftTFlat cut extraDepth e
          (noCalls_of_noCallsBool e (Bool.and_eq_true _ _ |>.mp hcond).2)⟩
    · cases hm
  | _, _, .roAddr .., hm | _, _, .load .., hm | _, _, .store .., hm | _, _, .call .., hm
  | _, _, .callTable .., hm | _, _, .stackalloc .., hm | _, _, .jump .., hm | _, _, .ret .., hm
  | _, _, .exit .., hm | _, _, .hlt, hm | _, _, .group .., hm => by
    dsimp only [matchFillVec16Header] at hm; cases hm

private theorem noCalls_buildFillVec16EntryPrefix {rs : List Ty} (sp : FillVec16Spec)
    (initArg : Arg K (.bits sp.w)) {vecBody : TFlat rs} (extraDepth : Nat)
    (hv : NoCalls vecBody) :
    ∀ (t : TFlat rs), NoCalls (buildFillVec16EntryPrefix sp initArg vecBody extraDepth t)
  | .let_ _ k => noCalls_buildFillVec16EntryPrefix sp initArg extraDepth hv k
  | .roAddr .. | .load .. | .store .. | .call .. | .callTable .. | .stackalloc ..
  | .jnz .. | .jump .. | .ret .. | .exit .. | .hlt | .group .. => ⟨⟨hv, trivial⟩, trivial⟩

private theorem noCalls_buildFillVec16Entry {rs : List Ty} {w : Nat} {sp : FillVec16Spec}
    (initArg : Arg K (.bits sp.w)) {vecBody : TFlat rs} (extraDepth : Nat)
    (hv : NoCalls vecBody) :
    ∀ (hdrDepth : Nat) (body : TFlat rs),
      matchFillVec16Header w hdrDepth body = some sp →
      NoCalls (buildFillVec16Entry sp initArg vecBody extraDepth body)
  | hdrDepth, .let_ (ts := ts) _ k, hm => by
    dsimp only [matchFillVec16Header] at hm; split at hm
    · exact noCalls_buildFillVec16Entry initArg extraDepth hv (hdrDepth + ts.length) k hm
    · cases hm
  | _, .jnz _ t e, hm => by
    dsimp only [matchFillVec16Header] at hm; split at hm
    · next hcond =>
      exact ⟨noCalls_buildFillVec16EntryPrefix sp initArg extraDepth hv t,
        noCalls_unshiftLabelsTFlat 0 e
          (noCalls_of_noCallsBool e (Bool.and_eq_true _ _ |>.mp hcond).2)⟩
    · cases hm
  | _, .roAddr .., hm | _, .load .., hm | _, .store .., hm | _, .call .., hm
  | _, .callTable .., hm | _, .stackalloc .., hm | _, .jump .., hm | _, .ret .., hm
  | _, .exit .., hm | _, .hlt, hm | _, .group .., hm => by
    dsimp only [matchFillVec16Header] at hm; cases hm

private theorem callsOkTF_widenFillVec16Single {allowed : List SigEntry} {exits : List Sym}
    {cfg : CopyWidenConfig} {rs : List Ty} {ts0 : List Ty} {body k g : TFlat rs}
    (h : widenFillVec16Single cfg ts0 body k = some g) :
    PassFlatKit.callsOkTF allowed exits g := by
  obtain ⟨sp, initArg, rfl, rfl, hm, rfl⟩ := widenFillVec16Single_eq_some h
  apply callsOkTF_of_noCalls
  have hv := noCalls_buildFillVec16Body (1 + sp.hdrDepth + sp.preDepth + 2) 1 0 body hm
  exact noCalls_letBindTup (ts := [.bits sp.w]) (initArg, ()) 0
    (noCalls_buildFillVec16Entry initArg (1 + sp.hdrDepth + sp.preDepth + 2) hv 0 body hm)

mutual
private theorem callsOkTF_copyWidenTFAux (cfg : CopyWidenConfig)
    {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    ∀ (cenv : ZeroPeel.ConstEnv) (benv : BaseOffEnv) (tf : TFlat rs),
      PassFlatKit.callsOkTF allowed exits tf →
      PassFlatKit.callsOkTF allowed exits (copyWidenTFAux cfg cenv benv tf)
  | _, _, .let_ _ k, h | _, _, .roAddr _ k, h
  | _, _, .load _ _ k, h | _, _, .store _ _ k, h =>
    callsOkTF_copyWidenTFAux cfg _ _ k h
  | cenv, benv, .call _ _ _ k _, h => ⟨h.1, callsOkTF_copyWidenTFAux cfg _ _ k h.2⟩
  | cenv, benv, .callTable _ _ _ _ k, h => ⟨h.1, callsOkTF_copyWidenTFAux cfg _ _ k h.2⟩
  | cenv, benv, .stackalloc _ _ _ body k, h =>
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
            dsimp only [copyWidenBsAux, PassFlatKit.callsOkBs] at hbs'
            rw [copyWidenTFAux_group_single]
            dsimp only
            cases hw : widenCopySingle cfg ts0 _ _ cenv benv with
            | some g => exact callsOkTF_widenCopySingle hbs'.1 hw
            | none =>
              cases hf : widenFillVec16Single cfg ts0 _ _ with
              | some g => exact callsOkTF_widenFillVec16Single hf
              | none =>
                cases hn : tryNormSmallFillSingle cenv benv ts0 _ _ with
                | some g => exact callsOk_tryNormSmallFillSingle hbs'.1 hn
                | none =>
                  cases hs : ZeroPeel.trySmallConstFillSingle 8 cenv ts0 _ _ with
                  | some g => exact callsOk_trySmallConstFillSingle hbs'.1 hs
                  | none => exact ⟨⟨hbs'.1, trivial⟩, hk'⟩

private theorem callsOkTF_copyWidenBsAux (cfg : CopyWidenConfig)
    {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    ∀ (cenv : ZeroPeel.ConstEnv) (benv : BaseOffEnv) {sig : List (List Ty)} (bs : TBlocks rs sig),
      PassFlatKit.callsOkBs allowed exits bs →
      PassFlatKit.callsOkBs allowed exits (copyWidenBsAux cfg cenv benv bs)
  | _, _, _, .nil, _ => trivial
  | cenv, benv, _, .cons b bs, h =>
    ⟨callsOkTF_copyWidenTFAux cfg _ _ b h.1, callsOkTF_copyWidenBsAux cfg cenv benv bs h.2⟩
end

private theorem callsOkTF_copyWidenTF (cfg : CopyWidenConfig)
    {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} (tf : TFlat rs)
    (h : PassFlatKit.callsOkTF allowed exits tf) :
    PassFlatKit.callsOkTF allowed exits (copyWidenTF cfg tf) :=
  callsOkTF_copyWidenTFAux cfg #[] #[] tf h

end CopyWiden

/-- Static call-closure preservation for `Func.copyWidenWith`. -/
public theorem Func.copyWidenWith_callsOk (cfg : CopyWidenConfig := {})
    {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((f.copyWidenWith cfg) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  dsimp only [Func.copyWidenWith]
  split
  · dsimp only [denoteFunc]
    have hSyn := (PassFlatKit.callsOkTF_reify_iff (allowed := allowed) (exits := exits) hf).2 hc
    exact PassFlatKit.callsOkTF_denote _ (CopyWiden.callsOkTF_copyWidenTF cfg _ hSyn) _ _
  · exact hc

end LeanQbe.T
