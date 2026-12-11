module

public import LeanQbe.T.CopyWiden
public import LeanQbe.T.CopyWidenLemmas0
public import LeanQbe.T.CopyWidenLemmas1
import LeanQbe.T.ZeroPeelLemmas4
import LeanQbe.T.GroupLfpLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.PassFlatKit
import Kraken.Mem

/-!
# Soundness Helpers for `CopyWiden` (Part 2: Shared WP, Single-Stream 32B & Forward-Overlap)

Proves:
1. Shared concrete WP/context lookup helpers (`wp_let_op1`, `wp_let_op2`, `emitBodyAddr_wp`,
   `mkStepJump_wp`, `mkTailJump_wp`).
2. Single-stream `32`-byte forward-overlap + optional `u32` poison invariants (`ForwardSafe`,
   `SingleCopyInv`, `singleCopyInv_step`, `singleCopy_iterN_wp`), wide body WP
   (`emitPoison32B_wp`, `emitWideCopySingle32B_wp`), and forward-separation guard WP
   (`mkForwardCheckTup_wp`).
3. Symmetric pair deduplication soundness (`mem_dedupIntervalPairs_symm`).
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std Std.ExtHashMap
open TFlatShiftKit
open ZeroPeel
open PassFlatKit (pushTup_singleton)

namespace CopyWiden

/-! ## Section 1: Shared Concrete Value, Context Lookup & Address Helpers -/

public theorem lookupL_0 {L : List Ty → Type} {ts : List Ty} (l : L ts)
    (ls : List ((ts : List Ty) × L ts)) : lookupL (⟨ts, l⟩ :: ls) ts 0 = some l := by
  dsimp only [lookupL, listGet?]; exact castListTy_self _ _

public theorem lookupL_1 {L : List Ty → Type} {ts0 ts1 : List Ty} (l0 : L ts0) (l1 : L ts1)
    (ls : List ((ts : List Ty) × L ts)) :
    lookupL (⟨ts0, l0⟩ :: ⟨ts1, l1⟩ :: ls) ts1 1 = some l1 := by
  dsimp only [lookupL, listGet?]; exact castListTy_self _ _

public theorem castTy_self {V : Ty → Type} : ∀ (t : Ty) (v : V t), castTy t t v = some v
  | .bool, _ => rfl
  | .bits _, _ => by dsimp only [castTy]; rw [dite_eq_left rfl]
  | .float _, _ => by dsimp only [castTy]; rw [dite_eq_left rfl]
  | .pair a b, _ => by
    dsimp only [castTy]
    cases tyDecEq a a with
    | isFalse h => exact absurd rfl h
    | isTrue _ =>
      cases tyDecEq b b with
      | isFalse h => exact absurd rfl h
      | isTrue _ => rfl

public theorem arg_val_var {t : Ty} (v : Val t) : (Arg.var v).val = v := rfl
public theorem arg_val_imm {t : Ty} (v : Val t) : (Arg.imm (V := Val) v).val = v := rfl

public theorem wp_let_op1 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {t : Ty}
    (code : OpCode [t] ts) (a : Arg K t) (k : TFlat rs)
    (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64) :
    wp Γ Q X (denote Val Cont (.let_ (op1 code a) k) vs ls) m =
      match denoteArg vs a with
      | some va => code.wp (va.val, ()) fun xs => wp Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | none => False := by
  rw [denote_let_eq]; dsimp only [op1]; rw [denoteArgs_singleton_eq]
  cases denoteArg vs a <;> rfl

public theorem wp_let_op2 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {t1 t2 : Ty}
    (code : OpCode [t1, t2] ts) (a : Arg K t1) (b : Arg K t2) (k : TFlat rs)
    (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64) :
    wp Γ Q X (denote Val Cont (.let_ (op2 code a b) k) vs ls) m =
      match denoteArg vs a, denoteArg vs b with
      | some va, some vb =>
        code.wp (va.val, vb.val, ()) fun xs => wp Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | _, _ => False := by
  rw [denote_let_eq]; dsimp only [op2]; rw [denoteArgs_pair_eq]
  cases denoteArg vs a <;> cases denoteArg vs b <;> rfl

public theorem denoteArg_lvl {vsLocal vsRest : List ((t : Ty) × Val t)} {lvl d : Nat}
    {t : Ty} {v : Val t} (hd : vsLocal.length = d)
    (h : vsLocal.reverse[lvl]? = some ⟨t, v⟩) :
    denoteArg (vsLocal ++ vsRest) (.var (d - 1 - lvl)) = some (.var v) := by
  have hlt : lvl < vsLocal.length := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  have hget : listGet? (vsLocal ++ vsRest) (d - 1 - lvl) = some ⟨t, v⟩ := by
    rw [listGet?_eq_getElem?, List.getElem?_append_left (by omega), ← listGet?_eq_getElem?]
    subst hd; exact listGet?_lvl h
  dsimp only [denoteArg, lookupV]; rw [hget]; dsimp only; rw [castTy_self]

public theorem denoteArg_var0 {vs : List ((t : Ty) × Val t)} {t : Ty} {v : Val t} :
    denoteArg (⟨t, v⟩ :: vs) (.var 0) = some (.var v) := by
  dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]

public theorem denoteArg_var0_app {vs rest : List ((t : Ty) × Val t)} {t : Ty} {v : Val t} :
    denoteArg ((⟨t, v⟩ :: vs) ++ rest) (.var 0) = some (.var v) := by
  rw [List.cons_append]; exact denoteArg_var0

public theorem denoteArg_var1 {vs : List ((t : Ty) × Val t)} {t0 t1 : Ty}
    {v0 : Val t0} {v1 : Val t1} :
    denoteArg (⟨t0, v0⟩ :: ⟨t1, v1⟩ :: vs) (.var 1) = some (.var v1) := by
  dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]

public theorem denoteArg_var1_app {vs rest : List ((t : Ty) × Val t)} {t0 t1 : Ty}
    {v0 : Val t0} {v1 : Val t1} :
    denoteArg (⟨t0, v0⟩ :: ((⟨t1, v1⟩ :: vs) ++ rest)) (.var 1) = some (.var v1) := by
  rw [List.cons_append]; exact denoteArg_var1

public theorem denoteArg_tArgShift_1 {x : (t : Ty) × Val t} {vsOuter : List ((t : Ty) × Val t)}
    {t : Ty} (a : Arg K t) {va : Arg Val t} (ha : denoteArg vsOuter a = some va) :
    denoteArg (x :: vsOuter) (tArgShift 1 a) = some va := by
  have h := denoteArg_shiftArgAbove [] [x] vsOuter a
  simpa [tArgShift] using h.trans ha

public theorem denoteArgs_shiftTupAbove_1 {x : (t : Ty) × Val t}
    {vsOuter : List ((t : Ty) × Val t)} {ts : List Ty} (as : Tup (Arg K) ts)
    {vs : Tup (Arg Val) ts} (has : denoteArgs vsOuter as = some vs) :
    denoteArgs (x :: vsOuter) (shiftTupAbove 0 1 as) = some vs := by
  have h := denoteArgs_shiftTupAbove [] [x] vsOuter as
  simpa using h.trans has

public theorem denoteArg_tArgShift_len {vsLocal vsOuter : List ((t : Ty) × Val t)} {t : Ty}
    (a : Arg K t) (d : Nat) (hd : vsLocal.length = d) {va : Arg Val t}
    (ha : denoteArg vsOuter a = some va) :
    denoteArg (vsLocal ++ vsOuter) (tArgShift d a) = some va := by
  subst hd
  have h := denoteArg_shiftArgAbove [] vsLocal vsOuter a
  simpa [tArgShift] using h.trans ha

private theorem pushTup_append {α : Type} {f : α → Type} :
    {as : List α} → (xs : Tup f as) → (a b : List ((x : α) × f x)) →
    pushTup xs (a ++ b) = pushTup xs a ++ b
  | [], (), _, _ => rfl
  | _ :: _, (x, xs), a, b => by
    dsimp only [pushTup]; rw [← List.cons_append, pushTup_append xs]

private theorem denoteArg_tArgShift_body {vsLocal vsPre vsOuter : List ((t : Ty) × Val t)}
    {w : Nat} {isTwo : Bool} {ivs : Tup Val (ivSig w isTwo)} {t : Ty}
    (a : Arg K t) (d outerShift : Nat) (hd : vsLocal.length = d) (ho : vsPre.length = outerShift)
    {va : Arg Val t} (ha : denoteArg vsOuter a = some va) :
    denoteArg (vsLocal ++ pushTup ivs (vsPre ++ vsOuter))
      (tArgShift (d + numIVs isTwo + outerShift) a) = some va := by
  have hlen : (vsLocal ++ pushTup ivs vsPre).length = d + numIVs isTwo + outerShift := by
    rw [List.length_append, hd, pushTup_length, ho]
    cases isTwo <;> (simp [ivSig, numIVs]; omega)
  have happ : vsLocal ++ pushTup ivs (vsPre ++ vsOuter) =
      (vsLocal ++ pushTup ivs vsPre) ++ vsOuter := by
    rw [pushTup_append, List.append_assoc]
  rw [happ]
  exact denoteArg_tArgShift_len a (d + numIVs isTwo + outerShift) hlen ha

public theorem denoteArgs_shiftTupAbove_len {vsLocal vsOuter : List ((t : Ty) × Val t)}
    {ts : List Ty} (args : Tup (Arg K) ts) (d : Nat) (hd : vsLocal.length = d)
    {vargs : Tup (Arg Val) ts} (ha : denoteArgs vsOuter args = some vargs) :
    denoteArgs (vsLocal ++ vsOuter) (shiftTupAbove 0 d args) = some vargs := by
  subst hd
  have h := denoteArgs_shiftTupAbove [] vsLocal vsOuter args
  simpa using h.trans ha

public theorem denoteArg_getIVArg {vsOuter : List ((t : Ty) × Val t)} (w : Nat) (isTwo : Bool)
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {initVals : Tup (Arg Val) (ivSig w isTwo)}
    (h : denoteArgs vsOuter initArgs = some initVals) (idx : Nat) :
    ∃ a : Arg Val (.bits w), denoteArg vsOuter (getIVArg w isTwo initArgs idx) = some a ∧
      a.val = ivTupVal w isTwo (vals initVals) idx := by
  cases isTwo with
  | false =>
    cases initArgs with | mk a0 u =>
    cases u
    cases initVals with | mk v0 u =>
    cases u
    rw [denoteArgs_singleton_eq] at h
    cases hd0 : denoteArg vsOuter a0 with
    | none => simp [hd0] at h
    | some x0 =>
      simp only [hd0, Option.some.injEq] at h
      have hx : x0 = v0 := by cases h; rfl
      subst hx; exact ⟨x0, hd0, rfl⟩
  | true =>
    cases initArgs with | mk a0 r =>
    cases r with | mk a1 u =>
    cases u
    cases initVals with | mk v0 r =>
    cases r with | mk v1 u =>
    cases u
    rw [denoteArgs_pair_eq] at h
    cases hd0 : denoteArg vsOuter a0 with
    | none => simp [hd0] at h
    | some x0 =>
      cases hd1 : denoteArg vsOuter a1 with
      | none => simp [hd0, hd1] at h
      | some x1 =>
        simp only [hd0, hd1, Option.some.injEq] at h
        have ⟨hx0, hx1⟩ : x0 = v0 ∧ x1 = v1 := by cases h; exact ⟨rfl, rfl⟩
        subst hx0; subst hx1
        by_cases h0 : (idx == 0) = true
        · refine ⟨x0, by dsimp only [getIVArg]; simp only [h0, ↓reduceIte, hd0], ?_⟩
          change x0.val = (if idx == 0 then x0.val else x1.val); simp [h0]
        · refine ⟨x1, by
            dsimp only [getIVArg]; simp only [h0, Bool.false_eq_true, ↓reduceIte, hd1], ?_⟩
          change x1.val = (if idx == 0 then x0.val else x1.val); simp [h0]

public theorem denoteArg_ivVarIdx {vsLocal vsInner : List ((t : Ty) × Val t)}
    (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (d : Nat) (hd : vsLocal.length = d) (idx : Nat) :
    denoteArg (vsLocal ++ pushTup ivs vsInner) (.var (ivVarIdx d isTwo idx)) =
      some (.var (t := .bits w) (ivTupVal w isTwo ivs idx)) := by
  cases isTwo with
  | false =>
    cases ivs with | mk v0 u =>
    cases u
    have hpt : pushTup (as := ivSig w false) (v0, ()) vsInner = ⟨.bits w, v0⟩ :: vsInner := rfl
    dsimp only [ivVarIdx, ivTupVal]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hpt]; dsimp only [denoteArg, lookupV]
    rw [listGet?_eq_getElem?, List.getElem?_append_right (by omega),
      show d - vsLocal.length = 0 by omega]
    dsimp only [List.getElem?_cons_zero]; rw [castTy_self]
  | true =>
    cases ivs with | mk v0 r =>
    cases r with | mk v1 u =>
    cases u
    have hpt : pushTup (as := ivSig w true) (v0, v1, ()) vsInner =
        ⟨.bits w, v1⟩ :: ⟨.bits w, v0⟩ :: vsInner := rfl
    dsimp only [ivVarIdx, ivTupVal]
    rw [hpt]
    by_cases hidx : idx == 0
    · simp only [hidx, ↓reduceIte]
      dsimp only [denoteArg, lookupV]
      rw [listGet?_eq_getElem?, List.getElem?_append_right (by omega),
        show d + 1 - vsLocal.length = 1 by omega]
      dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]; rw [castTy_self]
    · simp only [hidx, Bool.false_eq_true, ↓reduceIte]
      dsimp only [denoteArg, lookupV]
      rw [listGet?_eq_getElem?, List.getElem?_append_right (by omega),
        show d - vsLocal.length = 0 by omega]
      dsimp only [List.getElem?_cons_zero]; rw [castTy_self]

@[expose] public def BodyVal64Ok (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (vsLocal : List ((t : Ty) × Val t)) : Prop :=
  (w = 32 ∨ w = 64) ∧
  (w = 32 →
    vsLocal.reverse[1]? = some ⟨i64, ivTupVal64 w isTwo ivs 0⟩ ∧
    (isTwo = true → vsLocal.reverse[2]? = some ⟨i64, ivTupVal64 w isTwo ivs 1⟩))

public theorem bodyVal64Ok_cons {w : Nat} {isTwo : Bool} {ivs : Tup Val (ivSig w isTwo)}
    {vsLocal : List ((t : Ty) × Val t)} {x : (t : Ty) × Val t}
    (h : BodyVal64Ok w isTwo ivs vsLocal) : BodyVal64Ok w isTwo ivs (x :: vsLocal) :=
  ⟨h.1, fun hw => ⟨rev_getElem?_cons (h.2 hw).1, fun ht => rev_getElem?_cons ((h.2 hw).2 ht)⟩⟩

private theorem denoteArg_bodyIv64Arg {w : Nat} {isTwo : Bool} {ivs : Tup Val (ivSig w isTwo)}
    {vsLocal vsInner : List ((t : Ty) × Val t)} {d : Nat}
    (hd : vsLocal.length = d) (hok : BodyVal64Ok w isTwo ivs vsLocal) (idx : Nat) :
    denoteArg (vsLocal ++ pushTup ivs vsInner) (bodyIv64Arg w isTwo d idx) =
      some (.var (ivTupVal64 w isTwo ivs idx)) := by
  dsimp only [bodyIv64Arg]
  by_cases hw32 : (w == 32) = true
  · simp only [hw32, ↓reduceIte]
    have hw : w = 32 := beq_iff_eq.mp hw32
    have ⟨h1, h2⟩ := hok.2 hw
    by_cases hc : (isTwo && idx != 0) = true
    · simp only [hc, ↓reduceIte]
      have ⟨ht, hne⟩ := Bool.and_eq_true_iff.mp hc
      have hidx1 : (idx == 0) = false := by cases h0 : (idx == 0) <;> simp_all
      have hvalEq : ivTupVal64 w isTwo ivs 1 = ivTupVal64 w isTwo ivs idx := by
        subst ht
        cases ivs with | mk v0 r =>
        cases r with | mk v1 u =>
        cases u; dsimp only [ivTupVal64, ivTupVal]
        simp only [hidx1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [← hvalEq]; exact denoteArg_lvl hd (h2 ht)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hvalEq : ivTupVal64 w isTwo ivs 0 = ivTupVal64 w isTwo ivs idx := by
        cases isTwo with
        | false => rfl
        | true =>
          have h0 : (idx == 0) = true := by cases h0' : (idx == 0) <;> simp_all
          cases ivs with | mk v0 r =>
          cases r with | mk v1 u =>
          cases u; dsimp only [ivTupVal64, ivTupVal]
          simp only [h0, beq_self_eq_true, ↓reduceIte]
      rw [← hvalEq]; exact denoteArg_lvl hd h1
  · simp only [hw32, Bool.false_eq_true, ↓reduceIte]
    have hw64 : w = 64 := by
      rcases hok.1 with h | h
      · exact absurd (beq_iff_eq.mpr h) hw32
      · exact h
    subst hw64
    have h := denoteArg_ivVarIdx (vsLocal := vsLocal) (vsInner := vsInner) 64 isTwo ivs d hd idx
    simpa [ivTupVal64, BitVec.setWidth_eq] using h

public theorem emitBodyAddr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsLocal vsPre vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo : Bool} {outerShift : Nat} {ivs : Tup Val (ivSig w isTwo)}
    {addr : AddrSpec} {sb so : BitVec 64} {sh d : Nat} {m : Mem 64}
    {cont : Nat → Nat → TFlat rs}
    (hd : vsLocal.length = d) (ho : vsPre.length = outerShift)
    (hok : BodyVal64Ok w isTwo ivs vsLocal)
    (hev : evalAddrSpec vsOuter addr = some (sb, so))
    (hsh : sh < 64)
    (hcont : ∀ (vs' : List ((t : Ty) × Val t)) (ptrLvl d' : Nat),
      vs'.length = d' →
      vs'.reverse[ptrLvl]? = some ⟨i64, sb + ((ivTupVal64 w isTwo ivs addr.ivIdx + so) <<< sh)⟩ →
      (∀ (lvl : Nat) (x : (t : Ty) × Val t),
        vsLocal.reverse[lvl]? = some x → vs'.reverse[lvl]? = some x) →
      BodyVal64Ok w isTwo ivs vs' →
      wp Γ Q X (denote Val Cont (cont ptrLvl d') (vs' ++ pushTup ivs (vsPre ++ vsOuter)) ls) m) :
    wp Γ Q X (denote Val Cont (emitBodyAddr w isTwo outerShift addr sh d cont)
      (vsLocal ++ pushTup ivs (vsPre ++ vsOuter)) ls) m := by
  dsimp only [evalAddrSpec] at hev
  cases hdb : denoteArg vsOuter addr.base with
  | none => simp [hdb] at hev
  | some baseA =>
    rw [hdb] at hev; simp only [Option.bind_eq_bind, Option.bind_some] at hev
    have hmod : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt hsh]
    have hwith
      : ∀ (vs1 : List ((t : Ty) × Val t)) (d1 : Nat) (idxVar : Arg K i64) (idxVal : BitVec 64),
        vs1.length = d1 → BodyVal64Ok w isTwo ivs vs1 →
        (∀ (lvl : Nat) (x : (t : Ty) × Val t),
          vsLocal.reverse[lvl]? = some x → vs1.reverse[lvl]? = some x) →
        denoteArg (vs1 ++ pushTup ivs (vsPre ++ vsOuter)) idxVar = some (.var idxVal) →
        idxVal = ivTupVal64 w isTwo ivs addr.ivIdx + so →
        wp Γ Q X (denote Val Cont
          (.let_ (op2 (.shl i64) idxVar (.imm (BitVec.ofNat 64 sh)))
            (.let_ (op2 (.add i64) (tArgShift (d1 + 1 + numIVs isTwo + outerShift) addr.base)
              (.var 0)) (cont (d1 + 1) (d1 + 2))))
          (vs1 ++ pushTup ivs (vsPre ++ vsOuter)) ls) m := by
      intro vs1 d1 idxVar idxVal hd1 hok1 hext1 hidx hidxEq
      rw [wp_let_op2, hidx]
      dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
      rw [← List.cons_append, wp_let_op2,
        denoteArg_tArgShift_body (vsLocal := ⟨i64, _⟩ :: vs1) (vsPre := vsPre) addr.base
          (d1 + 1) outerShift (by simp [hd1]) ho hdb,
        denoteArg_var0_app]
      dsimp only [OpCode.wp, arg_val_var, lift2, pushTup]
      rw [hmod, hidxEq]
      have hsb : baseA.val = sb := by
        cases hoff : addr.off? with
        | none => rw [hoff] at hev; simp at hev; exact hev.1
        | some o =>
          rw [hoff] at hev
          cases hdo : denoteArg vsOuter o with
          | none => simp [hdo] at hev
          | some oA => simp [hdo] at hev; exact hev.1
      rw [hsb, ← List.cons_append]
      exact hcont (⟨i64, sb + ((ivTupVal64 w isTwo ivs addr.ivIdx + so) <<< sh)⟩ ::
          ⟨i64, (ivTupVal64 w isTwo ivs addr.ivIdx + so) <<< sh⟩ :: vs1)
        (d1 + 1) (d1 + 2) (by simp [hd1]) (by simp [List.reverse_cons, hd1])
        (fun lvl x h => rev_getElem?_cons (rev_getElem?_cons (hext1 lvl x h)))
        (bodyVal64Ok_cons (bodyVal64Ok_cons hok1))
    dsimp only [emitBodyAddr]
    cases hoff : addr.off? with
    | none =>
      rw [hoff] at hev; simp at hev
      exact hwith vsLocal d _ _ hd hok (fun _ _ h => h) (denoteArg_bodyIv64Arg hd hok addr.ivIdx)
        (by rw [← hev.2, BitVec.add_zero])
    | some o =>
      rw [hoff] at hev
      cases hdo : denoteArg vsOuter o with
      | none => simp [hdo] at hev
      | some oA =>
        simp [hdo] at hev
        rw [wp_let_op2, denoteArg_bodyIv64Arg hd hok addr.ivIdx,
          denoteArg_tArgShift_body (vsLocal := vsLocal) (vsPre := vsPre) o d outerShift hd ho hdo]
        dsimp only [OpCode.wp, arg_val_var, lift2, pushTup]
        rw [← List.cons_append]
        exact hwith (⟨i64, ivTupVal64 w isTwo ivs addr.ivIdx + oA.val⟩ :: vsLocal) (d + 1) (.var 0)
          _ (by simp [hd]) (bodyVal64Ok_cons hok) (fun _ _ h => rev_getElem?_cons h)
          denoteArg_var0 (by rw [hev.2])

public theorem mkStepJump_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsLocal vsInner : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo : Bool} {JWide : Cont (ivSig w isTwo)}
    {ivs : Tup Val (ivSig w isTwo)} {d step : Nat} {m : Mem 64}
    (hd : vsLocal.length = d)
    (hJ : JWide (ivTupAdd w isTwo ivs (BitVec.ofNat w step)) m) :
    wp Γ Q X (denote Val Cont (mkStepJump (rs := rs) w isTwo d step)
      (vsLocal ++ pushTup ivs vsInner) (⟨ivSig w isTwo, JWide⟩ :: lsOuter)) m := by
  cases isTwo with
  | false =>
    cases ivs with | mk v0 u =>
    cases u
    dsimp only [mkStepJump]
    rw [wp_let_op2]
    have h0 := denoteArg_ivVarIdx (vsLocal := vsLocal) (vsInner := vsInner) w false (v0, ()) d hd 0
    dsimp only [ivVarIdx, ivTupVal] at h0
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0]; dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
    rw [denote_jump_eq, lookupL_0, denoteArgs_singleton_eq, denoteArg_var0]
    exact hJ
  | true =>
    cases ivs with | mk v0 r =>
    cases r with | mk v1 u =>
    cases u
    dsimp only [mkStepJump]
    rw [wp_let_op2]
    have h0 := denoteArg_ivVarIdx (vsLocal := vsLocal) (vsInner := vsInner) w true
      (v0, v1, ()) d hd 0
    dsimp only [ivVarIdx, ivTupVal] at h0
    simp only [beq_self_eq_true, ↓reduceIte] at h0
    rw [h0]; dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
    rw [← List.cons_append, wp_let_op2]
    have h1 := denoteArg_ivVarIdx (vsLocal := ⟨.bits w, v0 + BitVec.ofNat w step⟩ :: vsLocal)
      (vsInner := vsInner) w true (v0, v1, ()) (d + 1) (by simp [hd]) 1
    dsimp only [ivVarIdx, ivTupVal] at h1
    simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at h1
    rw [h1]; dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
    rw [denote_jump_eq, lookupL_0, denoteArgs_pair_eq, denoteArg_var1_app, denoteArg_var0]
    exact hJ

public theorem mkTailJump_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsLocal vsInner : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo : Bool} {JWide JLoop : Cont (ivSig w isTwo)}
    {ivs : Tup Val (ivSig w isTwo)} {d : Nat} {m : Mem 64}
    (hd : vsLocal.length = d) (hJ : JLoop ivs m) :
    wp Γ Q X (denote Val Cont (mkTailJump (rs := rs) w isTwo d)
      (vsLocal ++ pushTup ivs vsInner)
      (⟨ivSig w isTwo, JWide⟩ :: ⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m := by
  cases isTwo with
  | false =>
    cases ivs with | mk v0 u =>
    cases u
    dsimp only [mkTailJump]
    rw [denote_jump_eq, lookupL_1, denoteArgs_singleton_eq]
    have h0 := denoteArg_ivVarIdx (vsLocal := vsLocal) (vsInner := vsInner) w false (v0, ()) d hd 0
    dsimp only [ivVarIdx, ivTupVal] at h0
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0]; exact hJ
  | true =>
    cases ivs with | mk v0 r =>
    cases r with | mk v1 u =>
    cases u
    dsimp only [mkTailJump]
    rw [denote_jump_eq, lookupL_1, denoteArgs_pair_eq]
    have h0 := denoteArg_ivVarIdx (vsLocal := vsLocal) (vsInner := vsInner) w true
      (v0, v1, ()) d hd 0
    have h1 := denoteArg_ivVarIdx (vsLocal := vsLocal) (vsInner := vsInner) w true
      (v0, v1, ()) d hd 1
    dsimp only [ivVarIdx, ivTupVal] at h0 h1
    simp only [beq_self_eq_true, show (1 == 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at h0 h1
    rw [h0, h1]; exact hJ

/-! ## Section 2: Single-Stream 32B Forward-Overlap & Poison Invariants + WP -/

/-- Forward-safe separation: either `src` completely precedes `dst` (`sLo + len ≤ dLo`), or
`dst` stays at least `strideBytes` behind `src` (`dLo + strideBytes ≤ sLo`). -/
@[expose] public def ForwardSafe (sLo dLo : BitVec 64) (len strideBytes : Nat) : Prop :=
  sLo.toNat + len ≤ dLo.toNat ∨ dLo.toNat + strideBytes ≤ sLo.toNat

/-- Single-stream invariant preserved across `stride`-element (`32B`) wide iterations. -/
@[expose] public def SingleCopyInv (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (rem : Nat) (s : ConcCopyStream) : Prop :=
  IvNoWrap w isTwo ivs rem ∧
  rem < 2 ^ 60 ∧
  s.srcIvIdx < numIVs isTwo ∧
  s.dstIvIdx < numIVs isTwo ∧
  IntervalNoWrap (s.srcPtr w isTwo ivs) (rem * s.elemBytes) ∧
  IntervalNoWrap (s.dstPtr w isTwo ivs) (rem * s.elemBytes) ∧
  (rem = 0 ∨ ForwardSafe (s.srcPtr w isTwo ivs) (s.dstPtr w isTwo ivs) (rem * s.elemBytes) 32)

/-- `k` copies of `u32Bytes c` concatenated (used for `0..8`-element poison prefixes). -/
@[expose] public def poisonBytesN (c : BitVec 32) : Nat → List UInt8
  | 0 => []
  | k + 1 => poisonBytesN c k ++ u32Bytes c

private theorem poisonBytesN_length (c : BitVec 32) : ∀ k, (poisonBytesN c k).length = 4 * k
  | 0 => rfl
  | k + 1 => by
    dsimp only [poisonBytesN]
    simp only [List.length_append, poisonBytesN_length c k, u32Bytes_length]; omega

public theorem singleCopy_strideBytes (s : ConcCopyStream) :
    (if s.is64 then 4 else 8) * s.elemBytes = 32 := by
  dsimp only [ConcCopyStream.elemBytes]; cases s.is64 <;> decide

private theorem singleCopyInv_blockDisj {w : Nat} {isTwo : Bool} {ivs : Tup Val (ivSig w isTwo)}
    {rem : Nat} {s : ConcCopyStream}
    (hinv : SingleCopyInv w isTwo ivs rem s) (hge : (if s.is64 then 4 else 8) ≤ rem) :
    IntervalNoWrap (s.srcPtr w isTwo ivs) 32 ∧
    IntervalNoWrap (s.dstPtr w isTwo ivs) 32 ∧
    IntervalsDisj (s.srcPtr w isTwo ivs) 32 (s.dstPtr w isTwo ivs) 32 := by
  rcases hinv with ⟨_, _, _, _, hsnw, hdnw, hfs⟩
  have hremPos : 0 < rem := by cases h64 : s.is64 <;> simp [h64] at hge <;> omega
  have hfs' : ForwardSafe (s.srcPtr w isTwo ivs) (s.dstPtr w isTwo ivs) (rem * s.elemBytes) 32 :=
    hfs.resolve_left (by omega)
  have h32le : 32 ≤ rem * s.elemBytes := by
    rw [← singleCopy_strideBytes s]; exact Nat.mul_le_mul_right _ hge
  unfold IntervalNoWrap IntervalsDisj ForwardSafe at *
  refine ⟨by omega, by omega, ?_⟩
  rcases hfs' with h | h
  · left; omega
  · right; omega

public theorem singleCopyInv_step {w : Nat} {isTwo : Bool} {ivs : Tup Val (ivSig w isTwo)}
    {rem : Nat} {s : ConcCopyStream}
    (hinv : SingleCopyInv w isTwo ivs rem s) (hge : (if s.is64 then 4 else 8) ≤ rem) :
    SingleCopyInv w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w (if s.is64 then 4 else 8)))
      (rem - (if s.is64 then 4 else 8)) s := by
  have hstPos : 0 < (if s.is64 then 4 else 8) := by cases s.is64 <;> decide
  have hsb : (if s.is64 then 4 else 8) * s.elemBytes = 32 := singleCopy_strideBytes s
  rcases hinv with ⟨hnw, hrem60, hsi, hdi, hsnw, hdnw, hfs⟩
  by_cases hremEq : rem = (if s.is64 then 4 else 8)
  · subst hremEq
    refine ⟨⟨hnw.1, fun hw32 idx _ => ?_⟩, by omega, hsi, hdi, ?_, ?_, Or.inl (Nat.sub_self _)⟩
    · subst hw32
      have hlt := (ivTupVal 32 isTwo
        (ivTupAdd 32 isTwo ivs (BitVec.ofNat 32 (if s.is64 then 4 else 8))) idx).isLt
      omega
    · unfold IntervalNoWrap; rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      exact (s.srcPtr w isTwo _).isLt
    · unfold IntervalNoWrap; rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      exact (s.dstPtr w isTwo _).isLt
  · have hlt : (if s.is64 then 4 else 8) < rem := by omega
    have hstLt32 : (if s.is64 then 4 else 8) < 2 ^ 32 := by cases s.is64 <;> decide
    have hfs' : ForwardSafe (s.srcPtr w isTwo ivs) (s.dstPtr w isTwo ivs) (rem * s.elemBytes) 32 :=
      hfs.resolve_left (by omega)
    have hnw' : IvNoWrap w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w (if s.is64 then 4 else 8)))
        (rem - (if s.is64 then 4 else 8)) := by
      refine ⟨hnw.1, fun hw32 idx hidx => ?_⟩
      subst hw32
      have h0 := hnw.2 rfl idx hidx
      rw [ivTupVal_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstLt32,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have ⟨hps, hpd⟩ := ptr_add_step (s := s) hnw hlt hsi hdi
    rw [hsb] at hps hpd
    have hmul : 32 + (rem - (if s.is64 then 4 else 8)) * s.elemBytes = rem * s.elemBytes := by
      rw [← hsb, ← Nat.add_mul, Nat.add_sub_of_le hge]
    unfold IntervalNoWrap at hsnw hdnw
    have hsToNat : (s.srcPtr w isTwo ivs + BitVec.ofNat 64 32).toNat =
        (s.srcPtr w isTwo ivs).toNat + 32 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    have hdToNat : (s.dstPtr w isTwo ivs + BitVec.ofNat 64 32).toNat =
        (s.dstPtr w isTwo ivs).toNat + 32 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨hnw', by omega, hsi, hdi, ?_, ?_, Or.inr ?_⟩
    · rw [hps]; unfold IntervalNoWrap; rw [hsToNat]; omega
    · rw [hpd]; unfold IntervalNoWrap; rw [hdToNat]; omega
    · rw [hps, hpd]; unfold ForwardSafe at hfs' ⊢; rw [hsToNat, hdToNat]
      rcases hfs' with h | h
      · left; omega
      · right; omega

/-- Helper: `m.storeBytes a [] = m`. -/
private theorem storeBytes_nil_mem (m : Mem 64) (a : BitVec 64) : m.storeBytes a [] = m := by
  apply Std.ExtHashMap.ext_getElem?; intro q
  exact storeBytes_get?_of_not_mem m a [] q (fun _ hj => by cases hj)

/-- Target memory after `k` scalar steps of a single stream `s` with optional `u32` poison. -/
@[expose] public def singleAfterK (m0 : Mem 64) (sLo dLo : BitVec 64) (bs : List UInt8)
    (poison? : Option (BitVec 32)) (k : Nat) : Mem 64 :=
  let m1 := m0.storeBytes dLo bs
  match poison? with
  | none => m1
  | some c => m1.storeBytes sLo (poisonBytesN c k)

/-- Unroll `k ≤ stride` sequential scalar iterations of `JLoop` on a single-stream loop under
`SingleCopyInv`, producing a single `k * eb`-byte block load from `m0`, destination writability,
and `JLoop (ivs + k) (singleAfterK m0 sLo dLo bsK poison? k)`. -/
public theorem singleCopy_iterN_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 isTwo isLt : Bool} {ivIdx : Nat}
    {body : TFlat rs} {bnd : Arg K (.bits (if is32 then 32 else 64))}
    {bndA : Arg Val (.bits (if is32 then 32 else 64))}
    {st : CopyStream} {cs : ConcCopyStream} {poison? : Option (BitVec 32)}
    {JLoop : Cont (ivSig (if is32 then 32 else 64) isTwo)}
    {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)}
    {rem : Nat} {m0 : Mem 64}
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hEv : evalCopyStreams vsOuter [st] = some [cs])
    (hm : matchCopyBody is32 isTwo #[] body = some (mkCopyBound is32 isLt ivIdx bnd, [st], poison?))
    (hpU32 : poison?.isSome = true → cs.is64 = false)
    (hUnfL : ∀ ivs' m', JLoop ivs' m' →
      wp Γ Q X (denote Val Cont body (pushTup ivs' vsOuter)
        (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m')
    (hrem : (bndA.val - ivTupVal (if is32 then 32 else 64) isTwo ivs ivIdx).toNat = rem)
    (hle : ivTupVal (if is32 then 32 else 64) isTwo ivs ivIdx ≤ bndA.val)
    (hinv : SingleCopyInv (if is32 then 32 else 64) isTwo ivs rem cs)
    (hge : (if cs.is64 then 4 else 8) ≤ rem)
    (hJ0 : JLoop ivs m0) :
    ∀ k ≤ (if cs.is64 then 4 else 8),
      ∃ bs : List UInt8,
        m0.loadBytes (cs.srcPtr (if is32 then 32 else 64) isTwo ivs) (k * cs.elemBytes) = some bs ∧
        (∀ j < k * cs.elemBytes,
          (m0.get? (cs.dstPtr (if is32 then 32 else 64) isTwo ivs + BitVec.ofNat 64 j)).isSome =
            true) ∧
        JLoop (ivTupAdd (if is32 then 32 else 64) isTwo ivs
            (BitVec.ofNat (if is32 then 32 else 64) k))
          (singleAfterK m0 (cs.srcPtr (if is32 then 32 else 64) isTwo ivs)
            (cs.dstPtr (if is32 then 32 else 64) isTwo ivs) bs poison? k) := by
  let w := if is32 then 32 else 64
  let sLo := cs.srcPtr w isTwo ivs
  let dLo := cs.dstPtr w isTwo ivs
  change (bndA.val - ivTupVal w isTwo ivs ivIdx).toNat = rem at hrem
  change ivTupVal w isTwo ivs ivIdx ≤ bndA.val at hle
  have ⟨hsnw32, hdnw32, hdisj32⟩ := singleCopyInv_blockDisj hinv hge
  have hsb : (if cs.is64 then 4 else 8) * cs.elemBytes = 32 := singleCopy_strideBytes cs
  have h1lt : 1 < 2 ^ w := by dsimp [w]; cases is32 <;> decide
  have hleNat : (ivTupVal w isTwo ivs ivIdx).toNat ≤ bndA.val.toNat := BitVec.le_def.mp hle
  have hsubNat : (bndA.val - ivTupVal w isTwo ivs ivIdx).toNat =
      bndA.val.toNat - (ivTupVal w isTwo ivs ivIdx).toNat := BitVec.toNat_sub_of_le hle
  have hBndLt : bndA.val.toNat < 2 ^ w := bndA.val.isLt
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], by simp [mem_loadBytes_def], fun _ hj => by omega, ?_⟩
    have hadd0 : ivTupAdd w isTwo ivs (BitVec.ofNat w 0) = ivs := ivTupAdd_zero w isTwo ivs
    have hm0Eq : singleAfterK m0 sLo dLo [] poison? 0 = m0 := by
      dsimp only [singleAfterK, poisonBytesN]
      cases poison? <;> simp [storeBytes_nil_mem]
    rw [hadd0, hm0Eq]; exact hJ0
  | succ k ih =>
    intro hkLe
    obtain ⟨bsK, hbsK, hdstK, hJK⟩ := ih (by omega)
    have hlenK : bsK.length = k * cs.elemBytes := loadBytes_length hbsK
    have hkLt : k < rem := by omega
    have hkW : k < 2 ^ w := by
      have : (if cs.is64 then 4 else 8) < 2 ^ w := by
        dsimp [w]; cases is32 <;> cases cs.is64 <;> decide
      omega
    let ivsK := ivTupAdd w isTwo ivs (BitVec.ofNat w k)
    let mK := singleAfterK m0 sLo dLo bsK poison? k
    have ⟨hpsK, hpdK⟩ := ptr_add_step (s := cs) hinv.1 hkLt hinv.2.2.1 hinv.2.2.2.1
    have hkeLe32 : (k + 1) * cs.elemBytes ≤ 32 := by
      rw [← hsb]; exact Nat.mul_le_mul_right _ hkLe
    have hkeEq : (k + 1) * cs.elemBytes = k * cs.elemBytes + cs.elemBytes := by
      rw [Nat.add_mul, Nat.one_mul]
    have hivKNat : (ivTupVal w isTwo ivsK ivIdx).toNat =
        (ivTupVal w isTwo ivs ivIdx).toNat + k := by
      rw [ivTupVal_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkW,
        Nat.mod_eq_of_lt (by omega)]
    have hltK : ivTupVal w isTwo ivsK ivIdx < bndA.val := by rw [BitVec.lt_def]; omega
    have hCondK : (if isLt then decide (ivTupVal w isTwo ivsK ivIdx < bndA.val)
                   else decide (ivTupVal w isTwo ivsK ivIdx ≤ bndA.val)) = true := by
      cases isLt <;> simp [hltK, BitVec.le_of_lt hltK]
    have hDisjK : ∀ s ∈ [cs], RangeDisjFrom (stepDstRanges w isTwo ivsK [cs])
        (s.srcPtr w isTwo ivsK) s.elemBytes := by
      intro s hs p hp i hi j hj
      rw [List.mem_singleton] at hs; subst hs
      rw [stepDstRanges, List.mem_map] at hp
      rcases hp with ⟨s2, hs2, rfl⟩
      rw [List.mem_singleton] at hs2; subst hs2
      rw [hpsK, hpdK]
      exact interval_sub_addr_ne hsnw32 hdnw32 hdisj32 (by omega) (by omega) hi hj
    have hStepK := matchCopyBody_spec (vsLocal := []) (env := #[]) hBnd hCondK hDisjK
      symEnvMatch_empty hEv hm (hUnfL ivsK mK hJK)
    -- Show mK has same domain as m0 and agrees with m0 on [sLo + k*eb, sLo + (k+1)*eb)
    have hm1Dom : ∀ q, ((m0.storeBytes dLo bsK).get? q).isSome = (m0.get? q).isSome := fun q =>
      storeBytes_preserves_dom m0 dLo bsK (fun j hj => hdstK j (hlenK ▸ hj)) q
    have hSrcKDom : ∀ j < k * cs.elemBytes, (m0.get? (sLo + BitVec.ofNat 64 j)).isSome = true := by
      intro j hj
      have h := (loadBytes_eq_some_iff_get?.mp hbsK).2 j hj
      exact Option.isSome_iff_exists.mpr ⟨_, h⟩
    have hmKDom : ∀ q, (mK.get? q).isSome = (m0.get? q).isSome := by
      intro q; dsimp only [mK, singleAfterK]
      cases hpo : poison? with
      | none => exact hm1Dom q
      | some c =>
        have hcsF : cs.is64 = false := hpU32 (by rw [hpo]; rfl)
        have heb4 : cs.elemBytes = 4 := by dsimp [ConcCopyStream.elemBytes]; rw [hcsF]; rfl
        rw [storeBytes_preserves_dom _ sLo (poisonBytesN c k) (fun j hj => by
          rw [hm1Dom]; apply hSrcKDom j; rw [poisonBytesN_length] at hj; rw [heb4]; omega), hm1Dom]
    have hmKSrcAgr : mK.loadBytes (sLo + BitVec.ofNat 64 (k * cs.elemBytes)) cs.elemBytes =
        m0.loadBytes (sLo + BitVec.ofNat 64 (k * cs.elemBytes)) cs.elemBytes := by
      apply loadBytes_congr; intro i hi
      dsimp only [mK, singleAfterK]
      have hneDst : ∀ j < bsK.length,
          (sLo + BitVec.ofNat 64 (k * cs.elemBytes)) + BitVec.ofNat 64 i ≠
            dLo + BitVec.ofNat 64 j := by
        intro j hj
        have := interval_sub_addr_ne hsnw32 hdnw32 hdisj32
          (offA := k * cs.elemBytes) (lenA' := cs.elemBytes) (offB := 0) (lenB' := k * cs.elemBytes)
          (by omega) (by omega) hi (hlenK ▸ hj)
        simpa using this
      cases hpo : poison? with
      | none => exact storeBytes_get?_of_not_mem m0 dLo bsK _ hneDst
      | some c =>
        have hcsF : cs.is64 = false := hpU32 (by rw [hpo]; rfl)
        have heb4 : cs.elemBytes = 4 := by dsimp [ConcCopyStream.elemBytes]; rw [hcsF]; rfl
        rw [storeBytes_get?_of_not_mem _ sLo (poisonBytesN c k) _ (fun j hj => by
          rw [poisonBytesN_length] at hj
          intro heq
          have hnat := congrArg BitVec.toNat heq
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hnat
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
          rw [heb4] at hkeLe32 hi hnat
          unfold IntervalNoWrap at hsnw32
          rw [Nat.mod_eq_of_lt (by omega : k * 4 + i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
          omega)]
        exact storeBytes_get?_of_not_mem m0 dLo bsK _ hneDst
    have hOk1 := hStepK.1 cs (List.mem_cons_self ..)
    obtain ⟨bs1, hbs1K⟩ := Option.isSome_iff_exists.mp hOk1.1
    rw [hpsK, hmKSrcAgr] at hbs1K
    have hlen1 : bs1.length = cs.elemBytes := loadBytes_length hbs1K
    have hbsNext : m0.loadBytes sLo ((k + 1) * cs.elemBytes) = some (bsK ++ bs1) := by
      rw [hkeEq, loadBytes_add, hbsK, Option.bind_some, hbs1K]; rfl
    have hdstNext : ∀ j < (k + 1) * cs.elemBytes,
        (m0.get? (dLo + BitVec.ofNat 64 j)).isSome = true := by
      intro j hj
      by_cases hjK : j < k * cs.elemBytes
      · exact hdstK j hjK
      · have hj1 : j - k * cs.elemBytes < cs.elemBytes := by omega
        have h := hOk1.2 (j - k * cs.elemBytes) hj1
        rw [hmKDom, hpdK, BitVec.add_assoc, ← BitVec.ofNat_add,
          Nat.add_sub_of_le (by omega)] at h
        exact h
    have haddNext : ivTupAdd w isTwo ivsK (BitVec.ofNat w 1) =
        ivTupAdd w isTwo ivs (BitVec.ofNat w (k + 1)) := by
      dsimp only [ivsK]; rw [ivTupAdd_add]; congr 1; simp [← BitVec.ofNat_add]
    have hMemEq : applyCopyPoisonBytes w isTwo ivsK mK [cs] poison? mK =
        singleAfterK m0 sLo dLo (bsK ++ bs1) poison? (k + 1) := by
      dsimp only [applyCopyPoisonBytes, applyCopyBytes]
      rw [hpsK, hmKSrcAgr, hbs1K, hpdK]
      dsimp only [mK, singleAfterK]
      have hlenSum : bsK.length + bs1.length ≤ 2 ^ 64 := by
        rw [hlenK, hlen1]; omega
      cases hpo : poison? with
      | none =>
        rw [← hlenK, storeBytes_append m0 dLo bsK bs1 hlenSum]
      | some c =>
        dsimp only
        have hcsF : cs.is64 = false := hpU32 (by rw [hpo]; rfl)
        have heb4 : cs.elemBytes = 4 := by dsimp [ConcCopyStream.elemBytes]; rw [hcsF]; rfl
        have h4kLe : (k + 1) * 4 ≤ 32 := by rw [← heb4]; exact hkeLe32
        have hcomm : ∀ i < (poisonBytesN c k).length, ∀ j < bs1.length,
            sLo + BitVec.ofNat 64 i ≠
              (dLo + BitVec.ofNat 64 (k * cs.elemBytes)) + BitVec.ofNat 64 j := by
          intro i hi j hj
          rw [poisonBytesN_length] at hi
          have := interval_sub_addr_ne hsnw32 hdnw32 hdisj32
            (offA := 0) (lenA' := 4 * k) (offB := k * cs.elemBytes) (lenB' := cs.elemBytes)
            (by omega) (by omega) hi (hlen1 ▸ hj)
          simpa using this
        rw [storeBytes_comm_disjoint _ sLo (dLo + BitVec.ofNat 64 (k * cs.elemBytes))
          (poisonBytesN c k) bs1 hcomm]
        rw [← hlenK, storeBytes_append m0 dLo bsK bs1 hlenSum]
        have hpLenSum : (poisonBytesN c k).length + (u32Bytes c).length ≤ 2 ^ 64 := by
          rw [poisonBytesN_length, u32Bytes_length]; omega
        have hpOff : k * cs.elemBytes = (poisonBytesN c k).length := by
          rw [poisonBytesN_length, heb4]; omega
        rw [hpsK, hpOff, storeBytes_append _ sLo (poisonBytesN c k) (u32Bytes c) hpLenSum]
        rfl
    refine ⟨bsK ++ bs1, hbsNext, hdstNext, ?_⟩
    have hJNext := hStepK.2
    rw [haddNext, hMemEq] at hJNext
    exact hJNext

/-- `4 × i64` poison store sequence writes `poisonBytesN c 8` to `[srcPtr, srcPtr + 32)`. -/
private theorem emitPoison32B_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsLocal vsRest : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {srcLvl d : Nat} {sPtr : BitVec 64} {c : BitVec 32} {cont : Nat → TFlat rs} {m : Mem 64}
    (hd : vsLocal.length = d)
    (hsrc : vsLocal.reverse[srcLvl]? = some ⟨i64, sPtr⟩)
    (hSrcOk : ∀ j < 32, (m.get? (sPtr + BitVec.ofNat 64 j)).isSome = true)
    (hcont : ∀ (vs' : List ((t : Ty) × Val t)),
      vs'.length = d + 3 →
      wp Γ Q X (denote Val Cont (cont (d + 3)) (vs' ++ vsRest) ls)
        (m.storeBytes sPtr (poisonBytesN c 8))) :
    wp Γ Q X (denote Val Cont (emitPoison32B srcLvl d c cont) (vsLocal ++ vsRest) ls) m := by
  let b2 := u32Bytes c ++ u32Bytes c
  have hb2Len : b2.length = 8 := by simp [b2, u32Bytes_length]
  have hp8 : poisonBytesN c 8 = ((b2 ++ b2) ++ b2) ++ b2 := by
    dsimp only [poisonBytesN, b2]; simp only [List.nil_append, List.append_assoc]
  have hstDom : ∀ (n : Nat) (bs : List UInt8), bs.length = n → n ≤ 32 →
      (∀ q, ((m.storeBytes sPtr bs).get? q).isSome = (m.get? q).isSome) := by
    intro n bs hlen hle q
    exact storeBytes_preserves_dom m sPtr bs (fun j hj => hSrcOk j (by omega)) q
  have hstOkAt : ∀ (off : Nat) (m' : Mem 64),
      (∀ q, (m'.get? q).isSome = (m.get? q).isSome) → off + 8 ≤ 32 →
      storeOk m' i64 (sPtr + BitVec.ofNat 64 off) := by
    intro off m' hdom hle
    rw [storeOk_of_dom hdom, storeOk_iff_forall_mem]
    intro j hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hSrcOk (off + j) (by change j < 8 at hj; omega)
  have hst1 : (m.storeBytes sPtr b2).storeBytes (sPtr + 8#64) b2 =
      m.storeBytes sPtr (b2 ++ b2) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 b2.length by rw [hb2Len]]
    exact storeBytes_append m sPtr b2 b2 (by rw [hb2Len]; decide)
  have hb4Len : (b2 ++ b2).length = 16 := by simp [hb2Len]
  have hst2 : (m.storeBytes sPtr (b2 ++ b2)).storeBytes (sPtr + 16#64) b2 =
      m.storeBytes sPtr ((b2 ++ b2) ++ b2) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 (b2 ++ b2).length by rw [hb4Len]]
    exact storeBytes_append m sPtr (b2 ++ b2) b2 (by rw [hb4Len, hb2Len]; decide)
  have hb6Len : ((b2 ++ b2) ++ b2).length = 24 := by simp [hb2Len]
  have hst3 : (m.storeBytes sPtr ((b2 ++ b2) ++ b2)).storeBytes (sPtr + 24#64) b2 =
      m.storeBytes sPtr (poisonBytesN c 8) := by
    rw [hp8, show (24#64 : BitVec 64) = BitVec.ofNat 64 ((b2 ++ b2) ++ b2).length by rw [hb6Len]]
    exact storeBytes_append m sPtr ((b2 ++ b2) ++ b2) b2 (by rw [hb6Len, hb2Len]; decide)
  dsimp only [emitPoison32B]
  -- Store 0 at sPtr + 0
  rw [denote_store_eq, denoteArg_lvl hd hsrc]; dsimp only [denoteArg, wp, arg_val_imm, arg_val_var]
  refine ⟨by simpa using hstOkAt 0 m (fun _ => rfl) (by omega), ?_⟩
  rw [storeMem_i64_splatU32]
  -- Let p8 = sPtr + 8, store 1
  rw [wp_let_op2, denoteArg_lvl hd hsrc]
  dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
  rw [← List.cons_append, denote_store_eq, denoteArg_var0_app]
  dsimp only [denoteArg, wp, arg_val_imm, arg_val_var]
  refine ⟨hstOkAt 8 _ (hstDom 8 b2 hb2Len (by omega)) (by omega), ?_⟩
  rw [storeMem_i64_splatU32, hst1]
  -- Let p16 = sPtr + 16, store 2
  have hs1 := denoteArg_lvl (vsLocal := ⟨i64, sPtr + 8#64⟩ :: vsLocal) (vsRest := vsRest)
    (d := d + 1) (by simp [hd]) (rev_getElem?_cons hsrc)
  rw [Nat.add_sub_cancel] at hs1
  rw [wp_let_op2, hs1]
  dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
  rw [← List.cons_append, denote_store_eq, denoteArg_var0_app]
  dsimp only [denoteArg, wp, arg_val_imm, arg_val_var]
  refine ⟨hstOkAt 16 _ (hstDom 16 (b2 ++ b2) hb4Len (by omega)) (by omega), ?_⟩
  rw [storeMem_i64_splatU32, hst2]
  -- Let p24 = sPtr + 24, store 3
  have hs2 := denoteArg_lvl (vsLocal := ⟨i64, sPtr + 16#64⟩ :: ⟨i64, sPtr + 8#64⟩ :: vsLocal)
    (vsRest := vsRest) (d := d + 2) (by simp [hd]) (rev_getElem?_cons (rev_getElem?_cons hsrc))
  rw [show d + 2 - 1 - srcLvl = d + 1 - srcLvl by omega] at hs2
  rw [wp_let_op2, hs2]
  dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
  rw [← List.cons_append, denote_store_eq, denoteArg_var0_app]
  dsimp only [denoteArg, wp, arg_val_imm, arg_val_var]
  refine ⟨hstOkAt 24 _ (hstDom 24 ((b2 ++ b2) ++ b2) hb6Len (by omega)) (by omega), ?_⟩
  rw [storeMem_i64_splatU32, hst3]
  exact hcont (⟨i64, sPtr + 24#64⟩ :: ⟨i64, sPtr + 16#64⟩ :: ⟨i64, sPtr + 8#64⟩ :: vsLocal)
    (by simp [hd])

/-- Single-stream `32`-byte wide copy body WP (covers both `2 × v4i32` and `4 × i64`, with or
without `4 × i64` poison stores). -/
public theorem emitWideCopySingle32B_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsLocal vsPre vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo useVec : Bool} {outerShift d : Nat}
    {JWide : Cont (ivSig w isTwo)} {ivs : Tup Val (ivSig w isTwo)}
    {st : CopyStream} {cs : ConcCopyStream} {poison? : Option (BitVec 32)}
    {m0 : Mem 64} {bs32 : List UInt8}
    (hd : vsLocal.length = d) (ho : vsPre.length = outerShift)
    (hok : BodyVal64Ok w isTwo ivs vsLocal)
    (hEv : evalCopyStreams vsOuter [st] = some [cs])
    (hbs32 : m0.loadBytes (cs.srcPtr w isTwo ivs) 32 = some bs32)
    (hdstOk : ∀ j < 32, (m0.get? (cs.dstPtr w isTwo ivs + BitVec.ofNat 64 j)).isSome = true)
    (hJ : JWide (ivTupAdd w isTwo ivs (BitVec.ofNat w (if cs.is64 then 4 else 8)))
      (singleAfterK m0 (cs.srcPtr w isTwo ivs) (cs.dstPtr w isTwo ivs) bs32 poison? 8)) :
    wp Γ Q X (denote Val Cont (emitWideCopySingle32B w isTwo useVec outerShift st poison? d)
      (vsLocal ++ pushTup ivs (vsPre ++ vsOuter)) (⟨ivSig w isTwo, JWide⟩ :: lsOuter)) m0 := by
  dsimp only [evalCopyStreams] at hEv
  cases hcs : evalCopyStream vsOuter st with
  | none => simp [hcs] at hEv
  | some c0 =>
    rw [hcs] at hEv; simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
      List.cons.injEq, and_true] at hEv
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
        let sPtr := sb + ((ivTupVal64 w isTwo ivs st.src.ivIdx + so) <<< st.shift)
        let dPtr := db + ((ivTupVal64 w isTwo ivs st.dst.ivIdx + doff) <<< st.shift)
        change m0.loadBytes sPtr 32 = some bs32 at hbs32
        have hlen32 : bs32.length = 32 := loadBytes_length hbs32
        have hSrcOk : ∀ j < 32, (m0.get? (sPtr + BitVec.ofNat 64 j)).isSome = true := by
          intro j hj
          exact Option.isSome_iff_exists.mpr ⟨_, (loadBytes_eq_some_iff_get?.mp hbs32).2 j hj⟩
        have hshLt : st.shift < 64 := by dsimp [CopyStream.shift]; cases st.is64 <;> decide
        change JWide (ivTupAdd w isTwo ivs (BitVec.ofNat w (if st.is64 then 4 else 8)))
          (singleAfterK m0 sPtr dPtr bs32 poison? 8) at hJ
        have hafter : ∀ (p? : Option (BitVec 32)) (vsEnd : List ((t : Ty) × Val t))
            (srcLvl dEnd : Nat),
            vsEnd.length = dEnd → vsEnd.reverse[srcLvl]? = some ⟨i64, sPtr⟩ →
            JWide (ivTupAdd w isTwo ivs (BitVec.ofNat w (if st.is64 then 4 else 8)))
              (singleAfterK m0 sPtr dPtr bs32 p? 8) →
            wp Γ Q X (denote Val Cont
              (match p? with
                | none => mkStepJump w isTwo dEnd (if st.is64 then 4 else 8)
                | some c => emitPoison32B srcLvl dEnd c
                    (fun dP => mkStepJump w isTwo dP (if st.is64 then 4 else 8)))
              (vsEnd ++ pushTup ivs (vsPre ++ vsOuter)) (⟨ivSig w isTwo, JWide⟩ :: lsOuter))
              (m0.storeBytes dPtr bs32) := by
          intro p? vsEnd srcLvl dEnd hdE hsE hJp
          cases p? with
          | none => exact mkStepJump_wp hdE hJp
          | some c =>
            have hdom1 : ∀ q, ((m0.storeBytes dPtr bs32).get? q).isSome = (m0.get? q).isSome :=
              fun q => storeBytes_preserves_dom m0 dPtr bs32
                (fun j hj => hdstOk j (hlen32 ▸ hj)) q
            exact emitPoison32B_wp hdE hsE (fun j hj => by rw [hdom1]; exact hSrcOk j hj)
              fun vsP hdP => mkStepJump_wp hdP hJp
        dsimp only [emitWideCopySingle32B]
        refine emitBodyAddr_wp hd ho hok hsrcEv hshLt fun vs1 srcLvl d1 hd1 hsrc1 _ hok1 => ?_
        refine emitBodyAddr_wp hd1 ho hok1 hdstEv hshLt fun vs2 dstLvl d2 hd2 hdst2 hext2 _ => ?_
        have hsrc2 : vs2.reverse[srcLvl]? = some ⟨i64, sPtr⟩ := hext2 srcLvl _ hsrc1
        have hdstOkAt : ∀ (off sz : Nat) (m' : Mem 64),
            (∀ q, (m'.get? q).isSome = (m0.get? q).isSome) → off + sz ≤ 32 →
            ∀ j < sz, (m'.get? ((dPtr + BitVec.ofNat 64 off) + BitVec.ofNat 64 j)).isSome =
              true := by
          intro off sz m' hdom hle j hj
          rw [hdom, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hdstOk (off + j) (by omega)
        cases useVec with
        | true =>
          simp only [↓reduceIte]
          -- Split bs32 = bsA (16B) ++ bsB (16B)
          have hsp := hbs32
          rw [show (32 : Nat) = 16 + 16 from rfl, loadBytes_add] at hsp
          cases hlbA : m0.loadBytes sPtr 16 with
          | none => rw [hlbA] at hsp; cases hsp
          | some bsA =>
            rw [hlbA] at hsp
            cases hlbB : m0.loadBytes (sPtr + 16#64) 16 with
            | none => rw [hlbB] at hsp; cases hsp
            | some bsB =>
              rw [hlbB] at hsp
              simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hsp
              have hlenA : bsA.length = 16 := loadBytes_length hlbA
              have hlenB : bsB.length = 16 := loadBytes_length hlbB
              -- Load v0 (v4i32) from sPtr
              rw [denote_load_eq, denoteArg_lvl hd2 hsrc2]; dsimp only [wp]
              obtain ⟨v0, hlv0⟩ := loadVal_of_loadBytes_nonBool (t := v4i32) (by decide) hlbA
              obtain ⟨bsA', hbsA', _, hst0⟩ :=
                loadVal_nonBool_spec (t := v4i32) (by decide) rfl hlv0
              change m0.loadBytes sPtr 16 = some bsA' at hbsA'
              rw [hlbA] at hbsA'; cases hbsA'
              refine ⟨v0, hlv0, ?_⟩
              -- Let s16 = sPtr + 16
              have hs1 := denoteArg_lvl (vsLocal := ⟨v4i32, v0⟩ :: vs2)
                (vsRest := pushTup ivs (vsPre ++ vsOuter)) (d := d2 + 1) (by simp [hd2])
                (rev_getElem?_cons hsrc2)
              rw [Nat.add_sub_cancel] at hs1
              rw [← List.cons_append, wp_let_op2, hs1]
              dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
              -- Load v1 (v4i32) from sPtr + 16
              rw [denote_load_eq, denoteArg_var0]; dsimp only [wp]
              obtain ⟨v1, hlv1⟩ := loadVal_of_loadBytes_nonBool (t := v4i32) (by decide) hlbB
              obtain ⟨bsB', hbsB', _, hst1⟩ :=
                loadVal_nonBool_spec (t := v4i32) (by decide) rfl hlv1
              change m0.loadBytes (sPtr + 16#64) 16 = some bsB' at hbsB'
              rw [hlbB] at hbsB'; cases hbsB'
              refine ⟨v1, hlv1, ?_⟩
              let vs5 := ⟨v4i32, v1⟩ :: ⟨i64, sPtr + 16#64⟩ :: ⟨v4i32, v0⟩ :: vs2
              have hdst5 := denoteArg_lvl (vsLocal := vs5)
                (vsRest := pushTup ivs (vsPre ++ vsOuter)) (d := d2 + 3) (by simp [vs5, hd2])
                (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons hdst2)))
              have heq5 : d2 + 3 - 1 - dstLvl = d2 + 2 - dstLvl := by omega
              rw [heq5] at hdst5
              have hv0_5 : denoteArg (vs5 ++ pushTup ivs (vsPre ++ vsOuter)) (.var 2) =
                  some (.var v0) := by
                dsimp only [vs5, List.cons_append, denoteArg, lookupV, listGet?]; rw [castTy_self]
              -- Store v0 to dPtr
              rw [← List.cons_append, ← List.cons_append, denote_store_eq, hv0_5, hdst5]
              dsimp only [wp, arg_val_var]
              refine ⟨by
                rw [storeOk_iff_forall_mem]
                exact fun j hj => hdstOk j (by change j < 16 at hj; omega), ?_⟩
              rw [hst0]
              have hdomA : ∀ q, ((m0.storeBytes dPtr bsA).get? q).isSome = (m0.get? q).isSome :=
                fun q => storeBytes_preserves_dom m0 dPtr bsA (fun j hj => hdstOk j (by omega)) q
              -- Let d16 = dPtr + 16
              rw [wp_let_op2, hdst5]
              dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
              -- Store v1 to dPtr + 16
              have hv1_6 : denoteArg
                  ((⟨i64, dPtr + 16#64⟩ :: vs5) ++ pushTup ivs (vsPre ++ vsOuter)) (.var 1) =
                  some (.var v1) := by
                dsimp only [vs5, List.cons_append, denoteArg, lookupV, listGet?]; rw [castTy_self]
              rw [← List.cons_append, denote_store_eq, hv1_6, denoteArg_var0_app]
              dsimp only [wp, arg_val_var]
              refine ⟨by
                rw [storeOk_iff_forall_mem]
                exact fun j hj => hdstOkAt 16 16 _ hdomA (by omega) j hj, ?_⟩
              have hstAB : (m0.storeBytes dPtr bsA).storeBytes (dPtr + 16#64) bsB =
                  m0.storeBytes dPtr bs32 := by
                rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 bsA.length by rw [hlenA],
                  storeBytes_append m0 dPtr bsA bsB (by rw [hlenA, hlenB]; decide), hsp]
              rw [hst1, hstAB]
              exact hafter poison? (⟨i64, dPtr + 16#64⟩ :: vs5) srcLvl (d2 + 4) (by simp [vs5, hd2])
                (rev_getElem?_cons (rev_getElem?_cons
                  (rev_getElem?_cons (rev_getElem?_cons hsrc2)))) hJ
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          -- Split bs32 into 4 × 8B chunks: bs0, bs1, bs2, bs3
          have hsp := hbs32
          have hsp16 : sPtr + 8#64 + 8#64 = sPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
          have hsp24 : sPtr + 16#64 + 8#64 = sPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
          rw [show (32 : Nat) = 8 + 24 from rfl, loadBytes_add] at hsp
          cases hlb0 : m0.loadBytes sPtr 8 with
          | none => rw [hlb0] at hsp; cases hsp
          | some bs0 =>
            rw [hlb0] at hsp; simp only [Option.bind_some] at hsp
            rw [show (24 : Nat) = 8 + 16 from rfl, loadBytes_add, hsp16] at hsp
            cases hlb1 : m0.loadBytes (sPtr + 8#64) 8 with
            | none => rw [hlb1] at hsp; cases hsp
            | some bs1 =>
              rw [hlb1] at hsp; simp only [Option.bind_some] at hsp
              rw [show (16 : Nat) = 8 + 8 from rfl, loadBytes_add, hsp24] at hsp
              cases hlb2 : m0.loadBytes (sPtr + 16#64) 8 with
              | none => rw [hlb2] at hsp; cases hsp
              | some bs2 =>
                rw [hlb2] at hsp; simp only [Option.bind_some] at hsp
                cases hlb3 : m0.loadBytes (sPtr + 24#64) 8 with
                | none => rw [hlb3] at hsp; cases hsp
                | some bs3 =>
                  rw [hlb3] at hsp
                  simp only [Option.map_some, Option.some.injEq] at hsp
                  have hl0 : bs0.length = 8 := loadBytes_length hlb0
                  have hl1 : bs1.length = 8 := loadBytes_length hlb1
                  have hl2 : bs2.length = 8 := loadBytes_length hlb2
                  have hl3 : bs3.length = 8 := loadBytes_length hlb3
                  -- Load 0..3
                  obtain ⟨v0, hlv0⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hlb0
                  obtain ⟨b0', hb0', _, hst0⟩ :=
                    loadVal_nonBool_spec (t := i64) (by decide) rfl hlv0
                  change m0.loadBytes sPtr 8 = some b0' at hb0'
                  rw [hlb0] at hb0'; cases hb0'
                  obtain ⟨v1, hlv1⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hlb1
                  obtain ⟨b1', hb1', _, hst1⟩ :=
                    loadVal_nonBool_spec (t := i64) (by decide) rfl hlv1
                  change m0.loadBytes (sPtr + 8#64) 8 = some b1' at hb1'
                  rw [hlb1] at hb1'; cases hb1'
                  obtain ⟨v2, hlv2⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hlb2
                  obtain ⟨b2', hb2', _, hst2⟩ :=
                    loadVal_nonBool_spec (t := i64) (by decide) rfl hlv2
                  change m0.loadBytes (sPtr + 16#64) 8 = some b2' at hb2'
                  rw [hlb2] at hb2'; cases hb2'
                  obtain ⟨v3, hlv3⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hlb3
                  obtain ⟨b3', hb3', _, hst3⟩ :=
                    loadVal_nonBool_spec (t := i64) (by decide) rfl hlv3
                  change m0.loadBytes (sPtr + 24#64) 8 = some b3' at hb3'
                  rw [hlb3] at hb3'; cases hb3'
                  -- Step through 4 loads
                  rw [denote_load_eq, denoteArg_lvl hd2 hsrc2]; dsimp only [wp]
                  refine ⟨v0, hlv0, ?_⟩
                  have hsrc_1 := denoteArg_lvl (vsLocal := ⟨i64, v0⟩ :: vs2)
                    (vsRest := pushTup ivs (vsPre ++ vsOuter)) (d := d2 + 1) (by simp [hd2])
                    (rev_getElem?_cons hsrc2)
                  rw [Nat.add_sub_cancel] at hsrc_1
                  rw [← List.cons_append, wp_let_op2, hsrc_1]
                  dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
                  rw [denote_load_eq, denoteArg_var0]; dsimp only [wp]
                  refine ⟨v1, hlv1, ?_⟩
                  let vsA := ⟨i64, v1⟩ :: ⟨i64, sPtr + 8#64⟩ :: ⟨i64, v0⟩ :: vs2
                  have hsrc_3 := denoteArg_lvl (vsLocal := vsA)
                    (vsRest := pushTup ivs (vsPre ++ vsOuter)) (d := d2 + 3) (by simp [vsA, hd2])
                    (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons hsrc2)))
                  rw [show d2 + 3 - 1 - srcLvl = d2 + 2 - srcLvl by omega] at hsrc_3
                  rw [← List.cons_append, ← List.cons_append, wp_let_op2, hsrc_3]
                  dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
                  rw [denote_load_eq, denoteArg_var0]; dsimp only [wp]
                  refine ⟨v2, hlv2, ?_⟩
                  let vsB := ⟨i64, v2⟩ :: ⟨i64, sPtr + 16#64⟩ :: vsA
                  have hsrc_5 := denoteArg_lvl (vsLocal := vsB)
                    (vsRest := pushTup ivs (vsPre ++ vsOuter)) (d := d2 + 5)
                    (by simp [vsB, vsA, hd2])
                    (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons
                      (rev_getElem?_cons (rev_getElem?_cons hsrc2)))))
                  rw [show d2 + 5 - 1 - srcLvl = d2 + 4 - srcLvl by omega] at hsrc_5
                  rw [← List.cons_append, ← List.cons_append, wp_let_op2, hsrc_5]
                  dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
                  rw [denote_load_eq, denoteArg_var0]; dsimp only [wp]
                  refine ⟨v3, hlv3, ?_⟩
                  let vsC := ⟨i64, v3⟩ :: ⟨i64, sPtr + 24#64⟩ :: vsB
                  have hdst_7 := denoteArg_lvl (vsLocal := vsC)
                    (vsRest := pushTup ivs (vsPre ++ vsOuter)) (d := d2 + 7)
                    (by simp [vsC, vsB, vsA, hd2])
                    (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons
                      (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons hdst2)))))))
                  rw [show d2 + 7 - 1 - dstLvl = d2 + 6 - dstLvl by omega] at hdst_7
                  -- Store 0 (v0 -> dPtr)
                  rw [← List.cons_append, ← List.cons_append, denote_store_eq]
                  have hv0_7 : denoteArg (vsC ++ pushTup ivs (vsPre ++ vsOuter)) (.var 6) =
                      some (.var v0) := by
                    dsimp only [vsC, vsB, vsA, List.cons_append, denoteArg, lookupV, listGet?]
                    rw [castTy_self]
                  rw [hv0_7, hdst_7]; dsimp only [wp, arg_val_var]
                  refine ⟨by
                    rw [storeOk_iff_forall_mem]
                    exact fun j hj => hdstOk j (by change j < 8 at hj; omega), ?_⟩
                  rw [hst0]
                  have hdom0 : ∀ q, ((m0.storeBytes dPtr bs0).get? q).isSome = (m0.get? q).isSome :=
                    fun q =>
                      storeBytes_preserves_dom m0 dPtr bs0 (fun j hj => hdstOk j (by omega)) q
                  -- Store 1 (v1 -> dPtr + 8)
                  rw [wp_let_op2, hdst_7]
                  dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
                  let vsD := ⟨i64, dPtr + 8#64⟩ :: vsC
                  rw [← List.cons_append, denote_store_eq]
                  have hv1_8 : denoteArg (vsD ++ pushTup ivs (vsPre ++ vsOuter)) (.var 5) =
                      some (.var v1) := by
                    dsimp only [vsD, vsC, vsB, vsA, List.cons_append, denoteArg, lookupV, listGet?]
                    rw [castTy_self]
                  rw [hv1_8, denoteArg_var0_app]; dsimp only [wp, arg_val_var]
                  refine ⟨by
                    rw [storeOk_iff_forall_mem]
                    exact fun j hj => hdstOkAt 8 8 _ hdom0 (by omega) j hj, ?_⟩
                  have hst01 : (m0.storeBytes dPtr bs0).storeBytes (dPtr + 8#64) bs1 =
                      m0.storeBytes dPtr (bs0 ++ bs1) := by
                    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 bs0.length by rw [hl0]]
                    exact storeBytes_append m0 dPtr bs0 bs1 (by rw [hl0, hl1]; decide)
                  rw [hst1, hst01]
                  have hdom1 : ∀ q, ((m0.storeBytes dPtr (bs0 ++ bs1)).get? q).isSome =
                      (m0.get? q).isSome := fun q =>
                    storeBytes_preserves_dom m0 dPtr (bs0 ++ bs1)
                      (fun j hj => hdstOk j (by simp [hl0, hl1] at hj; omega)) q
                  -- Store 2 (v2 -> dPtr + 16)
                  have hdst_8 := denoteArg_lvl (vsLocal := vsD)
                    (vsRest := pushTup ivs (vsPre ++ vsOuter)) (d := d2 + 8)
                    (by simp [vsD, vsC, vsB, vsA, hd2])
                    (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons
                      (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons
                        (rev_getElem?_cons hdst2))))))))
                  rw [show d2 + 8 - 1 - dstLvl = d2 + 7 - dstLvl by omega] at hdst_8
                  rw [wp_let_op2, hdst_8]
                  dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
                  let vsE := ⟨i64, dPtr + 16#64⟩ :: vsD
                  rw [← List.cons_append, denote_store_eq]
                  have hv2_9 : denoteArg (vsE ++ pushTup ivs (vsPre ++ vsOuter)) (.var 4) =
                      some (.var v2) := by
                    dsimp only [vsE, vsD, vsC, vsB, vsA, List.cons_append, denoteArg, lookupV,
                      listGet?]
                    rw [castTy_self]
                  rw [hv2_9, denoteArg_var0_app]; dsimp only [wp, arg_val_var]
                  refine ⟨by
                    rw [storeOk_iff_forall_mem]
                    exact fun j hj => hdstOkAt 16 8 _ hdom1 (by omega) j hj, ?_⟩
                  have hst02 : (m0.storeBytes dPtr (bs0 ++ bs1)).storeBytes (dPtr + 16#64) bs2 =
                      m0.storeBytes dPtr ((bs0 ++ bs1) ++ bs2) := by
                    rw [show (16#64 : BitVec 64) =
                        BitVec.ofNat 64 (bs0 ++ bs1).length by simp [hl0, hl1]]
                    exact storeBytes_append m0 dPtr (bs0 ++ bs1) bs2 (by simp [hl0, hl1, hl2])
                  rw [hst2, hst02]
                  have hdom2 : ∀ q, ((m0.storeBytes dPtr ((bs0 ++ bs1) ++ bs2)).get? q).isSome =
                      (m0.get? q).isSome := fun q =>
                    storeBytes_preserves_dom m0 dPtr ((bs0 ++ bs1) ++ bs2)
                      (fun j hj => hdstOk j (by simp [hl0, hl1, hl2] at hj; omega)) q
                  -- Store 3 (v3 -> dPtr + 24)
                  have hdst_9 := denoteArg_lvl (vsLocal := vsE)
                    (vsRest := pushTup ivs (vsPre ++ vsOuter)) (d := d2 + 9)
                    (by simp [vsE, vsD, vsC, vsB, vsA, hd2])
                    (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons
                      (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons
                        (rev_getElem?_cons hdst2)))))))))
                  rw [show d2 + 9 - 1 - dstLvl = d2 + 8 - dstLvl by omega] at hdst_9
                  rw [wp_let_op2, hdst_9]
                  dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
                  let vsF := ⟨i64, dPtr + 24#64⟩ :: vsE
                  rw [← List.cons_append, denote_store_eq]
                  have hv3_10 : denoteArg (vsF ++ pushTup ivs (vsPre ++ vsOuter)) (.var 3) =
                      some (.var v3) := by
                    dsimp only [vsF, vsE, vsD, vsC, vsB, vsA, List.cons_append, denoteArg, lookupV,
                      listGet?]
                    rw [castTy_self]
                  rw [hv3_10, denoteArg_var0_app]; dsimp only [wp, arg_val_var]
                  refine ⟨by
                    rw [storeOk_iff_forall_mem]
                    exact fun j hj => hdstOkAt 24 8 _ hdom2 (by omega) j hj, ?_⟩
                  have hst03 : (m0.storeBytes dPtr ((bs0 ++ bs1) ++ bs2)).storeBytes
                      (dPtr + 24#64) bs3 = m0.storeBytes dPtr bs32 := by
                    rw [show (24#64 : BitVec 64) =
                        BitVec.ofNat 64 ((bs0 ++ bs1) ++ bs2).length by simp [hl0, hl1, hl2],
                      storeBytes_append m0 dPtr ((bs0 ++ bs1) ++ bs2) bs3
                        (by simp [hl0, hl1, hl2, hl3]), ← hsp]
                    simp [List.append_assoc]
                  rw [hst3, hst03]
                  exact hafter poison? vsF srcLvl (d2 + 10)
                    (by simp [vsF, vsE, vsD, vsC, vsB, vsA, hd2])
                    (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons
                      (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons
                        (rev_getElem?_cons (rev_getElem?_cons hsrc2)))))))))) hJ

/-- Single-stream forward-overlap separation guard WP: proves `(sHi ≤u dLo) || (dLo + 32 ≤u sLo)`
establishes `ForwardSafe sLo dLo len 32` when `32 ≤ len` and both intervals do not wrap. -/
public theorem mkForwardCheckTup_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsLocal vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} {isTwo : Bool} {JLoop : Cont (ivSig w isTwo)}
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {initVals : Tup (Arg Val) (ivSig w isTwo)}
    {onPass : Nat → TFlat rs} {sLo sHi dLo d len : Nat} {vSLo vDLo : BitVec 64} {m : Mem 64}
    (hd : vsLocal.length = d)
    (hInit : denoteArgs vsOuter initArgs = some initVals)
    (hFall : JLoop (vals initVals) m)
    (hLen : 32 ≤ len)
    (hSnw : IntervalNoWrap vSLo len) (hDnw : IntervalNoWrap vDLo len)
    (hsLo : vsLocal.reverse[sLo]? = some ⟨i64, vSLo⟩)
    (hsHi : vsLocal.reverse[sHi]? = some ⟨i64, vSLo + BitVec.ofNat 64 len⟩)
    (hdLo : vsLocal.reverse[dLo]? = some ⟨i64, vDLo⟩)
    (hPass : ∀ (vs4 : List ((t : Ty) × Val t)),
      vs4.length = d + 4 → ForwardSafe vSLo vDLo len 32 →
      wp Γ Q X (denote Val Cont (onPass (d + 4)) (vs4 ++ vsOuter)
        (⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m) :
    wp Γ Q X (denote Val Cont (mkForwardCheckTup w isTwo initArgs onPass sLo sHi dLo d)
      (vsLocal ++ vsOuter) (⟨ivSig w isTwo, JLoop⟩ :: lsOuter)) m := by
  dsimp only [mkForwardCheckTup]
  rw [wp_let_op2, denoteArg_lvl hd hsHi, denoteArg_lvl hd hdLo]
  dsimp only [OpCode.wp, Arg.val, liftCmp, CmpOp.evalBits, pushTup]
  let cA := (vSLo + BitVec.ofNat 64 len).ule vDLo
  have hdLo1 := denoteArg_lvl (vsLocal := ⟨.bool, cA⟩ :: vsLocal) (vsRest := vsOuter)
    (d := d + 1) (by simp [hd]) (rev_getElem?_cons hdLo)
  rw [Nat.add_sub_cancel] at hdLo1
  rw [← List.cons_append, wp_let_op2, hdLo1]
  dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
  let vs2 := ⟨i64, vDLo + 32#64⟩ :: ⟨.bool, cA⟩ :: vsLocal
  have hsLo2 := denoteArg_lvl (vsLocal := vs2) (vsRest := vsOuter) (d := d + 2) (by simp [vs2, hd])
    (rev_getElem?_cons (rev_getElem?_cons hsLo))
  rw [show d + 2 - 1 - sLo = d + 1 - sLo by omega] at hsLo2
  rw [← List.cons_append, wp_let_op2, denoteArg_var0_app, hsLo2]
  dsimp only [OpCode.wp, Arg.val, liftCmp, CmpOp.evalBits, pushTup]
  let cB := (vDLo + 32#64).ule vSLo
  let vs3 := ⟨.bool, cB⟩ :: vs2
  have hcA3 : denoteArg (vs3 ++ vsOuter) (.var 2) = some (.var (t := .bool) cA) := by
    dsimp only [vs3, vs2, List.cons_append, denoteArg, lookupV, listGet?]; rw [castTy_self]
  rw [← List.cons_append, wp_let_op2, hcA3, denoteArg_var0_app]
  dsimp only [OpCode.wp, Arg.val, lift2, pushTup]
  rw [← List.cons_append, denote_jnz_eq, denoteArg_var0_app]
  dsimp only [wp, Arg.val]
  constructor
  · intro hOr
    have hFS : ForwardSafe vSLo vDLo len 32 := by
      unfold ForwardSafe IntervalNoWrap at *
      rw [Bool.or_eq_true] at hOr
      rcases hOr with h1 | h2
      · left
        have h := BitVec.le_def.mpr (of_decide_eq_true h1)
        rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.mod_eq_of_lt hSnw] at h
        exact h
      · right
        have h := BitVec.le_def.mpr (of_decide_eq_true h2)
        rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at h
        exact h
    exact hPass (⟨.bool, cA || cB⟩ :: vs3) (by simp [vs3, vs2, hd]) hFS
  · intro _
    rw [denote_jump_eq, lookupL_0,
      denoteArgs_shiftTupAbove_len (vsLocal := ⟨.bool, cA || cB⟩ :: vs3) initArgs (d + 4)
        (by simp [vs3, vs2, hd]) hInit]
    exact hFall

/-! ## Section 3: Symmetric Pair Deduplication Soundness -/

private theorem normPairKey_eq_iff (a b : (Nat × Nat) × (Nat × Nat)) :
    normPairKey a = normPairKey b → (a = b ∨ a = (b.2, b.1)) := by
  dsimp only [normPairKey]
  by_cases h1 : (decide (a.1.1 < a.2.1) || (a.1.1 == a.2.1 && decide (a.1.2 ≤ a.2.2))) = true <;>
    by_cases h2 : (decide (b.1.1 < b.2.1) || (b.1.1 == b.2.1 && decide (b.1.2 ≤ b.2.2))) = true <;>
    intro h
  · rw [ite_eq_left h1, ite_eq_left h2] at h; exact Or.inl h
  · rw [ite_eq_left h1, ite_eq_right h2] at h
    right; cases a; cases b; simp only [Prod.mk.injEq] at h ⊢; exact h
  · rw [ite_eq_right h1, ite_eq_left h2] at h
    right; cases a; cases b; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  · rw [ite_eq_right h1, ite_eq_right h2] at h
    left; cases a; cases b; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩

/-- Every pair `p ∈ xs` (or its swap `(p.2, p.1)`) is preserved by `dedupIntervalPairs`. -/
public theorem mem_dedupIntervalPairs_symm {xs : List ((Nat × Nat) × (Nat × Nat))}
    {p : (Nat × Nat) × (Nat × Nat)} (h : p ∈ xs) :
    p ∈ dedupIntervalPairs xs ∨ (p.2, p.1) ∈ dedupIntervalPairs xs := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    dsimp only [dedupIntervalPairs]
    rw [List.mem_cons] at h
    by_cases hany :
        (dedupIntervalPairs rest).any (fun q => normPairKey q == normPairKey x) = true
    · rw [ite_eq_left hany]
      rcases h with rfl | hrest
      · obtain ⟨q, hqMem, hqEq⟩ := List.any_eq_true.mp hany
        rcases normPairKey_eq_iff q p (beq_iff_eq.mp hqEq) with rfl | hswap
        · exact Or.inl hqMem
        · right; rw [← hswap]; exact hqMem
      · exact ih hrest
    · rw [ite_eq_right hany]
      rcases h with rfl | hrest
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr (List.mem_cons_of_mem _ h2)

/-! ## Section 4: `widenFillVec16Single` WP Soundness -/

private theorem denoteArg_imm {V : Ty → Type} (vs : List ((t : Ty) × V t)) {t : Ty} (c : Val t) :
    denoteArg vs (.imm c : Arg K t) = some (.imm c) := rfl

private theorem denoteArg_var_eq {V : Ty → Type} {vs : List ((t : Ty) × V t)} {t : Ty}
    {i : Nat} {v : V t} (h : lookupV vs t i = some v) :
    denoteArg vs (.var i : Arg K t) = some (.var v) := by
  dsimp only [denoteArg]; rw [h]

private theorem storeMem_i64_bytes (m : Mem 64) (p v : BitVec 64) :
    storeMem m i64 p v = m.storeBytes p (Int.toBytes 8 v.toInt) := by
  rw [storeMem_eq_storeBytes, bv64_setWidth_toBits]; rfl

private theorem storeBytes_idemp (m : Mem 64) (a : BitVec 64) (bs : List UInt8) :
    (m.storeBytes a bs).storeBytes a bs = m.storeBytes a bs := by
  apply Std.ExtHashMap.ext_getElem?
  intro k
  open scoped MemGrind in grind [mem_storeBytes_def]

private theorem storeBytes_idemp_prefix (m : Mem 64) (a : BitVec 64) (bs1 bs2 : List UInt8)
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    (m.storeBytes a bs1).storeBytes a (bs1 ++ bs2) = m.storeBytes a (bs1 ++ bs2) := by
  rw [← storeBytes_append (m.storeBytes a bs1) a bs1 bs2 hlen,
    storeBytes_idemp m a bs1, storeBytes_append m a bs1 bs2 hlen]

private theorem loadBytes_storeBytes_self (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (hlen : bs.length ≤ 2 ^ 64) :
    (m.storeBytes a bs).loadBytes a bs.length = some bs := by
  rw [loadBytes_eq_some_iff_get?]
  refine ⟨rfl, fun j hj => ?_⟩
  have h1 := get?_At_idx bs a j (Nat.lt_of_lt_of_le hj hlen) hlen
  simp only [mem_storeBytes_def, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union] at h1 ⊢
  rw [h1, List.getElem?_eq_getElem hj, Option.some_or]

private theorem flatten_replicate_twice (bs : List UInt8) (m : Nat) :
    (List.replicate (2 * m) bs).flatten = (List.replicate m (bs ++ bs)).flatten := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons,
      List.replicate_succ, List.flatten_cons, ← List.append_assoc, ih]

private theorem lookupV_append_left {V : Ty → Type} :
    ∀ (vs1 vs2 : List ((t : Ty) × V t)) (t : Ty) (i : Nat),
      i < vs1.length → lookupV (vs1 ++ vs2) t i = lookupV vs1 t i
  | [], _, _, _, hi => by simp at hi
  | _ :: _, _, _, 0, _ => rfl
  | _ :: rest, vs2, t, i + 1, hi =>
    lookupV_append_left rest vs2 t i (by simp only [List.length_cons] at hi; omega)

private theorem lookupV_append_drop_ge {V : Ty → Type} :
    ∀ (vs1 vs2 : List ((t : Ty) × V t)) (t : Ty) (i : Nat),
      vs1.length ≤ i → lookupV (vs1 ++ vs2) t i = lookupV vs2 t (i - vs1.length)
  | [], _, _, _, _ => by simp
  | _ :: rest, vs2, t, i + 1, hi => by
    change lookupV (rest ++ vs2) t i = lookupV vs2 t ((i + 1) - (rest.length + 1))
    rw [Nat.succ_sub_succ]
    exact lookupV_append_drop_ge rest vs2 t i (by simp only [List.length_cons] at hi; omega)
  | _ :: _, _, _, 0, hi => by simp at hi

private theorem matchAddImm64_eval {targetIdx : Nat} {targetOff : BitVec 64} {ts : List Ty}
    {op : Op K ts} (h : matchAddImm64 targetIdx targetOff op = true)
    {vs : List ((t : Ty) × Val t)} {ptrVal : BitVec 64}
    (hptr : lookupV vs i64 targetIdx = some ptrVal) :
    ∃ hts : ts = [i64], ∀ {vargs : Tup (Arg Val) op.sig},
      denoteArgs vs op.args = some vargs →
      ∀ P, op.code.wp (vals vargs) P → P (hts ▸ (ptrVal + targetOff, ())) := by
  have hts := matchAddImm64_ts h; subst hts
  rcases op with ⟨code, args⟩
  cases code with
  | add =>
    dsimp only [matchAddImm64] at h
    rw [dite_eq_left rfl] at h
    rcases args with ⟨a, b, ⟨⟩⟩
    refine ⟨rfl, fun {vargs} hda P hwp => ?_⟩
    rw [denoteArgs_pair_eq] at hda
    cases ha : denoteArg vs a with
    | none => rw [ha] at hda; cases hda
    | some va =>
      cases hb : denoteArg vs b with
      | none => rw [ha, hb] at hda; cases hda
      | some vb =>
        rw [ha, hb] at hda; cases hda
        dsimp only [OpCode.wp, lift2, vals, i64] at hwp
        cases a <;> cases b <;> dsimp only at h <;> try cases h
        · simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩
          dsimp only [denoteArg] at ha hb; rw [hptr] at ha; cases ha; cases hb; exact hwp
        · simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩
          dsimp only [denoteArg] at ha hb; rw [hptr] at hb; cases ha; cases hb
          rwa [BitVec.add_comm] at hwp
  | _ => dsimp only [matchAddImm64] at h; cases h

private theorem matchStepTail_eval {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {w iIdx : Nat} {step : BitVec w} {tf : TFlat rs} {vs : List ((t : Ty) × Val t)}
    {J0 : Cont [.bits w]} {ls : List ((ts : List Ty) × Cont ts)} {m : Mem 64}
    (hm : matchStepTail w tf = some (iIdx, step))
    (hwp : wp Γ Q X (denote Val Cont tf vs (⟨[.bits w], J0⟩ :: ls)) m) :
    ∃ iv : BitVec w, lookupV vs (.bits w) iIdx = some iv ∧ J0 (iv + step, ()) m := by
  rcases matchStepTail_eq_some hm with rfl | rfl
  · dsimp only [op2] at hwp
    rw [denote_let_eq, denoteArgs_pair_eq] at hwp
    cases ha : denoteArg vs (.var iIdx : Arg K (.bits w)) with
    | none => rw [ha] at hwp; exact False.elim (wp_hlt_false hwp)
    | some va =>
      rw [ha, denoteArg_imm] at hwp; dsimp only [denoteArg] at ha
      cases hl : lookupV vs (.bits w) iIdx with
      | none => rw [hl] at ha; cases ha
      | some iv =>
        rw [hl] at ha; cases ha; rw [wp_let] at hwp
        dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val, pushTup] at hwp
        rw [denote_jump_eq, lookupL_0, denoteArgs_singleton_eq, denoteArg_var0] at hwp
        exact ⟨iv, rfl, hwp⟩
  · dsimp only [op2] at hwp
    rw [denote_let_eq, denoteArgs_pair_eq, denoteArg_imm] at hwp
    cases hb : denoteArg vs (.var iIdx : Arg K (.bits w)) with
    | none => rw [hb] at hwp; exact False.elim (wp_hlt_false hwp)
    | some vb =>
      rw [hb] at hwp; dsimp only [denoteArg] at hb
      cases hl : lookupV vs (.bits w) iIdx with
      | none => rw [hl] at hb; cases hb
      | some iv =>
        rw [hl] at hb; cases hb; rw [wp_let] at hwp
        dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val, pushTup] at hwp
        rw [denote_jump_eq, lookupL_0, denoteArgs_singleton_eq, denoteArg_var0] at hwp
        rw [BitVec.add_comm] at hwp
        exact ⟨iv, rfl, hwp⟩

private theorem matchContigI64Stores_wp_extract {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {w ptrIdx halfN iIdx : Nat} {fill64 : BitVec 64} {step : BitVec w}
    {ptrVal : BitVec 64} {J0 : Cont [.bits w]} {ls : List ((ts : List Ty) × Cont ts)} :
    ∀ (k : Nat) (tf : TFlat rs) (vsTemps vsBase : List ((t : Ty) × Val t)) (m : Mem 64),
      1 ≤ k → k ≤ 64 → vsTemps.length = k - 1 →
      lookupV vsBase i64 ptrIdx = some ptrVal →
      matchContigI64Stores w fill64 ptrIdx k tf = some (halfN, iIdx, step) →
      wp Γ Q X (denote Val Cont tf (vsTemps ++ vsBase) (⟨[.bits w], J0⟩ :: ls)) m →
      2 ≤ halfN ∧ halfN ≤ 32 ∧ 2 * halfN ≥ k ∧
        (∀ j < 8 * (2 * halfN - k),
          (m.get? ((ptrVal + BitVec.ofNat 64 (8 * k)) + BitVec.ofNat 64 j)).isSome = true) ∧
        (2 * halfN - 1 ≤ iIdx →
          ∃ iv : BitVec w,
            lookupV vsBase (.bits w) (iIdx - (2 * halfN - 1)) = some iv ∧
            J0 (iv + step, ())
              (m.storeBytes (ptrVal + BitVec.ofNat 64 (8 * k))
                (List.replicate (2 * halfN - k) (Int.toBytes 8 fill64.toInt)).flatten))
  | k, .let_ (ts := ts) op (.store (t := t) v a rest), vsTemps, vsBase, m,
      hk, hk64, hlen, hptr, hm, hwp => by
    dsimp only [matchContigI64Stores] at hm
    by_cases ht : t = i64
    · subst ht; rw [dite_eq_left rfl] at hm; dsimp only at hm
      cases v with
      | var _ => cases hm
      | imm c =>
        cases a with
        | imm _ => cases hm
        | var idx =>
          cases idx with
          | succ _ => cases hm
          | zero =>
            have hm' : (if (k < 64 && matchAddImm64 (ptrIdx + (k - 1))
                (BitVec.ofNat 64 (8 * k)) op && (c == fill64)) = true then
                matchContigI64Stores w fill64 ptrIdx (k + 1) rest else none) =
                some (halfN, iIdx, step) := hm
            by_cases hcond : (k < 64 && matchAddImm64 (ptrIdx + (k - 1))
                (BitVec.ofNat 64 (8 * k)) op && (c == fill64)) = true
            · rw [ite_eq_left hcond] at hm'
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
              rcases hcond with ⟨⟨hkLt, hadd⟩, rfl⟩
              have hptrT : lookupV (vsTemps ++ vsBase) i64 (ptrIdx + (k - 1)) = some ptrVal := by
                rw [lookupV_append_drop_ge vsTemps vsBase i64 _ (by omega),
                  show ptrIdx + (k - 1) - vsTemps.length = ptrIdx by omega]; exact hptr
              obtain ⟨hts, heval⟩ := matchAddImm64_eval hadd hptrT; subst hts
              rw [denote_let_eq] at hwp
              cases hda : denoteArgs (vsTemps ++ vsBase) op.args with
              | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
              | some vargs =>
                rw [hda] at hwp; rw [wp_let] at hwp
                have hst := heval hda _ hwp
                dsimp only [pushTup] at hst
                rw [denote_store_eq, denoteArg_imm, denoteArg_var0] at hst
                dsimp only [wp, Arg.val] at hst; rcases hst with ⟨hok, hrest⟩
                have hok8 : ∀ j < 8,
                    (m.get? ((ptrVal + BitVec.ofNat 64 (8 * k)) + BitVec.ofNat 64 j)).isSome =
                      true := (storeOk_iff_forall_mem m i64 _).mp hok
                have hm1 : storeMem m i64 (ptrVal + BitVec.ofNat 64 (8 * k)) c =
                    m.storeBytes (ptrVal + BitVec.ofNat 64 (8 * k)) (Int.toBytes 8 c.toInt) :=
                  storeMem_i64_bytes m (ptrVal + BitVec.ofNat 64 (8 * k)) c
                rw [hm1] at hrest
                have hsub := matchContigI64Stores_wp_extract (k + 1) rest
                  (⟨i64, ptrVal + BitVec.ofNat 64 (8 * k)⟩ :: vsTemps) vsBase _
                  (by omega) (by omega) (by simp [hlen]; omega) hptr hm' hrest
                rcases hsub with ⟨h2, h32, hge, hdomR, htail⟩
                have hdom1 : ∀ q,
                    ((m.storeBytes (ptrVal + BitVec.ofNat 64 (8 * k))
                      (Int.toBytes 8 c.toInt)).get? q).isSome = (m.get? q).isSome :=
                  storeBytes_preserves_dom m _ _
                    (fun j hj => hok8 j (by rwa [Int.toBytes_length] at hj))
                refine ⟨h2, h32, by omega, fun j hj => ?_, fun hige => ?_⟩
                · by_cases hj8 : j < 8
                  · exact hok8 j hj8
                  · have hr := hdomR (j - 8) (by omega); rw [hdom1] at hr
                    have haddr : (ptrVal + BitVec.ofNat 64 (8 * (k + 1))) +
                        BitVec.ofNat 64 (j - 8) =
                        (ptrVal + BitVec.ofNat 64 (8 * k)) + BitVec.ofNat 64 j := by
                      rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
                      apply BitVec.eq_of_toNat_eq
                      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                    rwa [haddr] at hr
                · obtain ⟨iv, hiv, hJ⟩ := htail hige; refine ⟨iv, hiv, ?_⟩
                  have hrep : 2 * halfN - k = (2 * halfN - (k + 1)) + 1 := by omega
                  rw [hrep, List.replicate_succ, List.flatten_cons]
                  have hlen8 : (Int.toBytes 8 c.toInt).length = 8 := Int.toBytes_length 8 _
                  have hlenAll : (Int.toBytes 8 c.toInt).length +
                      (List.replicate (2 * halfN - (k + 1))
                        (Int.toBytes 8 c.toInt)).flatten.length ≤ 2 ^ 64 := by
                    simp [hlen8]; omega
                  rw [← storeBytes_append m _ _ _ hlenAll, hlen8]
                  have haddr : (ptrVal + BitVec.ofNat 64 (8 * k)) + BitVec.ofNat 64 8 =
                      ptrVal + BitVec.ofNat 64 (8 * (k + 1)) := by
                    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
                  rwa [haddr]
            · rw [ite_eq_right hcond] at hm'; cases hm'
    · rw [dite_eq_right ht] at hm; cases hm
  | k, .let_ (ts := ts) op (.jump (ts := tsJ) j argsJ), vsTemps, vsBase, m,
      hk, hk64, hlen, hptr, hm, hwp => by
    dsimp only [matchContigI64Stores] at hm
    by_cases hcond : (4 ≤ k && k % 2 == 0) = true
    · rw [ite_eq_left hcond] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases Option.map_eq_some_iff.mp hm with ⟨⟨iIdx', step'⟩, hst, heq⟩; cases heq
      obtain ⟨iv, hiv, hJ⟩ := matchStepTail_eval hst hwp
      refine ⟨by omega, by omega, by omega, fun j hj => by omega, fun hige => ?_⟩
      have hkEq : 2 * (k / 2) - k = 0 := by omega
      rw [hkEq, List.replicate_zero, List.flatten_nil, storeBytes_nil_mem]
      rw [lookupV_append_drop_ge vsTemps vsBase (.bits w) iIdx' (by omega),
        show iIdx' - vsTemps.length = iIdx' - (2 * (k / 2) - 1) by omega] at hiv
      exact ⟨iv, hiv, hJ⟩
    · rw [ite_eq_right hcond] at hm; cases hm
  | k, .let_ _ (.let_ ..), _, _, _, _, _, _, _, hm, _
  | k, .let_ _ (.load ..), _, _, _, _, _, _, _, hm, _
  | k, .let_ _ (.call ..), _, _, _, _, _, _, _, hm, _
  | k, .let_ _ (.callTable ..), _, _, _, _, _, _, _, hm, _
  | k, .let_ _ (.roAddr ..), _, _, _, _, _, _, _, hm, _
  | k, .let_ _ (.stackalloc ..), _, _, _, _, _, _, _, hm, _
  | k, .let_ _ (.jnz ..), _, _, _, _, _, _, _, hm, _
  | k, .let_ _ (.ret ..), _, _, _, _, _, _, _, hm, _
  | k, .let_ _ (.exit ..), _, _, _, _, _, _, _, hm, _
  | k, .let_ _ .hlt, _, _, _, _, _, _, _, hm, _
  | k, .let_ _ (.group ..), _, _, _, _, _, _, _, hm, _
  | k, .load .., _, _, _, _, _, _, _, hm, _ | k, .store .., _, _, _, _, _, _, _, hm, _
  | k, .call .., _, _, _, _, _, _, _, hm, _ | k, .callTable .., _, _, _, _, _, _, _, hm, _
  | k, .roAddr .., _, _, _, _, _, _, _, hm, _ | k, .stackalloc .., _, _, _, _, _, _, _, hm, _
  | k, .jnz .., _, _, _, _, _, _, _, hm, _
  | k, .jump .., _, _, _, _, _, _, _, hm, _ | k, .ret .., _, _, _, _, _, _, _, hm, _
  | k, .exit .., _, _, _, _, _, _, _, hm, _ | k, .hlt, _, _, _, _, _, _, _, hm, _
  | k, .group .., _, _, _, _, _, _, _, hm, _ => by
    dsimp only [matchContigI64Stores] at hm
    by_cases hcond : (4 ≤ k && k % 2 == 0) = true
    · rw [ite_eq_left hcond] at hm
      rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _⟩, hst, _⟩
      rcases matchStepTail_eq_some hst with h | h <;> cases h
    · rw [ite_eq_right hcond] at hm; cases hm

private theorem mkV4i32StoreChainGo_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vfill0 ptr0 : Nat} {vfill : Val v4i32} {ptrVal : BitVec 64} {bs16 : List UInt8}
    {ls : List ((ts : List Ty) × Cont ts)}
    (hbs16 : bs16.length = 16)
    (hvStore : ∀ m' p', storeMem m' v4i32 p' vfill = m'.storeBytes p' bs16) :
    ∀ (m r : Nat) (tail : TFlat rs) (vs : List ((t : Ty) × Val t)) (mem : Mem 64),
      1 ≤ m → m + r ≤ 32 →
      lookupV vs i64 (ptr0 + (m - 1)) = some ptrVal →
      lookupV vs v4i32 (vfill0 + (m - 1)) = some vfill →
      (∀ j < 16 * r,
        (mem.get? ((ptrVal + BitVec.ofNat 64 (16 * m)) + BitVec.ofNat 64 j)).isSome = true) →
      (∀ vsAdd : List ((t : Ty) × Val t), vsAdd.length = r →
        wp Γ Q X (denote Val Cont tail (vsAdd ++ vs) ls)
          (mem.storeBytes (ptrVal + BitVec.ofNat 64 (16 * m))
            (List.replicate r bs16).flatten)) →
      wp Γ Q X (denote Val Cont (mkV4i32StoreChainGo vfill0 ptr0 m r tail) vs ls) mem
  | _, 0, _, _, mem, _, _, _, _, _, htail => by
    dsimp only [mkV4i32StoreChainGo]
    simpa [storeBytes_nil_mem] using htail [] rfl
  | m, r + 1, tail, vs, mem, hm, hmr, hp, hv, hdom, htail => by
    dsimp only [mkV4i32StoreChainGo]
    rw [wp_let_op2, denoteArg_var_eq hp, denoteArg_imm]
    dsimp only [OpCode.wp, lift2, vals, Arg.val, i64,
      pushTup]
    have hv1 : lookupV (⟨i64, ptrVal + BitVec.ofNat 64 (16 * m)⟩ :: vs) v4i32 (vfill0 + m) =
        some vfill := by rw [show vfill0 + m = (vfill0 + (m - 1)) + 1 by omega]; exact hv
    rw [denote_store_eq, denoteArg_var_eq hv1, denoteArg_var0]; dsimp only [wp, Arg.val]
    have hok16 : storeOk mem v4i32 (ptrVal + BitVec.ofNat 64 (16 * m)) :=
      (storeOk_iff_forall_mem mem v4i32 _).mpr fun j hj => hdom j (by change j < 16 at hj; omega)
    refine ⟨hok16, ?_⟩; rw [hvStore]
    have hdom1 : ∀ q, ((mem.storeBytes (ptrVal + BitVec.ofNat 64 (16 * m)) bs16).get? q).isSome =
        (mem.get? q).isSome := storeBytes_preserves_dom mem _ _ (fun j hj => hdom j (by omega))
    refine mkV4i32StoreChainGo_wp hbs16 hvStore (m + 1) r tail
      (⟨i64, ptrVal + BitVec.ofNat 64 (16 * m)⟩ :: vs) _ (by omega) (by omega)
      (by rw [show ptr0 + (m + 1 - 1) = (ptr0 + (m - 1)) + 1 by omega]; exact hp)
      (by rw [show vfill0 + (m + 1 - 1) = (vfill0 + (m - 1)) + 1 by omega]; exact hv)
      (fun j hj => by
        rw [hdom1]
        have haddr : (ptrVal + BitVec.ofNat 64 (16 * (m + 1))) + BitVec.ofNat 64 j =
            (ptrVal + BitVec.ofNat 64 (16 * m)) + BitVec.ofNat 64 (16 + j) := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [haddr]; exact hdom (16 + j) (by omega))
      (fun vsAdd hlen => ?_)
    have hst := htail (vsAdd ++ [⟨i64, ptrVal + BitVec.ofNat 64 (16 * m)⟩]) (by simp [hlen])
    rw [List.append_assoc] at hst
    have hlenAll : bs16.length + (List.replicate r bs16).flatten.length ≤ 2 ^ 64 := by
      simp [hbs16]; omega
    rw [List.replicate_succ, List.flatten_cons, ← storeBytes_append mem _ _ _ hlenAll, hbs16] at hst
    have haddr : (ptrVal + BitVec.ofNat 64 (16 * m)) + BitVec.ofNat 64 16 =
        ptrVal + BitVec.ofNat 64 (16 * (m + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    rwa [haddr] at hst

private theorem mkV4i32StoreChain_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vfill0 ptr0 halfN : Nat} {vfill : Val v4i32} {ptrVal : BitVec 64} {bs16 : List UInt8}
    {tail : TFlat rs} {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {mem : Mem 64}
    (h1 : 1 ≤ halfN) (h32 : halfN ≤ 32) (hbs16 : bs16.length = 16)
    (hvStore : ∀ m' p', storeMem m' v4i32 p' vfill = m'.storeBytes p' bs16)
    (hp : lookupV vs i64 ptr0 = some ptrVal) (hv : lookupV vs v4i32 vfill0 = some vfill)
    (hdom : ∀ j < 16 * halfN, (mem.get? (ptrVal + BitVec.ofNat 64 j)).isSome = true)
    (htail : ∀ vsAdd : List ((t : Ty) × Val t), vsAdd.length = halfN - 1 →
      wp Γ Q X (denote Val Cont tail (vsAdd ++ vs) ls)
        (mem.storeBytes ptrVal (List.replicate halfN bs16).flatten)) :
    wp Γ Q X (denote Val Cont (mkV4i32StoreChain vfill0 ptr0 halfN tail) vs ls) mem := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : halfN ≠ 0)
  dsimp only [mkV4i32StoreChain]; rw [denote_store_eq, denoteArg_var_eq hv, denoteArg_var_eq hp]
  dsimp only [wp, Arg.val]
  have hok16 : storeOk mem v4i32 ptrVal :=
    (storeOk_iff_forall_mem mem v4i32 _).mpr fun j hj => hdom j (by change j < 16 at hj; omega)
  refine ⟨hok16, ?_⟩; rw [hvStore]
  have hdom1 : ∀ q, ((mem.storeBytes ptrVal bs16).get? q).isSome = (mem.get? q).isSome :=
    storeBytes_preserves_dom mem _ _ (fun j hj => hdom j (by omega))
  refine mkV4i32StoreChainGo_wp hbs16 hvStore 1 r tail vs _ (by omega) (by omega)
    (by simpa using hp) (by simpa using hv)
    (fun j hj => by
      rw [hdom1, BitVec.add_assoc]
      have haddr : BitVec.ofNat 64 16 + BitVec.ofNat 64 j = BitVec.ofNat 64 (16 + j) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [show (16 * 1 : Nat) = 16 by omega, haddr]; exact hdom (16 + j) (by omega))
    (fun vsAdd hlen => ?_)
  have hst := htail vsAdd (by simpa using hlen)
  have hlenAll : bs16.length + (List.replicate r bs16).flatten.length ≤ 2 ^ 64 := by
    simp [hbs16]; omega
  rw [List.replicate_succ, List.flatten_cons, ← storeBytes_append mem _ _ _ hlenAll, hbs16] at hst
  simpa using hst

private theorem buildFillVec16Prefix_wp_sim {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {w hdrDepth : Nat} {sp : FillVec16Spec} {vfill : Val v4i32}
    {vsExtra vsOuter : List ((t : Ty) × Val t)} {JVec : Cont [.bits w]}
    {ls : List ((ts : List Ty) × Cont ts)}
    (hv0 : lookupV vsExtra v4i32 0 = some vfill)
    (hvStore : ∀ m' p', storeMem m' v4i32 p' vfill =
      m'.storeBytes p' (Int.toBytes 8 sp.fill64.toInt ++ Int.toBytes 8 sp.fill64.toInt)) :
    ∀ (t : TFlat rs) (vsLocal : List ((t : Ty) × Val t)) (preDepth : Nat) (m : Mem 64),
      vsLocal.length = 1 + hdrDepth + preDepth →
      matchFillVec16Prefix w hdrDepth preDepth t = some sp →
      wp Γ Q X (denote Val Cont t (vsLocal ++ vsOuter) (⟨[.bits w], JVec⟩ :: ls)) m →
      wp Γ Q X (denote Val Cont (buildFillVec16Prefix sp vsExtra.length vsLocal.length t)
        (vsLocal ++ (vsExtra ++ vsOuter)) (⟨[.bits w], JVec⟩ :: ls)) m
  | .let_ (ts := ts) op k, vsLocal, preDepth, m, hlen, hm, hwp => by
    dsimp only [matchFillVec16Prefix] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm
      rw [denote_let_eq] at hwp; dsimp only [buildFillVec16Prefix]; rw [denote_let_eq]
      cases hda : denoteArgs (vsLocal ++ vsOuter) op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some vargs =>
        rw [hda] at hwp; rw [denoteArgs_shiftTupAbove vsLocal vsExtra vsOuter op.args, hda]
        refine OpCode.wp_mono _ _ (fun xs hx => ?_) hwp
        dsimp only at hx ⊢
        rw [pushTup_append_assoc] at hx ⊢
        have hlen' : (pushTup xs vsLocal).length = 1 + hdrDepth + (preDepth + ts.length) := by
          rw [pushTup_length]; omega
        rw [show vsLocal.length + ts.length = (pushTup xs vsLocal).length by
          rw [pushTup_length, Nat.add_comm]]
        exact buildFillVec16Prefix_wp_sim hv0 hvStore k (pushTup xs vsLocal)
          (preDepth + ts.length) m hlen' hm hx
    · rw [ite_eq_right hpure] at hm; cases hm
  | .store (t := t0) v a rest, vsLocal, preDepth, m, hlen, hm, hwp => by
    dsimp only [matchFillVec16Prefix] at hm
    by_cases ht : t0 = i64
    · subst ht; rw [dite_eq_left rfl] at hm; dsimp only at hm
      cases v with
      | var _ => cases hm
      | imm fill64 =>
        cases a with
        | imm _ => cases hm
        | var ptrIdx =>
          by_cases hptrLt : ptrIdx < 1 + hdrDepth + preDepth
          · have hm' : (match matchContigI64Stores w fill64 ptrIdx 1 rest with
                | some (halfN, iIdx, step) =>
                  let nTemps := 2 * halfN - 1
                  if nTemps ≤ iIdx && iIdx < nTemps + preDepth + hdrDepth + 1 then
                    some { w, hdrDepth, preDepth, ptrIdx, fill64, halfN, iIdx, step }
                  else none
                | none => none) = some sp := by
              have h1 : (if ptrIdx < 1 + hdrDepth + preDepth then
                  match matchContigI64Stores w fill64 ptrIdx 1 rest with
                  | some (halfN, iIdx, step) =>
                    let nTemps := 2 * halfN - 1
                    if nTemps ≤ iIdx && iIdx < nTemps + preDepth + hdrDepth + 1 then
                      some { w, hdrDepth, preDepth, ptrIdx, fill64, halfN, iIdx, step }
                    else none
                  | none => none
                else none) = some sp := hm
              rwa [ite_eq_left hptrLt] at h1
            dsimp only [K] at hptrLt
            cases hmc : matchContigI64Stores w fill64 ptrIdx 1 rest with
            | none => rw [hmc] at hm'; cases hm'
            | some r =>
              rcases r with ⟨halfN, iIdx, step⟩; rw [hmc] at hm'; dsimp only at hm'
              by_cases hiBnd : (2 * halfN - 1 ≤ iIdx &&
                  iIdx < 2 * halfN - 1 + preDepth + hdrDepth + 1) = true
              · rw [ite_eq_left hiBnd] at hm'
                cases hm'; simp only [Bool.and_eq_true, decide_eq_true_eq] at hiBnd
                rw [denote_store_eq, denoteArg_imm] at hwp
                cases hpa : denoteArg (vsLocal ++ vsOuter) (.var ptrIdx : Arg K i64) with
                | none => rw [hpa] at hwp; exact False.elim (wp_hlt_false hwp)
                | some pA =>
                  rw [hpa] at hwp; dsimp only [wp, Arg.val] at hwp; rcases hwp with ⟨hok0, hrest⟩
                  dsimp only [denoteArg] at hpa
                  cases hpl : lookupV (vsLocal ++ vsOuter) i64 ptrIdx with
                  | none => rw [hpl] at hpa; cases hpa
                  | some ptrVal =>
                    rw [hpl] at hpa; cases hpa
                    have hptrLoc : lookupV vsLocal i64 ptrIdx = some ptrVal := by
                      rwa [lookupV_append_left vsLocal vsOuter i64 ptrIdx (by omega)] at hpl
                    have hm1 : storeMem m i64 ptrVal fill64 =
                        m.storeBytes ptrVal (Int.toBytes 8 fill64.toInt) :=
                      storeMem_i64_bytes m ptrVal fill64
                    rw [hm1] at hrest
                    have hok8 : ∀ j < 8, (m.get? (ptrVal + BitVec.ofNat 64 j)).isSome = true :=
                      (storeOk_iff_forall_mem m i64 _).mp hok0
                    have hdom1 : ∀ q, ((m.storeBytes ptrVal
                        (Int.toBytes 8 fill64.toInt)).get? q).isSome = (m.get? q).isSome :=
                      storeBytes_preserves_dom m _ _
                        (fun j hj => hok8 j (by rwa [Int.toBytes_length] at hj))
                    have hex := matchContigI64Stores_wp_extract 1 rest [] (vsLocal ++ vsOuter) _
                      (by omega) (by omega) rfl hpl hmc hrest
                    rcases hex with ⟨h2, h32, _, hdomR, htail⟩
                    obtain ⟨iv, hiv, hJ⟩ := htail hiBnd.1
                    have hivLoc : lookupV vsLocal (.bits w) (iIdx - (2 * halfN - 1)) = some iv := by
                      rwa [lookupV_append_left vsLocal vsOuter (.bits w) _ (by omega)] at hiv
                    have hlen8 : (Int.toBytes 8 fill64.toInt).length = 8 := Int.toBytes_length 8 _
                    have hbsAll : (m.storeBytes ptrVal (Int.toBytes 8 fill64.toInt)).storeBytes
                        (ptrVal + BitVec.ofNat 64 (8 * 1))
                        (List.replicate (2 * halfN - 1) (Int.toBytes 8 fill64.toInt)).flatten =
                        m.storeBytes ptrVal
                          (List.replicate halfN
                            (Int.toBytes 8 fill64.toInt ++
                              Int.toBytes 8 fill64.toInt)).flatten := by
                      rw [← flatten_replicate_twice]
                      have hrep : 2 * halfN = (2 * halfN - 1) + 1 := by omega
                      rw [hrep, List.replicate_succ, List.flatten_cons]
                      have hlenAll : (Int.toBytes 8 fill64.toInt).length +
                          (List.replicate (2 * halfN - 1)
                            (Int.toBytes 8 fill64.toInt)).flatten.length ≤ 2 ^ 64 := by
                        simp [hlen8]; omega
                      rw [← storeBytes_append m _ _ _ hlenAll, hlen8]; rfl
                    rw [hbsAll] at hJ; dsimp only [buildFillVec16Prefix]
                    refine mkV4i32StoreChain_wp (by omega) h32 (by simp [hlen8]) hvStore
                      (by rw [lookupV_append_left vsLocal _ i64 ptrIdx (by omega)]; exact hptrLoc)
                      (by rw [lookupV_append_drop_ge vsLocal _ v4i32 vsLocal.length (Nat.le_refl _),
                            Nat.sub_self, lookupV_append_left vsExtra vsOuter v4i32 0
                              (by cases vsExtra with
                                  | nil => dsimp only [lookupV, listGet?] at hv0; cases hv0
                                  | cons _ _ => exact Nat.succ_pos _)]
                          exact hv0)
                      (fun j hj => by
                        by_cases hj8 : j < 8
                        · exact hok8 j hj8
                        · have hr := hdomR (j - 8) (by omega)
                          rw [hdom1, BitVec.add_assoc] at hr
                          have haddr : BitVec.ofNat 64 (8 * 1) + BitVec.ofNat 64 (j - 8) =
                              BitVec.ofNat 64 j := by
                            apply BitVec.eq_of_toNat_eq
                            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                          rwa [haddr] at hr)
                      (fun vsAdd hAdd => ?_)
                    have hivAdd : lookupV (vsAdd ++ (vsLocal ++ (vsExtra ++ vsOuter))) (.bits w)
                        (iIdx - halfN) = some iv := by
                      rw [lookupV_append_drop_ge vsAdd _ (.bits w) _ (by omega),
                        show iIdx - halfN - vsAdd.length = iIdx - (2 * halfN - 1) by omega,
                        lookupV_append_left vsLocal _ (.bits w) _ (by omega)]
                      exact hivLoc
                    rw [wp_let_op2, denoteArg_var_eq hivAdd, denoteArg_imm]
                    dsimp only [OpCode.wp, lift2, vals, Arg.val, pushTup]
                    rw [denote_jump_eq, lookupL_0, denoteArgs_singleton_eq, denoteArg_var0]
                    exact hJ
              · rw [ite_eq_right hiBnd] at hm'; cases hm'
          · have h1 : (if ptrIdx < 1 + hdrDepth + preDepth then
                match matchContigI64Stores w fill64 ptrIdx 1 rest with
                | some (halfN, iIdx, step) =>
                  let nTemps := 2 * halfN - 1
                  if nTemps ≤ iIdx && iIdx < nTemps + preDepth + hdrDepth + 1 then
                    some { w, hdrDepth, preDepth, ptrIdx, fill64, halfN, iIdx, step }
                  else none
                | none => none
              else none) = some sp := hm
            rw [ite_eq_right hptrLt] at h1; cases h1
    · rw [dite_eq_right ht] at hm; cases hm
  | .load .., _, _, _, _, hm, _ | .call .., _, _, _, _, hm, _ | .callTable .., _, _, _, _, hm, _
  | .jnz .., _, _, _, _, hm, _
  | .jump .., _, _, _, _, hm, _ | .ret .., _, _, _, _, hm, _ | .exit .., _, _, _, _, hm, _
  | .hlt, _, _, _, _, hm, _ | .group .., _, _, _, _, hm, _ => by
    dsimp only [matchFillVec16Prefix] at hm; cases hm

private theorem buildFillVec16Body_wp_sim {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {w : Nat} {sp : FillVec16Spec} {vfill : Val v4i32}
    {vsExtra vsOuter : List ((t : Ty) × Val t)} {JVec : Cont [.bits w]}
    {ls : List ((ts : List Ty) × Cont ts)}
    (hv0 : lookupV vsExtra v4i32 0 = some vfill)
    (hvStore : ∀ m' p', storeMem m' v4i32 p' vfill =
      m'.storeBytes p' (Int.toBytes 8 sp.fill64.toInt ++ Int.toBytes 8 sp.fill64.toInt)) :
    ∀ (body : TFlat rs) (vsLocal : List ((t : Ty) × Val t)) (hdrDepth : Nat) (m : Mem 64),
      vsLocal.length = 1 + hdrDepth →
      matchFillVec16Header w hdrDepth body = some sp →
      wp Γ Q X (denote Val Cont body (vsLocal ++ vsOuter) (⟨[.bits w], JVec⟩ :: ls)) m →
      wp Γ Q X (denote Val Cont (buildFillVec16Body sp vsExtra.length vsLocal.length body)
        (vsLocal ++ (vsExtra ++ vsOuter)) (⟨[.bits w], JVec⟩ :: ls)) m
  | .let_ (ts := ts) op k, vsLocal, hdrDepth, m, hlen, hm, hwp => by
    dsimp only [matchFillVec16Header] at hm
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm
      rw [denote_let_eq] at hwp; dsimp only [buildFillVec16Body]; rw [denote_let_eq]
      cases hda : denoteArgs (vsLocal ++ vsOuter) op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some vargs =>
        rw [hda] at hwp; rw [denoteArgs_shiftTupAbove vsLocal vsExtra vsOuter op.args, hda]
        refine OpCode.wp_mono _ _ (fun xs hx => ?_) hwp
        dsimp only at hx ⊢
        rw [pushTup_append_assoc] at hx ⊢
        have hlen' : (pushTup xs vsLocal).length = 1 + (hdrDepth + ts.length) := by
          rw [pushTup_length]; omega
        rw [show vsLocal.length + ts.length = (pushTup xs vsLocal).length by
          rw [pushTup_length, Nat.add_comm]]
        exact buildFillVec16Body_wp_sim hv0 hvStore k (pushTup xs vsLocal)
          (hdrDepth + ts.length) m hlen' hm hx
    · rw [ite_eq_right hpure] at hm; cases hm
  | .jnz c t e, vsLocal, hdrDepth, m, hlen, hm, hwp => by
    dsimp only [matchFillVec16Header] at hm
    by_cases hcond : (zpJumps 0 e == 0 && noCallsBool e) = true
    · rw [ite_eq_left hcond] at hm
      rw [denote_jnz_eq] at hwp; dsimp only [buildFillVec16Body]; rw [denote_jnz_eq]
      cases hc : denoteArg (vsLocal ++ vsOuter) c with
      | none => rw [hc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some vc =>
        rw [hc] at hwp; rw [denoteArg_shiftArgAbove vsLocal vsExtra vsOuter c, hc]
        dsimp only [wp] at hwp ⊢
        refine ⟨fun ht => buildFillVec16Prefix_wp_sim hv0 hvStore t vsLocal 0 m hlen hm (hwp.1 ht),
          fun he => ?_⟩
        rw [denote_shiftTFlat Val Cont e vsLocal vsExtra vsOuter]; exact hwp.2 he
    · rw [ite_eq_right hcond] at hm; cases hm
  | .load .., _, _, _, _, hm, _ | .store .., _, _, _, _, hm, _ | .call .., _, _, _, _, hm, _
  | .callTable .., _, _, _, _, hm, _
  | .jump .., _, _, _, _, hm, _ | .ret .., _, _, _, _, hm, _ | .exit .., _, _, _, _, hm, _
  | .hlt, _, _, _, _, hm, _ | .group .., _, _, _, _, hm, _ => by
    dsimp only [matchFillVec16Header] at hm; cases hm

private theorem buildFillVec16EntryPrefix_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {w hdrDepth : Nat} {sp : FillVec16Spec} {initArg : Arg K (.bits sp.w)}
    {body : TFlat rs} {vsOuter : List ((t : Ty) × Val t)}
    {JOrig : Cont [.bits w]} {ls : List ((ts : List Ty) × Cont ts)}
    {initVal : BitVec w} (hspW : sp.w = w)
    (hInit : denoteArg vsOuter initArg = some (.var (hspW ▸ initVal)) ∨
             denoteArg vsOuter initArg = some (.imm (hspW ▸ initVal)))
    (hmHdr : matchFillVec16Header w 0 body = some sp)
    (hOrigLe : ∀ (JVec : Cont [.bits w]),
      (∀ xs m', wp Γ Q X (denote Val Cont body (pushTup xs vsOuter)
        (⟨[.bits w], JVec⟩ :: ls)) m' → JVec xs m') →
      ∀ xs m', JOrig xs m' → JVec xs m') :
    ∀ (t : TFlat rs) (vsLocal : List ((t : Ty) × Val t)) (preDepth : Nat) (m : Mem 64),
      vsLocal.length = 1 + hdrDepth + preDepth →
      (∀ (vsExtra : List ((t : Ty) × Val t)) (vfill : Val v4i32) (JVec : Cont [.bits w])
          (m2 : Mem 64),
        vsExtra.length = 1 + sp.hdrDepth + sp.preDepth + 2 →
        lookupV vsExtra v4i32 0 = some vfill →
        (∀ m' p', storeMem m' v4i32 p' vfill =
          m'.storeBytes p' (Int.toBytes 8 sp.fill64.toInt ++ Int.toBytes 8 sp.fill64.toInt)) →
        wp Γ Q X (denote Val Cont (buildFillVec16Prefix sp vsExtra.length vsLocal.length t)
          (vsLocal ++ (vsExtra ++ vsOuter)) (⟨[.bits w], JVec⟩ :: ls)) m2 →
        wp Γ Q X (denote Val Cont (buildFillVec16Body sp vsExtra.length 1 body)
          (⟨.bits w, initVal⟩ :: (vsExtra ++ vsOuter)) (⟨[.bits w], JVec⟩ :: ls)) m2) →
      matchFillVec16Prefix w hdrDepth preDepth t = some sp →
      wp Γ Q X (denote Val Cont t (vsLocal ++ vsOuter) (⟨[.bits w], JOrig⟩ :: ls)) m →
      wp Γ Q X (denote Val Cont
        (buildFillVec16EntryPrefix sp initArg
          (buildFillVec16Body sp (1 + sp.hdrDepth + sp.preDepth + 2) 1 body)
          (1 + sp.hdrDepth + sp.preDepth + 2) t)
        (vsLocal ++ vsOuter) ls) m
  | .let_ (ts := ts) op k, vsLocal, preDepth, m, hlen, hLift, hm, hwp => by
    dsimp only [matchFillVec16Prefix] at hm
    by_cases hPure : isTotalPureOp op.code = true
    · rw [ite_eq_left hPure] at hm
      rw [denote_let_eq] at hwp; dsimp only [buildFillVec16EntryPrefix]; rw [denote_let_eq]
      cases hda : denoteArgs (vsLocal ++ vsOuter) op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some vargs =>
        rw [hda] at hwp; rw [wp_let] at hwp ⊢
        obtain ⟨res, hDet⟩ := opCode_wp_totalPure_det op.code hPure (vals vargs) _ hwp
        refine (hDet _).1 ?_
        have hkWp := (hDet _).2 hwp
        rw [pushTup_append_assoc] at hkWp ⊢
        refine buildFillVec16EntryPrefix_wp hspW hInit hmHdr hOrigLe k (pushTup res vsLocal)
          (preDepth + ts.length) m (by rw [pushTup_length]; omega)
          (fun vsExtra vfill JVec m2 hEL hv0 hvSt hkVec => ?_) hm hkWp
        apply hLift vsExtra vfill JVec m2 hEL hv0 hvSt
        dsimp only [buildFillVec16Prefix]; rw [denote_let_eq]
        rw [denoteArgs_shiftTupAbove vsLocal vsExtra vsOuter op.args, hda, wp_let]
        refine (hDet _).1 ?_
        rw [pushTup_append_assoc]
        rwa [show vsLocal.length + ts.length = (pushTup res vsLocal).length by
          rw [pushTup_length, Nat.add_comm]]
    · rw [ite_eq_right hPure] at hm; cases hm
  | .store (t := t0) v a rest, vsLocal, preDepth, m, hlen, hLift, hm, hwp => by
    dsimp only [matchFillVec16Prefix] at hm
    by_cases ht : t0 = i64
    · subst ht; rw [dite_eq_left rfl] at hm; dsimp only at hm
      cases v with
      | var _ => cases hm
      | imm fill64 =>
        cases a with
        | imm _ => cases hm
        | var ptrIdx =>
          by_cases hptrLt : ptrIdx < 1 + hdrDepth + preDepth
          · have hm' : (match matchContigI64Stores w fill64 ptrIdx 1 rest with
                | some (halfN, iIdx, step) =>
                  let nTemps := 2 * halfN - 1
                  if nTemps ≤ iIdx && iIdx < nTemps + preDepth + hdrDepth + 1 then
                    some { w, hdrDepth, preDepth, ptrIdx, fill64, halfN, iIdx, step }
                  else none
                | none => none) = some sp := by
              have h1 : (if ptrIdx < 1 + hdrDepth + preDepth then
                  match matchContigI64Stores w fill64 ptrIdx 1 rest with
                  | some (halfN, iIdx, step) =>
                    let nTemps := 2 * halfN - 1
                    if nTemps ≤ iIdx && iIdx < nTemps + preDepth + hdrDepth + 1 then
                      some { w, hdrDepth, preDepth, ptrIdx, fill64, halfN, iIdx, step }
                    else none
                  | none => none
                else none) = some sp := hm
              rwa [ite_eq_left hptrLt] at h1
            dsimp only [K] at hptrLt
            cases hmc : matchContigI64Stores w fill64 ptrIdx 1 rest with
            | none => rw [hmc] at hm'; cases hm'
            | some r =>
              rcases r with ⟨halfN, iIdx, step⟩; rw [hmc] at hm'; dsimp only at hm'
              by_cases hiBnd : (2 * halfN - 1 ≤ iIdx &&
                  iIdx < 2 * halfN - 1 + preDepth + hdrDepth + 1) = true
              · rw [ite_eq_left hiBnd] at hm'
                cases hm'; simp only [Bool.and_eq_true, decide_eq_true_eq] at hiBnd
                rw [denote_store_eq, denoteArg_imm] at hwp
                cases hpa : denoteArg (vsLocal ++ vsOuter) (.var ptrIdx : Arg K i64) with
                | none => rw [hpa] at hwp; exact False.elim (wp_hlt_false hwp)
                | some pA =>
                  rw [hpa] at hwp; dsimp only [wp, Arg.val] at hwp; rcases hwp with ⟨hok0, hrest⟩
                  dsimp only [denoteArg] at hpa
                  cases hpl : lookupV (vsLocal ++ vsOuter) i64 ptrIdx with
                  | none => rw [hpl] at hpa; cases hpa
                  | some ptrVal =>
                    rw [hpl] at hpa; cases hpa
                    have hptrLoc : lookupV vsLocal i64 ptrIdx = some ptrVal := by
                      rwa [lookupV_append_left vsLocal vsOuter i64 ptrIdx (by omega)] at hpl
                    have hm1 : storeMem m i64 ptrVal fill64 =
                        m.storeBytes ptrVal (Int.toBytes 8 fill64.toInt) :=
                      storeMem_i64_bytes m ptrVal fill64
                    rw [hm1] at hrest
                    have hok8 : ∀ j < 8, (m.get? (ptrVal + BitVec.ofNat 64 j)).isSome = true :=
                      (storeOk_iff_forall_mem m i64 _).mp hok0
                    have hdom1 : ∀ q, ((m.storeBytes ptrVal
                        (Int.toBytes 8 fill64.toInt)).get? q).isSome = (m.get? q).isSome :=
                      storeBytes_preserves_dom m _ _
                        (fun j hj => hok8 j (by rwa [Int.toBytes_length] at hj))
                    have hex := matchContigI64Stores_wp_extract 1 rest [] (vsLocal ++ vsOuter) _
                      (by omega) (by omega) rfl hpl hmc hrest
                    rcases hex with ⟨h2, h32, _, hdomR, htail⟩
                    obtain ⟨iv, hiv, hJOrig⟩ := htail hiBnd.1
                    have hivLoc : lookupV vsLocal (.bits w) (iIdx - (2 * halfN - 1)) = some iv := by
                      rwa [lookupV_append_left vsLocal vsOuter (.bits w) _ (by omega)] at hiv
                    have hlen8 : (Int.toBytes 8 fill64.toInt).length = 8 := Int.toBytes_length 8 _
                    let bs8 := Int.toBytes 8 fill64.toInt
                    let bs16 := bs8 ++ bs8
                    have hbs16Len : bs16.length = 16 := by simp [bs16, bs8, hlen8]
                    have hdomAll : ∀ j < 16 * halfN,
                        (m.get? (ptrVal + BitVec.ofNat 64 j)).isSome = true := by
                      intro j hj
                      by_cases hj8 : j < 8
                      · exact hok8 j hj8
                      · have hr := hdomR (j - 8) (by omega); rw [hdom1, BitVec.add_assoc] at hr
                        have haddr : BitVec.ofNat 64 (8 * 1) + BitVec.ofNat 64 (j - 8) =
                            BitVec.ofNat 64 j := by
                          apply BitVec.eq_of_toNat_eq
                          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                        rwa [haddr] at hr
                    have hbsAll : (m.storeBytes ptrVal bs8).storeBytes
                        (ptrVal + BitVec.ofNat 64 (8 * 1))
                        (List.replicate (2 * halfN - 1) bs8).flatten =
                        m.storeBytes ptrVal (List.replicate halfN bs16).flatten := by
                      rw [← flatten_replicate_twice]
                      have hrep : 2 * halfN = (2 * halfN - 1) + 1 := by omega
                      rw [hrep, List.replicate_succ, List.flatten_cons]
                      have hlenAll : bs8.length +
                          (List.replicate (2 * halfN - 1) bs8).flatten.length ≤ 2 ^ 64 := by
                        simp [bs8, hlen8]; omega
                      rw [← storeBytes_append m _ _ _ hlenAll, hlen8]; rfl
                    rw [hbsAll] at hJOrig
                    dsimp only [buildFillVec16EntryPrefix]
                    rw [denote_store_eq, denoteArg_imm, denoteArg_var_eq hpl]
                    dsimp only [wp, Arg.val]; refine ⟨hok0, ?_⟩; rw [hm1]
                    rw [wp_let_op2, denoteArg_var_eq hpl, denoteArg_imm]
                    dsimp only [OpCode.wp, lift2, vals, Arg.val, i64, pushTup]
                    rw [denote_store_eq, denoteArg_imm, denoteArg_var0]; dsimp only [wp, Arg.val]
                    have hok8_2 : storeOk (m.storeBytes ptrVal bs8) i64 (ptrVal + 8#64) :=
                      (storeOk_iff_forall_mem _ i64 _).mpr fun j hj => by
                        rw [hdom1, BitVec.add_assoc]
                        have haddr : 8#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 + j) := by
                          apply BitVec.eq_of_toNat_eq
                          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                        rw [haddr]; exact hdomAll (8 + j) (by change j < 8 at hj; omega)
                    refine ⟨hok8_2, ?_⟩
                    have hm2Eq : storeMem (m.storeBytes ptrVal bs8) i64 (ptrVal + 8#64) fill64 =
                        m.storeBytes ptrVal bs16 := by
                      rw [storeMem_i64_bytes]
                      have h8eq : (8#64 : BitVec 64) = BitVec.ofNat 64 bs8.length := by
                        rw [show bs8.length = 8 from hlen8]
                      rw [h8eq]
                      exact storeBytes_append m ptrVal bs8 bs8 (by simp [bs8, hlen8])
                    rw [hm2Eq]
                    have hpl1 : lookupV (⟨i64, ptrVal + 8#64⟩ :: (vsLocal ++ vsOuter)) i64
                        (ptrIdx + 1) = some ptrVal := hpl
                    rw [denote_load_eq, denoteArg_var_eq hpl1]; dsimp only [wp, Arg.val]
                    have hlb16 : (m.storeBytes ptrVal bs16).loadBytes ptrVal 16 = some bs16 := by
                      simpa [hbs16Len] using loadBytes_storeBytes_self m ptrVal bs16 (by omega)
                    obtain ⟨vfill, hlv⟩ :=
                      loadVal_of_loadBytes_nonBool (t := v4i32) (by decide) hlb16
                    obtain ⟨bs16', hbs16', _, hvStore⟩ :=
                      loadVal_nonBool_spec (t := v4i32) (by decide) rfl hlv
                    change (m.storeBytes ptrVal bs16).loadBytes ptrVal 16 = some bs16' at hbs16'
                    rw [hlb16] at hbs16'; cases hbs16'
                    refine ⟨vfill, hlv, ?_⟩
                    let vsExtra : List ((t : Ty) × Val t) :=
                      ⟨v4i32, vfill⟩ :: ⟨i64, ptrVal + 8#64⟩ :: vsLocal
                    have hEL : vsExtra.length = 1 + hdrDepth + preDepth + 2 := by
                      simp [vsExtra, hlen]
                    let sp0 : FillVec16Spec :=
                      { w := w, hdrDepth := hdrDepth, preDepth := preDepth, ptrIdx := ptrIdx,
                        fill64 := fill64, halfN := halfN, iIdx := iIdx, step := step }
                    let vecBody := buildFillVec16Body sp0 (1 + hdrDepth + preDepth + 2) 1 body
                    let vsGrp := vsExtra ++ vsOuter
                    change wp Γ Q X (denote Val Cont
                      (.group (sig := [[.bits w]]) (.cons vecBody .nil)
                        (.jump (ts := [.bits w]) 0
                          (tArgShift (1 + hdrDepth + preDepth + 2) initArg, ())))
                      vsGrp ls) (m.storeBytes ptrVal bs16)
                    have hG := ctx_diagV_of_vs (vs := vsGrp); have hD := ctx_monoD_of_ls (ls := ls)
                    have hRelV := ctxRel_refl_vs (vs := vsGrp)
                    have hRelL := ctxRel_refl_ls (ls := ls)
                    let vecBodies : Tup Cont [[.bits w]] → Blocks Val Cont rs [[.bits w]] :=
                      fun Js =>
                        denoteB Val Cont (.cons (ts := [.bits w]) vecBody .nil) vsGrp
                          (pushTup Js ls)
                    have hWfBV (Js₁ Js₂ : Tup Cont [[.bits w]]) :=
                      denoteB_wf (.cons (ts := [.bits w]) vecBody .nil) hRelV
                        (ctxRel_pushTup Js₁ Js₂ hRelL)
                    rw [denote_group_eq]
                    rw [wp_group_iff hG hD hWfBV (fun Js₁ Js₂ =>
                      denote_wf (.jump (ts := [.bits w]) 0
                        (tArgShift (1 + hdrDepth + preDepth + 2) initArg, ()))
                        hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))]
                    let JVec : Cont [.bits w] := (lfp Γ Q X vecBodies).fst
                    have hPushV : pushTup (lfp Γ Q X vecBodies) ls = ⟨[.bits w], JVec⟩ :: ls := by
                      cases hEq : lfp Γ Q X vecBodies with
                      | mk jv u => cases u; dsimp only [JVec]; rw [hEq]; rfl
                    have hInitShift :
                        denoteArg vsGrp (tArgShift (1 + hdrDepth + preDepth + 2) initArg) =
                          some (.var initVal) ∨
                        denoteArg vsGrp (tArgShift (1 + hdrDepth + preDepth + 2) initArg) =
                          some (.imm initVal) := by
                      have hSh := denoteArg_shiftArgAbove (vsPre := []) vsExtra vsOuter initArg
                      rw [hEL] at hSh; simpa [vsGrp, tArgShift] using
                        hInit.imp (fun h => hSh.trans h) (fun h => hSh.trans h)
                    have hJumpInit : wp Γ Q X (denote Val Cont
                        (.jump (ts := [.bits w]) 0
                          (tArgShift (1 + hdrDepth + preDepth + 2) initArg, ()))
                        vsGrp (⟨[.bits w], JVec⟩ :: ls)) (m.storeBytes ptrVal bs16) ↔
                        JVec (initVal, ()) (m.storeBytes ptrVal bs16) := by
                      rw [denote_jump_eq, lookupL_0, denoteArgs_singleton_eq]
                      rcases hInitShift with hS | hS <;> rw [hS] <;> rfl
                    rw [hPushV, hJumpInit]
                    have hClV : ∀ xs m', wp Γ Q X (denote Val Cont vecBody
                        (pushTup xs vsGrp) (⟨[.bits w], JVec⟩ :: ls)) m' → JVec xs m' := by
                      intro xs m' hwV
                      have h := (closed_iff Γ Q X (vecBodies (lfp Γ Q X vecBodies))
                        (lfp Γ Q X vecBodies)).mp (lfp_closed hG hD hWfBV) .here xs m'
                      dsimp only [vecBodies] at h; rw [hPushV, denoteB_cons_eq] at h; exact h hwV
                    have hOrigLeVec : ∀ xs m', JOrig xs m' → JVec xs m' :=
                      hOrigLe JVec fun xs m' hbw => by
                        rcases xs with ⟨x0, ⟨⟩⟩
                        apply hClV (x0, ()) m'
                        have hSim := buildFillVec16Body_wp_sim (sp := sp0) (vsExtra := vsExtra)
                          (vsOuter := vsOuter) (JVec := JVec) (ls := ls) rfl hvStore body
                          [⟨.bits w, x0⟩] 0 m' rfl hmHdr hbw
                        rw [hEL] at hSim; exact hSim
                    apply hClV (initVal, ()) (m.storeBytes ptrVal bs16)
                    have hL := hLift vsExtra vfill JVec (m.storeBytes ptrVal bs16) hEL rfl hvStore
                    rw [hEL] at hL; apply hL
                    dsimp only [buildFillVec16Prefix]
                    have hdom2 : ∀ q, ((m.storeBytes ptrVal bs16).get? q).isSome =
                        (m.get? q).isSome :=
                      storeBytes_preserves_dom m ptrVal bs16 (fun j hj => hdomAll j (by omega))
                    refine mkV4i32StoreChain_wp (by omega) h32 hbs16Len hvStore
                      (by rw [lookupV_append_left vsLocal _ i64 ptrIdx (by omega)]; exact hptrLoc)
                      (by rw [lookupV_append_drop_ge vsLocal _ v4i32 vsLocal.length (Nat.le_refl _),
                            Nat.sub_self]; rfl)
                      (fun j hj => by rw [hdom2]; exact hdomAll j hj)
                      (fun vsAdd hAdd => ?_)
                    have hivAdd : lookupV (vsAdd ++ (vsLocal ++ (vsExtra ++ vsOuter))) (.bits w)
                        (iIdx - halfN) = some iv := by
                      rw [lookupV_append_drop_ge vsAdd _ (.bits w) _ (by omega),
                        show iIdx - halfN - vsAdd.length = iIdx - (2 * halfN - 1) by omega,
                        lookupV_append_left vsLocal _ (.bits w) _ (by omega)]
                      exact hivLoc
                    rw [wp_let_op2, denoteArg_var_eq hivAdd, denoteArg_imm]
                    dsimp only [OpCode.wp, lift2, vals, Arg.val, pushTup]
                    rw [denote_jump_eq, lookupL_0, denoteArgs_singleton_eq, denoteArg_var0]
                    dsimp only [wp, vals, Arg.val]
                    have hIdemp : (m.storeBytes ptrVal bs16).storeBytes ptrVal
                        (List.replicate halfN bs16).flatten =
                        m.storeBytes ptrVal (List.replicate halfN bs16).flatten := by
                      obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : halfN ≠ 0)
                      rw [hr', List.replicate_succ, List.flatten_cons]
                      exact storeBytes_idemp_prefix m ptrVal bs16 (List.replicate r' bs16).flatten
                        (by simp [hbs16Len]; omega)
                    rw [hIdemp]; exact hOrigLeVec _ _ hJOrig
              · rw [ite_eq_right hiBnd] at hm'; cases hm'
          · have h1 : (if ptrIdx < 1 + hdrDepth + preDepth then
                match matchContigI64Stores w fill64 ptrIdx 1 rest with
                | some (halfN, iIdx, step) =>
                  let nTemps := 2 * halfN - 1
                  if nTemps ≤ iIdx && iIdx < nTemps + preDepth + hdrDepth + 1 then
                    some { w, hdrDepth, preDepth, ptrIdx, fill64, halfN, iIdx, step }
                  else none
                | none => none
              else none) = some sp := hm
            rw [ite_eq_right hptrLt] at h1; cases h1
    · rw [dite_eq_right ht] at hm; cases hm
  | .load .., _, _, _, _, _, hm, _ | .call .., _, _, _, _, _, hm, _
  | .callTable .., _, _, _, _, _, hm, _ | .jnz .., _, _, _, _, _, hm, _
  | .jump .., _, _, _, _, _, hm, _ | .ret .., _, _, _, _, _, hm, _ | .exit .., _, _, _, _, _, hm, _
  | .hlt, _, _, _, _, _, hm, _ | .group .., _, _, _, _, _, hm, _ => by
    dsimp only [matchFillVec16Prefix] at hm; cases hm

private theorem buildFillVec16Entry_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {w : Nat} {sp : FillVec16Spec} {initArg : Arg K (.bits sp.w)}
    {body : TFlat rs} {vsOuter : List ((t : Ty) × Val t)}
    {JOrig : Cont [.bits w]} {ls : List ((ts : List Ty) × Cont ts)}
    {initVal : BitVec w} (hspW : sp.w = w)
    (hInit : denoteArg vsOuter initArg = some (.var (hspW ▸ initVal)) ∨
             denoteArg vsOuter initArg = some (.imm (hspW ▸ initVal)))
    (hmHdr : matchFillVec16Header w 0 body = some sp)
    (hOrigLe : ∀ (JVec : Cont [.bits w]),
      (∀ xs m', wp Γ Q X (denote Val Cont body (pushTup xs vsOuter)
        (⟨[.bits w], JVec⟩ :: ls)) m' → JVec xs m') →
      ∀ xs m', JOrig xs m' → JVec xs m') :
    ∀ (cur : TFlat rs) (vsLocal : List ((t : Ty) × Val t)) (hdrDepth : Nat) (m : Mem 64),
      vsLocal.length = 1 + hdrDepth →
      (∀ (vsExtra : List ((t : Ty) × Val t)) (vfill : Val v4i32) (JVec : Cont [.bits w])
          (m2 : Mem 64),
        vsExtra.length = 1 + sp.hdrDepth + sp.preDepth + 2 →
        lookupV vsExtra v4i32 0 = some vfill →
        (∀ m' p', storeMem m' v4i32 p' vfill =
          m'.storeBytes p' (Int.toBytes 8 sp.fill64.toInt ++ Int.toBytes 8 sp.fill64.toInt)) →
        wp Γ Q X (denote Val Cont (buildFillVec16Body sp vsExtra.length vsLocal.length cur)
          (vsLocal ++ (vsExtra ++ vsOuter)) (⟨[.bits w], JVec⟩ :: ls)) m2 →
        wp Γ Q X (denote Val Cont (buildFillVec16Body sp vsExtra.length 1 body)
          (⟨.bits w, initVal⟩ :: (vsExtra ++ vsOuter)) (⟨[.bits w], JVec⟩ :: ls)) m2) →
      matchFillVec16Header w hdrDepth cur = some sp →
      wp Γ Q X (denote Val Cont cur (vsLocal ++ vsOuter) (⟨[.bits w], JOrig⟩ :: ls)) m →
      wp Γ Q X (denote Val Cont
        (buildFillVec16Entry sp initArg
          (buildFillVec16Body sp (1 + sp.hdrDepth + sp.preDepth + 2) 1 body)
          (1 + sp.hdrDepth + sp.preDepth + 2) cur)
        (vsLocal ++ vsOuter) ls) m
  | .let_ (ts := ts) op k, vsLocal, hdrDepth, m, hlen, hLift, hm, hwp => by
    dsimp only [matchFillVec16Header] at hm
    by_cases hPure : isTotalPureOp op.code = true
    · rw [ite_eq_left hPure] at hm
      rw [denote_let_eq] at hwp; dsimp only [buildFillVec16Entry]; rw [denote_let_eq]
      cases hda : denoteArgs (vsLocal ++ vsOuter) op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some vargs =>
        rw [hda] at hwp; rw [wp_let] at hwp ⊢
        obtain ⟨res, hDet⟩ := opCode_wp_totalPure_det op.code hPure (vals vargs) _ hwp
        refine (hDet _).1 ?_
        have hkWp := (hDet _).2 hwp
        rw [pushTup_append_assoc] at hkWp ⊢
        refine buildFillVec16Entry_wp hspW hInit hmHdr hOrigLe k (pushTup res vsLocal)
          (hdrDepth + ts.length) m (by rw [pushTup_length]; omega)
          (fun vsExtra vfill JVec m2 hEL hv0 hvSt hkVec => ?_) hm hkWp
        apply hLift vsExtra vfill JVec m2 hEL hv0 hvSt
        dsimp only [buildFillVec16Body]; rw [denote_let_eq]
        rw [denoteArgs_shiftTupAbove vsLocal vsExtra vsOuter op.args, hda, wp_let]
        refine (hDet _).1 ?_
        rw [pushTup_append_assoc]
        rwa [show vsLocal.length + ts.length = (pushTup res vsLocal).length by
          rw [pushTup_length, Nat.add_comm]]
    · rw [ite_eq_right hPure] at hm; cases hm
  | .jnz c t e, vsLocal, hdrDepth, m, hlen, hLift, hm, hwp => by
    dsimp only [matchFillVec16Header] at hm
    by_cases hcond : (zpJumps 0 e == 0 && noCallsBool e) = true
    · rw [ite_eq_left hcond] at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rw [denote_jnz_eq] at hwp; dsimp only [buildFillVec16Entry]; rw [denote_jnz_eq]
      cases hc : denoteArg (vsLocal ++ vsOuter) c with
      | none => rw [hc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some vc =>
        rw [hc] at hwp; dsimp only [wp] at hwp ⊢
        refine ⟨fun ht => ?_, fun he => ?_⟩
        · refine buildFillVec16EntryPrefix_wp hspW hInit hmHdr hOrigLe t vsLocal 0 m hlen
            (fun vsExtra vfill JVec m2 hEL hv0 hvSt htVec => ?_) hm (hwp.1 ht)
          apply hLift vsExtra vfill JVec m2 hEL hv0 hvSt
          dsimp only [buildFillVec16Body]; rw [denote_jnz_eq]
          rw [denoteArg_shiftArgAbove vsLocal vsExtra vsOuter c, hc]; dsimp only [wp]
          exact ⟨fun _ => htVec, fun hfalse => Bool.noConfusion (ht.symm.trans hfalse)⟩
        · have hu := denote_unshiftLabelsTFlat Val Cont JOrig e (vsLocal ++ vsOuter) [] ls hcond.1
          simpa using hu.symm ▸ hwp.2 he
    · rw [ite_eq_right hcond] at hm; cases hm
  | .load .., _, _, _, _, _, hm, _ | .store .., _, _, _, _, _, hm, _
  | .call .., _, _, _, _, _, hm, _ | .callTable .., _, _, _, _, _, hm, _
  | .jump .., _, _, _, _, _, hm, _
  | .ret .., _, _, _, _, _, hm, _ | .exit .., _, _, _, _, _, hm, _
  | .hlt, _, _, _, _, _, hm, _ | .group .., _, _, _, _, _, hm, _ => by
    dsimp only [matchFillVec16Header] at hm; cases hm

public theorem widenFillVec16Single_wp {cfg : CopyWidenConfig} {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} {ts0 : List Ty} {body k g : TFlat rs}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {m : Mem 64}
    (h : widenFillVec16Single cfg ts0 body k = some g)
    (hwp : wp Γ Q X (denote Val Cont (.group (sig := [ts0]) (.cons body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont g vs ls) m := by
  obtain ⟨sp, initArg, rfl, rfl, hm, rfl⟩ := widenFillVec16Single_eq_some h
  let w := sp.w
  have hG := ctx_diagV_of_vs (vs := vs); have hD := ctx_monoD_of_ls (ls := ls)
  have hRelV := ctxRel_refl_vs (vs := vs); have hRelL := ctxRel_refl_ls (ls := ls)
  let origBodies : Tup Cont [[.bits w]] → Blocks Val Cont rs [[.bits w]] :=
    fun Js => denoteB Val Cont (.cons (ts := [.bits w]) body .nil) vs (pushTup Js ls)
  have hWfB (Js₁ Js₂ : Tup Cont [[.bits w]]) :=
    denoteB_wf (.cons (ts := [.bits w]) body .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  rw [denote_group_eq] at hwp
  rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := [.bits w]) 0 (initArg, ())) hRelV
      (ctxRel_pushTup Js₁ Js₂ hRelL))] at hwp
  let JOrig : Cont [.bits w] := (lfp Γ Q X origBodies).fst
  have hPushO : pushTup (lfp Γ Q X origBodies) ls = ⟨[.bits w], JOrig⟩ :: ls := by
    cases hEq : lfp Γ Q X origBodies with
    | mk jo u => cases u; dsimp only [JOrig]; rw [hEq]; rfl
  rw [hPushO, denote_jump_eq, lookupL_0, denoteArgs_singleton_eq] at hwp
  cases hdInit : denoteArg vs initArg with
  | none => rw [hdInit] at hwp; exact False.elim (wp_hlt_false hwp)
  | some initA =>
    rw [hdInit] at hwp
    have hJInit : JOrig (initA.val, ()) m := by cases initA <;> exact hwp
    have hUnf : wp Γ Q X (denote Val Cont body
        (⟨.bits w, initA.val⟩ :: vs) (⟨[.bits w], JOrig⟩ :: ls)) m := by
      have hu := lfp_unroll_single hG hD hWfB (initA.val, ()) m hJInit
      rw [hPushO, denoteB_cons_eq] at hu; exact hu
    have hOrigLe : ∀ (JVec : Cont [.bits w]),
        (∀ xs m', wp Γ Q X (denote Val Cont body (pushTup xs vs)
          (⟨[.bits w], JVec⟩ :: ls)) m' → JVec xs m') →
        ∀ xs m', JOrig xs m' → JVec xs m' := fun JVec hCl => by
      have hClosed : Closed Γ Q X (origBodies (JVec, ())) (JVec, ()) := by
        rw [closed_iff]; intro _ i xs m' hb
        cases i with
        | here => dsimp only [origBodies] at hb; rw [denoteB_cons_eq] at hb; exact hCl xs m' hb
        | there i' => nomatch i'
      exact fun xs m' hj => lfp_le hClosed .here xs m' hj
    have hInitDisj : denoteArg vs initArg = some (.var initA.val) ∨
        denoteArg vs initArg = some (.imm initA.val) := by
      cases initA with | var _ => exact Or.inl hdInit | imm _ => exact Or.inr hdInit
    have hEnt := buildFillVec16Entry_wp (JOrig := JOrig) rfl hInitDisj hm hOrigLe body
      [⟨.bits w, initA.val⟩] 0 m rfl (fun _ _ _ _ _ _ _ hw => hw) hm hUnf
    have hArgs : denoteArgs vs (ts := [.bits sp.w]) (initArg, ()) = some (initA, ()) := by
      rw [denoteArgs_singleton_eq, hdInit]
    refine denote_letBindTup_wp (ts := [.bits sp.w]) (initArg, ()) [] vs ls _ m hArgs ?_
    dsimp only [List.nil_append, pushTup, vals]
    cases initA <;> exact hEnt

end CopyWiden

mutual
public theorem CopyWiden.wfCheck_copyWidenTFAux (cfg : CopyWidenConfig) {rs : List Ty} :
    ∀ (cenv : ZeroPeel.ConstEnv) (benv : CopyWiden.BaseOffEnv) (tf : TFlat rs)
      (G : List Ty) (D : List (List Ty)),
      CopyWiden.BaseOffEnvWf G benv → tf.wfCheck G D = true →
      (CopyWiden.copyWidenTFAux cfg cenv benv tf).wfCheck G D = true
  | cenv, benv, .let_ op k, G, D, hBenv, h => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at h; dsimp only [CopyWiden.copyWidenTFAux]
    rw [wfCheck_let_eq, Bool.and_eq_true]
    exact ⟨h.1, CopyWiden.wfCheck_copyWidenTFAux cfg _ _ k _ D
      (CopyWiden.evalBaseOffOp_wf hBenv op h.1) h.2⟩
  | cenv, benv, .load t a k, G, D, hBenv, h => by
    rw [wfCheck_load_eq, Bool.and_eq_true] at h; dsimp only [CopyWiden.copyWidenTFAux]
    rw [wfCheck_load_eq, Bool.and_eq_true]
    exact ⟨h.1, CopyWiden.wfCheck_copyWidenTFAux cfg _ _ k _ D
      (CopyWiden.baseOffEnvWf_push hBenv t none fun _ _ h0 => by cases h0) h.2⟩
  | cenv, benv, .roAddr _ k, G, D, hBenv, h => by
    rw [wfCheck_roAddr_eq] at h; dsimp only [CopyWiden.copyWidenTFAux]
    rw [wfCheck_roAddr_eq]
    exact CopyWiden.wfCheck_copyWidenTFAux cfg _ _ k _ D
      (CopyWiden.baseOffEnvWf_push hBenv i64 none fun _ _ h0 => by cases h0) h
  | cenv, benv, .store v a k, G, D, hBenv, h => by
    rw [wfCheck_store_eq, Bool.and_eq_true] at h; dsimp only [CopyWiden.copyWidenTFAux]
    rw [wfCheck_store_eq, Bool.and_eq_true]
    exact ⟨h.1, CopyWiden.wfCheck_copyWidenTFAux cfg cenv benv k G D hBenv h.2⟩
  | cenv, benv, .call f bs args k _, G, D, hBenv, h => by
    rw [wfCheck_call_eq, Bool.and_eq_true] at h; dsimp only [CopyWiden.copyWidenTFAux]
    rw [wfCheck_call_eq, Bool.and_eq_true]
    exact ⟨h.1, CopyWiden.wfCheck_copyWidenTFAux cfg _ _ k _ D
      (CopyWiden.baseOffEnvWf_push_nones hBenv bs) h.2⟩
  | cenv, benv, .callTable tbl bs idx args k, G, D, hBenv, h => by
    rw [wfCheck_callTable_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [CopyWiden.copyWidenTFAux]
    rw [wfCheck_callTable_eq, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨h.1, CopyWiden.wfCheck_copyWidenTFAux cfg _ _ k _ D
      (CopyWiden.baseOffEnvWf_push_nones hBenv bs) h.2⟩
  | cenv, benv, .stackalloc _ _ ts body k, G, D, hBenv, h => by
    rw [wfCheck_stackalloc_eq, Bool.and_eq_true] at h
    dsimp only [CopyWiden.copyWidenTFAux]
    rw [wfCheck_stackalloc_eq, Bool.and_eq_true]
    exact ⟨CopyWiden.wfCheck_copyWidenTFAux cfg _ _ body _ [ts]
      (CopyWiden.baseOffEnvWf_push hBenv i64 none fun _ _ h0 => by cases h0) h.1,
      CopyWiden.wfCheck_copyWidenTFAux cfg _ _ k _ D
        (CopyWiden.baseOffEnvWf_push_nones hBenv ts) h.2⟩
  | cenv, benv, .jnz c t e, G, D, hBenv, h => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [CopyWiden.copyWidenTFAux]
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨h.1.1, CopyWiden.wfCheck_copyWidenTFAux cfg cenv benv t G D hBenv h.1.2⟩,
      CopyWiden.wfCheck_copyWidenTFAux cfg cenv benv e G D hBenv h.2⟩
  | _, _, .jump _ _, _, _, _, h | _, _, .ret _, _, _, _, h |
    _, _, .exit _ _, _, _, _, h | _, _, .hlt, _, _, _, h => h
  | cenv, benv, .group (sig := sig) bs k, G, D, hBenv, h => by
    rw [wfCheck_group_eq, Bool.and_eq_true] at h
    have hbs' := CopyWiden.wfCheck_copyWidenBsAux cfg cenv benv bs G (pushTypes sig D) hBenv h.1
    have hk' := CopyWiden.wfCheck_copyWidenTFAux cfg cenv benv k G (pushTypes sig D) hBenv h.2
    cases sig with
    | nil =>
      dsimp only [CopyWiden.copyWidenTFAux]; rw [wfCheck_group_eq, Bool.and_eq_true]
      exact ⟨hbs', hk'⟩
    | cons ts0 sig' =>
      cases sig' with
      | cons _ _ =>
        dsimp only [CopyWiden.copyWidenTFAux]; rw [wfCheck_group_eq, Bool.and_eq_true]
        exact ⟨hbs', hk'⟩
      | nil =>
        cases bs with
        | cons body rest =>
          cases rest with
          | nil =>
            dsimp only [CopyWiden.copyWidenBsAux] at hbs'
            rw [wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true] at hbs'
            rw [CopyWiden.copyWidenTFAux_group_single]; dsimp only
            let b' := CopyWiden.copyWidenTFAux cfg (cenv ++ (ts0.map fun _ => none).toArray)
              (benv ++ (ts0.map fun _ => none).toArray) body
            let k' := CopyWiden.copyWidenTFAux cfg cenv benv k
            have hGrp : TFlat.wfCheck G D (.group (@TBlocks.cons rs ts0 [] b' .nil) k') = true := by
              rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true,
                Bool.and_eq_true]
              exact ⟨hbs', hk'⟩
            cases hw : CopyWiden.widenCopySingle cfg ts0 _ _ cenv benv with
            | some g => exact CopyWiden.wfCheck_widenCopySingle hBenv hbs' hk' hw
            | none =>
              cases hf : CopyWiden.widenFillVec16Single cfg ts0 _ _ with
              | some g => exact CopyWiden.wfCheck_widenFillVec16Single hbs' hk' hf
              | none =>
                cases hn : CopyWiden.tryNormSmallFillSingle cenv benv ts0 _ _ with
                | some g => exact CopyWiden.wfCheck_tryNormSmallFillSingle hBenv hGrp hn
                | none =>
                  cases hs : ZeroPeel.trySmallConstFillSingle 8 cenv ts0 _ _ with
                  | some g => exact CopyWiden.wfCheck_trySmallConstFillSingle hGrp hs
                  | none => exact hGrp

private theorem CopyWiden.wfCheck_copyWidenBsAux (cfg : CopyWidenConfig) {rs : List Ty} :
    ∀ (cenv : ZeroPeel.ConstEnv) (benv : CopyWiden.BaseOffEnv)
      {sig : List (List Ty)} (bs : TBlocks rs sig) (G : List Ty) (D : List (List Ty)),
      CopyWiden.BaseOffEnvWf G benv → bs.wfCheck G D = true →
      (CopyWiden.copyWidenBsAux cfg cenv benv bs).wfCheck G D = true
  | _, _, _, .nil, _, _, _, _ => rfl
  | cenv, benv, _, .cons (ts := ts) b bs, G, D, hBenv, h => by
    rw [wfCheckB_cons_eq, Bool.and_eq_true] at h; dsimp only [CopyWiden.copyWidenBsAux]
    rw [wfCheckB_cons_eq, Bool.and_eq_true]
    exact ⟨CopyWiden.wfCheck_copyWidenTFAux cfg _ _ b _ D
        (CopyWiden.baseOffEnvWf_push_nones hBenv ts) h.1,
      CopyWiden.wfCheck_copyWidenBsAux cfg cenv benv bs G D hBenv h.2⟩
end

public theorem CopyWiden.wfCheck_copyWidenTF (cfg : CopyWidenConfig) {rs : List Ty}
    (tf : TFlat rs) (G : List Ty) (D : List (List Ty)) (h : tf.wfCheck G D = true) :
    (CopyWiden.copyWidenTF cfg tf).wfCheck G D = true :=
  CopyWiden.wfCheck_copyWidenTFAux cfg #[] #[] tf G D CopyWiden.baseOffEnvWf_empty h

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

end LeanQbe.T
