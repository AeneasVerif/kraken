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
import LeanQbe.T.StepSimp
import Kraken.Mem

/-!
# Soundness Helpers for `CopyWiden` (Part 2: Shared WP, Single-Stream 32B & Forward-Overlap)

Proves:
1. Shared concrete WP/context lookup helpers (`wp_let_op1`, `wp_let_op2`, `emitBodyAddr_wp`,
   `mkStepJump_wp`, `mkTailJump_wp`, `emitCopyOne_wp`, `emitCopyPairAt_wp`, `emitCopyQuad64_wp`).
2. Single-stream `32`-byte forward-overlap + optional `u32` poison invariants (`ForwardSafe`,
   `SingleCopyInv`, `singleCopyInv_step`, `singleCopy_iterN_wp`) and wide body WP
   (`emitPoison32B_wp`, `emitWideCopySingle32B_wp`).
3. `widenFillVec16Single` WP soundness (`widenFillVec16Single_wp`).
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std Std.ExtHashMap
open TFlatShiftKit
open ZeroPeel
open PassFlatKit (pushTup_singleton)

namespace CopyWiden

/-! ## Section 0: Zero-Context Arithmetic & BitVec Bridge Helpers -/

private theorem nat_add_lt_of_add_le {a b c d : Nat} (h1 : a + b < c) (h2 : d ≤ b) : a + d < c := by
  omega
private theorem nat_sub_lt_of_ge {a b c : Nat} (h1 : a < b + c) (h2 : b ≤ a) : a - b < c := by omega
private theorem nat_sub_lt_sub {j a b : Nat} (h1 : j < a + b) (h2 : ¬ j < a) : j - a < b := by omega
private theorem nat_add_lt_pow32 {x k rem : Nat} (h1 : x + rem ≤ 2 ^ 32) (h2 : k < rem) :
    x + k < 2 ^ 32 := by omega
private theorem nat_sum_sub_le {x k r B : Nat} (h1 : x + r ≤ B) (h2 : k ≤ r) :
    (x + k) + (r - k) ≤ B := by omega
private theorem nat_add_lt_pow {x b r k P : Nat} (h1 : x ≤ b) (h2 : b < P) (h3 : b - x = r)
    (h4 : k < r) : x + k < P := by omega
private theorem nat_sub_add_lt {x b r k : Nat} (h1 : x ≤ b) (h2 : b - x = r) (h3 : k < r) :
    x + k < b := by omega
private theorem nat_k4_add_lt {k i : Nat} (h1 : (k + 1) * 4 ≤ 32) (h2 : i < 4) :
    k * 4 + i < 32 := by omega
private theorem nat_add_le_32_of_mul4 {k : Nat} (h : (k + 1) * 4 ≤ 32) : 4 * k ≤ 32 := by omega
private theorem nat_sub8_lt_mul8 {j n k : Nat} (hj : j < 8 * (n - k)) (hge : ¬ j < 8) :
    j - 8 < 8 * (n - (k + 1)) := by omega
private theorem nat_rep_le64 {c n : Nat} (hc : c ≤ 16) (hn : n ≤ 64) : c + n * c ≤ 2 ^ 64 :=
  Nat.le_trans (Nat.add_le_add hc (Nat.mul_le_mul hn hc)) (by decide)
private theorem nat_add_pred_succ {a m : Nat} (hm : 1 ≤ m) : a + m = (a + (m - 1)) + 1 := by omega
private theorem nat_lt_16_mul_succ {j r : Nat} (h : j < 16) : j < 16 * (r + 1) := by omega
private theorem nat_add16_lt_16_mul_succ {j r : Nat} (h : j < 16 * r) :
    16 + j < 16 * (r + 1) := by omega
private theorem nat_sub_half_sub {i h : Nat} (hi : 2 * h - 1 ≤ i) (h1 : 2 ≤ h) :
    h - 1 ≤ i - h ∧ i - h - (h - 1) = i - (2 * h - 1) := by omega
private theorem nat_len_push_pre {a b c d : Nat} (h : a = 1 + b + c) :
    a + d = 1 + b + (c + d) := by omega
private theorem nat_len_push_hdr {a b d : Nat} (h : a = 1 + b) : a + d = 1 + (b + d) := by omega
private theorem nat_idx_hi_local {i h p d l : Nat} (hl : l = 1 + d + p)
    (hi : i < 2 * h - 1 + p + d + 1) : i < 2 * h - 1 + l := by omega

private theorem list_length_flatten_replicate {α : Type} (n : Nat) (bs : List α) :
    (List.replicate n bs).flatten.length = n * bs.length := by
  induction n with
  | zero => rw [List.replicate_zero, List.flatten_nil, List.length_nil, Nat.zero_mul]
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul,
      Nat.add_comm]

private theorem bv64_add_ofNat_add (p : BitVec 64) (a b : Nat) :
    (p + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_add_ofNat_zero (p : BitVec 64) : p + BitVec.ofNat 64 0 = p :=
  BitVec.add_zero p

private theorem bv64_mul_succ (p : BitVec 64) (c k : Nat) :
    (p + BitVec.ofNat 64 (c * k)) + BitVec.ofNat 64 c = p + BitVec.ofNat 64 (c * (k + 1)) := by
  rw [bv64_add_ofNat_add, Nat.mul_succ]

private theorem bv64_mul_succ_add (p : BitVec 64) (c k j : Nat) :
    (p + BitVec.ofNat 64 (c * (k + 1))) + BitVec.ofNat 64 j =
      (p + BitVec.ofNat 64 (c * k)) + BitVec.ofNat 64 (c + j) := by
  rw [bv64_add_ofNat_add, bv64_add_ofNat_add, Nat.mul_succ, Nat.add_assoc]

private theorem bv64_toNat_add_ofNat {p : BitVec 64} {n : Nat} (h : p.toNat + n < 2 ^ 64) :
    (p + BitVec.ofNat 64 n).toNat = p.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem bv64_noWrap_add_ne {p : BitVec 64} {a b : Nat}
    (ha : p.toNat + a < 2 ^ 64) (hb : p.toNat + b < 2 ^ 64) (hne : a ≠ b) :
    p + BitVec.ofNat 64 a ≠ p + BitVec.ofNat 64 b := fun heq =>
  hne (Nat.add_left_cancel (by
    have hn := congrArg BitVec.toNat heq
    rwa [bv64_toNat_add_ofNat ha, bv64_toNat_add_ofNat hb] at hn))

/-! ## Section 1: Shared Concrete Value, Context Lookup & Address Helpers -/

public theorem lookupL_0 {L : List Ty → Type} {ts : List Ty} (l : L ts)
    (ls : List ((ts : List Ty) × L ts)) : lookupL (⟨ts, l⟩ :: ls) ts 0 = some l :=
  StepSimp.lookupL_zero l ls

private theorem lookupL_1 {L : List Ty → Type} {ts0 ts1 : List Ty} (l0 : L ts0) (l1 : L ts1)
    (ls : List ((ts : List Ty) × L ts)) :
    lookupL (⟨ts0, l0⟩ :: ⟨ts1, l1⟩ :: ls) ts1 1 = some l1 :=
  StepSimp.lookupL_zero l1 ls

public theorem castTy_self {V : Ty → Type} (t : Ty) (v : V t) : castTy t t v = some v :=
  StepSimp.castTy_self t v

public theorem arg_val_var {t : Ty} (v : Val t) : (Arg.var v).val = v := rfl
public theorem arg_val_imm {t : Ty} (v : Val t) : (Arg.imm (V := Val) v).val = v := rfl

public theorem wp_let_op1 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {t : Ty}
    (code : OpCode [t] ts) (a : Arg K t) (k : TFlat rs)
    (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64) :
    wp Γ Q X (denote Val Cont (.let_ (op1 code a) k) vs ls) m =
      match denoteArg vs a with
      | some va => code.wp (va.val, ()) fun xs => wp Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | none => False :=
  StepSimp.wp_denote_let_op1 code a k vs ls m

public theorem wp_let_op2 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {t1 t2 : Ty}
    (code : OpCode [t1, t2] ts) (a : Arg K t1) (b : Arg K t2) (k : TFlat rs)
    (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64) :
    wp Γ Q X (denote Val Cont (.let_ (op2 code a b) k) vs ls) m =
      match denoteArg vs a, denoteArg vs b with
      | some va, some vb =>
        code.wp (va.val, vb.val, ()) fun xs => wp Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | _, _ => False :=
  StepSimp.wp_denote_let_op2 code a b k vs ls m

public theorem denoteArg_lvl {vsLocal vsRest : List ((t : Ty) × Val t)} {lvl d : Nat}
    {t : Ty} {v : Val t} (hd : vsLocal.length = d)
    (h : vsLocal.reverse[lvl]? = some ⟨t, v⟩) :
    denoteArg (vsLocal ++ vsRest) (.var (d - 1 - lvl)) = some (.var v) := by
  have hlt : lvl < vsLocal.length := by
    have h' := (List.getElem?_eq_some_iff.mp h).1; rwa [List.length_reverse] at h'
  apply PassFlatKit.denoteArg_var_of_listGet?; subst hd
  have h1 := Nat.sub_lt (Nat.pos_of_ne_zero (Nat.ne_zero_of_lt hlt)) (by decide : 0 < 1)
  rw [PassFlatKit.listGet?_append_left (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h1)]
  exact PassFlatKit.listGet?_lvl h

private theorem denoteArg_ext_lvl {xs vs2 vsRest : List ((t : Ty) × Val t)} {lvl d2 idx : Nat}
    {val : BitVec 64} (hd2 : vs2.length = d2)
    (hg : vs2.reverse[lvl]? = some ⟨i64, val⟩) (hi : d2 + xs.length - 1 - lvl = idx) :
    denoteArg ((xs ++ vs2) ++ vsRest) (.var idx) = some (.var (t := i64) val) := by
  have hlt : lvl < vs2.reverse.length := (List.getElem?_eq_some_iff.mp hg).1
  have hr : (xs ++ vs2).reverse[lvl]? = some ⟨i64, val⟩ := by
    rw [List.reverse_append, List.getElem?_append_left hlt]; exact hg
  have hlen : (xs ++ vs2).length = d2 + xs.length := by
    rw [List.length_append, hd2, Nat.add_comm]
  rw [← hi]; exact denoteArg_lvl hlen hr

public theorem denoteArg_var0 {vs : List ((t : Ty) × Val t)} {t : Ty} {v : Val t} :
    denoteArg (⟨t, v⟩ :: vs) (.var 0) = some (.var v) :=
  StepSimp.denoteArg_var0 vs v

public theorem denoteArg_var0_app {vs rest : List ((t : Ty) × Val t)} {t : Ty} {v : Val t} :
    denoteArg ((⟨t, v⟩ :: vs) ++ rest) (.var 0) = some (.var v) := by
  rw [List.cons_append]; exact denoteArg_var0

public theorem denoteArg_var1 {vs : List ((t : Ty) × Val t)} {t0 t1 : Ty}
    {v0 : Val t0} {v1 : Val t1} :
    denoteArg (⟨t0, v0⟩ :: ⟨t1, v1⟩ :: vs) (.var 1) = some (.var v1) :=
  StepSimp.denoteArg_var0 vs v1

public theorem denoteArg_var1_app {vs rest : List ((t : Ty) × Val t)} {t0 t1 : Ty}
    {v0 : Val t0} {v1 : Val t1} :
    denoteArg (⟨t0, v0⟩ :: ((⟨t1, v1⟩ :: vs) ++ rest)) (.var 1) = some (.var v1) := by
  rw [List.cons_append]; exact denoteArg_var1

public theorem denoteArg_tArgShift_1 {x : (t : Ty) × Val t} {vsOuter : List ((t : Ty) × Val t)}
    {t : Ty} (a : Arg K t) {va : Arg Val t} (ha : denoteArg vsOuter a = some va) :
    denoteArg (x :: vsOuter) (tArgShift 1 a) = some va :=
  (denoteArg_shiftArgAbove [] [x] vsOuter a).trans ha

public theorem denoteArgs_shiftTupAbove_1 {x : (t : Ty) × Val t}
    {vsOuter : List ((t : Ty) × Val t)} {ts : List Ty} (as : Tup (Arg K) ts)
    {vs : Tup (Arg Val) ts} (has : denoteArgs vsOuter as = some vs) :
    denoteArgs (x :: vsOuter) (shiftTupAbove 0 1 as) = some vs :=
  (denoteArgs_shiftTupAbove [] [x] vsOuter as).trans has

public theorem denoteArg_tArgShift_len {vsLocal vsOuter : List ((t : Ty) × Val t)} {t : Ty}
    (a : Arg K t) (d : Nat) (hd : vsLocal.length = d) {va : Arg Val t}
    (ha : denoteArg vsOuter a = some va) :
    denoteArg (vsLocal ++ vsOuter) (tArgShift d a) = some va := by
  subst hd
  exact (denoteArg_shiftArgAbove [] vsLocal vsOuter a).trans ha

private theorem denoteArg_tArgShift_body {vsLocal vsPre vsOuter : List ((t : Ty) × Val t)}
    {w : Nat} {isTwo : Bool} {ivs : Tup Val (ivSig w isTwo)} {t : Ty}
    (a : Arg K t) (d outerShift : Nat) (hd : vsLocal.length = d) (ho : vsPre.length = outerShift)
    {va : Arg Val t} (ha : denoteArg vsOuter a = some va) :
    denoteArg (vsLocal ++ pushTup ivs (vsPre ++ vsOuter))
      (tArgShift (d + numIVs isTwo + outerShift) a) = some va := by
  have hlen : (vsLocal ++ pushTup ivs vsPre).length = d + numIVs isTwo + outerShift := by
    rw [List.length_append, hd, pushTup_length, ho, Nat.add_comm outerShift, ← Nat.add_assoc]
    cases isTwo <;> rfl
  rw [pushTup_append_assoc, ← List.append_assoc]
  exact denoteArg_tArgShift_len a (d + numIVs isTwo + outerShift) hlen ha

public theorem denoteArgs_shiftTupAbove_len {vsLocal vsOuter : List ((t : Ty) × Val t)}
    {ts : List Ty} (args : Tup (Arg K) ts) (d : Nat) (hd : vsLocal.length = d)
    {vargs : Tup (Arg Val) ts} (ha : denoteArgs vsOuter args = some vargs) :
    denoteArgs (vsLocal ++ vsOuter) (shiftTupAbove 0 d args) = some vargs := by
  subst hd
  exact (denoteArgs_shiftTupAbove [] vsLocal vsOuter args).trans ha

public theorem denoteArg_getIVArg {vsOuter : List ((t : Ty) × Val t)} (w : Nat) (isTwo : Bool)
    {initArgs : Tup (Arg K) (ivSig w isTwo)} {initVals : Tup (Arg Val) (ivSig w isTwo)}
    (h : denoteArgs vsOuter initArgs = some initVals) (idx : Nat) :
    ∃ a : Arg Val (.bits w), denoteArg vsOuter (getIVArg w isTwo initArgs idx) = some a ∧
      a.val = ivTupVal w isTwo (vals initVals) idx := by
  cases isTwo with
  | false =>
    rcases initArgs with ⟨a0, ⟨⟩⟩; rcases initVals with ⟨v0, ⟨⟩⟩
    rw [denoteArgs_singleton_eq] at h
    cases hd0 : denoteArg vsOuter a0 with
    | none => rw [hd0] at h; cases h
    | some x0 =>
      rw [hd0] at h; dsimp only [Option.map_some] at h; cases h
      exact ⟨v0, hd0, rfl⟩
  | true =>
    rcases initArgs with ⟨a0, a1, ⟨⟩⟩; rcases initVals with ⟨v0, v1, ⟨⟩⟩
    rw [denoteArgs_pair_eq] at h
    cases hd0 : denoteArg vsOuter a0 with
    | none => rw [hd0] at h; cases h
    | some x0 =>
      cases hd1 : denoteArg vsOuter a1 with
      | none => rw [hd0, hd1] at h; cases h
      | some x1 =>
        rw [hd0, hd1] at h; dsimp only [Option.bind_some, Option.map_some] at h; cases h
        dsimp only [getIVArg, ivTupVal, vals]
        cases h0 : (idx == 0)
        · exact ⟨v1, by rw [ite_eq_right Bool.false_ne_true]; exact hd1, by
            change v1.val = (if (idx == 0) = true then v0.val else v1.val)
            rw [h0, ite_eq_right Bool.false_ne_true]⟩
        · exact ⟨v0, by rw [ite_eq_left rfl]; exact hd0, by
            change v0.val = (if (idx == 0) = true then v0.val else v1.val)
            rw [h0, ite_eq_left rfl]⟩

public theorem denoteArg_ivVarIdx {vsLocal vsInner : List ((t : Ty) × Val t)}
    (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (d : Nat) (hd : vsLocal.length = d) (idx : Nat) :
    denoteArg (vsLocal ++ pushTup ivs vsInner) (.var (ivVarIdx d isTwo idx)) =
      some (.var (t := .bits w) (ivTupVal w isTwo ivs idx)) := by
  subst hd
  cases isTwo with
  | false =>
    rcases ivs with ⟨v0, ⟨⟩⟩
    change denoteArg (vsLocal ++ ⟨.bits w, v0⟩ :: vsInner) (.var vsLocal.length) = some (.var v0)
    dsimp only [denoteArg, lookupV]
    rw [listGet?_eq_getElem?, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero]
    dsimp only; rw [castTy_self]
  | true =>
    rcases ivs with ⟨v0, v1, ⟨⟩⟩
    change denoteArg (vsLocal ++ ⟨.bits w, v1⟩ :: ⟨.bits w, v0⟩ :: vsInner)
      (.var (if idx == 0 then vsLocal.length + 1 else vsLocal.length)) =
      some (.var (if idx == 0 then v0 else v1))
    dsimp only [denoteArg, lookupV]
    cases hidx : (idx == 0)
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, listGet?_eq_getElem?,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      dsimp only; rw [castTy_self]
    · rw [ite_eq_left rfl, ite_eq_left rfl, listGet?_eq_getElem?,
        List.getElem?_append_right (Nat.le_succ _), Nat.add_sub_cancel_left vsLocal.length 1,
        List.getElem?_cons_succ, List.getElem?_cons_zero]
      dsimp only; rw [castTy_self]

private theorem denoteArg_iv_0 {vsLocal vsInner : List ((t : Ty) × Val t)} {w : Nat}
    {v0 : Val (.bits w)} {d : Nat} (hd : vsLocal.length = d) :
    denoteArg (vsLocal ++ pushTup (as := [.bits w]) (v0, ()) vsInner) (.var d) =
      some (.var v0) := by
  have h := denoteArg_ivVarIdx (vsLocal := vsLocal) (vsInner := vsInner) w false (v0, ()) d hd 0
  dsimp only [ivVarIdx, ivTupVal] at h; rwa [ite_eq_right Bool.false_ne_true] at h

private theorem denoteArg_iv_two_0 {vsLocal vsInner : List ((t : Ty) × Val t)} {w : Nat}
    {v0 v1 : Val (.bits w)} {d : Nat} (hd : vsLocal.length = d) :
    denoteArg (vsLocal ++ pushTup (as := [.bits w, .bits w]) (v0, v1, ()) vsInner) (.var (d + 1)) =
      some (.var v0) := by
  have h := denoteArg_ivVarIdx (vsLocal := vsLocal) (vsInner := vsInner) w true (v0, v1, ()) d hd 0
  dsimp only [ivVarIdx, ivTupVal] at h
  rwa [ite_eq_left rfl, ite_eq_left (by decide : (0 == 0) = true),
    ite_eq_left (by decide : (0 == 0) = true)] at h

private theorem denoteArg_iv_two_1 {vsLocal vsInner : List ((t : Ty) × Val t)} {w : Nat}
    {v0 v1 : Val (.bits w)} {d : Nat} (hd : vsLocal.length = d) :
    denoteArg (vsLocal ++ pushTup (as := [.bits w, .bits w]) (v0, v1, ()) vsInner) (.var d) =
      some (.var v1) := by
  have h := denoteArg_ivVarIdx (vsLocal := vsLocal) (vsInner := vsInner) w true (v0, v1, ()) d hd 1
  dsimp only [ivVarIdx, ivTupVal] at h
  rwa [ite_eq_left rfl, ite_eq_right (by decide : ¬ (1 == 0) = true),
    ite_eq_right (by decide : ¬ (1 == 0) = true)] at h

@[expose] public def BodyVal64Ok (w : Nat) (isTwo : Bool) (ivs : Tup Val (ivSig w isTwo))
    (vsLocal : List ((t : Ty) × Val t)) : Prop :=
  (w = 32 ∨ w = 64) ∧
  (w = 32 →
    vsLocal.reverse[1]? = some ⟨i64, ivTupVal64 w isTwo ivs 0⟩ ∧
    (isTwo = true → vsLocal.reverse[2]? = some ⟨i64, ivTupVal64 w isTwo ivs 1⟩))

private theorem bodyVal64Ok_cons {w : Nat} {isTwo : Bool} {ivs : Tup Val (ivSig w isTwo)}
    {vsLocal : List ((t : Ty) × Val t)} {x : (t : Ty) × Val t}
    (h : BodyVal64Ok w isTwo ivs vsLocal) : BodyVal64Ok w isTwo ivs (x :: vsLocal) :=
  ⟨h.1, fun hw => ⟨rev_getElem?_cons (h.2 hw).1, fun ht => rev_getElem?_cons ((h.2 hw).2 ht)⟩⟩

public theorem bodyVal64Ok_mono {w : Nat} {isTwo : Bool} {ivs : Tup Val (ivSig w isTwo)}
    {vs1 vs2 : List ((t : Ty) × Val t)} (h : BodyVal64Ok w isTwo ivs vs1)
    (hext : ∀ (lvl : Nat) (x : (t : Ty) × Val t),
      vs1.reverse[lvl]? = some x → vs2.reverse[lvl]? = some x) :
    BodyVal64Ok w isTwo ivs vs2 :=
  ⟨h.1, fun hw => ⟨hext 1 _ (h.2 hw).1, fun ht => hext 2 _ ((h.2 hw).2 ht)⟩⟩

private theorem denoteArg_bodyIv64Arg {w : Nat} {isTwo : Bool} {ivs : Tup Val (ivSig w isTwo)}
    {vsLocal vsInner : List ((t : Ty) × Val t)} {d : Nat}
    (hd : vsLocal.length = d) (hok : BodyVal64Ok w isTwo ivs vsLocal) (idx : Nat) :
    denoteArg (vsLocal ++ pushTup ivs vsInner) (bodyIv64Arg w isTwo d idx) =
      some (.var (ivTupVal64 w isTwo ivs idx)) := by
  dsimp only [bodyIv64Arg]
  rcases hok.1 with rfl | rfl
  · rw [ite_eq_left (by decide : (32 == 32) = true)]
    have ⟨h1, h2⟩ := hok.2 rfl
    cases isTwo with
    | false =>
      rw [Bool.false_and, ite_eq_right Bool.false_ne_true]
      exact denoteArg_lvl hd h1
    | true =>
      rcases ivs with ⟨v0, v1, ⟨⟩⟩
      cases h0 : (idx == 0)
      · have hne : (idx != 0) = true := by dsimp only [bne]; rw [h0]; rfl
        rw [Bool.true_and, hne, ite_eq_left rfl]
        have hEq : ivTupVal64 32 true (v0, v1, ()) 1 = ivTupVal64 32 true (v0, v1, ()) idx := by
          dsimp only [ivTupVal64, ivTupVal]
          rw [ite_eq_right (by decide : ¬ (1 == 0) = true), h0, ite_eq_right Bool.false_ne_true]
        rw [← hEq]; exact denoteArg_lvl hd (h2 rfl)
      · have hne : (idx != 0) = false := by dsimp only [bne]; rw [h0]; rfl
        rw [Bool.true_and, hne, ite_eq_right Bool.false_ne_true]
        have hEq : ivTupVal64 32 true (v0, v1, ()) 0 = ivTupVal64 32 true (v0, v1, ()) idx := by
          dsimp only [ivTupVal64, ivTupVal]
          rw [ite_eq_left (by decide : (0 == 0) = true), h0, ite_eq_left rfl]
        rw [← hEq]; exact denoteArg_lvl hd h1
  · rw [ite_eq_right (by decide : ¬ (64 == 32) = true)]
    have h := denoteArg_ivVarIdx (vsLocal := vsLocal) (vsInner := vsInner) 64 isTwo ivs d hd idx
    dsimp only [ivTupVal64]; rwa [BitVec.setWidth_eq]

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
  dsimp only [evalAddrSpec, Option.bind_eq_bind] at hev
  cases hdb : denoteArg vsOuter addr.base with
  | none => rw [hdb] at hev; cases hev
  | some baseA =>
    rw [hdb, Option.bind_some] at hev
    have hmod : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hsh (by decide)), Nat.mod_eq_of_lt hsh]
    have hwith : ∀ (hsb : baseA.val = sb) (vs1 : List ((t : Ty) × Val t)) (d1 : Nat)
        (idxVar : Arg K i64) (idxVal : BitVec 64),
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
      intro hsb vs1 d1 idxVar idxVal hd1 hok1 hext1 hidx hidxEq
      rw [wp_let_op2, hidx]; dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
      rw [← List.cons_append, wp_let_op2,
        denoteArg_tArgShift_body (vsLocal := ⟨i64, _⟩ :: vs1) (vsPre := vsPre) addr.base
          (d1 + 1) outerShift (by rw [List.length_cons, hd1]) ho hdb, denoteArg_var0_app]
      dsimp only [OpCode.wp, arg_val_var, lift2, pushTup]
      rw [hmod, hidxEq, hsb, ← List.cons_append]
      let xSh : (t : Ty) × Val t := ⟨i64, (ivTupVal64 w isTwo ivs addr.ivIdx + so) <<< sh⟩
      let xPtr : (t : Ty) × Val t := ⟨i64, sb + ((ivTupVal64 w isTwo ivs addr.ivIdx + so) <<< sh)⟩
      have hrev2 : (xPtr :: xSh :: vs1).reverse[d1 + 1]? = some xPtr := by
        rw [List.reverse_cons, List.reverse_cons, List.getElem?_append_right
          (by rw [List.length_append, List.length_reverse, hd1]; exact Nat.le_refl _),
          show d1 + 1 - (vs1.reverse ++ [xSh]).length = 0 by
            rw [List.length_append, List.length_reverse, hd1]; exact Nat.sub_self _]; rfl
      exact hcont (xPtr :: xSh :: vs1) (d1 + 1) (d1 + 2)
        (by rw [List.length_cons, List.length_cons, hd1]) hrev2
        (fun lvl x h => rev_getElem?_cons (rev_getElem?_cons (hext1 lvl x h)))
        (bodyVal64Ok_cons (bodyVal64Ok_cons hok1))
    dsimp only [emitBodyAddr]
    cases hoff : addr.off? with
    | none =>
      rw [hoff] at hev; dsimp only [Option.bind_some] at hev; cases hev
      exact hwith rfl vsLocal d _ _ hd hok (fun _ _ h => h)
        (denoteArg_bodyIv64Arg hd hok addr.ivIdx) (BitVec.add_zero _).symm
    | some o =>
      rw [hoff] at hev; dsimp only at hev
      cases hdo : denoteArg vsOuter o with
      | none => rw [hdo] at hev; cases hev
      | some oA =>
        rw [hdo] at hev; dsimp only [Option.map_some, Option.bind_some] at hev; cases hev
        rw [wp_let_op2, denoteArg_bodyIv64Arg hd hok addr.ivIdx,
          denoteArg_tArgShift_body (vsLocal := vsLocal) (vsPre := vsPre) o d outerShift hd ho hdo]
        dsimp only [OpCode.wp, arg_val_var, lift2, pushTup]; rw [← List.cons_append]
        exact hwith rfl (⟨i64, ivTupVal64 w isTwo ivs addr.ivIdx + oA.val⟩ :: vsLocal) (d + 1)
          (.var 0) _ (by rw [List.length_cons, hd]) (bodyVal64Ok_cons hok)
          (fun _ _ h => rev_getElem?_cons h) denoteArg_var0 rfl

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
    rcases ivs with ⟨v0, ⟨⟩⟩; dsimp only [mkStepJump, pushTup]
    rw [wp_let_op2, denoteArg_iv_0 hd]; dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
    rw [denote_jump_eq, lookupL_0, denoteArgs_singleton_eq, denoteArg_var0]; exact hJ
  | true =>
    rcases ivs with ⟨v0, v1, ⟨⟩⟩; dsimp only [mkStepJump, pushTup]
    rw [wp_let_op2, denoteArg_iv_two_0 hd]
    dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
    rw [← List.cons_append, wp_let_op2,
      denoteArg_iv_two_1 (vsLocal := ⟨.bits w, v0 + BitVec.ofNat w step⟩ :: vsLocal)
        (by rw [List.length_cons, hd])]
    dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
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
    rcases ivs with ⟨v0, ⟨⟩⟩; dsimp only [mkTailJump, pushTup]
    rw [denote_jump_eq, lookupL_1, denoteArgs_singleton_eq, denoteArg_iv_0 hd]; exact hJ
  | true =>
    rcases ivs with ⟨v0, v1, ⟨⟩⟩; dsimp only [mkTailJump, pushTup]
    rw [denote_jump_eq, lookupL_1, denoteArgs_pair_eq, denoteArg_iv_two_0 hd, denoteArg_iv_two_1 hd]
    exact hJ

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

private theorem poisonBytesN_length (c : BitVec 32) (k : Nat) :
    (poisonBytesN c k).length = 4 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [poisonBytesN]
    rw [List.length_append, ih, u32Bytes_length, Nat.mul_succ]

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
  have hstPos : 0 < (if s.is64 then 4 else 8) := by cases s.is64 <;> decide
  have hfs' := hfs.resolve_left (Nat.ne_of_gt (Nat.lt_of_lt_of_le hstPos hge))
  have h32le : 32 ≤ rem * s.elemBytes := by
    rw [← singleCopy_strideBytes s]; exact Nat.mul_le_mul_right _ hge
  refine ⟨nat_add_lt_of_add_le hsnw h32le, nat_add_lt_of_add_le hdnw h32le, ?_⟩
  rcases hfs' with h | h
  · exact Or.inl (Nat.le_trans (Nat.add_le_add_left h32le _) h)
  · exact Or.inr h

private theorem intervalNoWrap_shift32 {p : BitVec 64} {remBytes : Nat}
    (h : IntervalNoWrap p (32 + remBytes)) :
    (p + BitVec.ofNat 64 32).toNat = p.toNat + 32 ∧
    IntervalNoWrap (p + BitVec.ofNat 64 32) remBytes := by
  have h32 : p.toNat + 32 < 2 ^ 64 := by unfold IntervalNoWrap at h; omega
  have ht := bv64_toNat_add_ofNat h32
  exact ⟨ht, by unfold IntervalNoWrap at h ⊢; rw [ht]; omega⟩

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
    refine ⟨⟨hnw.1, fun hw32 idx _ => by
        subst hw32; rw [Nat.sub_self, Nat.add_zero]
        exact Nat.le_of_lt (ivTupVal 32 isTwo _ idx).isLt⟩,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) hrem60, hsi, hdi,
      by unfold IntervalNoWrap; rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
         exact (s.srcPtr w isTwo _).isLt,
      by unfold IntervalNoWrap; rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
         exact (s.dstPtr w isTwo _).isLt, Or.inl (Nat.sub_self _)⟩
  · have hlt : (if s.is64 then 4 else 8) < rem := Nat.lt_of_le_of_ne hge (Ne.symm hremEq)
    have hstLt32 : (if s.is64 then 4 else 8) < 2 ^ 32 := by cases s.is64 <;> decide
    have hfs' := hfs.resolve_left (Nat.ne_of_gt (Nat.lt_of_lt_of_le hstPos hge))
    have hnw' : IvNoWrap w isTwo (ivTupAdd w isTwo ivs (BitVec.ofNat w (if s.is64 then 4 else 8)))
        (rem - (if s.is64 then 4 else 8)) := ⟨hnw.1, fun hw32 idx hidx => by
      subst hw32; have h0 := hnw.2 rfl idx hidx
      rw [ivTupVal_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstLt32,
        Nat.mod_eq_of_lt (nat_add_lt_pow32 h0 hlt)]
      exact nat_sum_sub_le h0 hge⟩
    have ⟨hps, hpd⟩ := ptr_add_step (s := s) hnw hlt hsi hdi; rw [hsb] at hps hpd
    have hmul : 32 + (rem - (if s.is64 then 4 else 8)) * s.elemBytes = rem * s.elemBytes := by
      rw [← hsb, ← Nat.add_mul, Nat.add_sub_of_le hge]
    rw [← hmul] at hsnw hdnw hfs'
    have ⟨hsToNat, hsnw'⟩ := intervalNoWrap_shift32 hsnw
    have ⟨hdToNat, hdnw'⟩ := intervalNoWrap_shift32 hdnw
    refine ⟨hnw', Nat.lt_of_le_of_lt (Nat.sub_le _ _) hrem60, hsi, hdi, by rwa [hps], by rwa [hpd],
      Or.inr ?_⟩
    rw [hps, hpd]; unfold ForwardSafe at hfs' ⊢; rw [hsToNat, hdToNat]
    rcases hfs' with h | h
    · left; exact Nat.le_trans (by rw [Nat.add_assoc]; exact h) (Nat.le_add_right _ 32)
    · right; rw [Nat.add_right_comm]; exact Nat.add_le_add_right h 32

/-- Target memory after `k` scalar steps of a single stream `s` with optional `u32` poison. -/
@[expose] public def singleAfterK (m0 : Mem 64) (sLo dLo : BitVec 64) (bs : List UInt8)
    (poison? : Option (BitVec 32)) (k : Nat) : Mem 64 :=
  let m1 := m0.storeBytes dLo bs
  match poison? with
  | none => m1
  | some c => m1.storeBytes sLo (poisonBytesN c k)

private theorem singleAfterK_zero (m0 : Mem 64) (sLo dLo : BitVec 64)
    (poison? : Option (BitVec 32)) : singleAfterK m0 sLo dLo [] poison? 0 = m0 := by
  dsimp only [singleAfterK, poisonBytesN]
  cases poison? <;> simp only [storeBytes_nil]

private theorem singleAfterK_dom {m0 : Mem 64} {sLo dLo : BitVec 64} {bsK : List UInt8}
    {cs : ConcCopyStream} {poison? : Option (BitVec 32)} {k : Nat}
    (hpU32 : poison?.isSome = true → cs.is64 = false)
    (hbsK : m0.loadBytes sLo (k * cs.elemBytes) = some bsK)
    (hdstK : ∀ j < k * cs.elemBytes, (m0.get? (dLo + BitVec.ofNat 64 j)).isSome = true) (q) :
    ((singleAfterK m0 sLo dLo bsK poison? k).get? q).isSome = (m0.get? q).isSome := by
  have hlenK : bsK.length = k * cs.elemBytes := loadBytes_length hbsK
  have hm1 : ∀ p, ((m0.storeBytes dLo bsK).get? p).isSome = (m0.get? p).isSome :=
    storeBytes_preserves_dom m0 dLo bsK (fun j hj => hdstK j (hlenK ▸ hj))
  dsimp only [singleAfterK]
  cases hpo : poison? with
  | none => exact hm1 q
  | some c =>
    have hcsF : cs.is64 = false := hpU32 (by rw [hpo]; rfl)
    have heb4 : cs.elemBytes = 4 := by dsimp [ConcCopyStream.elemBytes]; rw [hcsF]; rfl
    rw [storeBytes_preserves_dom _ sLo (poisonBytesN c k) (fun j hj => by
      rw [hm1]
      rw [poisonBytesN_length] at hj
      have h := (loadBytes_eq_some_iff_get?.mp hbsK).2 j (by rw [heb4, Nat.mul_comm]; exact hj)
      exact Option.isSome_iff_exists.mpr ⟨_, h⟩), hm1]

private theorem singleAfterK_src_loadBytes {m0 : Mem 64} {sLo dLo : BitVec 64} {bsK : List UInt8}
    {cs : ConcCopyStream} {poison? : Option (BitVec 32)} {k : Nat}
    (hsnw32 : IntervalNoWrap sLo 32) (hdnw32 : IntervalNoWrap dLo 32)
    (hdisj32 : IntervalsDisj sLo 32 dLo 32)
    (hpU32 : poison?.isSome = true → cs.is64 = false)
    (hlenK : bsK.length = k * cs.elemBytes)
    (hkeLe32 : (k + 1) * cs.elemBytes ≤ 32) :
    (singleAfterK m0 sLo dLo bsK poison? k).loadBytes
        (sLo + BitVec.ofNat 64 (k * cs.elemBytes)) cs.elemBytes =
      m0.loadBytes (sLo + BitVec.ofNat 64 (k * cs.elemBytes)) cs.elemBytes := by
  have hkeEq : k * cs.elemBytes + cs.elemBytes ≤ 32 := by rwa [Nat.succ_mul] at hkeLe32
  have hkLe32 : 0 + k * cs.elemBytes ≤ 32 := by
    rw [Nat.zero_add]; exact Nat.le_trans (Nat.le_add_right _ _) hkeEq
  apply loadBytes_congr; intro i hi
  dsimp only [singleAfterK]
  have hneDst : ∀ j < bsK.length,
      (sLo + BitVec.ofNat 64 (k * cs.elemBytes)) + BitVec.ofNat 64 i ≠
        dLo + BitVec.ofNat 64 j := by
    intro j hj
    have h := interval_sub_addr_ne hsnw32 hdnw32 hdisj32 hkeEq hkLe32 hi (hlenK ▸ hj)
    rwa [bv64_add_ofNat_zero] at h
  cases hpo : poison? with
  | none => exact storeBytes_get?_of_not_mem m0 dLo bsK _ hneDst
  | some c =>
    have hcsF : cs.is64 = false := hpU32 (by rw [hpo]; rfl)
    have heb4 : cs.elemBytes = 4 := by dsimp [ConcCopyStream.elemBytes]; rw [hcsF]; rfl
    rw [heb4] at hkeLe32 hi
    rw [storeBytes_get?_of_not_mem _ sLo (poisonBytesN c k) _ (fun j hj => by
      rw [poisonBytesN_length] at hj
      rw [heb4, bv64_add_ofNat_add]
      exact bv64_noWrap_add_ne
        (nat_add_lt_of_add_le hsnw32 (Nat.le_of_lt (nat_k4_add_lt hkeLe32 hi)))
        (nat_add_lt_of_add_le hsnw32
          (Nat.le_of_lt (Nat.lt_of_lt_of_le hj (nat_add_le_32_of_mul4 hkeLe32))))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.mul_comm k 4 ▸ hj) (Nat.le_add_right _ _))))]
    exact storeBytes_get?_of_not_mem m0 dLo bsK _ hneDst

private theorem applyCopyPoisonBytes_singleAfterK {w : Nat} {isTwo : Bool}
    {ivsK : Tup Val (ivSig w isTwo)} {m0 : Mem 64} {sLo dLo : BitVec 64}
    {bsK bs1 : List UInt8} {cs : ConcCopyStream} {poison? : Option (BitVec 32)} {k : Nat}
    (hsnw32 : IntervalNoWrap sLo 32) (hdnw32 : IntervalNoWrap dLo 32)
    (hdisj32 : IntervalsDisj sLo 32 dLo 32)
    (hpU32 : poison?.isSome = true → cs.is64 = false)
    (hpsK : cs.srcPtr w isTwo ivsK = sLo + BitVec.ofNat 64 (k * cs.elemBytes))
    (hpdK : cs.dstPtr w isTwo ivsK = dLo + BitVec.ofNat 64 (k * cs.elemBytes))
    (hlenK : bsK.length = k * cs.elemBytes) (hlen1 : bs1.length = cs.elemBytes)
    (hkeLe32 : (k + 1) * cs.elemBytes ≤ 32)
    (hbs1K : (singleAfterK m0 sLo dLo bsK poison? k).loadBytes
      (sLo + BitVec.ofNat 64 (k * cs.elemBytes)) cs.elemBytes = some bs1) :
    applyCopyPoisonBytes w isTwo ivsK (singleAfterK m0 sLo dLo bsK poison? k) [cs] poison?
        (singleAfterK m0 sLo dLo bsK poison? k) =
      singleAfterK m0 sLo dLo (bsK ++ bs1) poison? (k + 1) := by
  have hkeEq : k * cs.elemBytes + cs.elemBytes ≤ 32 := by rwa [Nat.succ_mul] at hkeLe32
  have hlenSum : bsK.length + bs1.length ≤ 2 ^ 64 := by
    rw [hlenK, hlen1]; exact Nat.le_trans hkeEq (by decide)
  dsimp only [applyCopyPoisonBytes, applyCopyBytes]
  rw [hpsK, hbs1K, hpdK]
  dsimp only [singleAfterK]
  cases hpo : poison? with
  | none => rw [← hlenK, storeBytes_append m0 dLo bsK bs1 hlenSum]
  | some c =>
    dsimp only
    have hcsF : cs.is64 = false := hpU32 (by rw [hpo]; rfl)
    have heb4 : cs.elemBytes = 4 := by dsimp [ConcCopyStream.elemBytes]; rw [hcsF]; rfl
    have h4kLe : (k + 1) * 4 ≤ 32 := heb4 ▸ hkeLe32
    have hcomm : ∀ i < (poisonBytesN c k).length, ∀ j < bs1.length,
        sLo + BitVec.ofNat 64 i ≠
          (dLo + BitVec.ofNat 64 (k * cs.elemBytes)) + BitVec.ofNat 64 j := by
      intro i hi j hj
      rw [poisonBytesN_length] at hi
      have h := interval_sub_addr_ne hsnw32 hdnw32 hdisj32
        (by rw [Nat.zero_add]; exact nat_add_le_32_of_mul4 h4kLe) hkeEq hi (hlen1 ▸ hj)
      rwa [bv64_add_ofNat_zero] at h
    rw [storeBytes_comm_disjoint _ sLo (dLo + BitVec.ofNat 64 (k * cs.elemBytes))
      (poisonBytesN c k) bs1 hcomm]
    rw [← hlenK, storeBytes_append m0 dLo bsK bs1 hlenSum]
    have hpLenSum : (poisonBytesN c k).length + (u32Bytes c).length ≤ 2 ^ 64 := by
      rw [poisonBytesN_length, u32Bytes_length]
      exact Nat.le_trans (Nat.add_le_add_right (nat_add_le_32_of_mul4 h4kLe) 4) (by decide)
    have hpOff : k * cs.elemBytes = (poisonBytesN c k).length := by
      rw [poisonBytesN_length, heb4, Nat.mul_comm]
    rw [hpsK, hpOff, storeBytes_append _ sLo (poisonBytesN c k) (u32Bytes c) hpLenSum]
    rfl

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
    (hm : matchCopyBody is32 isTwo #[] body = some (⟨isLt, ivIdx, bnd⟩, [st], poison?))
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
  let sLo := cs.srcPtr w isTwo ivs; let dLo := cs.dstPtr w isTwo ivs
  have ⟨hsnw32, hdnw32, hdisj32⟩ := singleCopyInv_blockDisj hinv hge
  have hsb := singleCopy_strideBytes cs
  have hstLtW : (if cs.is64 then 4 else 8) < 2 ^ w := by
    dsimp [w]; cases is32 <;> cases cs.is64 <;> decide
  have hleNat := BitVec.le_def.mp hle
  have hsubNat : bndA.val.toNat - (ivTupVal w isTwo ivs ivIdx).toNat = rem :=
    (BitVec.toNat_sub_of_le hle).symm.trans hrem
  intro k; induction k with
  | zero =>
    intro _
    refine ⟨[], by rw [Nat.zero_mul, mem_loadBytes_def]; rfl, fun _ hj => by
      rw [Nat.zero_mul] at hj; exact absurd hj (Nat.not_lt_zero _), ?_⟩
    rw [ivTupAdd_zero, singleAfterK_zero]; exact hJ0
  | succ k ih =>
    intro hkLe
    obtain ⟨bsK, hbsK, hdstK, hJK⟩ := ih (Nat.le_of_succ_le hkLe)
    have hlenK := loadBytes_length hbsK
    have hkLt : k < rem := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hkLe) hge
    have hkW : k < 2 ^ w := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hkLe) (Nat.le_of_lt hstLtW)
    let ivsK := ivTupAdd w isTwo ivs (BitVec.ofNat w k)
    let mK := singleAfterK m0 sLo dLo bsK poison? k
    have ⟨hpsK, hpdK⟩ := ptr_add_step (s := cs) hinv.1 hkLt hinv.2.2.1 hinv.2.2.2.1
    have hkeLe32 : (k + 1) * cs.elemBytes ≤ 32 := by rw [← hsb]; exact Nat.mul_le_mul_right _ hkLe
    have hkeEq : (k + 1) * cs.elemBytes = k * cs.elemBytes + cs.elemBytes := Nat.succ_mul k _
    have hkeLeSum : k * cs.elemBytes + cs.elemBytes ≤ 32 := hkeEq ▸ hkeLe32
    have hltK : ivTupVal w isTwo ivsK ivIdx < bndA.val := by
      rw [BitVec.lt_def, ivTupVal_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkW,
        Nat.mod_eq_of_lt (nat_add_lt_pow hleNat bndA.val.isLt hsubNat hkLt)]
      exact nat_sub_add_lt hleNat hsubNat hkLt
    have hCondK : (if isLt then decide (ivTupVal w isTwo ivsK ivIdx < bndA.val)
                   else decide (ivTupVal w isTwo ivsK ivIdx ≤ bndA.val)) = true := by
      cases isLt
      · rw [ite_eq_right Bool.false_ne_true, decide_eq_true (BitVec.le_of_lt hltK)]
      · rw [ite_eq_left rfl, decide_eq_true hltK]
    have hDisjK : ∀ s ∈ [cs], RangeDisjFrom (stepDstRanges w isTwo ivsK [cs])
        (s.srcPtr w isTwo ivsK) s.elemBytes := by
      intro s hs p hp i hi j hj; rw [List.mem_singleton] at hs; subst hs
      rw [stepDstRanges, List.mem_map] at hp; rcases hp with ⟨s2, hs2, rfl⟩
      rw [List.mem_singleton] at hs2; subst hs2; rw [hpsK, hpdK]
      exact interval_sub_addr_ne hsnw32 hdnw32 hdisj32 hkeLeSum hkeLeSum hi hj
    have hStepK := matchCopyBody_spec (vsLocal := []) (env := #[]) hBnd hCondK hDisjK
      symEnvMatch_empty hEv hm (hUnfL ivsK mK hJK)
    have hmKDom := singleAfterK_dom hpU32 hbsK hdstK
    have hmKSrcAgr :=
      singleAfterK_src_loadBytes (m0 := m0) hsnw32 hdnw32 hdisj32 hpU32 hlenK hkeLe32
    have hOk1 := hStepK.1 cs (List.mem_cons_self ..)
    obtain ⟨bs1, hbs1K⟩ := Option.isSome_iff_exists.mp hOk1.1; rw [hpsK] at hbs1K
    have hbs1M0 := hmKSrcAgr ▸ hbs1K
    have hlen1 := loadBytes_length hbs1M0
    refine ⟨bsK ++ bs1, by rw [hkeEq, loadBytes_add, hbsK, Option.bind_some, hbs1M0]; rfl,
      fun j hj => by
        by_cases hjK : j < k * cs.elemBytes
        · exact hdstK j hjK
        · have h := hOk1.2 (j - k * cs.elemBytes) (nat_sub_lt_sub (hkeEq ▸ hj) hjK)
          rwa [hmKDom, hpdK, bv64_add_ofNat_add, Nat.add_sub_of_le (Nat.le_of_not_lt hjK)] at h,
      ?_⟩
    have hJNext := hStepK.2
    have haddN : ivTupAdd w isTwo ivsK (BitVec.ofNat w 1) =
        ivTupAdd w isTwo ivs (BitVec.ofNat w (k + 1)) := by
      dsimp only [ivsK]; rw [ivTupAdd_add, ← BitVec.ofNat_add]
    rw [haddN, applyCopyPoisonBytes_singleAfterK hsnw32 hdnw32 hdisj32 hpU32 hpsK hpdK hlenK
      hlen1 hkeLe32 hbs1K] at hJNext
    exact hJNext

/-! ### Shared Load/Store WP Helpers for Poison, Pair, and Quad Copies -/

private theorem loadBytes_add_inv {m : Mem 64} {p : BitVec 64} {a b : Nat} {bs : List UInt8}
    (h : m.loadBytes p (a + b) = some bs) :
    ∃ bsA bsB, m.loadBytes p a = some bsA ∧
      m.loadBytes (p + BitVec.ofNat 64 a) b = some bsB ∧
      bsA.length = a ∧ bsB.length = b ∧ bsA ++ bsB = bs := by
  rw [loadBytes_add] at h
  cases hA : m.loadBytes p a with
  | none => rw [hA] at h; cases h
  | some bsA =>
    rw [hA, Option.bind_some] at h
    cases hB : m.loadBytes (p + BitVec.ofNat 64 a) b with
    | none => rw [hB] at h; cases h
    | some bsB =>
      rw [hB] at h; dsimp only [Option.map_some] at h; cases h
      exact ⟨bsA, bsB, rfl, rfl, loadBytes_length hA, loadBytes_length hB, rfl⟩

private theorem loadVal_nonBool_eq {m : Mem 64} {ty : Ty} {p : BitVec 64} {bs : List UInt8}
    (hnb : ty ≠ .bool) (hsz : ty.size = 8 * ty.bytes) (hlb : m.loadBytes p ty.bytes = some bs) :
    ∃ v : Val ty, loadVal m ty p = some v ∧
      ∀ m' dst, storeMem m' ty dst v = m'.storeBytes dst bs := by
  obtain ⟨v, hlv⟩ := loadVal_of_loadBytes_nonBool hnb hlb
  obtain ⟨bs', hbs', _, hst⟩ := loadVal_nonBool_spec hnb hsz hlv
  rw [hlb] at hbs'; cases hbs'
  exact ⟨v, hlv, hst⟩

private theorem storeOk_of_dom_shift {m m' : Mem 64} {ptr : BitVec 64} {ty : Ty} {off N : Nat}
    (hOk : ∀ j < N, (m.get? (ptr + BitVec.ofNat 64 j)).isSome = true)
    (hdom : ∀ q, (m'.get? q).isSome = (m.get? q).isSome)
    (hle : off + ty.bytes ≤ N) :
    storeOk m' ty (ptr + BitVec.ofNat 64 off) :=
  (storeOk_iff_forall_mem m' ty _).mpr fun j hj => by
    rw [hdom, bv64_add_ofNat_add]
    exact hOk (off + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj off) hle)

private theorem storeBytes_step_append {m : Mem 64} {ptr : BitVec 64} {acc bs : List UInt8}
    {off : Nat} (hoff : acc.length = off) (hle : acc.length + bs.length ≤ 2 ^ 64) :
    (m.storeBytes ptr acc).storeBytes (ptr + BitVec.ofNat 64 off) bs =
      m.storeBytes ptr (acc ++ bs) := by
  rw [← hoff]; exact storeBytes_append m ptr acc bs hle

private theorem emitAddLoad_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {ty : Ty} {idx : Nat} {off p : BitVec 64} {v : Val ty} {k : TFlat rs} {m : Mem 64}
    (hp : denoteArg vs (.var idx : Arg K i64) = some (.var p))
    (hlv : loadVal m ty (p + off) = some v)
    (hk : wp Γ Q X (denote Val Cont k (⟨ty, v⟩ :: ⟨i64, p + off⟩ :: vs) ls) m) :
    wp Γ Q X (denote Val Cont
      (.let_ (op2 (.add i64) (.var idx) (.imm off)) (.load ty (.var 0) k)) vs ls) m := by
  rw [wp_let_op2, hp]; dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
  rw [denote_load_eq, denoteArg_var0]; exact ⟨v, hlv, hk⟩

private theorem emitAddStore_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {ty : Ty} {dIdx vIdx : Nat} {off p : BitVec 64} {v : Val ty} {k : TFlat rs} {m : Mem 64}
    (hp : denoteArg vs (.var dIdx : Arg K i64) = some (.var p))
    (hv : denoteArg (⟨i64, p + off⟩ :: vs) (.var vIdx : Arg K ty) = some (.var v))
    (hok : storeOk m ty (p + off))
    (hk : wp Γ Q X (denote Val Cont k (⟨i64, p + off⟩ :: vs) ls) (storeMem m ty (p + off) v)) :
    wp Γ Q X (denote Val Cont
      (.let_ (op2 (.add i64) (.var dIdx) (.imm off)) (.store (t := ty) (.var vIdx) (.var 0) k))
      vs ls) m := by
  rw [wp_let_op2, hp]; dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
  rw [denote_store_eq, hv, denoteArg_var0]; exact ⟨hok, hk⟩

private theorem emitAddStoreImm_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {ty : Ty} {pIdx : Nat} {off p : BitVec 64} {c : Val ty} {k : TFlat rs} {m : Mem 64}
    (hp : denoteArg vs (.var pIdx : Arg K i64) = some (.var p))
    (hok : storeOk m ty (p + off))
    (hk : wp Γ Q X (denote Val Cont k (⟨i64, p + off⟩ :: vs) ls) (storeMem m ty (p + off) c)) :
    wp Γ Q X (denote Val Cont
      (.let_ (op2 (.add i64) (.var pIdx) (.imm off)) (.store (.imm c) (.var 0) k)) vs ls) m := by
  rw [wp_let_op2, hp]; dsimp only [denoteArg, OpCode.wp, Arg.val, lift2, pushTup]
  rw [denote_store_eq, denoteArg_var0]; exact ⟨hok, hk⟩

/-- `4 × i64` poison store sequence writes `poisonBytesN c 8` to `[srcPtr, srcPtr + 32)`. -/
private theorem emitPoison32B_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsLocal vsRest : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {srcLvl d : Nat} {sPtr : BitVec 64} {c : BitVec 32} {cont : Nat → TFlat rs} {m : Mem 64}
    (hd : vsLocal.length = d) (hsrc : vsLocal.reverse[srcLvl]? = some ⟨i64, sPtr⟩)
    (hSrcOk : ∀ j < 32, (m.get? (sPtr + BitVec.ofNat 64 j)).isSome = true)
    (hcont : ∀ (vs' : List ((t : Ty) × Val t)), vs'.length = d + 3 →
      wp Γ Q X (denote Val Cont (cont (d + 3)) (vs' ++ vsRest) ls)
        (m.storeBytes sPtr (poisonBytesN c 8))) :
    wp Γ Q X (denote Val Cont (emitPoison32B srcLvl d c cont) (vsLocal ++ vsRest) ls) m := by
  let b2 := u32Bytes c ++ u32Bytes c
  have hb2 : b2.length = 8 := by dsimp only [b2]; rw [List.length_append, u32Bytes_length]
  have hb4 : (b2 ++ b2).length = 16 := by rw [List.length_append, hb2]
  have hb6 : ((b2 ++ b2) ++ b2).length = 24 := by rw [List.length_append, hb4, hb2]
  have hp8 : poisonBytesN c 8 = ((b2 ++ b2) ++ b2) ++ b2 := by
    dsimp only [poisonBytesN, b2]; simp only [List.nil_append, List.append_assoc]
  have hdom : ∀ (bs : List UInt8), bs.length ≤ 32 →
      ∀ q, ((m.storeBytes sPtr bs).get? q).isSome = (m.get? q).isSome := fun bs hle =>
    storeBytes_preserves_dom m sPtr bs (fun j hj => hSrcOk j (Nat.lt_of_lt_of_le hj hle))
  dsimp only [emitPoison32B]
  rw [denote_store_eq, denoteArg_lvl hd hsrc]; dsimp only [denoteArg, wp, arg_val_imm, arg_val_var]
  refine ⟨by have h := storeOk_of_dom_shift (ty := i64) hSrcOk (fun _ => rfl) (off := 0) (by decide)
             rwa [bv64_add_ofNat_zero] at h, ?_⟩
  rw [storeMem_i64_splatU32]
  refine emitAddStoreImm_wp (denoteArg_lvl hd hsrc)
    (storeOk_of_dom_shift hSrcOk (hdom b2 (by rw [hb2]; decide)) (by decide)) ?_
  rw [storeMem_i64_splatU32, storeBytes_step_append hb2 (by rw [hb2]; decide)]
  refine emitAddStoreImm_wp (denoteArg_ext_lvl (xs := [⟨i64, sPtr + 8#64⟩]) hd hsrc rfl)
    (storeOk_of_dom_shift hSrcOk (hdom (b2 ++ b2) (by rw [hb4]; decide)) (by decide)) ?_
  rw [storeMem_i64_splatU32, storeBytes_step_append hb4 (by rw [hb4, hb2]; decide)]
  refine emitAddStoreImm_wp
    (denoteArg_ext_lvl (xs := [⟨i64, sPtr + 16#64⟩, ⟨i64, sPtr + 8#64⟩]) hd hsrc rfl)
    (storeOk_of_dom_shift hSrcOk (hdom ((b2 ++ b2) ++ b2) (by rw [hb6]; decide)) (by decide)) ?_
  rw [storeMem_i64_splatU32, storeBytes_step_append hb6 (by rw [hb6, hb2]; decide), ← hp8]
  exact hcont (⟨i64, sPtr + 24#64⟩ :: ⟨i64, sPtr + 16#64⟩ :: ⟨i64, sPtr + 8#64⟩ :: vsLocal)
    (by rw [List.length_cons, List.length_cons, List.length_cons, hd])

public theorem emitCopyOne_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs2 vsRest : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {ty : Ty} (hnb : ty ≠ .bool) (hsz : ty.size = 8 * ty.bytes)
    {srcLvl dstLvl d2 : Nat} {sPtr dPtr : BitVec 64} {cont : TFlat rs}
    {m : Mem 64} {bs : List UInt8}
    (hd2 : vs2.length = d2)
    (hsrc : vs2.reverse[srcLvl]? = some ⟨i64, sPtr⟩)
    (hdst : vs2.reverse[dstLvl]? = some ⟨i64, dPtr⟩)
    (hlb : m.loadBytes sPtr ty.bytes = some bs)
    (hdstOk : ∀ j < ty.bytes, (m.get? (dPtr + BitVec.ofNat 64 j)).isSome = true)
    (hcont : ∀ (vs' : List ((t : Ty) × Val t)),
      vs'.length = d2 + 1 →
      (∀ (lvl : Nat) (x : (t : Ty) × Val t),
        vs2.reverse[lvl]? = some x → vs'.reverse[lvl]? = some x) →
      wp Γ Q X (denote Val Cont cont (vs' ++ vsRest) ls) (m.storeBytes dPtr bs)) :
    wp Γ Q X (denote Val Cont (emitCopyOne ty srcLvl dstLvl d2 cont) (vs2 ++ vsRest) ls) m := by
  dsimp only [emitCopyOne]; rw [denote_load_eq, denoteArg_lvl hd2 hsrc]; dsimp only [wp]
  obtain ⟨v, hlv, hst⟩ := loadVal_nonBool_eq hnb hsz hlb
  refine ⟨v, hlv, ?_⟩
  have hdst1 : denoteArg (⟨ty, v⟩ :: (vs2 ++ vsRest)) (.var (d2 - dstLvl)) = some (.var dPtr) :=
    denoteArg_ext_lvl (xs := [⟨ty, v⟩]) hd2 hdst rfl
  rw [denote_store_eq, denoteArg_var0, hdst1]; dsimp only [wp, arg_val_var]
  refine ⟨(storeOk_iff_forall_mem m ty dPtr).mpr hdstOk, ?_⟩; rw [hst]
  exact hcont (⟨ty, v⟩ :: vs2) (by rw [List.length_cons, hd2]) fun _ _ h => rev_getElem?_cons h

public theorem emitCopyPairAt_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs2 vsRest : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {ty : Ty} (hnb : ty ≠ .bool) (hsz : ty.size = 8 * ty.bytes) (hbLe : ty.bytes ≤ 16)
    {off : BitVec 64} (hoff : off = BitVec.ofNat 64 ty.bytes)
    {srcLvl dstLvl d2 : Nat} {sPtr dPtr : BitVec 64} {cont : TFlat rs}
    {m : Mem 64} {bs : List UInt8}
    (hd2 : vs2.length = d2)
    (hsrc : vs2.reverse[srcLvl]? = some ⟨i64, sPtr⟩)
    (hdst : vs2.reverse[dstLvl]? = some ⟨i64, dPtr⟩)
    (hlb : m.loadBytes sPtr (2 * ty.bytes) = some bs)
    (hdstOk : ∀ j < 2 * ty.bytes, (m.get? (dPtr + BitVec.ofNat 64 j)).isSome = true)
    (hcont : ∀ (vs' : List ((t : Ty) × Val t)),
      vs'.length = d2 + 4 →
      (∀ (lvl : Nat) (x : (t : Ty) × Val t),
        vs2.reverse[lvl]? = some x → vs'.reverse[lvl]? = some x) →
      wp Γ Q X (denote Val Cont cont (vs' ++ vsRest) ls) (m.storeBytes dPtr bs)) :
    wp Γ Q X (denote Val Cont (emitCopyPairAt ty off srcLvl dstLvl d2 cont)
      (vs2 ++ vsRest) ls) m := by
  subst hoff
  obtain ⟨bsA, bsB, hlbA, hlbB, hlenA, hlenB, hsp⟩ := loadBytes_add_inv (Nat.two_mul _ ▸ hlb)
  obtain ⟨v0, hlv0, hst0⟩ := loadVal_nonBool_eq hnb hsz hlbA
  obtain ⟨v1, hlv1, hst1⟩ := loadVal_nonBool_eq hnb hsz hlbB
  dsimp only [emitCopyPairAt]; rw [denote_load_eq, denoteArg_lvl hd2 hsrc]; dsimp only [wp]
  refine ⟨v0, hlv0, ?_⟩
  refine emitAddLoad_wp (denoteArg_ext_lvl (xs := [⟨ty, v0⟩]) hd2 hsrc rfl) hlv1 ?_
  let vs5 := ⟨ty, v1⟩ :: ⟨i64, sPtr + BitVec.ofNat 64 ty.bytes⟩ :: ⟨ty, v0⟩ :: vs2
  have hdst5 : denoteArg (vs5 ++ vsRest) (.var (d2 + 2 - dstLvl)) = some (.var dPtr) :=
    denoteArg_ext_lvl (xs := [⟨ty, v1⟩, ⟨i64, sPtr + BitVec.ofNat 64 ty.bytes⟩, ⟨ty, v0⟩])
      hd2 hdst rfl
  change wp Γ Q X (denote Val Cont _ (vs5 ++ vsRest) ls) m
  rw [denote_store_eq, hdst5,
    (by dsimp only [vs5, List.cons_append, denoteArg, lookupV, listGet?]; rw [castTy_self] :
      denoteArg (vs5 ++ vsRest) (.var 2 : Arg K ty) = some (.var v0))]
  dsimp only [wp, arg_val_var]
  refine ⟨(storeOk_iff_forall_mem m ty dPtr).mpr fun j hj =>
    hdstOk j (Nat.lt_of_lt_of_le hj (Nat.le_mul_of_pos_left _ (by decide))), ?_⟩
  rw [hst0]
  have hdomA := storeBytes_preserves_dom m dPtr bsA (fun j hj =>
    hdstOk j (Nat.lt_of_lt_of_le (hlenA ▸ hj) (Nat.le_mul_of_pos_left _ (by decide))))
  refine emitAddStore_wp hdst5
    (by dsimp only [vs5, List.cons_append, denoteArg, lookupV, listGet?]; rw [castTy_self])
    (storeOk_of_dom_shift hdstOk hdomA (by rw [Nat.two_mul]; exact Nat.le_refl _)) ?_
  have hlenSum : bsA.length + bsB.length ≤ 2 ^ 64 := by
    rw [hlenA, hlenB]; exact Nat.le_trans (Nat.add_le_add hbLe hbLe) (by decide)
  rw [hst1, storeBytes_step_append hlenA hlenSum, hsp]
  exact hcont (⟨i64, dPtr + BitVec.ofNat 64 ty.bytes⟩ :: vs5)
    (by dsimp only [vs5]; rw [List.length_cons, List.length_cons, List.length_cons,
      List.length_cons, hd2])
    fun _ _ h => rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons (rev_getElem?_cons h)))

public theorem emitCopyQuad64_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs2 vsRest : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {srcLvl dstLvl d2 : Nat} {sPtr dPtr : BitVec 64} {cont : TFlat rs}
    {m0 : Mem 64} {bs32 : List UInt8}
    (hd2 : vs2.length = d2)
    (hsrc2 : vs2.reverse[srcLvl]? = some ⟨i64, sPtr⟩)
    (hdst2 : vs2.reverse[dstLvl]? = some ⟨i64, dPtr⟩)
    (hbs32 : m0.loadBytes sPtr 32 = some bs32)
    (hdstOk : ∀ j < 32, (m0.get? (dPtr + BitVec.ofNat 64 j)).isSome = true)
    (hcont : ∀ (vs' : List ((t : Ty) × Val t)),
      vs'.length = d2 + 10 →
      (∀ (lvl : Nat) (x : (t : Ty) × Val t),
        vs2.reverse[lvl]? = some x → vs'.reverse[lvl]? = some x) →
      wp Γ Q X (denote Val Cont cont (vs' ++ vsRest) ls) (m0.storeBytes dPtr bs32)) :
    wp Γ Q X (denote Val Cont (emitCopyQuad64 srcLvl dstLvl d2 cont) (vs2 ++ vsRest) ls) m0 := by
  obtain ⟨bs0, bs24, hlb0, hlb24, hl0, _, hsp0⟩ := loadBytes_add_inv (a := 8) (b := 24) hbs32
  obtain ⟨bs1, bs16, hlb1, hlb16, hl1, _, hsp1⟩ := loadBytes_add_inv (a := 8) (b := 16) hlb24
  rw [bv64_add_ofNat_add] at hlb16
  obtain ⟨bs2, bs3, hlb2, hlb3, hl2, hl3, hsp2⟩ := loadBytes_add_inv (a := 8) (b := 8) hlb16
  rw [bv64_add_ofNat_add] at hlb3
  obtain ⟨v0, hlv0, hst0⟩ := loadVal_nonBool_eq (ty := i64) (by decide) rfl hlb0
  obtain ⟨v1, hlv1, hst1⟩ := loadVal_nonBool_eq (ty := i64) (by decide) rfl hlb1
  obtain ⟨v2, hlv2, hst2⟩ := loadVal_nonBool_eq (ty := i64) (by decide) rfl hlb2
  obtain ⟨v3, hlv3, hst3⟩ := loadVal_nonBool_eq (ty := i64) (by decide) rfl hlb3
  have hdom : ∀ (bs : List UInt8), bs.length ≤ 32 →
      ∀ q, ((m0.storeBytes dPtr bs).get? q).isSome = (m0.get? q).isSome := fun bs hle =>
    storeBytes_preserves_dom m0 dPtr bs (fun j hj => hdstOk j (Nat.lt_of_lt_of_le hj hle))
  dsimp only [emitCopyQuad64]; rw [denote_load_eq, denoteArg_lvl hd2 hsrc2]; dsimp only [wp]
  refine ⟨v0, hlv0, ?_⟩
  refine emitAddLoad_wp (denoteArg_ext_lvl (xs := [⟨i64, v0⟩]) hd2 hsrc2 rfl) hlv1 ?_
  refine emitAddLoad_wp
    (denoteArg_ext_lvl (xs := [⟨i64, v1⟩, ⟨i64, sPtr + 8#64⟩, ⟨i64, v0⟩]) hd2 hsrc2 rfl) hlv2 ?_
  refine emitAddLoad_wp (denoteArg_ext_lvl (xs := [⟨i64, v2⟩, ⟨i64, sPtr + 16#64⟩, ⟨i64, v1⟩,
    ⟨i64, sPtr + 8#64⟩, ⟨i64, v0⟩]) hd2 hsrc2 rfl) hlv3 ?_
  let xs7 : List ((t : Ty) × Val t) := [⟨i64, v3⟩, ⟨i64, sPtr + 24#64⟩, ⟨i64, v2⟩,
    ⟨i64, sPtr + 16#64⟩, ⟨i64, v1⟩, ⟨i64, sPtr + 8#64⟩, ⟨i64, v0⟩]
  change wp Γ Q X (denote Val Cont _ ((xs7 ++ vs2) ++ vsRest) _) m0
  have hd_7 : denoteArg ((xs7 ++ vs2) ++ vsRest) (.var (d2 + 6 - dstLvl)) = some (.var dPtr) :=
    denoteArg_ext_lvl hd2 hdst2 rfl
  rw [denote_store_eq, hd_7,
    (by dsimp only [xs7, List.cons_append, denoteArg, lookupV, listGet?]; rw [castTy_self] :
      denoteArg ((xs7 ++ vs2) ++ vsRest) (.var 6 : Arg K i64) = some (.var v0))]
  dsimp only [wp, arg_val_var]
  refine ⟨by have h := storeOk_of_dom_shift (ty := i64) hdstOk (fun _ => rfl) (off := 0) (by decide)
             rwa [bv64_add_ofNat_zero] at h, ?_⟩
  rw [hst0]
  have hl01 : (bs0 ++ bs1).length = 16 := by rw [List.length_append, hl0, hl1]
  have hl02 : ((bs0 ++ bs1) ++ bs2).length = 24 := by rw [List.length_append, hl01, hl2]
  let xs8 := ⟨i64, dPtr + 8#64⟩ :: xs7; let xs9 := ⟨i64, dPtr + 16#64⟩ :: xs8
  refine emitAddStore_wp hd_7
    (by dsimp only [xs7, List.cons_append, denoteArg, lookupV, listGet?]; rw [castTy_self])
    (storeOk_of_dom_shift hdstOk (hdom bs0 (by rw [hl0]; decide)) (by decide)) ?_
  rw [hst1, storeBytes_step_append hl0 (by rw [hl0, hl1]; decide)]
  change wp Γ Q X (denote Val Cont _ ((xs8 ++ vs2) ++ vsRest) _) _
  refine emitAddStore_wp (denoteArg_ext_lvl (xs := xs8) hd2 hdst2 rfl)
    (by dsimp only [xs8, xs7, List.cons_append, denoteArg, lookupV, listGet?]; rw [castTy_self])
    (storeOk_of_dom_shift hdstOk (hdom (bs0 ++ bs1) (by rw [hl01]; decide)) (by decide)) ?_
  rw [hst2, storeBytes_step_append hl01 (by rw [hl01, hl2]; decide)]
  change wp Γ Q X (denote Val Cont _ ((xs9 ++ vs2) ++ vsRest) _) _
  refine emitAddStore_wp (denoteArg_ext_lvl (xs := xs9) hd2 hdst2 rfl)
    (by dsimp only [xs9, xs8, xs7, List.cons_append, denoteArg, lookupV, listGet?]
        rw [castTy_self])
    (storeOk_of_dom_shift hdstOk (hdom ((bs0 ++ bs1) ++ bs2) (by rw [hl02]; decide)) (by decide)) ?_
  have hbsEq : ((bs0 ++ bs1) ++ bs2) ++ bs3 = bs32 := by
    rw [List.append_assoc, List.append_assoc, hsp2, hsp1, hsp0]
  rw [hst3, storeBytes_step_append hl02 (by rw [hl02, hl3]; decide), hbsEq]
  exact hcont ((⟨i64, dPtr + 24#64⟩ :: xs9) ++ vs2)
    (by dsimp only [xs9, xs8, xs7]; rw [List.length_append, hd2, Nat.add_comm]; rfl)
    fun lvl x hg => by
      rw [List.reverse_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hg).1]
      exact hg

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
  dsimp only [evalCopyStreams, Option.bind_eq_bind] at hEv
  obtain ⟨c0, hcs, hEv'⟩ := Option.bind_eq_some_iff.mp hEv
  rw [Option.bind_some] at hEv'; cases hEv'
  dsimp only [evalCopyStream, Option.bind_eq_bind] at hcs
  obtain ⟨⟨sb, so⟩, hsrcEv, hcs1⟩ := Option.bind_eq_some_iff.mp hcs
  obtain ⟨⟨db, doff⟩, hdstEv, hcs2⟩ := Option.bind_eq_some_iff.mp hcs1
  cases hcs2
  let sPtr := sb + ((ivTupVal64 w isTwo ivs st.src.ivIdx + so) <<< st.shift)
  let dPtr := db + ((ivTupVal64 w isTwo ivs st.dst.ivIdx + doff) <<< st.shift)
  have hlen32 : bs32.length = 32 := loadBytes_length hbs32
  have hSrcOk : ∀ j < 32, (m0.get? (sPtr + BitVec.ofNat 64 j)).isSome = true :=
    fun j hj => Option.isSome_iff_exists.mpr ⟨_, (loadBytes_eq_some_iff_get?.mp hbs32).2 j hj⟩
  have hshLt : st.shift < 64 := by dsimp [CopyStream.shift]; cases st.is64 <;> decide
  have hafter : ∀ (p? : Option (BitVec 32)) (vsEnd : List ((t : Ty) × Val t))
      (srcLvl dEnd : Nat), vsEnd.length = dEnd → vsEnd.reverse[srcLvl]? = some ⟨i64, sPtr⟩ →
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
      have hdom1 := storeBytes_preserves_dom m0 dPtr bs32 (fun j hj => hdstOk j (hlen32 ▸ hj))
      exact emitPoison32B_wp hdE hsE (fun j hj => by rw [hdom1]; exact hSrcOk j hj)
        fun vsP hdP => mkStepJump_wp hdP hJp
  dsimp only [emitWideCopySingle32B]
  refine emitBodyAddr_wp hd ho hok hsrcEv hshLt fun vs1 srcLvl d1 hd1 hsrc1 _ hok1 => ?_
  refine emitBodyAddr_wp hd1 ho hok1 hdstEv hshLt fun vs2 dstLvl d2 hd2 hdst2 hext2 _ => ?_
  have hsrc2 : vs2.reverse[srcLvl]? = some ⟨i64, sPtr⟩ := hext2 srcLvl _ hsrc1
  cases useVec with
  | true =>
    rw [ite_eq_left rfl]
    exact emitCopyPairAt_wp (ty := v4i32) (by decide) rfl (by decide) rfl hd2 hsrc2 hdst2 hbs32
      hdstOk fun vs' hd' hext' => hafter poison? vs' srcLvl (d2 + 4) hd' (hext' srcLvl _ hsrc2) hJ
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    exact emitCopyQuad64_wp hd2 hsrc2 hdst2 hbs32 hdstOk fun vs' hd' hext' =>
      hafter poison? vs' srcLvl (d2 + 10) hd' (hext' srcLvl _ hsrc2) hJ

/-! ## Section 3: `widenFillVec16Single` WP Soundness -/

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
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons,
      List.replicate_succ, List.flatten_cons, ← List.append_assoc, ih]

private theorem lookupV_append_left {V : Ty → Type}
    (vs1 vs2 : List ((t : Ty) × V t)) (t : Ty) (i : Nat) (hi : i < vs1.length) :
    lookupV (vs1 ++ vs2) t i = lookupV vs1 t i := by
  induction vs1 generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons _ rest ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

private theorem lookupV_append_drop_ge {V : Ty → Type}
    (vs1 vs2 : List ((t : Ty) × V t)) (t : Ty) (i : Nat) (hi : vs1.length ≤ i) :
    lookupV (vs1 ++ vs2) t i = lookupV vs2 t (i - vs1.length) := by
  induction vs1 generalizing i with
  | nil => rw [List.nil_append, List.length_nil, Nat.sub_zero]
  | cons _ rest ih =>
    cases i with
    | zero => exact absurd hi (Nat.not_le_of_lt (Nat.succ_pos _))
    | succ i =>
      change lookupV (rest ++ vs2) t i = lookupV vs2 t ((i + 1) - (rest.length + 1))
      rw [Nat.succ_sub_succ]
      exact ih i (Nat.le_of_succ_le_succ hi)

private theorem matchAddImm64_eval {targetIdx : Nat} {targetOff : BitVec 64} {ts : List Ty}
    {op : Op K ts} (h : matchAddImm64 targetIdx targetOff op = true)
    {vs : List ((t : Ty) × Val t)} {ptrVal : BitVec 64}
    (hptr : lookupV vs i64 targetIdx = some ptrVal) :
    ∃ hts : ts = [i64], ∀ {vargs : Tup (Arg Val) op.sig},
      denoteArgs vs op.args = some vargs →
      ∀ P, op.code.wp (vals vargs) P → P (hts ▸ (ptrVal + targetOff, ())) := by
  obtain ⟨rfl, hOp | hOp⟩ := matchAddImm64_eq_true h <;> dsimp only at hOp <;> subst hOp
  · refine ⟨rfl, fun hda P hwp => ?_⟩
    dsimp only [op2] at hda hwp
    rw [denoteArgs_pair_eq, denoteArg_var_eq hptr, denoteArg_imm] at hda
    cases hda; exact hwp
  · refine ⟨rfl, fun hda P hwp => ?_⟩
    dsimp only [op2] at hda hwp
    rw [denoteArgs_pair_eq, denoteArg_imm, denoteArg_var_eq hptr] at hda
    cases hda; dsimp only [OpCode.wp, lift2, vals, Arg.val] at hwp
    rwa [BitVec.add_comm] at hwp

private theorem matchStepTail_eval {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {w iIdx : Nat} {step : BitVec w} {tf : TFlat rs} {vs : List ((t : Ty) × Val t)}
    {J0 : Cont [.bits w]} {ls : List ((ts : List Ty) × Cont ts)} {m : Mem 64}
    (hm : matchStepTail w tf = some (iIdx, step))
    (hwp : wp Γ Q X (denote Val Cont tf vs (⟨[.bits w], J0⟩ :: ls)) m) :
    ∃ iv : BitVec w, lookupV vs (.bits w) iIdx = some iv ∧ J0 (iv + step, ()) m := by
  rcases matchStepTail_eq_some hm with rfl | rfl <;>
    (rw [wp_let_op2, denoteArg_imm] at hwp; dsimp only [denoteArg] at hwp
     cases hl : lookupV vs (.bits w) iIdx with
     | none => rw [hl] at hwp; exact False.elim hwp
     | some iv =>
       rw [hl] at hwp; dsimp only [OpCode.wp, lift2, Arg.val, pushTup] at hwp
       rw [denote_jump_eq, lookupL_0, denoteArgs_singleton_eq, denoteArg_var0] at hwp
       first | exact ⟨iv, rfl, hwp⟩ | (rw [BitVec.add_comm] at hwp; exact ⟨iv, rfl, hwp⟩))

private theorem matchContigI64Stores_tail_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {w halfN iIdx k : Nat} {fill64 : BitVec 64} {step : BitVec w} {ptrVal : BitVec 64}
    {J0 : Cont [.bits w]} {ls : List ((ts : List Ty) × Cont ts)} {tf : TFlat rs}
    {vsTemps vsBase : List ((t : Ty) × Val t)} {m : Mem 64}
    (hk64 : k ≤ 64) (hlen : vsTemps.length = k - 1)
    (ht : (if 4 ≤ k && k % 2 == 0 then
        (matchStepTail w tf).map fun (iIdx', step') => (k / 2, iIdx', step') else none) =
      some (halfN, iIdx, step))
    (hwp : wp Γ Q X (denote Val Cont tf (vsTemps ++ vsBase) (⟨[.bits w], J0⟩ :: ls)) m) :
    2 ≤ halfN ∧ halfN ≤ 32 ∧ 2 * halfN ≥ k ∧
      (∀ j < 8 * (2 * halfN - k),
        (m.get? ((ptrVal + BitVec.ofNat 64 (8 * k)) + BitVec.ofNat 64 j)).isSome = true) ∧
      (2 * halfN - 1 ≤ iIdx →
        ∃ iv : BitVec w,
          lookupV vsBase (.bits w) (iIdx - (2 * halfN - 1)) = some iv ∧
          J0 (iv + step, ())
            (m.storeBytes (ptrVal + BitVec.ofNat 64 (8 * k))
              (List.replicate (2 * halfN - k) (Int.toBytes 8 fill64.toInt)).flatten)) := by
  by_cases hcond : (4 ≤ k && k % 2 == 0) = true
  · rw [ite_eq_left hcond] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases Option.map_eq_some_iff.mp ht with ⟨⟨iIdx', step'⟩, hst, heq⟩; cases heq
    obtain ⟨iv, hiv, hJ⟩ := matchStepTail_eval hst hwp
    have h2eq : 2 * (k / 2) = k := by
      have := Nat.div_add_mod k 2; rw [hcond.2, Nat.add_zero] at this; exact this
    have hsub0 : 2 * (k / 2) - k = 0 := by rw [h2eq, Nat.sub_self]
    refine ⟨by omega, by omega, Nat.le_of_eq h2eq.symm,
      fun _ hj => by rw [hsub0, Nat.mul_zero] at hj; exact absurd hj (Nat.not_lt_zero _),
      fun hige => ?_⟩
    rw [hsub0, List.replicate_zero, List.flatten_nil, storeBytes_nil]
    rw [lookupV_append_drop_ge vsTemps vsBase (.bits w) iIdx (by rw [hlen, ← h2eq]; exact hige),
      hlen, ← h2eq] at hiv
    exact ⟨iv, hiv, hJ⟩
  · rw [ite_eq_right hcond] at ht; cases ht

/-- Minimal-context case split for `matchContigI64Stores` avoiding a 28-arm dependent matcher. -/
private theorem tflat_contigStores_cases {rs : List Ty} {w ptrIdx halfN iIdx k : Nat}
    {fill64 : BitVec 64} {step : BitVec w} {P : Prop} (tf : TFlat rs)
    (hm : matchContigI64Stores w fill64 ptrIdx k tf = some (halfN, iIdx, step))
    (hstep : ∀ {ts : List Ty} (op : Op K ts) {t : Ty} (v : Arg K t) (a : Arg K i64)
      (rest : TFlat rs), tf = .let_ op (.store v a rest) →
      matchContigI64Stores w fill64 ptrIdx k (.let_ op (.store v a rest)) =
        some (halfN, iIdx, step) → P)
    (htail : (if 4 ≤ k && k % 2 == 0 then
        (matchStepTail w tf).map fun (iIdx', step') => (k / 2, iIdx', step') else none) =
      some (halfN, iIdx, step) → P) : P := by
  cases tf with
  | let_ op k1 =>
    cases k1 with
    | store v a rest => exact hstep op v a rest rfl hm
    | _ => exact htail hm
  | _ => exact htail hm

private theorem matchContigI64Stores_step_inv {rs ts : List Ty} {t : Ty}
    {w ptrIdx halfN iIdx k : Nat} {fill64 : BitVec 64} {step : BitVec w}
    {op : Op K ts} {v : Arg K t} {a : Arg K i64} {rest : TFlat rs}
    (hm : matchContigI64Stores w fill64 ptrIdx k (.let_ op (.store v a rest)) =
      some (halfN, iIdx, step)) :
    t = i64 ∧ k < 64 ∧ matchAddImm64 (ptrIdx + (k - 1)) (BitVec.ofNat 64 (8 * k)) op = true ∧
      a = .var 0 ∧ (∃ h : t = i64, h ▸ v = .imm fill64) ∧
      matchContigI64Stores w fill64 ptrIdx (k + 1) rest = some (halfN, iIdx, step) := by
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
          dsimp only at hm
          by_cases hcond : ((0 == 0) && k < 64 && matchAddImm64 (ptrIdx + (k - 1))
              (BitVec.ofNat 64 (8 * k)) op && (c == fill64)) = true
          · rw [ite_eq_left hcond] at hm
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            rcases hcond with ⟨⟨⟨_, hkLt⟩, hadd⟩, rfl⟩
            exact ⟨rfl, hkLt, hadd, rfl, ⟨rfl, rfl⟩, hm⟩
          · rw [ite_eq_right hcond] at hm; cases hm
  · rw [dite_eq_right ht] at hm; cases hm

private theorem matchContigI64Stores_wp_extract {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {w ptrIdx halfN iIdx : Nat} {fill64 : BitVec 64} {step : BitVec w}
    {ptrVal : BitVec 64} {J0 : Cont [.bits w]} {ls : List ((ts : List Ty) × Cont ts)}
    {vsBase : List ((t : Ty) × Val t)} (hptr : lookupV vsBase i64 ptrIdx = some ptrVal) :
    ∀ (n k : Nat) (tf : TFlat rs) (vsTemps : List ((t : Ty) × Val t)) (m : Mem 64),
      64 - k = n → 1 ≤ k → k ≤ 64 → vsTemps.length = k - 1 →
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
                (List.replicate (2 * halfN - k) (Int.toBytes 8 fill64.toInt)).flatten)) := by
  intro n; induction n with
  | zero =>
    intro k' tf' vsTemps' m' hfuel _ hk64' hlen' hm' hwp'
    refine tflat_contigStores_cases tf' hm' ?_
      (fun ht => matchContigI64Stores_tail_wp (fill64 := fill64) hk64' hlen' ht hwp')
    intro _ _ _ _ _ _ _ hms
    exact absurd (matchContigI64Stores_step_inv hms).2.1
      (Nat.not_lt.mpr (Nat.le_of_sub_eq_zero hfuel))
  | succ n ih =>
    intro k' tf' vsTemps' m' hfuel hk' hk64' hlen' hm' hwp'
    refine tflat_contigStores_cases tf' hm' ?_
      (fun ht => matchContigI64Stores_tail_wp (fill64 := fill64) hk64' hlen' ht hwp')
    intro ts op t v a rest htf hms; subst htf
    obtain ⟨rfl, hkLt, hadd, rfl, ⟨_, rfl⟩, hm''⟩ := matchContigI64Stores_step_inv hms
    have hptrT : lookupV (vsTemps' ++ vsBase) i64 (ptrIdx + (k' - 1)) = some ptrVal := by
      rw [lookupV_append_drop_ge vsTemps' vsBase i64 _ (hlen' ▸ Nat.le_add_left _ _),
        hlen', Nat.add_sub_cancel]; exact hptr
    obtain ⟨hts, heval⟩ := matchAddImm64_eval hadd hptrT; subst hts
    rw [denote_let_eq] at hwp'
    cases hda : denoteArgs (vsTemps' ++ vsBase) op.args with
    | none => rw [hda] at hwp'; exact False.elim (wp_hlt_false hwp')
    | some vargs =>
      rw [hda, wp_let] at hwp'
      have hst := heval hda _ hwp'; dsimp only [pushTup] at hst
      rw [denote_store_eq, denoteArg_imm, denoteArg_var0] at hst
      dsimp only [wp, Arg.val] at hst; rcases hst with ⟨hok, hrest⟩
      have hok8 := (storeOk_iff_forall_mem m' i64 _).mp hok
      rw [storeMem_i64_bytes] at hrest
      have hlenS : (⟨i64, ptrVal + BitVec.ofNat 64 (8 * k')⟩ :: vsTemps').length = k' + 1 - 1 := by
        rw [List.length_cons, hlen', Nat.add_sub_cancel, Nat.sub_add_cancel hk']
      have hsub := ih (k' + 1) rest (⟨i64, ptrVal + BitVec.ofNat 64 (8 * k')⟩ :: vsTemps') _
        (by rw [Nat.sub_add_eq, hfuel]; rfl) (Nat.le_succ_of_le hk') hkLt hlenS hm'' hrest
      rcases hsub with ⟨h2, h32, hge, hdomR, htail⟩
      have hdom1 := storeBytes_preserves_dom m' (ptrVal + BitVec.ofNat 64 (8 * k'))
        (Int.toBytes 8 fill64.toInt) (fun j hj => hok8 j (by rwa [Int.toBytes_length] at hj))
      refine ⟨h2, h32, Nat.le_of_succ_le hge, fun j hj => ?_, fun hige => ?_⟩
      · by_cases hj8 : j < 8
        · exact hok8 j hj8
        · have hr := hdomR (j - 8) (nat_sub8_lt_mul8 hj hj8)
          rw [hdom1, bv64_mul_succ_add, Nat.add_sub_of_le (Nat.le_of_not_lt hj8)] at hr; exact hr
      · obtain ⟨iv, hiv, hJ⟩ := htail hige; refine ⟨iv, hiv, ?_⟩
        have hlen8 : (Int.toBytes 8 fill64.toInt).length = 8 := Int.toBytes_length 8 _
        have hlenAll : (Int.toBytes 8 fill64.toInt).length +
            (List.replicate (2 * halfN - (k' + 1))
              (Int.toBytes 8 fill64.toInt)).flatten.length ≤ 2 ^ 64 := by
          rw [hlen8, list_length_flatten_replicate, hlen8]
          exact nat_rep_le64 (by decide) (Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left 2 h32))
        have hrep : 2 * halfN - k' = (2 * halfN - (k' + 1)) + 1 := by
          rw [Nat.sub_add_eq]; exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt hge)).symm
        rw [hrep, List.replicate_succ, List.flatten_cons,
          ← storeBytes_append m' _ _ _ hlenAll, hlen8, bv64_mul_succ]
        exact hJ

private theorem mkV4i32StoreChainGo_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vfill0 ptr0 : Nat} {vfill : Val v4i32} {ptrVal : BitVec 64} {bs16 : List UInt8}
    {ls : List ((ts : List Ty) × Cont ts)}
    (hbs16 : bs16.length = 16)
    (hvStore : ∀ m' p', storeMem m' v4i32 p' vfill = m'.storeBytes p' bs16)
    (m r : Nat) (tail : TFlat rs) (vs : List ((t : Ty) × Val t)) (mem : Mem 64)
    (hm : 1 ≤ m) (hmr : m + r ≤ 32)
    (hp : lookupV vs i64 (ptr0 + (m - 1)) = some ptrVal)
    (hv : lookupV vs v4i32 (vfill0 + (m - 1)) = some vfill)
    (hdom : ∀ j < 16 * r,
      (mem.get? ((ptrVal + BitVec.ofNat 64 (16 * m)) + BitVec.ofNat 64 j)).isSome = true)
    (htail : ∀ vsAdd : List ((t : Ty) × Val t), vsAdd.length = r →
      wp Γ Q X (denote Val Cont tail (vsAdd ++ vs) ls)
        (mem.storeBytes (ptrVal + BitVec.ofNat 64 (16 * m))
          (List.replicate r bs16).flatten)) :
    wp Γ Q X (denote Val Cont (mkV4i32StoreChainGo vfill0 ptr0 m r tail) vs ls) mem := by
  induction r generalizing m vs mem with
  | zero =>
    dsimp only [mkV4i32StoreChainGo]
    have h := htail [] rfl
    rwa [List.nil_append, List.replicate_zero, List.flatten_nil, storeBytes_nil] at h
  | succ r ih =>
    dsimp only [mkV4i32StoreChainGo]
    rw [wp_let_op2, denoteArg_var_eq hp, denoteArg_imm]
    dsimp only [OpCode.wp, lift2, vals, Arg.val, i64, pushTup]
    have hv1 : lookupV (⟨i64, ptrVal + BitVec.ofNat 64 (16 * m)⟩ :: vs) v4i32 (vfill0 + m) =
        some vfill := by rw [nat_add_pred_succ hm]; exact hv
    rw [denote_store_eq, denoteArg_var_eq hv1, denoteArg_var0]; dsimp only [wp, Arg.val]
    have hok16 : storeOk mem v4i32 (ptrVal + BitVec.ofNat 64 (16 * m)) :=
      (storeOk_iff_forall_mem mem v4i32 _).mpr fun j hj => hdom j (nat_lt_16_mul_succ hj)
    refine ⟨hok16, ?_⟩; rw [hvStore]
    have hdom1 := storeBytes_preserves_dom mem (ptrVal + BitVec.ofNat 64 (16 * m)) bs16
      (fun j hj => hdom j (nat_lt_16_mul_succ (hbs16 ▸ hj)))
    refine ih (m + 1) (⟨i64, ptrVal + BitVec.ofNat 64 (16 * m)⟩ :: vs) _
      (Nat.le_succ_of_le hm) (by rw [Nat.add_right_comm]; exact hmr)
      (by rw [Nat.add_sub_cancel, nat_add_pred_succ hm]; exact hp)
      (by rw [Nat.add_sub_cancel, nat_add_pred_succ hm]; exact hv)
      (fun j hj => by
        rw [hdom1, bv64_mul_succ_add]; exact hdom (16 + j) (nat_add16_lt_16_mul_succ hj))
      (fun vsAdd hlen => ?_)
    have hst := htail (vsAdd ++ [⟨i64, ptrVal + BitVec.ofNat 64 (16 * m)⟩])
      (by rw [List.length_append, hlen, List.length_singleton])
    rw [List.append_assoc] at hst
    have hlenAll : bs16.length + (List.replicate r bs16).flatten.length ≤ 2 ^ 64 := by
      rw [hbs16, list_length_flatten_replicate, hbs16]
      exact nat_rep_le64 (by decide) (Nat.le_trans (Nat.le_add_left _ m)
        (Nat.le_trans (Nat.le_of_succ_le hmr) (by decide)))
    rw [List.replicate_succ, List.flatten_cons, ← storeBytes_append mem _ _ _ hlenAll, hbs16,
      bv64_mul_succ] at hst
    exact hst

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
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h1)
  dsimp only [mkV4i32StoreChain]; rw [denote_store_eq, denoteArg_var_eq hv, denoteArg_var_eq hp]
  dsimp only [wp, Arg.val]
  have hok16 : storeOk mem v4i32 ptrVal :=
    (storeOk_iff_forall_mem mem v4i32 _).mpr fun j hj => hdom j (nat_lt_16_mul_succ hj)
  refine ⟨hok16, ?_⟩; rw [hvStore]
  have hdom1 := storeBytes_preserves_dom mem ptrVal bs16
    (fun j hj => hdom j (nat_lt_16_mul_succ (hbs16 ▸ hj)))
  refine mkV4i32StoreChainGo_wp hbs16 hvStore 1 r tail vs _ (Nat.le_refl 1)
    (by rw [Nat.add_comm]; exact h32)
    (by rw [Nat.sub_self, Nat.add_zero]; exact hp)
    (by rw [Nat.sub_self, Nat.add_zero]; exact hv)
    (fun j hj => by
      rw [hdom1, Nat.mul_one, bv64_add_ofNat_add]
      exact hdom (16 + j) (nat_add16_lt_16_mul_succ hj))
    (fun vsAdd hlen => ?_)
  have hst := htail vsAdd hlen
  have hlenAll : bs16.length + (List.replicate r bs16).flatten.length ≤ 2 ^ 64 := by
    rw [hbs16, list_length_flatten_replicate, hbs16]
    exact nat_rep_le64 (by decide) (Nat.le_trans (Nat.le_of_succ_le h32) (by decide))
  rw [List.replicate_succ, List.flatten_cons, ← storeBytes_append mem _ _ _ hlenAll, hbs16] at hst
  exact hst

private theorem extractFillVec16Stores_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {w ptrIdx halfN iIdx : Nat} {fill64 : BitVec 64} {step : BitVec w} {rest : TFlat rs}
    {vsLocal vsOuter : List ((t : Ty) × Val t)} {J0 : Cont [.bits w]}
    {ls : List ((ts : List Ty) × Cont ts)} {m : Mem 64}
    (hptrLt : ptrIdx < vsLocal.length) (hiLo : 2 * halfN - 1 ≤ iIdx)
    (hiHi : iIdx < 2 * halfN - 1 + vsLocal.length)
    (hmc : matchContigI64Stores w fill64 ptrIdx 1 rest = some (halfN, iIdx, step))
    (hwp : wp Γ Q X (denote Val Cont (.store (t := i64) (.imm fill64) (.var ptrIdx) rest)
      (vsLocal ++ vsOuter) (⟨[.bits w], J0⟩ :: ls)) m) :
    2 ≤ halfN ∧ halfN ≤ 32 ∧
    ∃ (ptrVal : BitVec 64) (iv : BitVec w),
      lookupV (vsLocal ++ vsOuter) i64 ptrIdx = some ptrVal ∧
      lookupV vsLocal i64 ptrIdx = some ptrVal ∧
      lookupV vsLocal (.bits w) (iIdx - (2 * halfN - 1)) = some iv ∧
      storeOk m i64 ptrVal ∧
      (∀ j < 16 * halfN, (m.get? (ptrVal + BitVec.ofNat 64 j)).isSome = true) ∧
      J0 (iv + step, ())
        (m.storeBytes ptrVal
          (List.replicate halfN
            (Int.toBytes 8 fill64.toInt ++ Int.toBytes 8 fill64.toInt)).flatten) := by
  rw [denote_store_eq, denoteArg_imm] at hwp
  dsimp only [denoteArg] at hwp
  cases hpl : lookupV (vsLocal ++ vsOuter) i64 ptrIdx with
  | none => rw [hpl] at hwp; exact False.elim (wp_hlt_false hwp)
  | some ptrVal =>
    rw [hpl] at hwp; dsimp only [wp, Arg.val] at hwp; rcases hwp with ⟨hok0, hrest⟩
    have hptrLoc : lookupV vsLocal i64 ptrIdx = some ptrVal := by
      rwa [lookupV_append_left vsLocal vsOuter i64 ptrIdx hptrLt] at hpl
    rw [storeMem_i64_bytes m ptrVal fill64] at hrest
    have hok8 := (storeOk_iff_forall_mem m i64 ptrVal).mp hok0
    have hdom1 := storeBytes_preserves_dom m ptrVal (Int.toBytes 8 fill64.toInt)
      (fun j hj => hok8 j (by rwa [Int.toBytes_length] at hj))
    obtain ⟨h2, h32, _, hdomR, htail⟩ :=
      matchContigI64Stores_wp_extract hpl 63 1 rest [] _ rfl (Nat.le_refl 1) (by decide) rfl hmc
        hrest
    obtain ⟨iv, hiv, hJ⟩ := htail hiLo
    have hivLoc : lookupV vsLocal (.bits w) (iIdx - (2 * halfN - 1)) = some iv := by
      rwa [lookupV_append_left vsLocal vsOuter (.bits w) _ (nat_sub_lt_of_ge hiHi hiLo)] at hiv
    have hlen8 : (Int.toBytes 8 fill64.toInt).length = 8 := Int.toBytes_length 8 _
    have hbsAll : (m.storeBytes ptrVal (Int.toBytes 8 fill64.toInt)).storeBytes
        (ptrVal + BitVec.ofNat 64 (8 * 1))
        (List.replicate (2 * halfN - 1) (Int.toBytes 8 fill64.toInt)).flatten =
        m.storeBytes ptrVal
          (List.replicate halfN
            (Int.toBytes 8 fill64.toInt ++ Int.toBytes 8 fill64.toInt)).flatten := by
      have hlenAll : (Int.toBytes 8 fill64.toInt).length +
          (List.replicate (2 * halfN - 1) (Int.toBytes 8 fill64.toInt)).flatten.length ≤
            2 ^ 64 := by
        rw [hlen8, list_length_flatten_replicate, hlen8]
        exact nat_rep_le64 (by decide) (Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left 2 h32))
      have h2ge1 : 2 * halfN = (2 * halfN - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2 * 2) (Nat.mul_le_mul_left 2 h2))).symm
      rw [← flatten_replicate_twice, h2ge1, List.replicate_succ, List.flatten_cons,
        ← storeBytes_append m _ _ _ hlenAll, hlen8]; rfl
    rw [hbsAll] at hJ
    refine ⟨h2, h32, ptrVal, iv, rfl, hptrLoc, hivLoc, hok0, fun j hj => ?_, hJ⟩
    by_cases hj8 : j < 8
    · exact hok8 j hj8
    · have hj16 : j < 8 * (2 * halfN - 0) := by
        rw [Nat.sub_zero, ← Nat.mul_assoc]; exact hj
      have hr := hdomR (j - 8) (nat_sub8_lt_mul8 hj16 hj8)
      rw [hdom1, bv64_add_ofNat_add, Nat.mul_one, Nat.add_sub_of_le (Nat.le_of_not_lt hj8)] at hr
      exact hr

private theorem runBuildFillVec16Prefix_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {w hdrDepth preDepth ptrIdx halfN iIdx : Nat} {fill64 : BitVec 64} {step iv : BitVec w}
    {ptrVal : BitVec 64} {vfill : Val v4i32} {t0 : Ty} {v : Arg K t0} {a : Arg K i64}
    {rest : TFlat rs} {vsLocal vsExtra vsOuter : List ((t : Ty) × Val t)}
    {JVec : Cont [.bits w]} {ls : List ((ts : List Ty) × Cont ts)} {m2 : Mem 64}
    (h2 : 2 ≤ halfN) (h32 : halfN ≤ 32)
    (hptrLt : ptrIdx < vsLocal.length) (hiLo : 2 * halfN - 1 ≤ iIdx)
    (hiHi : iIdx < 2 * halfN - 1 + vsLocal.length)
    (hv0 : lookupV vsExtra v4i32 0 = some vfill)
    (hvStore : ∀ m' p', storeMem m' v4i32 p' vfill =
      m'.storeBytes p' (Int.toBytes 8 fill64.toInt ++ Int.toBytes 8 fill64.toInt))
    (hptrLoc : lookupV vsLocal i64 ptrIdx = some ptrVal)
    (hivLoc : lookupV vsLocal (.bits w) (iIdx - (2 * halfN - 1)) = some iv)
    (hdom : ∀ j < 16 * halfN, (m2.get? (ptrVal + BitVec.ofNat 64 j)).isSome = true)
    (hJ : JVec (iv + step, ()) (m2.storeBytes ptrVal
      (List.replicate halfN (Int.toBytes 8 fill64.toInt ++ Int.toBytes 8 fill64.toInt)).flatten)) :
    wp Γ Q X (denote Val Cont
      (buildFillVec16Prefix { w, hdrDepth, preDepth, ptrIdx, fill64, halfN, iIdx, step }
        vsExtra.length vsLocal.length (.store v a rest))
      (vsLocal ++ (vsExtra ++ vsOuter)) (⟨[.bits w], JVec⟩ :: ls)) m2 := by
  dsimp only [buildFillVec16Prefix]
  have hlen8 : (Int.toBytes 8 fill64.toInt).length = 8 := Int.toBytes_length 8 _
  have hlen16 : (Int.toBytes 8 fill64.toInt ++ Int.toBytes 8 fill64.toInt).length = 16 := by
    rw [List.length_append, hlen8]
  refine mkV4i32StoreChain_wp (Nat.le_of_succ_le h2) h32 hlen16 hvStore
    (by rw [lookupV_append_left vsLocal _ i64 ptrIdx hptrLt]; exact hptrLoc)
    (by rw [lookupV_append_drop_ge vsLocal _ v4i32 vsLocal.length (Nat.le_refl _),
          Nat.sub_self, lookupV_append_left vsExtra vsOuter v4i32 0
            (by cases vsExtra with
                | nil => dsimp only [lookupV, listGet?] at hv0; cases hv0
                | cons _ _ => exact Nat.succ_pos _)]
        exact hv0)
    hdom fun vsAdd hAdd => ?_
  have hivAdd : lookupV (vsAdd ++ (vsLocal ++ (vsExtra ++ vsOuter))) (.bits w)
      (iIdx - halfN) = some iv := by
    have ⟨hge, heq⟩ := nat_sub_half_sub hiLo h2
    rw [lookupV_append_drop_ge vsAdd _ (.bits w) _ (hAdd ▸ hge), hAdd, heq,
      lookupV_append_left vsLocal _ (.bits w) _ (nat_sub_lt_of_ge hiHi hiLo)]
    exact hivLoc
  rw [wp_let_op2, denoteArg_var_eq hivAdd, denoteArg_imm]
  dsimp only [OpCode.wp, lift2, vals, Arg.val, pushTup]
  rw [denote_jump_eq, lookupL_0, denoteArgs_singleton_eq, denoteArg_var0]
  exact hJ

/-- Minimal-context `TFlat.rec` induction for `matchFillVec16Prefix`. -/
private theorem tflat_fillPrefix_ind {rs : List Ty} {w : Nat} {sp : FillVec16Spec}
    {P : TFlat rs → Nat → Nat → Prop}
    (hlet : ∀ {ts : List Ty} (op : Op K ts) (k : TFlat rs) (hdrDepth preDepth : Nat),
      (∀ h p, matchFillVec16Prefix w h p k = some sp → P k h p) →
      matchFillVec16Prefix w hdrDepth preDepth (.let_ op k) = some sp →
      P (.let_ op k) hdrDepth preDepth)
    (hstore : ∀ {t : Ty} (v : Arg K t) (a : Arg K i64) (rest : TFlat rs) (hdrDepth preDepth : Nat),
      matchFillVec16Prefix w hdrDepth preDepth (.store v a rest) = some sp →
      P (.store v a rest) hdrDepth preDepth) :
    ∀ (tf : TFlat rs) hdrDepth preDepth, matchFillVec16Prefix w hdrDepth preDepth tf = some sp →
      P tf hdrDepth preDepth := fun tf =>
  TFlat.rec (motive_1 := fun t => ∀ h p, matchFillVec16Prefix w h p t = some sp → P t h p)
    (motive_2 := fun _ _ => True)
    (fun op k ih h p hm => hlet op k h p ih hm)
    (fun _ _ _ _ _ hm => nomatch hm) (fun _ _ _ _ _ hm => nomatch hm)
    (fun _ _ _ _ _ _ hm => nomatch hm) (fun v a rest _ h p hm => hstore v a rest h p hm)
    (fun _ _ _ _ _ _ _ _ _ hm => nomatch hm) (fun _ _ _ _ _ _ _ _ _ hm => nomatch hm)
    (fun _ _ _ _ _ _ _ _ hm => nomatch hm) (fun _ _ _ _ _ _ _ _ _ hm => nomatch hm)
    (fun _ _ _ _ _ _ _ hm => nomatch hm) (fun _ _ _ _ hm => nomatch hm)
    (fun _ _ _ hm => nomatch hm) (fun _ _ _ _ _ hm => nomatch hm)
    (fun _ _ hm => nomatch hm) (fun _ _ _ _ _ _ hm => nomatch hm)
    trivial (fun _ _ _ _ => trivial) tf

/-- Minimal-context `TFlat.rec` induction for `matchFillVec16Header`. -/
private theorem tflat_fillHeader_ind {rs : List Ty} {w : Nat} {sp : FillVec16Spec}
    {P : TFlat rs → Nat → Prop}
    (hlet : ∀ {ts : List Ty} (op : Op K ts) (k : TFlat rs) (hdrDepth : Nat),
      (∀ h, matchFillVec16Header w h k = some sp → P k h) →
      matchFillVec16Header w hdrDepth (.let_ op k) = some sp → P (.let_ op k) hdrDepth)
    (hjnz : ∀ (c : Arg K .bool) (t e : TFlat rs) (hdrDepth : Nat),
      matchFillVec16Header w hdrDepth (.jnz c t e) = some sp → P (.jnz c t e) hdrDepth) :
    ∀ (tf : TFlat rs) hdrDepth, matchFillVec16Header w hdrDepth tf = some sp → P tf hdrDepth :=
  fun tf =>
  TFlat.rec (motive_1 := fun t => ∀ h, matchFillVec16Header w h t = some sp → P t h)
    (motive_2 := fun _ _ => True)
    (fun op k ih h hm => hlet op k h ih hm)
    (fun _ _ _ _ hm => nomatch hm) (fun _ _ _ _ hm => nomatch hm)
    (fun _ _ _ _ _ hm => nomatch hm) (fun _ _ _ _ _ hm => nomatch hm)
    (fun _ _ _ _ _ _ _ _ hm => nomatch hm) (fun _ _ _ _ _ _ _ _ hm => nomatch hm)
    (fun _ _ _ _ _ _ _ hm => nomatch hm) (fun _ _ _ _ _ _ _ _ hm => nomatch hm)
    (fun c t e _ _ h hm => hjnz c t e h hm) (fun _ _ _ hm => nomatch hm)
    (fun _ _ hm => nomatch hm) (fun _ _ _ _ hm => nomatch hm)
    (fun _ hm => nomatch hm) (fun _ _ _ _ _ hm => nomatch hm)
    trivial (fun _ _ _ _ => trivial) tf

private theorem wp_let_shift_step {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {op : Op K ts} {k k' : TFlat rs}
    {vsLocal vsExtra vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {m : Mem 64}
    (hwp : wp Γ Q X (denote Val Cont (.let_ op k) (vsLocal ++ vsOuter) ls) m)
    (hstep : ∀ xs : Tup Val ts,
      wp Γ Q X (denote Val Cont k (pushTup xs vsLocal ++ vsOuter) ls) m →
      wp Γ Q X (denote Val Cont k' (pushTup xs vsLocal ++ (vsExtra ++ vsOuter)) ls) m) :
    wp Γ Q X (denote Val Cont
      (.let_ ⟨op.code, shiftTupAbove vsLocal.length vsExtra.length op.args⟩ k')
      (vsLocal ++ (vsExtra ++ vsOuter)) ls) m := by
  rw [denote_let_eq] at hwp ⊢
  cases hda : denoteArgs (vsLocal ++ vsOuter) op.args with
  | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
  | some vargs =>
    rw [hda] at hwp; rw [denoteArgs_shiftTupAbove vsLocal vsExtra vsOuter op.args, hda]
    refine OpCode.wp_mono _ _ (fun xs hx => ?_) hwp
    dsimp only at hx ⊢
    rw [pushTup_append_assoc] at hx ⊢
    exact hstep xs hx

private theorem buildFillVec16Prefix_wp_sim {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {w : Nat} {sp : FillVec16Spec} {vfill : Val v4i32}
    {vsExtra vsOuter : List ((t : Ty) × Val t)} {JVec : Cont [.bits w]}
    {ls : List ((ts : List Ty) × Cont ts)}
    (hv0 : lookupV vsExtra v4i32 0 = some vfill)
    (hvStore : ∀ m' p', storeMem m' v4i32 p' vfill =
      m'.storeBytes p' (Int.toBytes 8 sp.fill64.toInt ++ Int.toBytes 8 sp.fill64.toInt)) :
    ∀ (t : TFlat rs) hdrDepth preDepth, matchFillVec16Prefix w hdrDepth preDepth t = some sp →
      ∀ (vsLocal : List ((t : Ty) × Val t)) (m : Mem 64),
        vsLocal.length = 1 + hdrDepth + preDepth →
        wp Γ Q X (denote Val Cont t (vsLocal ++ vsOuter) (⟨[.bits w], JVec⟩ :: ls)) m →
        wp Γ Q X (denote Val Cont (buildFillVec16Prefix sp vsExtra.length vsLocal.length t)
          (vsLocal ++ (vsExtra ++ vsOuter)) (⟨[.bits w], JVec⟩ :: ls)) m := by
  refine tflat_fillPrefix_ind ?_ ?_
  · intro ts op k hd pd ih hm' vsL m' hlen' hwp'
    dsimp only [matchFillVec16Prefix] at hm'
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm'; dsimp only [buildFillVec16Prefix]
      refine wp_let_shift_step hwp' fun xs hx => ?_
      have hlen2 : (pushTup xs vsL).length = 1 + hd + (pd + ts.length) := by
        rw [pushTup_length]; exact nat_len_push_pre hlen'
      rw [show vsL.length + ts.length = (pushTup xs vsL).length by
        rw [pushTup_length, Nat.add_comm]]
      exact ih hd (pd + ts.length) hm' (pushTup xs vsL) m' hlen2 hx
    · rw [ite_eq_right hpure] at hm'; cases hm'
  · intro t0 v a rest hd pd hm' vsL m' hlen' hwp'
    obtain ⟨rfl, fill64, ptrIdx, halfN, iIdx, step, rfl, rfl, hptrLt, hmc, hiLo, hiHi, rfl⟩ :=
      matchFillVec16Prefix_store_inv hm'
    have hptrL : ptrIdx < vsL.length := hlen'.symm ▸ hptrLt
    have hiHiL : iIdx < 2 * halfN - 1 + vsL.length := nat_idx_hi_local hlen' hiHi
    obtain ⟨h2, h32, ptrVal, iv, _, hptrLoc, hivLoc, _, hdomAll, hJ⟩ :=
      extractFillVec16Stores_wp hptrL hiLo hiHiL hmc hwp'
    exact runBuildFillVec16Prefix_wp h2 h32 hptrL hiLo hiHiL hv0 hvStore hptrLoc hivLoc hdomAll hJ

private theorem buildFillVec16Body_wp_sim {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {w : Nat} {sp : FillVec16Spec} {vfill : Val v4i32}
    {vsExtra vsOuter : List ((t : Ty) × Val t)} {JVec : Cont [.bits w]}
    {ls : List ((ts : List Ty) × Cont ts)}
    (hv0 : lookupV vsExtra v4i32 0 = some vfill)
    (hvStore : ∀ m' p', storeMem m' v4i32 p' vfill =
      m'.storeBytes p' (Int.toBytes 8 sp.fill64.toInt ++ Int.toBytes 8 sp.fill64.toInt)) :
    ∀ (body : TFlat rs) hdrDepth, matchFillVec16Header w hdrDepth body = some sp →
      ∀ (vsLocal : List ((t : Ty) × Val t)) (m : Mem 64),
        vsLocal.length = 1 + hdrDepth →
        wp Γ Q X (denote Val Cont body (vsLocal ++ vsOuter) (⟨[.bits w], JVec⟩ :: ls)) m →
        wp Γ Q X (denote Val Cont (buildFillVec16Body sp vsExtra.length vsLocal.length body)
          (vsLocal ++ (vsExtra ++ vsOuter)) (⟨[.bits w], JVec⟩ :: ls)) m := by
  refine tflat_fillHeader_ind ?_ ?_
  · intro ts op k hd ih hm' vsL m' hlen' hwp'
    dsimp only [matchFillVec16Header] at hm'
    by_cases hpure : isTotalPureOp op.code = true
    · rw [ite_eq_left hpure] at hm'; dsimp only [buildFillVec16Body]
      refine wp_let_shift_step hwp' fun xs hx => ?_
      have hlen2 : (pushTup xs vsL).length = 1 + (hd + ts.length) := by
        rw [pushTup_length]; exact nat_len_push_hdr hlen'
      rw [show vsL.length + ts.length = (pushTup xs vsL).length by
        rw [pushTup_length, Nat.add_comm]]
      exact ih (hd + ts.length) hm' (pushTup xs vsL) m' hlen2 hx
    · rw [ite_eq_right hpure] at hm'; cases hm'
  · intro c t e hd hm' vsL m' hlen' hwp'
    dsimp only [matchFillVec16Header] at hm'
    by_cases hcond : (zpJumps 0 e == 0 && noCallsBool e) = true
    · rw [ite_eq_left hcond] at hm'
      rw [denote_jnz_eq] at hwp'; dsimp only [buildFillVec16Body]; rw [denote_jnz_eq]
      cases hc : denoteArg (vsL ++ vsOuter) c with
      | none => rw [hc] at hwp'; exact False.elim (wp_hlt_false hwp')
      | some vc =>
        rw [hc] at hwp'; rw [denoteArg_shiftArgAbove vsL vsExtra vsOuter c, hc]
        dsimp only [wp] at hwp' ⊢
        refine ⟨fun ht =>
            buildFillVec16Prefix_wp_sim hv0 hvStore t hd 0 hm' vsL m' hlen' (hwp'.1 ht),
          fun he => ?_⟩
        rw [denote_shiftTFlat Val Cont e vsL vsExtra vsOuter]; exact hwp'.2 he
    · rw [ite_eq_right hcond] at hm'; cases hm'

private theorem wp_let_pure_entry_step {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {op : Op K ts} {k k' : TFlat rs}
    {vsLocal vsOuter : List ((t : Ty) × Val t)} {ls1 ls2 : List ((ts : List Ty) × Cont ts)}
    {m : Mem 64} (hPure : isTotalPureOp op.code = true)
    (hwp : wp Γ Q X (denote Val Cont (.let_ op k) (vsLocal ++ vsOuter) ls1) m)
    (hstep : ∀ (vargs : Tup (Arg Val) op.sig) (res : Tup Val ts),
      denoteArgs (vsLocal ++ vsOuter) op.args = some vargs →
      (∀ P, op.code.wp (vals vargs) P ↔ P res) →
      wp Γ Q X (denote Val Cont k (pushTup res vsLocal ++ vsOuter) ls1) m →
      wp Γ Q X (denote Val Cont k' (pushTup res vsLocal ++ vsOuter) ls2) m) :
    wp Γ Q X (denote Val Cont (.let_ op k') (vsLocal ++ vsOuter) ls2) m := by
  rw [denote_let_eq] at hwp ⊢
  cases hda : denoteArgs (vsLocal ++ vsOuter) op.args with
  | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
  | some vargs =>
    rw [hda] at hwp; rw [wp_let] at hwp ⊢
    obtain ⟨res, hDet⟩ := opCode_wp_totalPure_det op.code hPure (vals vargs) _ hwp
    refine (hDet _).1 ?_
    have hkWp := (hDet _).2 hwp
    rw [pushTup_append_assoc] at hkWp ⊢
    exact hstep vargs res hda (fun P => ⟨(hDet P).2, (hDet P).1⟩) hkWp

private def FillVecLift {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {w : Nat}
    (sp : FillVec16Spec) (body : TFlat rs) (vsOuter : List ((t : Ty) × Val t))
    (ls : List ((ts : List Ty) × Cont ts)) (initVal : BitVec w)
    (build : FillVec16Spec → Nat → {rs : List Ty} → Nat → TFlat rs → TFlat rs)
    (cur : TFlat rs) (vsLocal : List ((t : Ty) × Val t)) : Prop :=
  ∀ (vsExtra : List ((t : Ty) × Val t)) (vfill : Val v4i32) (JVec : Cont [.bits w]) (m2 : Mem 64),
    vsExtra.length = 1 + sp.hdrDepth + sp.preDepth + 2 →
    lookupV vsExtra v4i32 0 = some vfill →
    (∀ m' p', storeMem m' v4i32 p' vfill =
      m'.storeBytes p' (Int.toBytes 8 sp.fill64.toInt ++ Int.toBytes 8 sp.fill64.toInt)) →
    wp Γ Q X (denote Val Cont (build sp vsExtra.length vsLocal.length cur)
      (vsLocal ++ (vsExtra ++ vsOuter)) (⟨[.bits w], JVec⟩ :: ls)) m2 →
    wp Γ Q X (denote Val Cont (buildFillVec16Body sp vsExtra.length 1 body)
      (⟨.bits w, initVal⟩ :: (vsExtra ++ vsOuter)) (⟨[.bits w], JVec⟩ :: ls)) m2

/-- Shared single-block `.group` + `.jump 0 (arg, ())` LFP bridge. -/
private theorem wp_group_single_lfp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {w : Nat}
    (body : TFlat rs) (arg : Arg K (.bits w))
    (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64) :
    ∃ J : Cont [.bits w],
      (wp Γ Q X (denote Val Cont
        (.group (sig := [[.bits w]]) (.cons body .nil) (.jump (ts := [.bits w]) 0 (arg, ())))
        vs ls) m ↔
        match denoteArg vs arg with | some a => J (a.val, ()) m | none => False) ∧
      (∀ xs m', wp Γ Q X (denote Val Cont body (pushTup xs vs) (⟨[.bits w], J⟩ :: ls)) m' →
        J xs m') ∧
      (∀ xs m', J xs m' →
        wp Γ Q X (denote Val Cont body (pushTup xs vs) (⟨[.bits w], J⟩ :: ls)) m') ∧
      (∀ (J' : Cont [.bits w]),
        (∀ xs m', wp Γ Q X (denote Val Cont body (pushTup xs vs) (⟨[.bits w], J'⟩ :: ls)) m' →
          J' xs m') → ∀ xs m', J xs m' → J' xs m') := by
  have hG := ctx_diagV_of_vs (vs := vs); have hD := ctx_monoD_of_ls (ls := ls)
  have hRelV := ctxRel_refl_vs (vs := vs); have hRelL := ctxRel_refl_ls (ls := ls)
  let Bs : Tup Cont [[.bits w]] → Blocks Val Cont rs [[.bits w]] :=
    fun Js => denoteB Val Cont (.cons (ts := [.bits w]) body .nil) vs (pushTup Js ls)
  have hWfB (Js₁ Js₂ : Tup Cont [[.bits w]]) :=
    denoteB_wf (.cons (ts := [.bits w]) body .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  let J : Cont [.bits w] := (lfp Γ Q X Bs).fst
  have hPush : pushTup (lfp Γ Q X Bs) ls = ⟨[.bits w], J⟩ :: ls := by
    cases hEq : lfp Γ Q X Bs with | mk j u => cases u; dsimp only [J]; rw [hEq]; rfl
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · rw [denote_group_eq, wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
      denote_wf (.jump (ts := [.bits w]) 0 (arg, ())) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)),
      hPush, denote_jump_eq, lookupL_0, denoteArgs_singleton_eq]
    cases denoteArg vs arg with
    | none => exact ⟨wp_hlt_false, False.elim⟩
    | some a => cases a <;> exact Iff.rfl
  · intro xs m' hw
    have h := (closed_iff Γ Q X (Bs (lfp Γ Q X Bs)) (lfp Γ Q X Bs)).mp
      (lfp_closed hG hD hWfB) .here xs m'
    dsimp only [Bs] at h; rw [hPush, denoteB_cons_eq] at h; exact h hw
  · intro xs m' hJ
    have hu := lfp_unroll_single hG hD hWfB xs m' hJ
    rw [hPush, denoteB_cons_eq] at hu; exact hu
  · intro J' hCl
    have hClosed : Closed Γ Q X (Bs (J', ())) (J', ()) := by
      rw [closed_iff]; intro _ i xs m' hb
      cases i with
      | here => dsimp only [Bs] at hb; rw [denoteB_cons_eq] at hb; exact hCl xs m' hb
      | there i' => nomatch i'
    exact fun xs m' hj => lfp_le hClosed .here xs m' hj

private theorem buildFillVec16EntryPrefix_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {w : Nat} {sp : FillVec16Spec} {initArg : Arg K (.bits sp.w)}
    {body : TFlat rs} {vsOuter : List ((t : Ty) × Val t)}
    {JOrig : Cont [.bits w]} {ls : List ((ts : List Ty) × Cont ts)}
    {initVal : BitVec w} (hspW : sp.w = w)
    (hInit : denoteArg vsOuter initArg = some (.var (hspW ▸ initVal)) ∨
             denoteArg vsOuter initArg = some (.imm (hspW ▸ initVal)))
    (hmHdr : matchFillVec16Header w 0 body = some sp)
    (hOrigLe : ∀ (JVec : Cont [.bits w]),
      (∀ xs m', wp Γ Q X (denote Val Cont body (pushTup xs vsOuter)
        (⟨[.bits w], JVec⟩ :: ls)) m' → JVec xs m') → ∀ xs m', JOrig xs m' → JVec xs m') :
    ∀ (t : TFlat rs) hdrDepth preDepth, matchFillVec16Prefix w hdrDepth preDepth t = some sp →
      ∀ (vsLocal : List ((t : Ty) × Val t)) (m : Mem 64),
        vsLocal.length = 1 + hdrDepth + preDepth →
        FillVecLift (Γ := Γ) (Q := Q) (X := X) sp body vsOuter ls initVal
          buildFillVec16Prefix t vsLocal →
        wp Γ Q X (denote Val Cont t (vsLocal ++ vsOuter) (⟨[.bits w], JOrig⟩ :: ls)) m →
        wp Γ Q X (denote Val Cont
          (buildFillVec16EntryPrefix sp initArg
            (buildFillVec16Body sp (1 + sp.hdrDepth + sp.preDepth + 2) 1 body)
            (1 + sp.hdrDepth + sp.preDepth + 2) t)
          (vsLocal ++ vsOuter) ls) m := by
  refine tflat_fillPrefix_ind ?_ ?_
  · intro ts op k hd pd ih hm' vsL m' hlen' hLift' hwp'
    dsimp only [matchFillVec16Prefix] at hm'
    by_cases hPure : isTotalPureOp op.code = true
    · rw [ite_eq_left hPure] at hm'; dsimp only [buildFillVec16EntryPrefix]
      refine wp_let_pure_entry_step hPure hwp' fun vargs res hda hDet hkWp => ?_
      have hlen2 : (pushTup res vsL).length = 1 + hd + (pd + ts.length) := by
        rw [pushTup_length]; exact nat_len_push_pre hlen'
      refine ih hd (pd + ts.length) hm' (pushTup res vsL) m' hlen2
        (fun vsExtra vfill JVec m2 hEL hv0 hvSt hkVec => ?_) hkWp
      apply hLift' vsExtra vfill JVec m2 hEL hv0 hvSt
      dsimp only [buildFillVec16Prefix]; rw [denote_let_eq]
      rw [denoteArgs_shiftTupAbove vsL vsExtra vsOuter op.args, hda, wp_let]
      refine (hDet _).mpr ?_; rw [pushTup_append_assoc]
      rwa [show vsL.length + ts.length = (pushTup res vsL).length by
        rw [pushTup_length, Nat.add_comm]]
    · rw [ite_eq_right hPure] at hm'; cases hm'
  · intro t0 v a rest hd pd hm' vsL m' hlen' hLift' hwp'
    obtain ⟨rfl, fill64, ptrIdx, halfN, iIdx, step, rfl, rfl, hptrLt, hmc, hiLo, hiHi, hspEq⟩ :=
      matchFillVec16Prefix_store_inv hm'
    cases sp; cases hspEq; cases hspW
    have hptrL : ptrIdx < vsL.length := hlen'.symm ▸ hptrLt
    have hiHiL : iIdx < 2 * halfN - 1 + vsL.length := nat_idx_hi_local hlen' hiHi
    obtain ⟨h2, h32, ptrVal, iv, hpl, hptrLoc, hivLoc, hok0, hdomAll, hJOrig⟩ :=
      extractFillVec16Stores_wp hptrL hiLo hiHiL hmc hwp'
    have hlen8 : (Int.toBytes 8 fill64.toInt).length = 8 := Int.toBytes_length 8 _
    let bs8 := Int.toBytes 8 fill64.toInt; let bs16 := bs8 ++ bs8
    have hbs16Len : bs16.length = 16 := by dsimp only [bs16, bs8]; rw [List.length_append, hlen8]
    have h16le : 16 ≤ 16 * halfN := Nat.le_mul_of_pos_right 16 (Nat.lt_of_lt_of_le (by decide) h2)
    have hdom1 := storeBytes_preserves_dom m' ptrVal bs8
      (fun j hj => hdomAll j (Nat.lt_of_lt_of_le (Nat.lt_trans (hlen8 ▸ hj) (by decide)) h16le))
    dsimp only [buildFillVec16EntryPrefix]
    rw [denote_store_eq, denoteArg_imm, denoteArg_var_eq hpl]
    dsimp only [wp, Arg.val]; refine ⟨hok0, ?_⟩; rw [storeMem_i64_bytes m' ptrVal fill64]
    refine emitAddStoreImm_wp (denoteArg_var_eq hpl)
      (storeOk_of_dom_shift (ty := i64) hdomAll hdom1 h16le) ?_
    rw [storeMem_i64_bytes, storeBytes_step_append hlen8 (by rw [hlen8]; decide)]
    have hpl1 : lookupV (⟨i64, ptrVal + 8#64⟩ :: (vsL ++ vsOuter)) i64 (ptrIdx + 1) =
        some ptrVal := hpl
    rw [denote_load_eq, denoteArg_var_eq hpl1]; dsimp only [wp, Arg.val]
    have hlb16 : (m'.storeBytes ptrVal bs16).loadBytes ptrVal 16 = some bs16 := by
      rw [← hbs16Len]; exact loadBytes_storeBytes_self m' ptrVal bs16 (by rw [hbs16Len]; decide)
    obtain ⟨vfill, hlv, hvStore⟩ := loadVal_nonBool_eq (ty := v4i32) (by decide) rfl hlb16
    refine ⟨vfill, hlv, ?_⟩
    let vsExtra : List ((t : Ty) × Val t) := ⟨v4i32, vfill⟩ :: ⟨i64, ptrVal + 8#64⟩ :: vsL
    have hEL : vsExtra.length = 1 + hd + pd + 2 := by
      dsimp only [vsExtra]; rw [List.length_cons, List.length_cons, hlen']
    let sp0 : FillVec16Spec := ⟨w, hd, pd, ptrIdx, fill64, halfN, iIdx, step⟩
    let vecBody := buildFillVec16Body sp0 (1 + hd + pd + 2) 1 body
    let vsGrp := vsExtra ++ vsOuter
    obtain ⟨JVec, hGrpIff, hClV, _, _⟩ := wp_group_single_lfp (Γ := Γ) (Q := Q) (X := X) vecBody
      (tArgShift (1 + hd + pd + 2) initArg) vsGrp ls (m'.storeBytes ptrVal bs16)
    change wp Γ Q X (denote Val Cont
      (.group (sig := [[.bits w]]) (.cons vecBody .nil)
        (.jump (ts := [.bits w]) 0 (tArgShift (1 + hd + pd + 2) initArg, ())))
      vsGrp ls) (m'.storeBytes ptrVal bs16)
    rw [hGrpIff]
    have hGoal : JVec (initVal, ()) (m'.storeBytes ptrVal bs16) := by
      have hOrigLeVec : ∀ xs m2, JOrig xs m2 → JVec xs m2 :=
        hOrigLe JVec fun xs m2 hbw => by
          rcases xs with ⟨x0, ⟨⟩⟩; apply hClV (x0, ()) m2
          have hSim := buildFillVec16Body_wp_sim (sp := sp0) (vsExtra := vsExtra)
            (vsOuter := vsOuter) (JVec := JVec) (ls := ls) rfl hvStore body 0 hmHdr
            [⟨.bits w, x0⟩] m2 rfl hbw
          rwa [hEL] at hSim
      apply hClV (initVal, ()) (m'.storeBytes ptrVal bs16)
      have hL := hLift' vsExtra vfill JVec (m'.storeBytes ptrVal bs16) hEL rfl hvStore
      rw [hEL] at hL; apply hL; rw [← hEL]
      have hdom2 := storeBytes_preserves_dom m' ptrVal bs16
        (fun j hj => hdomAll j (Nat.lt_of_lt_of_le (hbs16Len ▸ hj) h16le))
      have hIdemp : (m'.storeBytes ptrVal bs16).storeBytes ptrVal
          (List.replicate halfN bs16).flatten =
          m'.storeBytes ptrVal (List.replicate halfN bs16).flatten := by
        obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.le_of_succ_le h2))
        rw [hr', List.replicate_succ, List.flatten_cons]
        have hlenAll : bs16.length + (List.replicate r' bs16).flatten.length ≤ 2 ^ 64 := by
          rw [hbs16Len, list_length_flatten_replicate, hbs16Len]
          exact nat_rep_le64 (by decide) (Nat.le_trans (Nat.le_of_succ_le (hr' ▸ h32)) (by decide))
        exact storeBytes_idemp_prefix m' ptrVal bs16 (List.replicate r' bs16).flatten hlenAll
      exact runBuildFillVec16Prefix_wp (vsExtra := vsExtra) h2 h32 hptrL hiLo hiHiL rfl hvStore
        hptrLoc hivLoc (fun j hj => by rw [hdom2]; exact hdomAll j hj)
        (by rw [hIdemp]; exact hOrigLeVec _ _ hJOrig)
    rcases hInit with hS | hS <;>
      rw [denoteArg_tArgShift_len initArg (1 + hd + pd + 2) hEL hS] <;> exact hGoal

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
        (⟨[.bits w], JVec⟩ :: ls)) m' → JVec xs m') → ∀ xs m', JOrig xs m' → JVec xs m') :
    ∀ (cur : TFlat rs) hdrDepth, matchFillVec16Header w hdrDepth cur = some sp →
      ∀ (vsLocal : List ((t : Ty) × Val t)) (m : Mem 64),
        vsLocal.length = 1 + hdrDepth →
        FillVecLift (Γ := Γ) (Q := Q) (X := X) sp body vsOuter ls initVal
          buildFillVec16Body cur vsLocal →
        wp Γ Q X (denote Val Cont cur (vsLocal ++ vsOuter) (⟨[.bits w], JOrig⟩ :: ls)) m →
        wp Γ Q X (denote Val Cont
          (buildFillVec16Entry sp initArg
            (buildFillVec16Body sp (1 + sp.hdrDepth + sp.preDepth + 2) 1 body)
            (1 + sp.hdrDepth + sp.preDepth + 2) cur)
          (vsLocal ++ vsOuter) ls) m := by
  refine tflat_fillHeader_ind ?_ ?_
  · intro ts op k hd ih hm' vsL m' hlen' hLift' hwp'
    dsimp only [matchFillVec16Header] at hm'
    by_cases hPure : isTotalPureOp op.code = true
    · rw [ite_eq_left hPure] at hm'; dsimp only [buildFillVec16Entry]
      refine wp_let_pure_entry_step hPure hwp' fun vargs res hda hDet hkWp => ?_
      have hlen2 : (pushTup res vsL).length = 1 + (hd + ts.length) := by
        rw [pushTup_length]; exact nat_len_push_hdr hlen'
      refine ih (hd + ts.length) hm' (pushTup res vsL) m' hlen2
        (fun vsExtra vfill JVec m2 hEL hv0 hvSt hkVec => ?_) hkWp
      apply hLift' vsExtra vfill JVec m2 hEL hv0 hvSt
      dsimp only [buildFillVec16Body]; rw [denote_let_eq]
      rw [denoteArgs_shiftTupAbove vsL vsExtra vsOuter op.args, hda, wp_let]
      refine (hDet _).mpr ?_; rw [pushTup_append_assoc]
      rwa [show vsL.length + ts.length = (pushTup res vsL).length by
        rw [pushTup_length, Nat.add_comm]]
    · rw [ite_eq_right hPure] at hm'; cases hm'
  · intro c t e hd hm' vsL m' hlen' hLift' hwp'
    dsimp only [matchFillVec16Header] at hm'
    by_cases hcond : (zpJumps 0 e == 0 && noCallsBool e) = true
    · rw [ite_eq_left hcond] at hm'
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rw [denote_jnz_eq] at hwp'; dsimp only [buildFillVec16Entry]; rw [denote_jnz_eq]
      cases hc : denoteArg (vsL ++ vsOuter) c with
      | none => rw [hc] at hwp'; exact False.elim (wp_hlt_false hwp')
      | some vc =>
        rw [hc] at hwp'; dsimp only [wp] at hwp' ⊢
        refine ⟨fun ht => ?_, fun he => ?_⟩
        · refine buildFillVec16EntryPrefix_wp hspW hInit hmHdr hOrigLe t hd 0 hm' vsL m' hlen'
            (fun vsExtra vfill JVec m2 hEL hv0 hvSt htVec => ?_) (hwp'.1 ht)
          apply hLift' vsExtra vfill JVec m2 hEL hv0 hvSt
          dsimp only [buildFillVec16Body]; rw [denote_jnz_eq]
          rw [denoteArg_shiftArgAbove vsL vsExtra vsOuter c, hc]; dsimp only [wp]
          exact ⟨fun _ => htVec, fun hfalse => Bool.noConfusion (ht.symm.trans hfalse)⟩
        · have hu := denote_unshiftLabelsTFlat Val Cont JOrig e (vsL ++ vsOuter) [] ls hcond.1
          rw [List.nil_append, List.nil_append] at hu
          exact hu.symm ▸ hwp'.2 he
    · rw [ite_eq_right hcond] at hm'; cases hm'

public theorem widenFillVec16Single_wp {cfg : CopyWidenConfig} {Γ : Env} {rs : List Ty}
    {Q : Post rs} {X : XPost} {ts0 : List Ty} {body k g : TFlat rs}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {m : Mem 64}
    (h : widenFillVec16Single cfg ts0 body k = some g)
    (hwp : wp Γ Q X (denote Val Cont (.group (sig := [ts0]) (.cons body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont g vs ls) m := by
  obtain ⟨sp, initArg, rfl, rfl, hm, rfl⟩ := widenFillVec16Single_eq_some h
  obtain ⟨JOrig, hGrpIff, _, hUnfAll, hOrigLe⟩ :=
    wp_group_single_lfp (Γ := Γ) (Q := Q) (X := X) body initArg vs ls m
  rw [hGrpIff] at hwp
  cases hdInit : denoteArg vs initArg with
  | none => rw [hdInit] at hwp; exact False.elim hwp
  | some initA =>
    rw [hdInit] at hwp
    have hUnf := hUnfAll (initA.val, ()) m hwp
    have hInitDisj : denoteArg vs initArg = some (.var initA.val) ∨
        denoteArg vs initArg = some (.imm initA.val) := by
      cases initA with | var _ => exact Or.inl hdInit | imm _ => exact Or.inr hdInit
    have hEnt := buildFillVec16Entry_wp (JOrig := JOrig) rfl hInitDisj hm hOrigLe body 0 hm
      [⟨.bits sp.w, initA.val⟩] m rfl (fun _ _ _ _ _ _ _ hw => hw) hUnf
    have hArgs : denoteArgs vs (ts := [.bits sp.w]) (initArg, ()) = some (initA, ()) := by
      rw [denoteArgs_singleton_eq, hdInit]
    refine denote_letBindTup_wp (ts := [.bits sp.w]) (initArg, ()) [] vs ls _ m hArgs ?_
    dsimp only [List.nil_append, pushTup, vals]
    cases initA <;> exact hEnt

end CopyWiden

end LeanQbe.T
