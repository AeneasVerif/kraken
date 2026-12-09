module

public import LeanQbe.T.CopyWiden
public import LeanQbe.T.CopyWidenLemmas0
public import LeanQbe.T.CopyWidenLemmas2
public import LeanQbe.T.CopyWidenLemmas3
public import LeanQbe.T.ZeroPeelLemmas
import LeanQbe.T.CopyWidenLemmas1
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.GroupLfpLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.PassFlatKit
import Kraken.Mem

/-!
# Soundness Helpers for `LeanQbe.T.CopyWiden` (Part 3b: Disjoint Small Copy & Norm/Const Fill WP)

Proves:
1. Statically-disjoint constant-trip same-base copy unrolling WP (`trySmallDisjointCopy_wp`).
2. Post-`Canon` small constant-trip fill unrolling WP (`tryNormSmallFillSingle_wp`,
   `trySmallConstFillSingle_wp`).
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std Std.ExtHashMap
open TFlatShiftKit
open ZeroPeel
open PassFlatKit (pushTup_singleton)

namespace CopyWiden

/-! ## Section 3: Statically-Disjoint Constant-Trip Same-Base Copy WP -/

private theorem bv64_add_left_comm (a b c : BitVec 64) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

private theorem bv64_add_right_comm (a b c : BitVec 64) : a + b + c = a + c + b := by
  rw [BitVec.add_assoc, BitVec.add_comm b c, ← BitVec.add_assoc]

private theorem bv64_neg_sub (a b : BitVec 64) : -(a - b) = b - a := by
  rw [BitVec.neg_sub, BitVec.add_comm, BitVec.sub_eq_add_neg]

private theorem bv64_diff_of_add_eq {a b c d : BitVec 64} (h : a + b = c + d) : c - a = b - d := by
  have h1 : (c + d) - d = (a + b) - d := congrArg (· - d) h.symm
  rw [BitVec.sub_eq_add_neg (c + d), BitVec.add_assoc c d (-d), ← BitVec.sub_eq_add_neg d d,
    BitVec.sub_self, BitVec.add_zero] at h1
  calc c - a = (a + b - d) - a := by rw [h1]
    _ = b - d := by
        rw [BitVec.sub_eq_add_neg (a + b), BitVec.sub_eq_add_neg, BitVec.add_assoc,
          BitVec.add_comm (-d) (-a), ← BitVec.add_assoc (a + b), BitVec.add_comm a b,
          BitVec.add_assoc b a (-a), ← BitVec.sub_eq_add_neg a a, BitVec.sub_self, BitVec.add_zero,
          ← BitVec.sub_eq_add_neg]

private theorem bv64_add_left_cancel {a b c : BitVec 64} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (-a + ·) h
  rw [← BitVec.add_assoc (-a) a b, ← BitVec.add_assoc (-a) a c,
    BitVec.add_comm (-a) a, ← BitVec.sub_eq_add_neg a a, BitVec.sub_self,
    BitVec.zero_add, BitVec.zero_add] at h1
  exact h1

private theorem disjoint_sameBase_bytes {srcOff dstOff : BitVec 64} {n : Nat}
    (h1 : n ≤ (dstOff - srcOff).toNat) (h2 : n ≤ (srcOff - dstOff).toNat)
    (base : BitVec 64) {i j : Nat} (hi : i < n) (hj : j < n) :
    base + srcOff + BitVec.ofNat 64 i ≠ base + dstOff + BitVec.ofNat 64 j := by
  intro heq
  have hlt64 : n < 2 ^ 64 := Nat.lt_of_le_of_lt h1 (dstOff - srcOff).isLt
  have hS : srcOff + BitVec.ofNat 64 i = dstOff + BitVec.ofNat 64 j :=
    bv64_add_left_cancel (by rw [← BitVec.add_assoc, ← BitVec.add_assoc]; exact heq)
  have hDiff : dstOff - srcOff = BitVec.ofNat 64 i - BitVec.ofNat 64 j :=
    bv64_diff_of_add_eq hS
  by_cases hij : j ≤ i
  · have hEqN : (dstOff - srcOff).toNat = i - j := by
      rw [hDiff, BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hij),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have hDiff2 : srcOff - dstOff = BitVec.ofNat 64 j - BitVec.ofNat 64 i :=
      bv64_diff_of_add_eq hS.symm
    have hEqN : (srcOff - dstOff).toNat = j - i := by
      rw [hDiff2, BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem cmpBound_false {w : Nat} {isLt : Bool} (x bnd : BitVec w)
    (hNotCond : ¬ ((if isLt then decide (x < bnd) else decide (x ≤ bnd)) = true)) :
    (if isLt then x.ult bnd else x.ule bnd) = false := by
  cases isLt
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hNotCond ⊢
    rw [BitVec.le_def] at hNotCond
    dsimp only [BitVec.ule]; exact decide_eq_false hNotCond
  · simp only [↓reduceIte, decide_eq_true_eq] at hNotCond ⊢
    rw [BitVec.lt_def] at hNotCond
    dsimp only [BitVec.ult]; exact decide_eq_false hNotCond

/-- False-arm extraction for `matchCopyBody`: when `cond(iv, bnd) = false`, `stripJnzFalse` is
implied by the loop body WP. -/
private theorem matchCopyBody_stripJnzFalse_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 isTwo isLt : Bool} {ivIdx : Nat}
    {JLoop : Cont (ivSig (if is32 then 32 else 64) isTwo)}
    {ivs : Tup Val (ivSig (if is32 then 32 else 64) isTwo)}
    {bnd : Arg K (.bits (if is32 then 32 else 64))} {bndA : Arg Val (.bits (if is32 then 32 else
      64))}
    {m0 : Mem 64} {poison? : Option (BitVec 32)}
    (hBnd : denoteArg vsOuter bnd = some bndA)
    (hNotCond : ¬ ((if isLt then decide (ivTupVal _ isTwo ivs ivIdx < bndA.val)
                    else decide (ivTupVal _ isTwo ivs ivIdx ≤ bndA.val)) = true)) :
    ∀ {vsLocal : List ((t : Ty) × Val t)} {env : Array SymCopy}
      {tf : TFlat rs} {streams : List CopyStream},
      SymEnvMatch vsOuter is32 isTwo ivs m0 [] vsLocal env →
      matchCopyBody is32 isTwo env tf = some (mkCopyBound is32 isLt ivIdx bnd, streams, poison?) →
      wp Γ Q X (denote Val Cont tf (vsLocal ++ pushTup ivs vsOuter)
        (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m0 →
      wp Γ Q X (denote Val Cont (ZeroPeel.stripJnzFalse tf) (vsLocal ++ pushTup ivs vsOuter)
        (⟨ivSig (if is32 then 32 else 64) isTwo, JLoop⟩ :: lsOuter)) m0
  | vsLocal, env, .let_ (ts := ts) op k, streams, henv, hm, hwp => by
    dsimp only [matchCopyBody] at hm
    split at hm
    · next htot =>
      dsimp only [ZeroPeel.stripJnzFalse]
      rw [denote_let_eq] at hwp ⊢
      cases hda : denoteArgs (vsLocal ++ pushTup ivs vsOuter) op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only [wp, Op.wp] at hwp ⊢
        obtain ⟨v, hDet⟩ := opCode_wp_totalPure_det op.code htot (vals valArgs) _ hwp
        have hvEq : op.code.wp (vals valArgs) (fun r => r = v) := (hDet (fun r => r = v)).1 rfl
        obtain ⟨res, hEq, henv'⟩ := evalSymOp_wp henv op hda hvEq
        subst hEq
        have hP := (hDet _).2 hwp
        rw [pushTup_append_assoc] at hP
        have hRec := matchCopyBody_stripJnzFalse_wp hBnd hNotCond henv' hm hP
        refine (hDet _).1 ?_
        rw [pushTup_append_assoc]; exact hRec
    · cases hm
  | vsLocal, env, .jnz c t e, streams, henv, hm, hwp => by
    dsimp only [matchCopyBody] at hm; dsimp only [ZeroPeel.stripJnzFalse]
    rw [denote_jnz_eq] at hwp
    cases hdc : denoteArg (vsLocal ++ pushTup ivs vsOuter) c with
    | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
    | some vc =>
      rw [hdc] at hwp; dsimp only [wp] at hwp
      have hcOk := argToSym_correct henv c hdc
      cases hcSym : argToSym is32 (numIVs isTwo) env c with
      | cmpU32 isLt' ivIdx' b' =>
        rw [hcSym] at hm hcOk; dsimp only at hm
        by_cases hcondB : (is32 && decide (ivIdx' < numIVs isTwo)) = true
        · simp only [hcondB, ↓reduceIte] at hm
          have hisT : is32 = true := (Bool.and_eq_true_iff.mp hcondB).1
          subst hisT
          rcases Option.map_eq_some_iff.mp hm with ⟨⟨sts, p?⟩, _, heq⟩
          cases heq
          rcases hcOk with ⟨bA', _, hbA', hvEq⟩
          rw [hBnd] at hbA'; cases hbA'
          have hsw32 : (ivTupVal64 32 isTwo ivs ivIdx).setWidth 32 = ivTupVal 32 isTwo ivs ivIdx :=
            BitVec.setWidth_setWidth_of_le (x := ivTupVal 32 isTwo ivs ivIdx) (by decide)
          have hvEq' : vc.val =
              (if isLt then ((ivTupVal64 32 isTwo ivs ivIdx).setWidth 32).ult bndA.val
               else ((ivTupVal64 32 isTwo ivs ivIdx).setWidth 32).ule bndA.val) := by
            injection hvEq with _ h
          rw [hsw32] at hvEq'
          exact hwp.2 (hvEq'.trans (cmpBound_false _ _ hNotCond))
        · simp only [hcondB, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
      | cmpU64 isLt' ivIdx' b' =>
        rw [hcSym] at hm hcOk; dsimp only at hm
        by_cases hcondB : (!is32 && decide (ivIdx' < numIVs isTwo)) = true
        · simp only [hcondB, ↓reduceIte] at hm
          have hisF : is32 = false := by
            have hAnd := (Bool.and_eq_true_iff.mp hcondB).1
            cases is32 with
            | false => rfl
            | true => cases hAnd
          subst hisF
          rcases Option.map_eq_some_iff.mp hm with ⟨⟨sts, p?⟩, _, heq⟩
          cases heq
          rcases hcOk with ⟨bA', _, hbA', hvEq⟩
          rw [hBnd] at hbA'; cases hbA'
          have hvEq' : vc.val =
              (if isLt then (ivTupVal64 64 isTwo ivs ivIdx).ult bndA.val
               else (ivTupVal64 64 isTwo ivs ivIdx).ule bndA.val) := by
            injection hvEq with _ h
          dsimp only [ivTupVal64] at hvEq'; rw [BitVec.setWidth_eq] at hvEq'
          exact hwp.2 (hvEq'.trans (cmpBound_false _ _ hNotCond))
        · simp only [hcondB, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
      | _ => rw [hcSym] at hm; cases hm
  | _, _, .load .., _, _, hm, _ | _, _, .store .., _, _, hm, _ | _, _, .call .., _, _, hm, _
  | _, _, .jump .., _, _, hm, _ | _, _, .ret .., _, _, hm, _ | _, _, .exit .., _, _, hm, _
  | _, _, .hlt, _, _, hm, _ | _, _, .group .., _, _, hm, _ => by
    dsimp only [matchCopyBody] at hm; cases hm

private theorem runSingleCopyMem_ptrK {w : Nat} (hw : w = 32 ∨ w = 64)
    (cs : ConcCopyStream) (hEbPos : 1 ≤ cs.elemBytes) (initVal : BitVec w)
    (trip : Nat) (hTripW : initVal.toNat + trip < 2 ^ w) (hTripBytes : trip * cs.elemBytes ≤ 128) :
    let src0 := cs.srcPtr w false (initVal, ())
    let dst0 := cs.dstPtr w false (initVal, ())
    ∀ k ≤ trip,
      cs.srcPtr w false (initVal + BitVec.ofNat w k, ()) =
        src0 + BitVec.ofNat 64 (k * cs.elemBytes) ∧
      cs.dstPtr w false (initVal + BitVec.ofNat w k, ()) =
        dst0 + BitVec.ofNat 64 (k * cs.elemBytes) := by
  intro src0 dst0 k hk
  have hkLe : k * cs.elemBytes ≤ 128 :=
    Nat.le_trans (Nat.mul_le_mul_right cs.elemBytes hk) hTripBytes
  have hkLeTrip : k ≤ trip * cs.elemBytes :=
    Nat.le_trans hk (Nat.le_mul_of_pos_right trip hEbPos)
  have h128Lt : 128 < 2 ^ w := by rcases hw with rfl | rfl <;> decide
  have hkW : k < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_trans hkLeTrip hTripBytes) h128Lt
  have hkLtW : initVal.toNat + k < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hk initVal.toNat) hTripW
  have hkLt64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hkLeTrip (by omega)
  have hAddNat : (initVal + BitVec.ofNat w k).toNat = initVal.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkW,
      Nat.mod_eq_of_lt hkLtW]
  have h64 : ivTupVal64 w false (initVal + BitVec.ofNat w k, ()) 0 =
      ivTupVal64 w false (initVal, ()) 0 + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    rcases hw with rfl | rfl
    · have hInitLt64 : initVal.toNat < 2 ^ 64 := Nat.lt_trans initVal.isLt (by decide)
      have hAddLt64 : initVal.toNat + k < 2 ^ 64 := Nat.lt_trans hkLtW (by decide)
      dsimp only [ivTupVal64, ivTupVal]
      rw [BitVec.toNat_setWidth, hAddNat, BitVec.toNat_add, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAddLt64,
        Nat.mod_eq_of_lt hInitLt64, Nat.mod_eq_of_lt hkLt64,
        Nat.mod_eq_of_lt hAddLt64]
    · dsimp only [ivTupVal64, ivTupVal]
      simp only [BitVec.setWidth_eq]
  have hShMul : BitVec.ofNat 64 k <<< cs.shift = BitVec.ofNat 64 (k * cs.elemBytes) := by
    apply BitVec.eq_of_toNat_eq
    cases hs64 : cs.is64 <;>
      simp only [ConcCopyStream.shift, ConcCopyStream.elemBytes, hs64, ↓reduceIte,
        Bool.false_eq_true, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          BitVec.toNat_ofNat] at hkLe ⊢
    · have hkM4 : k * 2 ^ 2 < 2 ^ 64 := Nat.lt_of_le_of_lt hkLe (by decide)
      rw [Nat.mod_eq_of_lt hkLt64, Nat.mod_eq_of_lt hkM4]
    · have hkM8 : k * 2 ^ 3 < 2 ^ 64 := Nat.lt_of_le_of_lt hkLe (by decide)
      rw [Nat.mod_eq_of_lt hkLt64, Nat.mod_eq_of_lt hkM8]
  have hDist : ∀ a b : BitVec 64, (a + b) <<< cs.shift = (a <<< cs.shift) + (b <<< cs.shift) := by
    intro a b
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow,
      BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_mul]
  constructor
  · dsimp only [src0, ConcCopyStream.srcPtr]
    have hIvAny : ∀ (v : BitVec w) (idx : Nat),
        ivTupVal64 w false (v, ()) idx = ivTupVal64 w false (v, ()) 0 := by
      intro v idx; dsimp [ivTupVal64, ivTupVal]
    rw [hIvAny _ cs.srcIvIdx, hIvAny _ cs.srcIvIdx, h64]
    rw [bv64_add_right_comm (ivTupVal64 w false (initVal, ()) 0) (BitVec.ofNat 64 k) cs.srcOff]
    rw [hDist, hShMul, BitVec.add_assoc]
  · dsimp only [dst0, ConcCopyStream.dstPtr]
    have hIvAny : ∀ (v : BitVec w) (idx : Nat),
        ivTupVal64 w false (v, ()) idx = ivTupVal64 w false (v, ()) 0 := by
      intro v idx; dsimp [ivTupVal64, ivTupVal]
    rw [hIvAny _ cs.dstIvIdx, hIvAny _ cs.dstIvIdx, h64]
    rw [bv64_add_right_comm (ivTupVal64 w false (initVal, ()) 0) (BitVec.ofNat 64 k) cs.dstOff]
    rw [hDist, hShMul, BitVec.add_assoc]

/-- Run `k` scalar steps of a single disjoint `ConcCopyStream` from `(initVal, m0)`, producing
`bs` (`bs.length = k * cs.elemBytes`) with `m0.loadBytes src0 (k * cs.elemBytes) = some bs`,
destination domain validity, and `JLoop (initVal + k, ()) (m0.storeBytes dst0 bs)`. -/
private theorem runSingleCopyMem_step {w : Nat} (hw : w = 32 ∨ w = 64)
    {JLoop : Cont [.bits w]} (cs : ConcCopyStream)
    (hiCut : Nat) (hCutLt : hiCut < 2 ^ w)
    (initVal : BitVec w) (m0 : Mem 64)
    (hStep : ∀ (i' : BitVec w) (m' : Mem 64), i'.toNat < hiCut → JLoop (i', ()) m' →
      Step1Ok w false (i', ()) m' [cs] ∧
      JLoop (i' + BitVec.ofNat w 1, ()) (applyCopyBytes w false (i', ()) m' [cs] m'))
    (trip : Nat) (hTripCut : initVal.toNat + trip ≤ hiCut)
    (hTripBytes : trip * cs.elemBytes ≤ 128)
    (hDisj : ∀ i < trip * cs.elemBytes, ∀ j < trip * cs.elemBytes,
      cs.srcPtr w false (initVal, ()) + BitVec.ofNat 64 i ≠
      cs.dstPtr w false (initVal, ()) + BitVec.ofNat 64 j)
    (hJInit : JLoop (initVal, ()) m0) :
    ∀ k ≤ trip,
      ∃ bs : List UInt8,
        m0.loadBytes (cs.srcPtr w false (initVal, ())) (k * cs.elemBytes) = some bs ∧
        bs.length = k * cs.elemBytes ∧
        (∀ j < k * cs.elemBytes,
          (m0.get? (cs.dstPtr w false (initVal, ()) + BitVec.ofNat 64 j)).isSome = true) ∧
        JLoop (initVal + BitVec.ofNat w k, ())
          (m0.storeBytes (cs.dstPtr w false (initVal, ())) bs) := by
  let src0 := cs.srcPtr w false (initVal, ())
  let dst0 := cs.dstPtr w false (initVal, ())
  have hEbPos : 1 ≤ cs.elemBytes := by
    cases hs64 : cs.is64 <;> simp [ConcCopyStream.elemBytes, hs64]
  have hTripW : initVal.toNat + trip < 2 ^ w := Nat.lt_of_le_of_lt hTripCut hCutLt
  have h128Lt : 128 < 2 ^ w := by rcases hw with rfl | rfl <;> decide
  have hPtrK := runSingleCopyMem_ptrK hw cs hEbPos initVal trip hTripW hTripBytes
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], by rw [Nat.zero_mul]; exact loadBytes_eq_some_iff_get?.mpr ⟨rfl,
      fun _ h => by cases h⟩,
      by simp, ?_, ?_⟩
    · intro _ hj; rw [Nat.zero_mul] at hj; cases hj
    · rw [storeBytes_nil]; simpa using hJInit
  | succ k ih =>
    intro hk
    have hkLe : k ≤ trip := Nat.le_of_succ_le hk
    have hkW : k < 2 ^ w := Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_trans hkLe (Nat.le_mul_of_pos_right trip hEbPos)) hTripBytes) h128Lt
    have hkLtW : initVal.toNat + k < 2 ^ w := by omega
    have hikLtCut : initVal.toNat + k < hiCut := by omega
    have hMulK1 : (k + 1) * cs.elemBytes ≤ trip * cs.elemBytes := Nat.mul_le_mul_right _ hk
    have hMulK : k * cs.elemBytes ≤ trip * cs.elemBytes := Nat.mul_le_mul_right _ hkLe
    have hBnd64 : (k + 1) * cs.elemBytes ≤ 2 ^ 64 :=
      Nat.le_trans (Nat.le_trans hMulK1 hTripBytes) (by decide)
    obtain ⟨bs, hbs, hlen, hdom, hJk⟩ := ih hkLe
    let ik : BitVec w := initVal + BitVec.ofNat w k
    have hikNat : ik.toNat = initVal.toNat + k := by
      dsimp only [ik]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkW, Nat.mod_eq_of_lt hkLtW]
    have hStepK := hStep ik (m0.storeBytes dst0 bs) (hikNat ▸ hikLtCut) hJk
    have hOkK := hStepK.1 cs (List.mem_cons_self ..)
    have ⟨hSrcK, hDstK⟩ := hPtrK k hkLe
    have hMkDom : ∀ q, ((m0.storeBytes dst0 bs).get? q).isSome = (m0.get? q).isSome :=
      fun q => storeBytes_preserves_dom m0 dst0 bs (fun j hj => hdom j (hlen ▸ hj)) q
    have hMkLoad : (m0.storeBytes dst0 bs).loadBytes (cs.srcPtr w false (ik, ())) cs.elemBytes =
        m0.loadBytes (cs.srcPtr w false (ik, ())) cs.elemBytes := by
      rw [hSrcK]
      apply loadBytes_storeBytes_disjoint m0 _ dst0 cs.elemBytes bs
      intro i hi j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hi' : k * cs.elemBytes + i < trip * cs.elemBytes := by
        rw [Nat.succ_mul] at hMulK1; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hMulK1
      exact hDisj (k * cs.elemBytes + i) hi' j (Nat.lt_of_lt_of_le (hlen ▸ hj) hMulK)
    obtain ⟨bsK, hbsK⟩ := Option.isSome_iff_exists.mp hOkK.1
    have hbsK0 : m0.loadBytes (src0 + BitVec.ofNat 64 (k * cs.elemBytes)) cs.elemBytes = some bsK :=
      by rw [← hSrcK, ← hMkLoad]; exact hbsK
    have hlenK := loadBytes_length hbsK0
    refine ⟨bs ++ bsK, ?_, ?_, ?_, ?_⟩
    · rw [Nat.succ_mul, loadBytes_add, hbs, Option.bind_some, hbsK0]; rfl
    · rw [List.length_append, hlen, hlenK, Nat.succ_mul]
    · intro j hj
      rw [Nat.succ_mul] at hj
      by_cases hjk : j < k * cs.elemBytes
      · exact hdom j hjk
      · have hjGe : k * cs.elemBytes ≤ j := Nat.le_of_not_lt hjk
        have hj' : j - k * cs.elemBytes < cs.elemBytes := Nat.sub_lt_left_of_lt_add hjGe hj
        have hget := hOkK.2 (j - k * cs.elemBytes) hj'
        rw [hMkDom, hDstK, BitVec.add_assoc, ← BitVec.ofNat_add,
          Nat.add_sub_of_le hjGe] at hget
        exact hget
    · have hApp := hStepK.2
      dsimp only [applyCopyBytes] at hApp
      rw [hbsK, hDstK] at hApp; dsimp only at hApp
      have hBound : bs.length + bsK.length ≤ 2 ^ 64 := by
        rw [hlen, hlenK, ← Nat.succ_mul]; exact hBnd64
      rw [← hlen, storeBytes_append m0 dst0 bs bsK hBound] at hApp
      have hAdd1 : ik + BitVec.ofNat w 1 = initVal + BitVec.ofNat w (k + 1) := by
        dsimp only [ik]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rwa [hAdd1] at hApp

private theorem lookupV_local_lvl_ty {vsLocal vsOuter : List ((t : Ty) × Val t)} {t : Ty}
    {lvl : Nat} {val : Val t} (hLt : lvl < vsLocal.length)
    (hGet : vsLocal[vsLocal.length - 1 - lvl]? = some ⟨t, val⟩) :
    denoteArg (vsLocal ++ vsOuter) (.var (vsLocal.length - 1 - lvl)) = some (.var (t := t) val) :=
      by
  dsimp only [denoteArg, lookupV]
  rw [listGet?_eq_getElem?, List.getElem?_append_left (by omega), hGet]
  dsimp only; rw [castTy_self]

private theorem lookupV_local_lvl {vsLocal vsOuter : List ((t : Ty) × Val t)} {lvl : Nat}
    {val : BitVec 64} (hLt : lvl < vsLocal.length)
    (hGet : vsLocal[vsLocal.length - 1 - lvl]? = some ⟨i64, val⟩) :
    denoteArg (vsLocal ++ vsOuter) (.var (vsLocal.length - 1 - lvl)) = some (.var (t := i64) val) :=
  lookupV_local_lvl_ty hLt hGet

private theorem list_getElem?_append_lvl {t : Ty} {vsExtra vsLocal : List ((u : Ty) × Val u)}
    {lvl : Nat} {val : Val t} (hLt : lvl < vsLocal.length)
    (hGet : vsLocal[vsLocal.length - 1 - lvl]? = some ⟨t, val⟩) :
    (vsExtra ++ vsLocal)[(vsExtra ++ vsLocal).length - 1 - lvl]? = some ⟨t, val⟩ := by
  rw [List.length_append]
  have hIdx : vsExtra.length + vsLocal.length - 1 - lvl =
      vsExtra.length + (vsLocal.length - 1 - lvl) := by omega
  rw [hIdx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact hGet

private theorem mkPtrOff_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {ptrLvl byteOff : Nat} {norm0? : Option (Nat × BitVec 64)}
    {cont : Arg K i64 → Nat → TFlat rs} {vsLocal : List ((t : Ty) × Val t)}
    {ptrVal : BitVec 64} {m : Mem 64}
    (hPtrLt : ptrLvl < vsLocal.length)
    (hPtrVal : vsLocal[vsLocal.length - 1 - ptrLvl]? = some ⟨i64, ptrVal⟩)
    (hNorm : ∀ bl off0, norm0? = some (bl, off0) →
      bl < vsLocal.length ∧
      ∃ baseVal : BitVec 64,
        vsLocal[vsLocal.length - 1 - bl]? = some ⟨i64, baseVal⟩ ∧
        baseVal + off0 = ptrVal)
    (hCont : ∀ (vsExtra : List ((t : Ty) × Val t)) (a : Arg K i64) (aVal : Arg Val i64),
      denoteArg ((vsExtra ++ vsLocal) ++ vsOuter) a = some aVal →
      aVal.val = ptrVal + BitVec.ofNat 64 byteOff →
      wp Γ Q X (denote Val Cont (cont a (vsLocal.length + vsExtra.length))
        ((vsExtra ++ vsLocal) ++ vsOuter) ls) m) :
    wp Γ Q X (denote Val Cont (mkPtrOff ptrLvl vsLocal.length byteOff cont norm0?)
      (vsLocal ++ vsOuter) ls) m := by
  dsimp only [mkPtrOff]
  split
  · next h0 =>
    have hB0 : byteOff = 0 := beq_iff_eq.mp h0
    subst hB0
    cases hN : norm0? with
    | none =>
      exact hCont [] (.var (vsLocal.length - 1 - ptrLvl)) (.var ptrVal)
        (lookupV_local_lvl hPtrLt hPtrVal) (by simp)
    | some p =>
      rcases p with ⟨bl, off0⟩
      obtain ⟨hBlLt, baseVal, hBlVal, hAddEq⟩ := hNorm bl off0 hN
      rw [wp_let_op2, lookupV_local_lvl hBlLt hBlVal]
      dsimp only [denoteArg]
      rw [OpCode.wp_sub]
      dsimp only [Ty.hasFloat, lift2, Arg.val, pushTup]
      rw [ite_eq_right Bool.false_ne_true]
      have hSubEq : baseVal - -off0 = ptrVal + BitVec.ofNat 64 0 := by
        rw [BitVec.sub_neg, hAddEq]; simp
      have hRes := hCont [⟨i64, baseVal - -off0⟩] (.var 0) (.var (baseVal - -off0))
        (by dsimp only [List.cons_append, denoteArg, lookupV, listGet?]; rw [castTy_self]) hSubEq
      simpa [List.length_cons, List.length_nil] using hRes
  · rw [wp_let_op2, lookupV_local_lvl hPtrLt hPtrVal]
    dsimp only [denoteArg]
    rw [OpCode.wp_add]
    dsimp only [Ty.hasFloat, lift2, Arg.val, pushTup]
    rw [ite_eq_right Bool.false_ne_true]
    have hRes := hCont [⟨i64, ptrVal + BitVec.ofNat 64 byteOff⟩] (.var 0)
      (.var (ptrVal + BitVec.ofNat 64 byteOff))
      (by dsimp only [List.cons_append, denoteArg, lookupV, listGet?]; rw [castTy_self]) rfl
    simpa [List.length_cons, List.length_nil] using hRes

private theorem loadBytes_take_slice (m : Mem 64) (a : BitVec 64) (bs : List UInt8)
    (off len : Nat) (hLoad : m.loadBytes a bs.length = some bs)
    (hLe : off + len ≤ bs.length) :
    m.loadBytes (a + BitVec.ofNat 64 off) len = some ((bs.drop off).take len) := by
  have hSplit1 : bs.length = off + (bs.length - off) := by omega
  rw [hSplit1, loadBytes_add] at hLoad
  cases h0 : m.loadBytes a off with
  | none => simp [h0] at hLoad
  | some bs0 =>
    rw [h0, Option.bind_some] at hLoad
    cases h1 : m.loadBytes (a + BitVec.ofNat 64 off) (bs.length - off) with
    | none => simp [h1] at hLoad
    | some bs1 =>
      rw [h1, Option.map_some, Option.some.injEq] at hLoad
      have hl0 : bs0.length = off := loadBytes_length h0
      have hDrop : bs.drop off = bs1 := by
        rw [← hLoad, ← hl0, List.drop_append_of_le_length (Nat.le_refl _)]
        simp [List.drop_eq_nil_of_le]
      have hSplit2 : bs.length - off = len + (bs.length - off - len) := by omega
      rw [hSplit2, loadBytes_add] at h1
      cases h2 : m.loadBytes (a + BitVec.ofNat 64 off) len with
      | none => simp [h2] at h1
      | some bs2 =>
        rw [h2, Option.bind_some] at h1
        cases h3 : m.loadBytes (a + BitVec.ofNat 64 off +
          BitVec.ofNat 64 len) (bs.length - off - len) with
        | none => simp [h3] at h1
        | some bs3 =>
          rw [h3, Option.map_some, Option.some.injEq] at h1
          have hl2 : bs2.length = len := loadBytes_length h2
          rw [hDrop, ← h1, ← hl2, List.take_append_of_le_length (Nat.le_refl _), List.take_length]

private theorem storeBytes_take_step (m0 : Mem 64) (dst0 : BitVec 64) (bs : List UInt8)
    (off len : Nat) (hLe : off + len ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64) :
    (m0.storeBytes dst0 (bs.take off)).storeBytes (dst0 + BitVec.ofNat 64 off)
        ((bs.drop off).take len) =
      m0.storeBytes dst0 (bs.take (off + len)) := by
  have hLenTake : (bs.take off).length = off := by rw [List.length_take]; omega
  have hLenDrop : ((bs.drop off).take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  have hApp := storeBytes_append m0 dst0 (bs.take off) ((bs.drop off).take len) (by omega)
  rw [hLenTake] at hApp; rw [hApp]
  congr 1
  apply List.ext_getElem
  · simp [hLenTake, hLenDrop]; omega
  · intro i hi1 hi2
    by_cases hio : i < off
    · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
    · rw [List.getElem_append_right (by rw [hLenTake]; omega)]
      simp only [hLenTake, List.getElem_take, List.getElem_drop]
      congr 1; omega

private theorem emitCopy_slice_val {t : Ty} (ht : t ≠ .bool) (hSz : t.size = 8 * t.bytes)
    {m0 : Mem 64} {src0 dst0 : BitVec 64} {bs : List UInt8} (takeOff off : Nat)
    (hLoad : m0.loadBytes src0 bs.length = some bs)
    (hDisj : ∀ i < bs.length, ∀ j < bs.length,
      src0 + BitVec.ofNat 64 i ≠ dst0 + BitVec.ofNat 64 j)
    (hTake : takeOff ≤ bs.length) (hOff : off + t.bytes ≤ bs.length) :
    ∃ v : Val t,
      loadVal (m0.storeBytes dst0 (bs.take takeOff)) t (src0 + BitVec.ofNat 64 off) = some v ∧
      ∀ (m1 : Mem 64) (p : BitVec 64),
        storeMem m1 t p v = m1.storeBytes p ((bs.drop off).take t.bytes) := by
  have hS : (m0.storeBytes dst0 (bs.take takeOff)).loadBytes
      (src0 + BitVec.ofNat 64 off) t.bytes = some ((bs.drop off).take t.bytes) := by
    rw [loadBytes_storeBytes_disjoint m0 _ dst0 t.bytes (bs.take takeOff) (fun i hi j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rw [List.length_take] at hj
      exact hDisj (off + i) (by omega) j (by omega))]
    exact loadBytes_take_slice m0 src0 bs off t.bytes hLoad hOff
  obtain ⟨v, hlv⟩ := loadVal_of_loadBytes_nonBool ht hS
  obtain ⟨bs', hbs', _, hst⟩ := loadVal_nonBool_spec ht hSz hlv
  change (m0.storeBytes dst0 (bs.take takeOff)).loadBytes _ t.bytes = some bs' at hbs'
  rw [hS] at hbs'; cases hbs'
  exact ⟨v, hlv, hst⟩

private theorem vs_lift_lvl {t : Ty} (vsE vsLocal : List ((u : Ty) × Val u)) {lvl : Nat}
    {val : Val t} (hLt : lvl < vsLocal.length)
    (hGet : vsLocal[vsLocal.length - 1 - lvl]? = some ⟨t, val⟩) :
    lvl < (vsE ++ vsLocal).length ∧
    (vsE ++ vsLocal)[(vsE ++ vsLocal).length - 1 - lvl]? = some ⟨t, val⟩ :=
  ⟨by rw [List.length_append]; omega, list_getElem?_append_lvl hLt hGet⟩

private theorem vs_var0_lvl {t : Ty} (vsPre vsLocal : List ((u : Ty) × Val u)) (v : Val t) :
    vsLocal.length + vsPre.length < ((⟨t, v⟩ :: vsPre) ++ vsLocal).length ∧
    ((⟨t, v⟩ :: vsPre) ++ vsLocal)[((⟨t, v⟩ :: vsPre) ++ vsLocal).length - 1 -
      (vsLocal.length + vsPre.length)]? = some ⟨t, v⟩ := by
  have hL : vsLocal.length + vsPre.length = (vsPre ++ vsLocal).length := by
    rw [List.length_append, Nat.add_comm]
  have hSub : ((⟨t, v⟩ :: vsPre) ++ vsLocal).length - 1 - (vsLocal.length + vsPre.length) = 0 := by
    rw [hL]; simp
  exact ⟨by rw [hL]; simp, by rw [hSub]; rfl⟩

private theorem emitCopy_load_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((u : Ty) × Val u)} {ls : List ((ts : List Ty) × Cont ts)}
    {t : Ty} {ptrLvl off : Nat} {norm0? : Option (Nat × BitVec 64)}
    {cont : Nat → TFlat rs} {vsLocal : List ((u : Ty) × Val u)}
    {ptr0 : BitVec 64} {m : Mem 64} {v : Val t}
    (hPtrLt : ptrLvl < vsLocal.length)
    (hPtrVal : vsLocal[vsLocal.length - 1 - ptrLvl]? = some ⟨i64, ptr0⟩)
    (hPN : ∀ bl off0, norm0? = some (bl, off0) →
      bl < vsLocal.length ∧ ∃ bv, vsLocal[vsLocal.length - 1 - bl]? = some ⟨i64,
        bv⟩ ∧ bv + off0 = ptr0)
    (hlv : loadVal m t (ptr0 + BitVec.ofNat 64 off) = some v)
    (hCont : ∀ (vsEx : List ((u : Ty) × Val u)),
      wp Γ Q X (denote Val Cont (cont (vsLocal.length + vsEx.length))
        (((⟨t, v⟩ :: vsEx) ++ vsLocal) ++ vsOuter) ls) m) :
    wp Γ Q X (denote Val Cont
      (mkPtrOff ptrLvl vsLocal.length off (fun a d1 => .load t a (cont d1)) norm0?)
      (vsLocal ++ vsOuter) ls) m := by
  refine mkPtrOff_wp hPtrLt hPtrVal hPN fun vsEx a aV ha haV => ?_
  rw [denote_load_eq, ha]; dsimp only [wp]; rw [haV]
  refine ⟨v, hlv, ?_⟩
  rw [← List.cons_append]
  exact hCont vsEx

private theorem emitCopy_store_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((u : Ty) × Val u)} {ls : List ((ts : List Ty) × Cont ts)}
    {t : Ty} {dstLvl vLvl off : Nat} {norm0? : Option (Nat × BitVec 64)}
    {cont : Nat → TFlat rs} {vsLocal : List ((u : Ty) × Val u)}
    {dst0 : BitVec 64} {m0 : Mem 64} {bs : List UInt8} {v : Val t}
    (hDstLt : dstLvl < vsLocal.length)
    (hDstVal : vsLocal[vsLocal.length - 1 - dstLvl]? = some ⟨i64, dst0⟩)
    (hDN : ∀ bl off0, norm0? = some (bl, off0) →
      bl < vsLocal.length ∧ ∃ bv, vsLocal[vsLocal.length - 1 - bl]? = some ⟨i64,
        bv⟩ ∧ bv + off0 = dst0)
    (hVLt : vLvl < vsLocal.length)
    (hVVal : vsLocal[vsLocal.length - 1 - vLvl]? = some ⟨t, v⟩)
    (hDom : ∀ j < bs.length, (m0.get? (dst0 + BitVec.ofNat 64 j)).isSome = true)
    (hSt : ∀ m1 p, storeMem m1 t p v = m1.storeBytes p ((bs.drop off).take t.bytes))
    (hLe : off + t.bytes ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64)
    (hCont : ∀ (vsEx : List ((u : Ty) × Val u)),
      wp Γ Q X (denote Val Cont (cont (vsEx ++ vsLocal).length)
        ((vsEx ++ vsLocal) ++ vsOuter) ls) (m0.storeBytes dst0 (bs.take (off + t.bytes)))) :
    wp Γ Q X (denote Val Cont
      (mkPtrOff dstLvl vsLocal.length off
        (fun b d' => .store (t := t) (.var (d' - 1 - vLvl)) b (cont d')) norm0?)
      (vsLocal ++ vsOuter) ls) (m0.storeBytes dst0 (bs.take off)) := by
  refine mkPtrOff_wp hDstLt hDstVal hDN fun vsEx b bV hb hbV => ?_
  rw [denote_store_eq, hb]
  have hL : vsLocal.length + vsEx.length = (vsEx ++ vsLocal).length := by
    rw [List.length_append, Nat.add_comm]
  have hvLift := vs_lift_lvl vsEx vsLocal hVLt hVVal
  have hvRead := lookupV_local_lvl_ty (vsOuter := vsOuter) hvLift.1 hvLift.2
  rw [hL, hvRead]; dsimp only [wp, arg_val_var]; rw [hbV]
  have hStOk : storeOk (m0.storeBytes dst0 (bs.take off)) t (dst0 + BitVec.ofNat 64 off) := by
    rw [storeOk_iff_forall_mem]; intro j hj
    rw [storeBytes_preserves_dom m0 dst0 (bs.take off)
      (fun q hq => hDom q (by rw [List.length_take] at hq; omega))]
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using hDom (off + j) (by omega)
  refine ⟨hStOk, ?_⟩
  rw [hSt, storeBytes_take_step m0 dst0 bs off t.bytes hLe hBnd]
  exact hCont vsEx

private theorem list_len_add_comm {α : Type _} (a b : List α) :
    b.length + a.length = (a ++ b).length :=
  (List.length_append.trans (Nat.add_comm _ _)).symm

private theorem list_len_push_app {α : Type _} (x : α) (a b : List α) :
    b.length + a.length + 1 = ((x :: a) ++ b).length := by
  simp only [List.length_append, List.length_cons]; omega

private theorem vs_lift_lvl_norm {norm? : Option (Nat × BitVec 64)}
    (vsPre vsOld : List ((t : Ty) × Val t)) {p0 : BitVec 64}
    (hNorm : ∀ bl off0, norm? = some (bl, off0) →
      bl < vsOld.length ∧ ∃ bv, vsOld[vsOld.length - 1 - bl]? = some ⟨i64, bv⟩ ∧ bv + off0 = p0) :
    ∀ bl off0, norm? = some (bl, off0) →
      bl < (vsPre ++ vsOld).length ∧
      ∃ bv, (vsPre ++ vsOld)[(vsPre ++ vsOld).length - 1 - bl]? = some ⟨i64, bv⟩ ∧
        bv + off0 = p0 :=
  fun bl off0 h =>
    let ⟨hlt, bv, hg, heq⟩ := hNorm bl off0 h
    ⟨(vs_lift_lvl vsPre vsOld hlt hg).1, bv, list_getElem?_append_lvl hlt hg, heq⟩

private theorem norm0_none_ok {p0 : BitVec 64} (vsLocal : List ((t : Ty) × Val t)) :
    ∀ bl off0, (none : Option (Nat × BitVec 64)) = some (bl, off0) →
      bl < vsLocal.length ∧
      ∃ bv, vsLocal[vsLocal.length - 1 - bl]? = some ⟨i64, bv⟩ ∧ bv + off0 = p0 :=
  fun _ _ h => by cases h

private theorem emitCopyChunk4_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {srcLvl dstLvl byteOff : Nat} {srcNorm0? dstNorm0? : Option (Nat × BitVec 64)}
    {cont : Nat → TFlat rs} {vsLocal : List ((t : Ty) × Val t)}
    {src0 dst0 : BitVec 64} {m0 : Mem 64} {bs : List UInt8}
    (hSrcLt : srcLvl < vsLocal.length)
    (hSrcVal : vsLocal[vsLocal.length - 1 - srcLvl]? = some ⟨i64, src0⟩)
    (hDstLt : dstLvl < vsLocal.length)
    (hDstVal : vsLocal[vsLocal.length - 1 - dstLvl]? = some ⟨i64, dst0⟩)
    (hSN : ∀ bl off0, srcNorm0? = some (bl, off0) →
      bl < vsLocal.length ∧ ∃ bv, vsLocal[vsLocal.length - 1 - bl]? = some ⟨i64,
        bv⟩ ∧ bv + off0 = src0)
    (hDN : ∀ bl off0, dstNorm0? = some (bl, off0) →
      bl < vsLocal.length ∧ ∃ bv, vsLocal[vsLocal.length - 1 - bl]? = some ⟨i64,
        bv⟩ ∧ bv + off0 = dst0)
    (hLoad : m0.loadBytes src0 bs.length = some bs)
    (hDom : ∀ j < bs.length, (m0.get? (dst0 + BitVec.ofNat 64 j)).isSome = true)
    (hDisj : ∀ i < bs.length, ∀ j < bs.length,
      src0 + BitVec.ofNat 64 i ≠ dst0 + BitVec.ofNat 64 j)
    (hLe : byteOff + 32 ≤ bs.length) (hBnd : bs.length ≤ 128)
    (hCont : ∀ (vsExtra : List ((t : Ty) × Val t)),
      wp Γ Q X (denote Val Cont (cont (vsLocal.length + vsExtra.length))
        ((vsExtra ++ vsLocal) ++ vsOuter) ls)
        (m0.storeBytes dst0 (bs.take (byteOff + 32)))) :
    wp Γ Q X (denote Val Cont
      (emitCopyChunk4 srcLvl dstLvl byteOff vsLocal.length cont srcNorm0? dstNorm0?)
      (vsLocal ++ vsOuter) ls) (m0.storeBytes dst0 (bs.take byteOff)) := by
  have hi64B : i64.bytes = 8 := rfl
  have hLe0 : byteOff ≤ bs.length := by omega
  have hLe8 : byteOff + 8 ≤ bs.length := by omega
  have hLe16 : byteOff + 16 ≤ bs.length := by omega
  have hLe24 : byteOff + 24 ≤ bs.length := by omega
  have h8B : byteOff + i64.bytes ≤ bs.length := by rw [hi64B]; exact hLe8
  have h16B : byteOff + 8 + i64.bytes ≤ bs.length := by rw [hi64B]; exact hLe16
  have h24B : byteOff + 16 + i64.bytes ≤ bs.length := by rw [hi64B]; exact hLe24
  have h32B : byteOff + 24 + i64.bytes ≤ bs.length := by rw [hi64B]; exact hLe
  have hBnd64 : bs.length ≤ 2 ^ 64 := Nat.le_trans hBnd (by decide)
  obtain ⟨v0, hlv0, hst0⟩ := emitCopy_slice_val (t := i64) (by decide) rfl hLoad hDisj
    (takeOff := byteOff) (off := byteOff) hLe0 h8B
  obtain ⟨v1, hlv1, hst1⟩ := emitCopy_slice_val (t := i64) (by decide) rfl hLoad hDisj
    (takeOff := byteOff) (off := byteOff + 8) hLe0 h16B
  obtain ⟨v2, hlv2, hst2⟩ := emitCopy_slice_val (t := i64) (by decide) rfl hLoad hDisj
    (takeOff := byteOff) (off := byteOff + 16) hLe0 h24B
  obtain ⟨v3, hlv3, hst3⟩ := emitCopy_slice_val (t := i64) (by decide) rfl hLoad hDisj
    (takeOff := byteOff) (off := byteOff + 24) hLe0 h32B
  dsimp only [emitCopyChunk4]
  refine emitCopy_load_wp hSrcLt hSrcVal hSN hlv0 fun vs1 => ?_
  let vsL1 := (⟨i64, v0⟩ :: vs1) ++ vsLocal
  have hS1 := vs_lift_lvl (⟨i64, v0⟩ :: vs1) vsLocal hSrcLt hSrcVal
  have hV0_1 := vs_var0_lvl vs1 vsLocal v0
  rw [list_len_push_app]
  refine emitCopy_load_wp (vsLocal := vsL1) (norm0? := none) hS1.1 hS1.2
    (norm0_none_ok _) hlv1 fun vs2 => ?_
  let vsL2 := (⟨i64, v1⟩ :: vs2) ++ vsL1
  have hS2 := vs_lift_lvl (⟨i64, v1⟩ :: vs2) vsL1 hS1.1 hS1.2
  have hV0_2 := vs_lift_lvl (⟨i64, v1⟩ :: vs2) vsL1 hV0_1.1 hV0_1.2
  have hV1_2 := vs_var0_lvl vs2 vsL1 v1
  rw [list_len_push_app]
  refine emitCopy_load_wp (vsLocal := vsL2) (norm0? := none) hS2.1 hS2.2
    (norm0_none_ok _) hlv2 fun vs3 => ?_
  let vsL3 := (⟨i64, v2⟩ :: vs3) ++ vsL2
  have hS3 := vs_lift_lvl (⟨i64, v2⟩ :: vs3) vsL2 hS2.1 hS2.2
  have hV0_3 := vs_lift_lvl (⟨i64, v2⟩ :: vs3) vsL2 hV0_2.1 hV0_2.2
  have hV1_3 := vs_lift_lvl (⟨i64, v2⟩ :: vs3) vsL2 hV1_2.1 hV1_2.2
  have hV2_3 := vs_var0_lvl vs3 vsL2 v2
  rw [list_len_push_app]
  refine emitCopy_load_wp (vsLocal := vsL3) (norm0? := none) hS3.1 hS3.2
    (norm0_none_ok _) hlv3 fun vs4 => ?_
  let vsL4 := (⟨i64, v3⟩ :: vs4) ++ vsL3
  have hV0_4 := vs_lift_lvl (⟨i64, v3⟩ :: vs4) vsL3 hV0_3.1 hV0_3.2
  have hV1_4 := vs_lift_lvl (⟨i64, v3⟩ :: vs4) vsL3 hV1_3.1 hV1_3.2
  have hV2_4 := vs_lift_lvl (⟨i64, v3⟩ :: vs4) vsL3 hV2_3.1 hV2_3.2
  have hV3_4 := vs_var0_lvl vs4 vsL3 v3
  have hEq4 : vsL4 = ((⟨i64, v3⟩ :: vs4) ++ (⟨i64, v2⟩ :: vs3) ++
      (⟨i64, v1⟩ :: vs2) ++ (⟨i64, v0⟩ :: vs1)) ++ vsLocal := by
    simp only [vsL4, vsL3, vsL2, vsL1, List.append_assoc]
  have hD4 := hEq4 ▸ vs_lift_lvl _ vsLocal hDstLt hDstVal
  have hDN4 := hEq4 ▸ vs_lift_lvl_norm _ vsLocal hDN
  rw [list_len_push_app]
  refine emitCopy_store_wp (vsLocal := vsL4) hD4.1 hD4.2 hDN4 hV0_4.1 hV0_4.2 hDom hst0
    h8B hBnd64 fun vs5 => ?_
  rw [hi64B]
  let vsL5 := vs5 ++ vsL4
  have hD5 := vs_lift_lvl vs5 vsL4 hD4.1 hD4.2
  have hV1_5 := vs_lift_lvl vs5 vsL4 hV1_4.1 hV1_4.2
  have hV2_5 := vs_lift_lvl vs5 vsL4 hV2_4.1 hV2_4.2
  have hV3_5 := vs_lift_lvl vs5 vsL4 hV3_4.1 hV3_4.2
  refine emitCopy_store_wp (vsLocal := vsL5) (norm0? := none) hD5.1 hD5.2
    (norm0_none_ok _) hV1_5.1 hV1_5.2 hDom hst1 h16B hBnd64
    fun vs6 => ?_
  rw [hi64B, show byteOff + 8 + 8 = byteOff + 16 by omega]
  let vsL6 := vs6 ++ vsL5
  have hD6 := vs_lift_lvl vs6 vsL5 hD5.1 hD5.2
  have hV2_6 := vs_lift_lvl vs6 vsL5 hV2_5.1 hV2_5.2
  have hV3_6 := vs_lift_lvl vs6 vsL5 hV3_5.1 hV3_5.2
  refine emitCopy_store_wp (vsLocal := vsL6) (norm0? := none) hD6.1 hD6.2
    (norm0_none_ok _) hV2_6.1 hV2_6.2 hDom hst2 h24B hBnd64
    fun vs7 => ?_
  rw [hi64B, show byteOff + 16 + 8 = byteOff + 24 by omega]
  let vsL7 := vs7 ++ vsL6
  have hD7 := vs_lift_lvl vs7 vsL6 hD6.1 hD6.2
  have hV3_7 := vs_lift_lvl vs7 vsL6 hV3_6.1 hV3_6.2
  refine emitCopy_store_wp (vsLocal := vsL7) (norm0? := none) hD7.1 hD7.2
    (norm0_none_ok _) hV3_7.1 hV3_7.2 hDom hst3 h32B hBnd64
    fun vs8 => ?_
  rw [hi64B, show byteOff + 24 + 8 = byteOff + 32 by omega]
  let vsExtraAll := vs8 ++ vs7 ++ vs6 ++ vs5 ++ (⟨i64, v3⟩ :: vs4) ++ (⟨i64, v2⟩ :: vs3) ++
    (⟨i64, v1⟩ :: vs2) ++ (⟨i64, v0⟩ :: vs1)
  have hEq8 : vs8 ++ vsL7 = vsExtraAll ++ vsLocal := by
    simp only [vsExtraAll, vsL7, vsL6, vsL5, hEq4, List.append_assoc]
  rw [hEq8, ← list_len_add_comm]
  exact hCont vsExtraAll

private theorem emitCopyChunks4_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (srcLvl dstLvl : Nat) (srcNorm0? dstNorm0? : Option (Nat × BitVec 64))
    {src0 dst0 : BitVec 64} {m0 : Mem 64} {bs : List UInt8}
    (hLoad : m0.loadBytes src0 bs.length = some bs)
    (hDom : ∀ j < bs.length, (m0.get? (dst0 + BitVec.ofNat 64 j)).isSome = true)
    (hDisj : ∀ i < bs.length, ∀ j < bs.length,
      src0 + BitVec.ofNat 64 i ≠ dst0 + BitVec.ofNat 64 j)
    (hBnd : bs.length ≤ 128) :
    ∀ (n byteOff : Nat) (cont : Nat → Nat → TFlat rs) (vsLocal : List ((t : Ty) × Val t)),
      srcLvl < vsLocal.length → vsLocal[vsLocal.length - 1 - srcLvl]? = some ⟨i64, src0⟩ →
      dstLvl < vsLocal.length → vsLocal[vsLocal.length - 1 - dstLvl]? = some ⟨i64, dst0⟩ →
      (∀ bl off0, srcNorm0? = some (bl, off0) →
        bl < vsLocal.length ∧ ∃ bv, vsLocal[vsLocal.length - 1 - bl]? = some ⟨i64,
          bv⟩ ∧ bv + off0 = src0) →
      (∀ bl off0, dstNorm0? = some (bl, off0) →
        bl < vsLocal.length ∧ ∃ bv, vsLocal[vsLocal.length - 1 - bl]? = some ⟨i64,
          bv⟩ ∧ bv + off0 = dst0) →
      byteOff + n * 32 ≤ bs.length →
      (∀ (vsExtra : List ((t : Ty) × Val t)),
        wp Γ Q X (denote Val Cont (cont (byteOff + n * 32) (vsLocal.length + vsExtra.length))
          ((vsExtra ++ vsLocal) ++ vsOuter) ls)
          (m0.storeBytes dst0 (bs.take (byteOff + n * 32)))) →
      wp Γ Q X (denote Val Cont
        (emitCopyChunks4 srcLvl dstLvl srcNorm0? dstNorm0? n byteOff vsLocal.length cont)
        (vsLocal ++ vsOuter) ls) (m0.storeBytes dst0 (bs.take byteOff))
  | 0, byteOff, cont, vsLocal, _, _, _, _, _, _, _, hCont => by
    dsimp only [emitCopyChunks4]; simpa using hCont []
  | n + 1, byteOff, cont, vsLocal, hSL, hSV, hDL, hDV, hSN, hDN, hLe, hCont => by
    dsimp only [emitCopyChunks4]
    refine emitCopyChunk4_wp hSL hSV hDL hDV hSN hDN hLoad hDom hDisj (by omega) hBnd fun vsE1 => ?_
    have hS1 := vs_lift_lvl vsE1 vsLocal hSL hSV
    have hD1 := vs_lift_lvl vsE1 vsLocal hDL hDV
    rw [list_len_add_comm]
    refine emitCopyChunks4_wp srcLvl dstLvl srcNorm0? dstNorm0? hLoad hDom hDisj hBnd
      n (byteOff + 32) cont (vsE1 ++ vsLocal) hS1.1 hS1.2 hD1.1 hD1.2
      (vs_lift_lvl_norm vsE1 vsLocal hSN) (vs_lift_lvl_norm vsE1 vsLocal hDN)
      (by omega) fun vsE2 => ?_
    have hOffEq : byteOff + 32 + n * 32 = byteOff + (n + 1) * 32 := by omega
    have hLenEq : (vsE1 ++ vsLocal).length + vsE2.length =
        vsLocal.length + (vsE2 ++ vsE1).length := by
      rw [list_len_add_comm, ← List.append_assoc vsE2, ← list_len_add_comm]
    rw [hOffEq, hLenEq, ← List.append_assoc vsE2]
    exact hCont (vsE2 ++ vsE1)

private theorem emitCopyRem64_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (srcLvl dstLvl : Nat) (srcNorm0? dstNorm0? : Option (Nat × BitVec 64))
    {src0 dst0 : BitVec 64} {m0 : Mem 64} {bs : List UInt8}
    (hLoad : m0.loadBytes src0 bs.length = some bs)
    (hDom : ∀ j < bs.length, (m0.get? (dst0 + BitVec.ofNat 64 j)).isSome = true)
    (hDisj : ∀ i < bs.length, ∀ j < bs.length,
      src0 + BitVec.ofNat 64 i ≠ dst0 + BitVec.ofNat 64 j)
    (hBnd : bs.length ≤ 128) :
    ∀ (n byteOff : Nat) (cont : Nat → Nat → TFlat rs) (vsLocal : List ((t : Ty) × Val t)),
      srcLvl < vsLocal.length → vsLocal[vsLocal.length - 1 - srcLvl]? = some ⟨i64, src0⟩ →
      dstLvl < vsLocal.length → vsLocal[vsLocal.length - 1 - dstLvl]? = some ⟨i64, dst0⟩ →
      (∀ bl off0, srcNorm0? = some (bl, off0) →
        bl < vsLocal.length ∧ ∃ bv, vsLocal[vsLocal.length - 1 - bl]? = some ⟨i64,
          bv⟩ ∧ bv + off0 = src0) →
      (∀ bl off0, dstNorm0? = some (bl, off0) →
        bl < vsLocal.length ∧ ∃ bv, vsLocal[vsLocal.length - 1 - bl]? = some ⟨i64,
          bv⟩ ∧ bv + off0 = dst0) →
      byteOff + n * 8 ≤ bs.length →
      (∀ (vsExtra : List ((t : Ty) × Val t)),
        wp Γ Q X (denote Val Cont (cont (byteOff + n * 8) (vsLocal.length + vsExtra.length))
          ((vsExtra ++ vsLocal) ++ vsOuter) ls)
          (m0.storeBytes dst0 (bs.take (byteOff + n * 8)))) →
      wp Γ Q X (denote Val Cont
        (emitCopyRem64 srcLvl dstLvl srcNorm0? dstNorm0? n byteOff vsLocal.length cont)
        (vsLocal ++ vsOuter) ls) (m0.storeBytes dst0 (bs.take byteOff))
  | 0, byteOff, cont, vsLocal, _, _, _, _, _, _, _, hCont => by
    dsimp only [emitCopyRem64]; simpa using hCont []
  | n + 1, byteOff, cont, vsLocal, hSL, hSV, hDL, hDV, hSN, hDN, hLe, hCont => by
    have hi64B : i64.bytes = 8 := rfl
    dsimp only [emitCopyRem64]
    obtain ⟨v0, hlv0, hst0⟩ := emitCopy_slice_val (t := i64) (by decide) rfl hLoad hDisj
      (takeOff := byteOff) (off := byteOff) (by omega) (by rw [hi64B]; omega)
    refine emitCopy_load_wp hSL hSV hSN hlv0 fun vs1 => ?_
    let vsL1 := (⟨i64, v0⟩ :: vs1) ++ vsLocal
    have hD1 := vs_lift_lvl (⟨i64, v0⟩ :: vs1) vsLocal hDL hDV
    have hV0 := vs_var0_lvl vs1 vsLocal v0
    rw [list_len_push_app]
    refine emitCopy_store_wp (vsLocal := vsL1) hD1.1 hD1.2
      (vs_lift_lvl_norm (⟨i64, v0⟩ :: vs1) vsLocal hDN) hV0.1 hV0.2 hDom hst0
      (by rw [hi64B]; omega) (by omega) fun vs2 => ?_
    rw [hi64B]
    let vsL2 := vs2 ++ vsL1
    have hEq2 : vsL2 = (vs2 ++ ⟨i64, v0⟩ :: vs1) ++ vsLocal := by
      simp only [vsL2, vsL1, List.append_assoc]
    have hS2 := hEq2 ▸ vs_lift_lvl _ vsLocal hSL hSV
    have hD2 := hEq2 ▸ vs_lift_lvl _ vsLocal hDL hDV
    refine emitCopyRem64_wp srcLvl dstLvl srcNorm0? dstNorm0? hLoad hDom hDisj hBnd
      n (byteOff + 8) cont vsL2 hS2.1 hS2.2 hD2.1 hD2.2
      (hEq2 ▸ vs_lift_lvl_norm _ vsLocal hSN) (hEq2 ▸ vs_lift_lvl_norm _ vsLocal hDN)
      (by omega) fun vsE3 => ?_
    have hOffEq : byteOff + 8 + n * 8 = byteOff + (n + 1) * 8 := by omega
    have hLenEq : vsL2.length + vsE3.length =
        vsLocal.length + (vsE3 ++ (vs2 ++ ⟨i64, v0⟩ :: vs1)).length := by
      rw [list_len_add_comm, hEq2, ← List.append_assoc vsE3, ← list_len_add_comm]
    have hStackEq : vsE3 ++ vsL2 = (vsE3 ++ (vs2 ++ ⟨i64, v0⟩ :: vs1)) ++ vsLocal := by
      rw [hEq2, ← List.append_assoc]
    rw [hOffEq, hLenEq, hStackEq]
    exact hCont (vsE3 ++ (vs2 ++ ⟨i64, v0⟩ :: vs1))

private theorem constTripCount_bounds {w : Nat} {isLt : Bool} (initVal bndVal : BitVec w)
    {trip : Nat} (hTrip : ZeroPeel.constTripCount? w isLt initVal bndVal = some trip) :
    let hiCut := if isLt then bndVal.toNat else bndVal.toNat + 1
    let iTrip := initVal + BitVec.ofNat w trip
    hiCut < 2 ^ w ∧
    initVal.toNat + trip = hiCut ∧
    trip < 2 ^ w ∧
    (∀ i' : BitVec w, i'.toNat < hiCut →
      (if isLt then decide (i' < bndVal) else decide (i' ≤ bndVal)) = true) ∧
    iTrip.toNat = hiCut ∧
    ¬ ((if isLt then decide (iTrip < bndVal) else decide (iTrip ≤ bndVal)) = true) := by
  have hTripSpec :
      (isLt = false → bndVal.toNat + 1 < 2 ^ w) ∧
      (if isLt then initVal.toNat + trip = bndVal.toNat
       else initVal.toNat + trip = bndVal.toNat + 1) := by
    dsimp only [ZeroPeel.constTripCount?] at hTrip
    cases isLt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hTrip ⊢
    · split at hTrip
      · rename_i h; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
        cases hTrip; exact ⟨fun _ => h.2, by omega⟩
      · cases hTrip
    · split at hTrip
      · cases hTrip; exact ⟨fun _ => by contradiction, by omega⟩
      · cases hTrip
  let hiCut : Nat := if isLt then bndVal.toNat else bndVal.toNat + 1
  have hCutLt : hiCut < 2 ^ w := by
    dsimp only [hiCut]; cases isLt with
    | true => exact bndVal.isLt
    | false => exact hTripSpec.1 rfl
  have hSumCut : initVal.toNat + trip = hiCut := by
    dsimp only [hiCut]; cases isLt <;> simpa using hTripSpec.2
  have hTripLtW : trip < 2 ^ w := Nat.lt_of_le_of_lt (by omega) hCutLt
  have hCmpStep : ∀ i' : BitVec w, i'.toNat < hiCut →
      (if isLt then decide (i' < bndVal) else decide (i' ≤ bndVal)) = true := by
    intro i' hi; dsimp only [hiCut] at hi
    cases isLt <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hi ⊢
    · rw [BitVec.le_def]; omega
    · rw [BitVec.lt_def]; exact hi
  let iTrip := initVal + BitVec.ofNat w trip
  have hITripNat : iTrip.toNat = hiCut := by
    dsimp only [iTrip]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTripLtW, hSumCut,
      Nat.mod_eq_of_lt hCutLt]
  have hExitFalse :
      ¬ ((if isLt then decide (iTrip < bndVal) else decide (iTrip ≤ bndVal)) = true) := by
    dsimp only [hiCut] at hITripNat
    cases isLt <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hITripNat ⊢
    · rw [BitVec.le_def]; omega
    · rw [BitVec.lt_def]; omega
  exact ⟨hCutLt, hSumCut, hTripLtW, hCmpStep, hITripNat, hExitFalse⟩

private theorem mkSmallDisjointCopy_rem32_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} (iTrip : BitVec w) {fls : TFlat rs}
    {src0 dst0 : BitVec 64} {m0 : Mem 64} {bs : List UInt8}
    {srcNorm0? dstNorm0? : Option (Nat × BitVec 64)}
    {vsL2 : List ((t : Ty) × Val t)} {off2 : Nat}
    (hS2L : 1 < vsL2.length) (hS2V : vsL2[vsL2.length - 1 - 1]? = some ⟨i64, src0⟩)
    (hD2L : 2 < vsL2.length) (hD2V : vsL2[vsL2.length - 1 - 2]? = some ⟨i64, dst0⟩)
    (hSN2 : ∀ bl off0, srcNorm0? = some (bl, off0) →
      bl < vsL2.length ∧ ∃ bv, vsL2[vsL2.length - 1 - bl]? = some ⟨i64, bv⟩ ∧ bv + off0 = src0)
    (hDN2 : ∀ bl off0, dstNorm0? = some (bl, off0) →
      bl < vsL2.length ∧ ∃ bv, vsL2[vsL2.length - 1 - bl]? = some ⟨i64, bv⟩ ∧ bv + off0 = dst0)
    (hLoad : m0.loadBytes src0 bs.length = some bs)
    (hDom : ∀ j < bs.length, (m0.get? (dst0 + BitVec.ofNat 64 j)).isSome = true)
    (hDisj : ∀ i < bs.length, ∀ j < bs.length,
      src0 + BitVec.ofNat 64 i ≠ dst0 + BitVec.ofNat 64 j)
    (hBnd : bs.length ≤ 128) (hOff4 : off2 + 4 = bs.length)
    (hEnd : ∀ (vsPre : List ((t : Ty) × Val t)),
      wp Γ Q X (denote Val Cont
        (.let_ (op1 (.copy (.bits w)) (.imm iTrip))
          (shiftTFlat 1 vsPre.length (unshiftLabelsTFlat 0 fls)))
        (vsPre ++ vsOuter) lsOuter) (m0.storeBytes dst0 bs)) :
    wp Γ Q X (denote Val Cont
      (mkPtrOff 1 vsL2.length off2 (fun a d1 =>
        .load i32 a
          (mkPtrOff 2 (d1 + 1) off2 (fun b d2 =>
            .store (t := i32) (.var (d2 - 1 - d1)) b
              (.let_ (op1 (.copy (.bits w)) (.imm iTrip))
                (shiftTFlat 1 d2 (unshiftLabelsTFlat 0 fls)))) dstNorm0?)) srcNorm0?)
      (vsL2 ++ vsOuter) lsOuter) (m0.storeBytes dst0 (bs.take off2)) := by
  have hi32B : i32.bytes = 4 := rfl
  obtain ⟨v32, hlv32, hst32⟩ := emitCopy_slice_val (t := i32) (by decide) rfl hLoad hDisj
    (takeOff := off2) (off := off2) (by omega) (by rw [hi32B]; omega)
  refine emitCopy_load_wp (vsLocal := vsL2) hS2L hS2V hSN2 hlv32 fun vs3' => ?_
  let vsL3 := (⟨i32, v32⟩ :: vs3') ++ vsL2
  have hD3 := vs_lift_lvl (⟨i32, v32⟩ :: vs3') vsL2 hD2L hD2V
  have hDN3 := vs_lift_lvl_norm (⟨i32, v32⟩ :: vs3') vsL2 hDN2
  have hV32 := vs_var0_lvl vs3' vsL2 v32
  rw [list_len_push_app]
  refine emitCopy_store_wp (vsLocal := vsL3) hD3.1 hD3.2 hDN3 hV32.1 hV32.2 hDom hst32
    (by rw [hi32B]; omega) (by omega) fun vs4' => ?_
  rw [hi32B, hOff4, List.take_length]
  exact hEnd (vs4' ++ vsL3)

private theorem mkSmallDisjointCopy_body_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w trip : Nat} {iTrip : BitVec w} {st : CopyStream} {fls : TFlat rs}
    {baseVal src0 dst0 srcOff dstOff : BitVec 64} {m0 : Mem 64} {bs : List UInt8}
    (hSrc0Eq : src0 = baseVal + srcOff)
    (hDst0Eq : dst0 = baseVal + dstOff)
    (hLenN : bs.length = trip * (1 <<< st.shift))
    (hBytesLe : trip * (1 <<< st.shift) ≤ 128)
    (hLoad : m0.loadBytes src0 bs.length = some bs)
    (hDom : ∀ j < bs.length, (m0.get? (dst0 + BitVec.ofNat 64 j)).isSome = true)
    (hDisj : ∀ i < bs.length, ∀ j < bs.length,
      src0 + BitVec.ofNat 64 i ≠ dst0 + BitVec.ofNat 64 j)
    (hEnd : ∀ (vsPre : List ((t : Ty) × Val t)),
      wp Γ Q X (denote Val Cont
        (.let_ (op1 (.copy (.bits w)) (.imm iTrip))
          (shiftTFlat 1 vsPre.length (unshiftLabelsTFlat 0 fls)))
        (vsPre ++ vsOuter) lsOuter) (m0.storeBytes dst0 bs)) :
    let vs3 : List ((t : Ty) × Val t) := [⟨i64, dst0⟩, ⟨i64, src0⟩, ⟨i64, baseVal⟩]
    let nBytes := trip * (1 <<< st.shift)
    let chunks4 := nBytes / 32
    let rem64 := (nBytes % 32) / 8
    let hasRem32 := nBytes % 8 == 4
    let srcNorm0? : Option (Nat × BitVec 64) := if srcOff == 0#64 then none else some (0, srcOff)
    let dstNorm0? : Option (Nat × BitVec 64) := if dstOff == 0#64 then none else some (0, dstOff)
    wp Γ Q X (denote Val Cont
      (emitCopyChunks4 1 2 srcNorm0? dstNorm0? chunks4 0 3 fun off1 d1 =>
        emitCopyRem64 1 2 srcNorm0? dstNorm0? rem64 off1 d1 fun byteOff d =>
          if hasRem32 then
            mkPtrOff 1 d byteOff (fun a d1 =>
            .load i32 a
              (let vLvl := d1
               mkPtrOff 2 (d1 + 1) byteOff (fun b d2 =>
               .store (t := i32) (.var (d2 - 1 - vLvl)) b
                 (.let_ (op1 (.copy (.bits w)) (.imm iTrip))
                   (shiftTFlat 1 d2 (unshiftLabelsTFlat 0 fls)))) dstNorm0?)) srcNorm0?
          else
            .let_ (op1 (.copy (.bits w)) (.imm iTrip))
              (shiftTFlat 1 d (unshiftLabelsTFlat 0 fls)))
      (vs3 ++ vsOuter) lsOuter) m0 := by
  intro vs3 nBytes chunks4 rem64 hasRem32 srcNorm0? dstNorm0?
  have hSN : ∀ bl off0, srcNorm0? = some (bl, off0) →
      bl < vs3.length ∧ ∃ bv, vs3[vs3.length - 1 - bl]? = some ⟨i64, bv⟩ ∧ bv + off0 = src0 := by
    intro bl off0 h; dsimp only [srcNorm0?] at h; split at h <;> cases h
    exact ⟨by simp [vs3], baseVal, rfl, hSrc0Eq.symm⟩
  have hDN : ∀ bl off0, dstNorm0? = some (bl, off0) →
      bl < vs3.length ∧ ∃ bv, vs3[vs3.length - 1 - bl]? = some ⟨i64, bv⟩ ∧ bv + off0 = dst0 := by
    intro bl off0 h; dsimp only [dstNorm0?] at h; split at h <;> cases h
    exact ⟨by simp [vs3], baseVal, rfl, hDst0Eq.symm⟩
  have hm0Eq : m0 = m0.storeBytes dst0 (bs.take 0) := by rw [List.take_zero, storeBytes_nil]
  rw [hm0Eq]
  have hBnd128 : bs.length ≤ 128 := by omega
  have h1Lt3 : 1 < vs3.length := Nat.lt_succ_of_lt (Nat.lt_succ_self 1)
  have h2Lt3 : 2 < vs3.length := Nat.lt_succ_self 2
  have hChunksLe : 0 + chunks4 * 32 ≤ bs.length := by dsimp [chunks4, nBytes]; omega
  have hRemLe : (0 + chunks4 * 32) + rem64 * 8 ≤ bs.length := by
    dsimp [chunks4, rem64, nBytes]; omega
  refine emitCopyChunks4_wp 1 2 srcNorm0? dstNorm0? hLoad hDom hDisj hBnd128
    chunks4 0 _ vs3 h1Lt3 rfl h2Lt3 rfl hSN hDN hChunksLe fun vsE1 => ?_
  let vsL1 := vsE1 ++ vs3
  rw [list_len_add_comm]
  refine emitCopyRem64_wp 1 2 srcNorm0? dstNorm0? hLoad hDom hDisj hBnd128
    rem64 (0 + chunks4 * 32) _ vsL1
    (vs_lift_lvl vsE1 vs3 h1Lt3 rfl).1 (vs_lift_lvl vsE1 vs3 h1Lt3 rfl).2
    (vs_lift_lvl vsE1 vs3 h2Lt3 rfl).1 (vs_lift_lvl vsE1 vs3 h2Lt3 rfl).2
    (vs_lift_lvl_norm vsE1 vs3 hSN) (vs_lift_lvl_norm vsE1 vs3 hDN)
    hRemLe fun vsE2 => ?_
  let vsL2 := vsE2 ++ vsL1
  rw [list_len_add_comm]
  have hEq2 : vsL2 = (vsE2 ++ vsE1) ++ vs3 := by simp only [vsL2, vsL1, List.append_assoc]
  have hDiv4 : 4 ∣ nBytes := by
    dsimp only [nBytes]; cases hs64 : st.is64 <;> simp [CopyStream.shift, hs64]
    · exact ⟨trip, by omega⟩
    · exact ⟨2 * trip, by omega⟩
  let off2 := 0 + chunks4 * 32 + rem64 * 8
  by_cases hRem32 : hasRem32 = true
  · rw [ite_eq_left hRem32]
    have hMod4 : nBytes % 8 = 4 := beq_iff_eq.mp hRem32
    have hOff4 : off2 + 4 = bs.length := by dsimp only [off2, chunks4, rem64]; omega
    have hS2 := hEq2 ▸ vs_lift_lvl (lvl := 1) _ vs3 h1Lt3 rfl
    have hD2 := hEq2 ▸ vs_lift_lvl (lvl := 2) _ vs3 h2Lt3 rfl
    have hSN2 := vs_lift_lvl_norm (vsE2 ++ vsE1) vs3 hSN
    have hDN2 := vs_lift_lvl_norm (vsE2 ++ vsE1) vs3 hDN
    rw [← hEq2] at hSN2 hDN2
    exact mkSmallDisjointCopy_rem32_wp iTrip hS2.1 hS2.2 hD2.1 hD2.2
      hSN2 hDN2 hLoad hDom hDisj hBnd128 hOff4 hEnd
  · rw [ite_eq_right hRem32]
    have hMod0 : nBytes % 8 = 0 := by
      rcases hDiv4 with ⟨k, hk⟩
      have hNe4 : nBytes % 8 ≠ 4 := fun h4 => hRem32 (beq_iff_eq.mpr h4)
      omega
    have hOffEq : off2 = bs.length := by dsimp only [off2, chunks4, rem64]; omega
    rw [show (0 + chunks4 * 32 + rem64 * 8) = bs.length from hOffEq, List.take_length]
    exact hEnd vsL2

/-- WP soundness for `mkSmallDisjointCopy`. -/
private theorem mkSmallDisjointCopy_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} (hw : w = 32 ∨ w = 64) {isLt : Bool}
    (initVal bndVal : BitVec w) {trip : Nat} {st : CopyStream} {cs : ConcCopyStream}
    {o1 o2 : BitVec 64} {baseArg : Arg K i64} {baseA srcBaseA dstBaseA : Arg Val i64}
    {c1 c2 : BitVec 64} {fls : TFlat rs} {m0 : Mem 64} {JLoop : Cont [.bits w]}
    (hTrip : ZeroPeel.constTripCount? w isLt initVal bndVal = some trip)
    (_hTripPos : 1 ≤ trip) (hBytesLe : trip * (1 <<< st.shift) ≤ 128)
    (hEv : evalCopyStream vsOuter st = some cs)
    (hBase : denoteArg vsOuter baseArg = some baseA)
    (hSrcBase : denoteArg vsOuter st.src.base = some srcBaseA)
    (hDstBase : denoteArg vsOuter st.dst.base = some dstBaseA)
    (hSrcEq : srcBaseA.val = baseA.val + c1)
    (hDstEq : dstBaseA.val = baseA.val + c2)
    (hO1 : evalAddrSpec vsOuter st.src = some (srcBaseA.val, o1))
    (hO2 : evalAddrSpec vsOuter st.dst = some (dstBaseA.val, o2))
    (hDisj1 : trip * (1 <<< st.shift) ≤
      ((c2 + ((initVal.setWidth 64 + o2) <<< st.shift)) -
       (c1 + ((initVal.setWidth 64 + o1) <<< st.shift))).toNat)
    (hDisj2 : trip * (1 <<< st.shift) ≤
      ((c1 + ((initVal.setWidth 64 + o1) <<< st.shift)) -
       (c2 + ((initVal.setWidth 64 + o2) <<< st.shift))).toNat)
    (hJmp0 : zpJumps 0 fls = 0)
    (hJInit : JLoop (initVal, ()) m0)
    (hStep : ∀ (i' : BitVec w) (m' : Mem 64),
      (if isLt then decide (i' < bndVal) else decide (i' ≤ bndVal)) = true →
      JLoop (i', ()) m' →
      Step1Ok w false (i', ()) m' [cs] ∧
      JLoop (i' + BitVec.ofNat w 1, ()) (applyCopyBytes w false (i', ()) m' [cs] m'))
    (hExit : ∀ (i' : BitVec w) (m' : Mem 64),
      ¬ ((if isLt then decide (i' < bndVal) else decide (i' ≤ bndVal)) = true) →
      JLoop (i', ()) m' →
      wp Γ Q X (denote Val Cont fls (⟨.bits w, i'⟩ :: vsOuter) (⟨[.bits w],
        JLoop⟩ :: lsOuter)) m') :
    let srcOff := c1 + ((initVal.setWidth 64 + o1) <<< st.shift)
    let dstOff := c2 + ((initVal.setWidth 64 + o2) <<< st.shift)
    wp Γ Q X (denote Val Cont
      (mkSmallDisjointCopy w initVal trip st o1 o2 baseArg srcOff dstOff fls)
      vsOuter lsOuter) m0 := by
  intro srcOff dstOff
  have hCsEq : cs = ConcCopyStream.mk st.is64 srcBaseA.val o1 st.src.ivIdx
      dstBaseA.val o2 st.dst.ivIdx := by
    dsimp only [evalCopyStream] at hEv; rw [hO1, hO2] at hEv; cases hEv; rfl
  have hebEq : cs.elemBytes = 1 <<< st.shift := by
    rw [hCsEq]; cases hs64 : st.is64 <;> simp [ConcCopyStream.elemBytes, CopyStream.shift, hs64]
  obtain ⟨hCutLt, hSumCut, _, hCmpStep, _, hExitFalse⟩ :=
    constTripCount_bounds initVal bndVal hTrip
  let hiCut : Nat := if isLt then bndVal.toNat else bndVal.toNat + 1
  let iTrip := initVal + BitVec.ofNat w trip
  let src0 := cs.srcPtr w false (initVal, ())
  let dst0 := cs.dstPtr w false (initVal, ())
  have hInit64 : ivTupVal64 w false (initVal, ()) cs.srcIvIdx = initVal.setWidth 64 ∧
      ivTupVal64 w false (initVal, ()) cs.dstIvIdx = initVal.setWidth 64 := by
    rcases hw with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hSrc0Eq : src0 = baseA.val + srcOff := by
    dsimp only [src0, srcOff, ConcCopyStream.srcPtr]
    rw [hInit64.1, hCsEq]; dsimp only [ConcCopyStream.shift, CopyStream.shift]
    rw [hSrcEq, BitVec.add_assoc]
  have hDst0Eq : dst0 = baseA.val + dstOff := by
    dsimp only [dst0, dstOff, ConcCopyStream.dstPtr]
    rw [hInit64.2, hCsEq]; dsimp only [ConcCopyStream.shift, CopyStream.shift]
    rw [hDstEq, BitVec.add_assoc]
  have hSrc0Adj : srcBaseA.val + ((initVal.setWidth 64 + o1) <<< st.shift) = src0 := by
    rw [hSrc0Eq, hSrcEq, BitVec.add_assoc]
  have hDst0Adj : dstBaseA.val + ((initVal.setWidth 64 + o2) <<< st.shift) = dst0 := by
    rw [hDst0Eq, hDstEq, BitVec.add_assoc]
  have hDisj : ∀ i < trip * cs.elemBytes, ∀ j < trip * cs.elemBytes,
      src0 + BitVec.ofNat 64 i ≠ dst0 + BitVec.ofNat 64 j := fun i hi j hj => by
    rw [hSrc0Eq, hDst0Eq]
    exact disjoint_sameBase_bytes (hebEq ▸ hDisj1) (hebEq ▸ hDisj2) baseA.val hi hj
  obtain ⟨bs, hLoad, hLenBs, hDom, hJEnd⟩ := runSingleCopyMem_step hw cs hiCut hCutLt initVal m0
    (fun i' m' hi hJi => hStep i' m' (hCmpStep i' hi) hJi)
    trip (by omega) (hebEq ▸ hBytesLe) hDisj hJInit trip (Nat.le_refl _)
  have hLenN : bs.length = trip * (1 <<< st.shift) := by rw [hLenBs, hebEq]
  have hLoad' : m0.loadBytes src0 bs.length = some bs := by rwa [hLenBs]
  have hDom' : ∀ j < bs.length, (m0.get? (dst0 + BitVec.ofNat 64 j)).isSome = true := by
    rwa [hLenBs]
  have hDisj' : ∀ i < bs.length, ∀ j < bs.length,
      src0 + BitVec.ofNat 64 i ≠ dst0 + BitVec.ofNat 64 j := by rwa [hLenBs]
  have hEnd : ∀ (vsPre : List ((t : Ty) × Val t)),
      wp Γ Q X (denote Val Cont
        (.let_ (op1 (.copy (.bits w)) (.imm iTrip))
          (shiftTFlat 1 vsPre.length (unshiftLabelsTFlat 0 fls)))
        (vsPre ++ vsOuter) lsOuter) (m0.storeBytes dst0 bs) := by
    intro vsPre
    dsimp only [op1]; rw [denote_let_eq, denoteArgs_singleton_eq]
    have hImm : denoteArg (vsPre ++ vsOuter) (.imm iTrip : Arg K (.bits w)) = some (.imm iTrip) :=
      rfl
    rw [hImm, wp_let]; dsimp only [Op.wp]; rw [OpCode.wp_copy]
    dsimp only [vals, Arg.val, pushTup]
    have hSh := denote_shiftTFlat Val Cont (unshiftLabelsTFlat 0 fls)
      [⟨.bits w, iTrip⟩] vsPre vsOuter lsOuter
    rw [List.length_singleton, List.singleton_append, List.cons_append] at hSh
    rw [hSh]
    have hUn := denote_unshiftLabelsTFlat Val Cont JLoop fls ([⟨.bits w, iTrip⟩] ++ vsOuter)
      [] lsOuter hJmp0
    rw [List.length_nil, List.nil_append, List.nil_append, List.singleton_append] at hUn
    rw [List.nil_append, hUn]
    exact hExit iTrip (m0.storeBytes dst0 bs) hExitFalse hJEnd
  have hBody := mkSmallDisjointCopy_body_wp hSrc0Eq hDst0Eq hLenN hBytesLe hLoad' hDom' hDisj' hEnd
  dsimp only [mkSmallDisjointCopy]
  rw [wp_let_op1, hBase]; dsimp only [Op.wp]; rw [OpCode.wp_copy]
  dsimp only [vals, pushTup]
  have hSrc1 : denoteArg (⟨i64,
    baseA.val⟩ :: vsOuter) (tArgShift 1 st.src.base) = some srcBaseA := by
    simpa [tArgShift] using (denoteArg_shiftArgAbove (vsPre := []) (vsNew := [⟨i64, baseA.val⟩])
      (vsPost := vsOuter) st.src.base).trans hSrcBase
  have hDst2 : ∀ v : BitVec 64, denoteArg (⟨i64, v⟩ :: ⟨i64, baseA.val⟩ :: vsOuter)
      (tArgShift 2 st.dst.base) = some dstBaseA := fun v => by
    simpa [tArgShift] using (denoteArg_shiftArgAbove (vsPre := [])
      (vsNew := [⟨i64, v⟩, ⟨i64, baseA.val⟩]) (vsPost := vsOuter) st.dst.base).trans hDstBase
  have hBindDst : ∀ (bodyT : TFlat rs),
      wp Γ Q X (denote Val Cont bodyT ([⟨i64, dst0⟩, ⟨i64, src0⟩, ⟨i64,
        baseA.val⟩] ++ vsOuter) lsOuter) m0 →
      wp Γ Q X (denote Val Cont
      (if ((initVal.setWidth 64 + o2) <<< st.shift == 0#64) = true then
        .let_ (op1 (.copy i64) (tArgShift 2 st.dst.base)) bodyT
      else .let_ (op2 (.add i64) (tArgShift 2 st.dst.base) (.imm ((initVal.setWidth 64 +
        o2) <<< st.shift))) bodyT)
      (⟨i64, src0⟩ :: ⟨i64, baseA.val⟩ :: vsOuter) lsOuter) m0 := by
    intro bodyT hB
    split
    · next hZ =>
      have hZ' : (initVal.setWidth 64 + o2) <<< st.shift = 0#64 := beq_iff_eq.mp hZ
      rw [wp_let_op1, hDst2 src0]; dsimp only [Op.wp]; rw [OpCode.wp_copy]
      dsimp only [vals, pushTup]
      have hEq : dstBaseA.val = dst0 := by rw [← hDst0Adj, hZ', BitVec.add_zero]
      rw [hEq]; exact hB
    · rw [wp_let_op2, hDst2 src0]
      dsimp only [denoteArg]
      rw [OpCode.wp_add]
      dsimp only [Ty.hasFloat, lift2, Arg.val, pushTup]
      rw [ite_eq_right Bool.false_ne_true]
      change wp Γ Q X (denote Val Cont bodyT (⟨i64,
        dstBaseA.val + ((initVal.setWidth 64 + o2) <<< st.shift)⟩ :: _) _) m0
      rw [hDst0Adj]; exact hB
  split
  · next hZ =>
    have hZ' : (initVal.setWidth 64 + o1) <<< st.shift = 0#64 := beq_iff_eq.mp hZ
    rw [wp_let_op1, hSrc1]; dsimp only [Op.wp]; rw [OpCode.wp_copy]
    dsimp only [vals, pushTup]
    have hEq : srcBaseA.val = src0 := by rw [← hSrc0Adj, hZ', BitVec.add_zero]
    rw [hEq]; exact hBindDst _ hBody
  · rw [wp_let_op2, hSrc1]
    dsimp only [denoteArg]
    rw [OpCode.wp_add]
    dsimp only [Ty.hasFloat, lift2, Arg.val, pushTup]
    rw [ite_eq_right Bool.false_ne_true]
    change wp Γ Q X (denote Val Cont _ (⟨i64,
      srcBaseA.val + ((initVal.setWidth 64 + o1) <<< st.shift)⟩ :: _) _) m0
    rw [hSrc0Adj]; exact hBindDst _ hBody

private theorem trySmallDisjointCopy_step_disj {w trip : Nat} (iv i' : BitVec w)
    {st : CopyStream} {cs : ConcCopyStream}
    {baseVal srcBaseVal dstBaseVal c1 c2 o1 o2 : BitVec 64}
    (hCs : cs = { is64 := st.is64, srcBase := srcBaseVal, srcOff := o1, srcIvIdx := st.src.ivIdx,
                  dstBase := dstBaseVal, dstOff := o2, dstIvIdx := st.dst.ivIdx })
    (hSrcEq : srcBaseVal = baseVal + c1) (hDstEq : dstBaseVal = baseVal + c2)
    (hTripPos : 1 ≤ trip)
    (hDisj1 : trip * (1 <<< st.shift) ≤
      ((c2 + ((iv.setWidth 64 + o2) <<< st.shift)) -
       (c1 + ((iv.setWidth 64 + o1) <<< st.shift))).toNat)
    (hDisj2 : trip * (1 <<< st.shift) ≤
      ((c1 + ((iv.setWidth 64 + o1) <<< st.shift)) -
       (c2 + ((iv.setWidth 64 + o2) <<< st.shift))).toNat) :
    ∀ s ∈ [cs], RangeDisjFrom (stepDstRanges w false (i', ()) [cs])
      (s.srcPtr w false (i', ())) s.elemBytes := by
  intro s hs p hp a ha b hb
  simp only [List.mem_singleton] at hs; subst hs
  simp only [stepDstRanges, List.map_cons, List.map_nil, List.mem_singleton] at hp
  subst hp
  have hPtrDiff : s.dstPtr w false (i', ()) - s.srcPtr w false (i', ()) =
      (c2 + ((iv.setWidth 64 + o2) <<< st.shift)) -
      (c1 + ((iv.setWidth 64 + o1) <<< st.shift)) := by
    have hIvEq : ivTupVal64 w false (i', ()) s.srcIvIdx =
        ivTupVal64 w false (i', ()) s.dstIvIdx := by
      dsimp [ivTupVal64, ivTupVal]
    have hShAdd : ∀ a b : BitVec 64,
        (a + b) <<< st.shift = (a <<< st.shift) + (b <<< st.shift) := fun a b => by
      rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow,
        BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_mul]
    dsimp only [ConcCopyStream.dstPtr, ConcCopyStream.srcPtr]
    rw [hIvEq, hCs]; dsimp only [ConcCopyStream.shift, CopyStream.shift]
    rw [hSrcEq, hDstEq]
    have hSh1 := hShAdd (ivTupVal64 w false (i', ()) st.dst.ivIdx) o2
    have hSh2 := hShAdd (ivTupVal64 w false (i', ()) st.dst.ivIdx) o1
    have hSh3 := hShAdd (iv.setWidth 64) o2
    have hSh4 := hShAdd (iv.setWidth 64) o1
    dsimp only [CopyStream.shift] at hSh1 hSh2 hSh3 hSh4
    rw [hSh1, hSh2, hSh3, hSh4]
    generalize ivTupVal64 w false (i',
      ()) st.dst.ivIdx <<< (if st.is64 = true then 3 else 2) = x1
    generalize iv.setWidth 64 <<< (if st.is64 = true then 3 else 2) = x2
    generalize o1 <<< (if st.is64 = true then 3 else 2) = y1
    generalize o2 <<< (if st.is64 = true then 3 else 2) = y2
    have hCancel : ∀ a b c : BitVec 64, (a + b) - (a + c) = b - c := fun a b c => by
      rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg (-a) c,
        BitVec.add_assoc, bv64_add_left_comm b (-a) (-c), ← BitVec.add_assoc a (-a),
        ← BitVec.sub_eq_add_neg a a, BitVec.sub_self, BitVec.zero_add,
        ← BitVec.sub_eq_add_neg]
    rw [BitVec.add_assoc baseVal, BitVec.add_assoc baseVal, hCancel]
    rw [bv64_add_left_comm c2 x1 y2, bv64_add_left_comm c1 x1 y1, hCancel]
    rw [bv64_add_left_comm c2 x2 y2, bv64_add_left_comm c1 x2 y1, hCancel]
  have hEbLe : s.elemBytes ≤ trip * s.elemBytes := Nat.le_mul_of_pos_left _ hTripPos
  have hebEq' : s.elemBytes = 1 <<< st.shift := by
    rw [hCs]; cases hs64 : st.is64 <;> simp [ConcCopyStream.elemBytes, CopyStream.shift, hs64]
  have hTripEb : trip * s.elemBytes = trip * (1 <<< st.shift) := by rw [hebEq']
  have h1' : s.elemBytes ≤ (s.dstPtr w false (i', ()) - s.srcPtr w false (i', ())).toNat := by
    rw [hPtrDiff]; omega
  have h2' : s.elemBytes ≤ (s.srcPtr w false (i', ()) - s.dstPtr w false (i', ())).toNat := by
    have hNeg : s.srcPtr w false (i', ()) - s.dstPtr w false (i', ()) =
        (c1 + ((iv.setWidth 64 + o1) <<< st.shift)) -
        (c2 + ((iv.setWidth 64 + o2) <<< st.shift)) := by
      rw [← bv64_neg_sub (s.dstPtr w false (i', ())) (s.srcPtr w false (i', ())),
        hPtrDiff, bv64_neg_sub]
    rw [hNeg]; omega
  have := disjoint_sameBase_bytes h1' h2' 0#64 ha hb
  simpa using this

/-- WP soundness for `trySmallDisjointCopy` on a single-stream matched copy loop. -/
public theorem trySmallDisjointCopy_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv}
    {is32 isLt : Bool} {ivIdx : Nat}
    {initArg bnd : Arg K (.bits (if is32 then 32 else 64))} {st : CopyStream}
    {body res : TFlat rs} {m0 : Mem 64}
    {GOuter : List Ty}
    (hCtxV : CtxTypes GOuter vsOuter)
    (hC : ZeroPeel.ConstEnvMatch vsOuter cenv)
    (hB : BaseOffEnvMatch vsOuter benv)
    (hSrcWf : checkArg GOuter i64 st.src.base = true)
    (hDstWf : checkArg GOuter i64 st.dst.base = true)
    (hm : matchCopyBody is32 false #[] body =
      some (mkCopyBound is32 isLt ivIdx bnd, [st], none))
    (ht : trySmallDisjointCopy cenv benv (if is32 then 32 else 64) isLt initArg bnd st body =
      some res)
    (hwp : wp Γ Q X (denote Val Cont
      (.group (sig := [[.bits (if is32 then 32 else 64)]]) (.cons body .nil)
        (.jump (ts := [.bits (if is32 then 32 else 64)]) 0 (initArg, ())))
      vsOuter lsOuter) m0) :
    wp Γ Q X (denote Val Cont res vsOuter lsOuter) m0 := by
  let w := if is32 then 32 else 64
  have hwEq : w = 32 ∨ w = 64 := by dsimp [w]; cases is32 <;> simp
  obtain ⟨hJmp0, iv, bv, k, c1, c2, o1, o2, trip, hResI, hResB, hRes1, hRes2, hO1, hO2, hTrip,
    hTripPos, _, hBytesLe, hDisj1, hDisj2, rfl⟩ := trySmallDisjointCopy_eq_some ht
  obtain ⟨initA, hdInit, hIV⟩ := ZeroPeel.resolveConstVal_correct hC initArg iv hResI
  obtain ⟨bndA, hdBnd, hBV⟩ := ZeroPeel.resolveConstVal_correct hC bnd bv hResB
  obtain ⟨srcBaseA, hdSrcBase⟩ :=
    Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hSrcWf)
  obtain ⟨dstBaseA, hdDstBase⟩ :=
    Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hDstWf)
  obtain ⟨_, baseA, hdBase, hSrcEq⟩ := resolveBaseOff_correct hB hdSrcBase hRes1
  obtain ⟨_, baseA2, hdBase2, hDstEq⟩ := resolveBaseOff_correct hB hdDstBase hRes2
  rw [hdBase] at hdBase2; cases hdBase2
  have hEvalO : ∀ (a : AddrSpec) (ba : Arg Val i64) (o : BitVec 64),
      denoteArg vsOuter a.base = some ba →
      (match a.off? with
        | none => some 0#64
        | some oa => ZeroPeel.resolveConstVal cenv oa) = some o →
      evalAddrSpec vsOuter a = some (ba.val, o) := by
    intro a ba o hba ho
    cases hOpt : a.off? with
    | none => rw [hOpt] at ho; cases ho; simp [evalAddrSpec, hba, hOpt]
    | some oa =>
      rw [hOpt] at ho
      obtain ⟨oaV, hdaO, hvo⟩ := ZeroPeel.resolveConstVal_correct hC oa o ho
      simp [evalAddrSpec, hba, hOpt, hdaO, hvo]
  have hEvSrc := hEvalO st.src srcBaseA o1 hdSrcBase hO1
  have hEvDst := hEvalO st.dst dstBaseA o2 hdDstBase hO2
  let cs : ConcCopyStream :=
    { is64 := st.is64, srcBase := srcBaseA.val, srcOff := o1, srcIvIdx := st.src.ivIdx,
      dstBase := dstBaseA.val, dstOff := o2, dstIvIdx := st.dst.ivIdx }
  have hEvSt : evalCopyStream vsOuter st = some cs := by
    dsimp only [evalCopyStream]; rw [hEvSrc, hEvDst]; rfl
  have hEvSts : evalCopyStreams vsOuter [st] = some [cs] := by
    dsimp only [evalCopyStreams]; rw [hEvSt]; rfl
  -- Unfold `.group` lfp from `hwp`
  have hG := ctx_diagV_of_vs (vs := vsOuter); have hD := ctx_monoD_of_ls (ls := lsOuter)
  have hRelV := ctxRel_refl_vs (vs := vsOuter); have hRelL := ctxRel_refl_ls (ls := lsOuter)
  let bodies : Tup Cont [[.bits w]] → Blocks Val Cont rs [[.bits w]] := fun Js =>
    denoteB Val Cont (.cons (ts := [.bits w]) body .nil) vsOuter (pushTup Js lsOuter)
  have hWfB (Js₁ Js₂ : Tup Cont [[.bits w]]) :
      WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vsOuter)
        (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) lsOuter)
        (bodies Js₁) (bodies Js₂) :=
    denoteB_wf (.cons (ts := [.bits w]) body .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  rw [denote_group_eq] at hwp
  rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := [.bits w]) 0 (initArg, ())) hRelV
      (ctxRel_pushTup Js₁ Js₂ hRelL))] at hwp
  let JLoop : Cont [.bits w] := (lfp Γ Q X bodies).fst
  have hPushJs : pushTup (lfp Γ Q X bodies) lsOuter = ⟨[.bits w], JLoop⟩ :: lsOuter := by
    cases hEq : lfp Γ Q X bodies with
    | mk jl u => cases u; dsimp only [JLoop]; rw [hEq]; rfl
  have hJInit : JLoop (iv, ()) m0 := by
    rw [hPushJs, denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hdInit] at hwp
    rw [← hIV]; simpa [wp_jump, vals] using hwp
  have hBodyStep : ∀ (i' : BitVec w) (m' : Mem 64), JLoop (i', ()) m' →
      wp Γ Q X (denote Val Cont body (⟨.bits w, i'⟩ :: vsOuter)
        (⟨[.bits w], JLoop⟩ :: lsOuter)) m' := by
    intro i' m' hJi
    have hUnr := lfp_unroll_single hG hD hWfB (i', ()) m' hJi
    change wp Γ Q X ((denoteB Val Cont (.cons (ts := [.bits w]) body .nil) vsOuter
      (pushTup (lfp Γ Q X bodies) lsOuter)).get Member.here (i', ())) m' at hUnr
    rwa [hPushJs, denoteB_cons_eq] at hUnr
  have hStep : ∀ (i' : BitVec w) (m' : Mem 64),
      (if isLt then decide (i' < bv) else decide (i' ≤ bv)) = true →
      JLoop (i', ()) m' →
      Step1Ok w false (i', ()) m' [cs] ∧
      JLoop (i' + BitVec.ofNat w 1, ()) (applyCopyBytes w false (i', ()) m' [cs] m') := by
    intro i' m' hCmp hJi
    have hDisj1Step := trySmallDisjointCopy_step_disj iv i' rfl hSrcEq hDstEq hTripPos hDisj1 hDisj2
    have hRes := matchCopyBody_spec (vsLocal := []) (env := #[]) (is32 := is32)
      (isTwo := false) (ivIdx := ivIdx) (ivs := (i', ())) (cAll := [cs]) (poison? := none)
      hdBnd (by simpa [ivTupVal, hBV] using hCmp) hDisj1Step symEnvMatch_empty hEvSts hm
      (by simpa [pushTup, ivSig, w] using hBodyStep i' m' hJi)
    rw [applyCopyPoisonBytes_none] at hRes
    exact ⟨hRes.1, by simpa [ivTupAdd] using hRes.2⟩
  have hExit : ∀ (i' : BitVec w) (m' : Mem 64),
      ¬ ((if isLt then decide (i' < bv) else decide (i' ≤ bv)) = true) →
      JLoop (i', ()) m' →
      wp Γ Q X (denote Val Cont (ZeroPeel.stripJnzFalse body)
        (⟨.bits w, i'⟩ :: vsOuter) (⟨[.bits w], JLoop⟩ :: lsOuter)) m' := by
    intro i' m' hNotCmp hJi
    exact matchCopyBody_stripJnzFalse_wp (vsLocal := []) (env := #[]) (is32 := is32)
      (isTwo := false) (ivIdx := ivIdx) (ivs := (i', ())) (poison? := none)
      hdBnd (by simpa [ivTupVal, hBV] using hNotCmp) symEnvMatch_empty hm
      (by simpa [pushTup, ivSig, w] using hBodyStep i' m' hJi)
  exact mkSmallDisjointCopy_wp hwEq iv bv hTrip hTripPos hBytesLe hEvSt hdBase
    hdSrcBase hdDstBase hSrcEq hDstEq hEvSrc hEvDst hDisj1 hDisj2 hJmp0 hJInit
    hStep hExit

/-! ## Section 4: Post-`Canon` Small Constant-Trip Fill WP -/

private theorem mkNormSmallFill_rem_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {w trip n64 k64 rem : Nat} {iTrip : BitVec w} {sc : ZeroPeel.ScalarStream}
    {baseVal ptr0 : BitVec 64} {body : TFlat rs} {m : Mem 64}
    (hkEq8 : k64 * sc.tAtom.bytes = 8)
    (hSplitTrip : n64 * k64 + rem = trip)
    (hBndSc : trip * sc.tAtom.bytes ≤ 2 ^ 64)
    (hOkAll : ∀ j < trip, storeOk m sc.tAtom (ptr0 + BitVec.ofNat 64 (sc.tAtom.bytes * j)))
    (hEndRun : ∀ (vsPre : List ((t : Ty) × Val t)),
      wp Γ Q X (denote Val Cont
        (TFlat.let_ (op1 (.copy (.bits w)) (.imm iTrip))
          (shiftTFlat 1 vsPre.length (unshiftLabelsTFlat 0 (stripJnzFalse body))))
        (vsPre ++ vs) ls) (m.storeBytes ptr0 (List.replicate trip sc.atomBytes).flatten))
    (vsEx1 : List ((t : Ty) × Val t))
    (hPtr1 : lookupV ((vsEx1 ++ [⟨i64, ptr0⟩, ⟨i64, baseVal⟩]) ++ vs) i64 vsEx1.length =
      some ptr0) :
    let mem1 := m.storeBytes ptr0 (List.replicate (n64 * k64) sc.atomBytes).flatten
    ∀ (tRem : Ty) (vRem : Val tRem) (stride : Nat),
      (⟨sc.tAtom, sc.fillAtom⟩ : (u : Ty) × Val u) = ⟨tRem, vRem⟩ →
      stride = tRem.bytes →
      wp Γ Q X (denote Val Cont
        (mkConstStoreRun tRem vRem stride rem vsEx1.length (n64 * 8) fun p2 _ =>
          TFlat.let_ (op1 (.copy (.bits w)) (.imm iTrip))
            (shiftTFlat 1 (2 + p2) (unshiftLabelsTFlat 0 (stripJnzFalse body))))
        ((vsEx1 ++ [⟨i64, ptr0⟩, ⟨i64, baseVal⟩]) ++ vs) ls) mem1 := by
  intro mem1 tRem vRem stride hSig hStr
  subst hStr
  obtain ⟨hTBytes, hAbEq⟩ := sigma_atom_bytes_eq hSig
  have hBytesPosR : 0 < tRem.bytes := by rw [← hTBytes]; exact sc.bytes_pos
  have hn64Mul : n64 * k64 ≤ trip := by omega
  have hn64B : n64 * 8 = (n64 * k64) * sc.tAtom.bytes := by rw [← hkEq8, Nat.mul_assoc]
  have hMem1Dom : ∀ j < (List.replicate (n64 * k64) sc.atomBytes).flatten.length,
      (m.get? (ptr0 + BitVec.ofNat 64 j)).isSome = true := by
    intro j hj
    have hjLen : (List.replicate (n64 * k64) sc.atomBytes).flatten.length =
        (n64 * k64) * sc.tAtom.bytes := by
      rw [length_flatten_replicate, sc.atomBytes_length]
    rw [hjLen] at hj
    have hq : j / sc.tAtom.bytes < n64 * k64 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have h0 := (storeOk_iff_forall_mem m sc.tAtom _).1
      (hOkAll _ (Nat.lt_of_lt_of_le hq hn64Mul)) (j % sc.tAtom.bytes) (Nat.mod_lt _ sc.bytes_pos)
    have hsp : sc.tAtom.bytes * (j / sc.tAtom.bytes) + j % sc.tAtom.bytes = j :=
      Nat.div_add_mod j sc.tAtom.bytes
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, hsp] at h0
  have hOkRem : ∀ j < rem,
      storeOk mem1 tRem (ptr0 + BitVec.ofNat 64 (n64 * 8 + tRem.bytes * j)) := by
    intro j hj
    rw [storeOk_storeBytes_iff m ptr0 _ hMem1Dom]
    rw [storeOk_iff_forall_mem, ← hTBytes, ← storeOk_iff_forall_mem]
    rw [hn64B, Nat.mul_comm (n64 * k64) sc.tAtom.bytes, ← Nat.mul_add]
    exact hOkAll (n64 * k64 + j) (by rw [← hSplitTrip]; omega)
  have hBndR : n64 * 8 + rem * tRem.bytes ≤ 2 ^ 64 := by
    rw [hn64B, hTBytes, ← Nat.add_mul, hSplitTrip, ← hTBytes]; exact hBndSc
  refine mkConstStoreRun_wp tRem vRem tRem.bytes rfl hBytesPosR rem vsEx1.length (n64 * 8)
    ((vsEx1 ++ [⟨i64, ptr0⟩, ⟨i64, baseVal⟩]) ++ vs) ls hPtr1 hBndR hOkRem _ ?_
  intro extra2
  have hAbR : Int.toBytes tRem.bytes
      (BitVec.setWidth (8 * tRem.bytes) (toBits tRem vRem)).toInt = sc.atomBytes := by
    simpa [ScalarStream.atomBytes] using hAbEq.symm
  rw [hAbR]
  have hLen1 : (List.replicate (n64 * k64) sc.atomBytes).flatten.length = n64 * 8 := by
    rw [length_flatten_replicate, sc.atomBytes_length, Nat.mul_assoc, hkEq8]
  have hLB : (List.replicate (n64 * k64) sc.atomBytes).flatten.length +
      (List.replicate rem sc.atomBytes).flatten.length ≤ 2 ^ 64 := by
    rw [hLen1, length_flatten_replicate, sc.atomBytes_length, hTBytes]; exact hBndR
  dsimp only [mem1]
  rw [← hLen1, storeBytes_append _ _ _ _ hLB, ← List.flatten_append, ← list_replicate_add,
    hSplitTrip]
  have hL : 2 + (vsEx1.length + extra2.length) =
      (extra2 ++ vsEx1 ++ [(⟨i64, ptr0⟩ : (t : Ty) × Val t), ⟨i64, baseVal⟩]).length := by
    simp; omega
  rw [hL, show extra2 ++ (vsEx1 ++ [⟨i64, ptr0⟩, ⟨i64, baseVal⟩] ++ vs) =
      (extra2 ++ vsEx1 ++ [⟨i64, ptr0⟩, ⟨i64, baseVal⟩]) ++ vs by simp [List.append_assoc]]
  exact hEndRun (extra2 ++ vsEx1 ++ [⟨i64, ptr0⟩, ⟨i64, baseVal⟩])

private theorem mkNormSmallFill_succ_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {trip r k64 : Nat} {st : ZeroPeel.StoreSpec} {sc : ZeroPeel.ScalarStream}
    {baseVal constOff : BitVec 64} {m : Mem 64} (remCont : Nat → Nat → TFlat rs)
    (hBaseOff : sc.baseA.val = baseVal + constOff)
    (hShEq : sc.sh = st.shift) (hFillEq : sc.fill64 = st.fill64)
    (hk64Def : k64 = 8 >>> st.shift)
    (hkEq8 : k64 * sc.tAtom.bytes = 8)
    (hn64 : trip / k64 = r + 1)
    (hBndSc : trip * sc.tAtom.bytes ≤ 2 ^ 64)
    (hOkAll : ∀ j < trip,
      storeOk m sc.tAtom (sc.baseA.val + BitVec.ofNat 64 (sc.tAtom.bytes * j)))
    (hRem : ∀ (extra1 : List ((t : Ty) × Val t)),
      let ptrEntry : (t : Ty) × Val t := ⟨i64, sc.baseA.val⟩
      lookupV (((extra1 ++ [ptrEntry]) ++ [ptrEntry, ⟨i64, baseVal⟩]) ++ vs)
        i64 (extra1 ++ [ptrEntry]).length = some sc.baseA.val →
      wp Γ Q X (denote Val Cont (remCont (1 + extra1.length) ((r + 1) * 8))
        (((extra1 ++ [ptrEntry]) ++ [ptrEntry, ⟨i64, baseVal⟩]) ++ vs) ls)
        (m.storeBytes sc.baseA.val (List.replicate ((r + 1) * k64) sc.atomBytes).flatten)) :
    wp Γ Q X (denote Val Cont
      (.let_ (op2 (.sub i64) (.var 1) (.imm (-constOff)))
        (.store (t := i64) (.imm st.fill64) (.var 0)
          (mkConstStoreRun i64 st.fill64 8 r 1 8 remCont)))
      (⟨i64, sc.baseA.val⟩ :: ⟨i64, baseVal⟩ :: vs) ls) m := by
  let ptr0 := sc.baseA.val
  let n64 := r + 1
  have hn64Mul : n64 * k64 ≤ trip := by
    have := Nat.mul_div_le trip k64
    rw [Nat.mul_comm, hn64] at this; exact this
  have hOkWide : ∀ j < n64, storeOk m i64 (ptr0 + BitVec.ofNat 64 (0 + 8 * j)) := by
    simpa only [Nat.zero_add] using storeOk_split_8 m sc.tAtom ptr0 n64 k64 hkEq8 sc.bytes_pos
      (fun j hj => hOkAll j (Nat.lt_of_lt_of_le hj hn64Mul))
  have hOk0 : storeOk m i64 ptr0 := by simpa using hOkWide 0 (by omega)
  rw [wp_let_op2]
  have hVar1 : denoteArg (⟨i64, ptr0⟩ :: ⟨i64, baseVal⟩ :: vs) (.var 1) =
      some (.var (t := i64) baseVal) := by
    dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
  rw [hVar1]
  dsimp only [denoteArg]
  rw [OpCode.wp_sub]
  dsimp only [Ty.hasFloat, lift2, arg_val_var, pushTup]
  rw [ite_eq_right Bool.false_ne_true]
  change wp Γ Q X (denote Val Cont _
    (⟨i64, baseVal - -constOff⟩ :: ⟨i64, ptr0⟩ :: ⟨i64, baseVal⟩ :: vs) ls) m
  have hSubPtr : baseVal - -constOff = ptr0 := by
    rw [BitVec.sub_neg, ← hBaseOff]
  rw [hSubPtr, denote_store_eq]
  have hVar0 : denoteArg (⟨i64, ptr0⟩ :: ⟨i64, ptr0⟩ :: ⟨i64, baseVal⟩ :: vs) (.var 0) =
      some (.var (t := i64) ptr0) := by
    dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
  rw [hVar0]; dsimp only [denoteArg, wp, arg_val_var, Arg.val]
  refine ⟨hOk0, ?_⟩
  let wBytes :=
    Int.toBytes i64.bytes (BitVec.setWidth (8 * i64.bytes) (toBits i64 st.fill64)).toInt
  have hSt0Eq : storeMem m i64 ptr0 st.fill64 = m.storeBytes ptr0 wBytes := by
    dsimp only [storeMem, wBytes]; rw [mem_storeInt_def]
  have hWBytesEq : wBytes = (List.replicate k64 sc.atomBytes).flatten := by
    dsimp only [wBytes]
    rw [hk64Def]
    have hSw : BitVec.setWidth (8 * i64.bytes) (toBits i64 st.fill64) = st.fill64 := rfl
    rw [hSw, ← hFillEq]
    change Int.toBytes 8 sc.fill64.toInt = _
    rw [← sc.hWideBytes, ← hShEq]; rfl
  have hWLen : wBytes.length = 8 := by rw [hWBytesEq, length_flatten_replicate,
    sc.atomBytes_length, hkEq8]
  have hDom0 : ∀ q, ((m.storeBytes ptr0 wBytes).get? q).isSome = (m.get? q).isSome :=
    fun q => storeBytes_preserves_dom m ptr0 wBytes (fun j hj =>
      (storeOk_iff_forall_mem m i64 ptr0).1 hOk0 j (by
        have : i64.bytes = 8 := rfl; rw [this]; omega)) q
  have hOkR : ∀ j < r,
      storeOk (storeMem m i64 ptr0 st.fill64) i64 (ptr0 + BitVec.ofNat 64 (8 + 8 * j)) := by
    intro j hj
    rw [hSt0Eq, storeOk_iff_forall_mem]; intro q hq
    rw [hDom0]
    have hW := (storeOk_iff_forall_mem m i64 _).1 (hOkWide (j + 1) (by omega)) q hq
    simpa [Nat.zero_add, Nat.mul_add, Nat.add_comm, BitVec.add_assoc] using hW
  have hBndR : 8 + r * 8 ≤ 2 ^ 64 := by
    have hEq8 : 8 + r * 8 = (n64 * k64) * sc.tAtom.bytes := by
      rw [Nat.mul_assoc, hkEq8]; dsimp [n64]; omega
    exact hEq8 ▸ Nat.le_trans (Nat.mul_le_mul_right sc.tAtom.bytes hn64Mul) hBndSc
  have hPtr1' : lookupV (⟨i64, ptr0⟩ :: ⟨i64, ptr0⟩ :: ⟨i64, baseVal⟩ :: vs) i64 1 = some ptr0 := by
    dsimp [lookupV, listGet?]; rw [castTy_self]
  refine mkConstStoreRun_wp i64 st.fill64 8 rfl (by decide) r 1 8
    (⟨i64, ptr0⟩ :: ⟨i64, ptr0⟩ :: ⟨i64, baseVal⟩ :: vs) ls hPtr1' hBndR hOkR _ ?_
  intro extra1
  have hMemAfter : (storeMem m i64 ptr0 st.fill64).storeBytes (ptr0 + BitVec.ofNat 64 8)
      (List.replicate r wBytes).flatten =
      m.storeBytes ptr0 (List.replicate (n64 * k64) sc.atomBytes).flatten := by
    rw [hSt0Eq, ← hWLen, storeBytes_append m ptr0 wBytes (List.replicate r wBytes).flatten (by
      rw [hWLen, length_flatten_replicate, hWLen]; exact hBndR)]
    rw [← List.flatten_cons, ← List.replicate_succ, show r + 1 = n64 from rfl, hWBytesEq,
      flatten_replicate_flatten]
  rw [hMemAfter]
  let ptrEntry : (t : Ty) × Val t := ⟨i64, ptr0⟩
  have hPtrEx : lookupV (((extra1 ++ [ptrEntry]) ++ [ptrEntry, ⟨i64, baseVal⟩]) ++ vs)
      i64 (extra1 ++ [ptrEntry]).length = some ptr0 := by
    rw [List.append_assoc, List.append_assoc]
    simpa using (lookupV_append_extra (extra1 ++ [ptrEntry])
      (ptrEntry :: ⟨i64, baseVal⟩ :: vs) (t := i64) (idx := 0)).trans
      (by dsimp [ptrEntry, lookupV, listGet?]; rw [castTy_self])
  have hOffEx : 8 + r * 8 = n64 * 8 := by dsimp [n64]; omega
  have hStackEq : extra1 ++ ptrEntry :: ptrEntry :: ⟨i64, baseVal⟩ :: vs =
      ((extra1 ++ [ptrEntry]) ++ [ptrEntry, ⟨i64, baseVal⟩]) ++ vs := by
    simp [List.append_assoc]
  rw [hStackEq, hOffEx]
  exact hRem extra1 hPtrEx

/-- Dispatch `match st.shift` remainder cases cleanly for `mkNormSmallFill_wp`. -/
private theorem mkNormSmallFill_rem_dispatch {rs : List Ty} {st : ZeroPeel.StoreSpec}
    {fillAtom : Sigma Val} (step : (t : Ty) → Val t → Nat → TFlat rs) (P : TFlat rs → Prop)
    (hSpF :
      (st.shift = 0 → fillAtom = ⟨.bits 8, st.fill64.setWidth 8⟩) ∧
      (st.shift = 1 → fillAtom = ⟨.bits 16, st.fill64.setWidth 16⟩) ∧
      (st.shift = 2 → fillAtom = ⟨.bits 32, st.fill64.setWidth 32⟩) ∧
      (st.shift ≥ 3 → st.shift = 3 ∧ fillAtom = ⟨i64, st.fill64⟩))
    (hRem : ∀ (t : Ty) (fv : Val t) (sz : Nat),
      fillAtom = ⟨t, fv⟩ → sz = t.bytes → P (step t fv sz)) :
    P (match st.shift with
      | 0 => step (.bits 8) (st.fill64.setWidth 8) 1
      | 1 => step (.bits 16) (st.fill64.setWidth 16) 2
      | 2 => step (.bits 32) (st.fill64.setWidth 32) 4
      | _ => step i64 st.fill64 8) := by
  cases hSh : st.shift with
  | zero => exact hRem (.bits 8) (st.fill64.setWidth 8) 1 (hSpF.1 hSh) rfl
  | succ s1 =>
    cases s1 with
    | zero => exact hRem (.bits 16) (st.fill64.setWidth 16) 2 (hSpF.2.1 hSh) rfl
    | succ s2 =>
      cases s2 with
      | zero => exact hRem (.bits 32) (st.fill64.setWidth 32) 4 (hSpF.2.2.1 hSh) rfl
      | succ s3 =>
        have ⟨_, hSig⟩ := hSpF.2.2.2 (by omega)
        exact hRem i64 st.fill64 8 hSig rfl

/-- WP soundness for `mkNormSmallFill` (`initVal = 0`, `st.off? = none`,
`st.base = base + constOff`). -/
private theorem mkNormSmallFill_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {w : Nat} (hw : w = if is32 then 32 else 64)
    {isLt : Bool} (bndVal : BitVec w) {trip : Nat} {st : ZeroPeel.StoreSpec}
    {sc : ZeroPeel.ScalarStream} {baseArg : Arg K i64} {baseA : Arg Val i64}
    {constOff : BitVec 64} {body : TFlat rs} {m : Mem 64} {JLoop : Cont [.bits w]}
    (hOffNone : st.off? = none)
    (hBase : denoteArg vs baseArg = some baseA)
    (hBaseOff : sc.baseA.val = baseA.val + constOff)
    (hTrip : ZeroPeel.constTripCount? w isLt 0#w bndVal = some trip)
    (hTripPos : 1 ≤ trip) (hBytesSmall : trip * (1 <<< st.shift) ≤ 2 ^ 32)
    (hMatch : ZeroPeel.StreamMatchesSpec vs sc st)
    (hJmp0 : zpJumps 0 (ZeroPeel.stripJnzFalse body) = 0)
    (hJInit : JLoop (0#w, ()) m)
    (hStepSc : ∀ (i' : BitVec w) (m' : Mem 64),
      (if isLt then decide (i' < bndVal) else decide (i' ≤ bndVal)) = true →
      JLoop (i', ()) m' →
      storeOk m' sc.tAtom (sc.ptr (bv64OfW i')) ∧
      JLoop (i' + BitVec.ofNat w 1, ())
        (storeMem m' sc.tAtom (sc.ptr (bv64OfW i')) sc.fillAtom))
    (hFalseExit : ∀ (i' : BitVec w) (m' : Mem 64),
      ¬ ((if isLt then decide (i' < bndVal) else decide (i' ≤ bndVal)) = true) →
      JLoop (i', ()) m' →
      wp Γ Q X (denote Val Cont (ZeroPeel.stripJnzFalse body)
        (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], JLoop⟩ :: ls)) m') :
    wp Γ Q X (denote Val Cont (mkNormSmallFill w 0#w trip st baseArg constOff
      (ZeroPeel.stripJnzFalse body))
      vs ls) m := by
  have hwEq : w = 32 ∨ w = 64 := by cases is32 <;> simp [hw]
  obtain ⟨hCutLt, _, _, hCmpStep, _, hExitFalse⟩ := constTripCount_bounds 0#w bndVal hTrip
  let hiCut : Nat := if isLt then bndVal.toNat else bndVal.toNat + 1
  have hShPos : 1 ≤ 1 <<< st.shift := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow
  let iTrip := 0#w + BitVec.ofNat w trip
  have hShLe3 : st.shift ≤ 3 := hMatch.2.2.1 ▸ sc.hShLe
  have hTripLe32 : trip ≤ 2 ^ 32 := Nat.le_trans (Nat.le_mul_of_pos_right trip hShPos) hBytesSmall
  have hBndSc : trip * sc.tAtom.bytes ≤ 2 ^ 64 := by
    rw [sc.hBytesEq, hMatch.2.2.1]
    have h8 : 2 ^ st.shift ≤ 8 := by
      have : st.shift = 0 ∨ st.shift = 1 ∨ st.shift = 2 ∨ st.shift = 3 := by omega
      rcases this with h | h | h | h <;> simp [h]
    exact Nat.le_trans (Nat.mul_le_mul hTripLe32 h8) (by decide)
  obtain ⟨hOkAll, hJEnd⟩ := runSingleScalarMem_step hwEq sc hiCut hCutLt
    (fun i' m' hi hJi => hStepSc i' m' (hCmpStep i' hi) hJi)
    0#w m hJInit trip (by omega) hBndSc
  let ptr0 := sc.ptr (bv64OfW (0#w : BitVec w))
  have hO0 : sc.oVal = 0#64 := by
    have hm2 := hMatch.2.1; dsimp only [offVal] at hm2; rw [hOffNone] at hm2
    exact (Option.some.inj hm2).symm
  have hPtr0Eq : ptr0 = sc.baseA.val := by
    dsimp only [ptr0, ScalarStream.ptr, bv64OfW]
    rw [hO0]; cases hwEq with | inl h => subst h; simp | inr h => subst h; simp
  have hOkAll' : ∀ j < trip,
      storeOk m sc.tAtom (ptr0 + BitVec.ofNat 64 (sc.tAtom.bytes * j)) := hOkAll
  let k64 := 8 >>> st.shift
  let n64 := trip / k64
  let rem := trip % k64
  have hkEq8 : k64 * sc.tAtom.bytes = 8 := by
    dsimp only [k64]; rw [← hMatch.2.2.1]; exact sc.hK64Mul
  have hSplitTrip : n64 * k64 + rem = trip := by simpa [Nat.mul_comm] using Nat.div_add_mod trip k64
  have hEndRun : ∀ (vsPre : List ((t : Ty) × Val t)),
      wp Γ Q X (denote Val Cont
        (TFlat.let_ (op1 (.copy (.bits w)) (.imm iTrip))
          (shiftTFlat 1 vsPre.length (unshiftLabelsTFlat 0 (stripJnzFalse body))))
        (vsPre ++ vs) ls) (m.storeBytes ptr0 (List.replicate trip sc.atomBytes).flatten) := by
    intro vsPre
    dsimp only [op1]; rw [denote_let_eq, denoteArgs_singleton_eq]
    have hImm : denoteArg (vsPre ++ vs) (.imm iTrip : Arg K (.bits w)) = some (.imm iTrip) := rfl
    rw [hImm, wp_let]; dsimp only [Op.wp]; rw [OpCode.wp_copy]
    dsimp only [vals, Arg.val, pushTup]
    have hSh := denote_shiftTFlat Val Cont (unshiftLabelsTFlat 0 (stripJnzFalse body))
      [⟨.bits w, iTrip⟩] vsPre vs ls
    rw [List.length_singleton, List.singleton_append, List.cons_append] at hSh
    rw [hSh]
    have hUn := denote_unshiftLabelsTFlat Val Cont JLoop (stripJnzFalse body)
      ([⟨.bits w, iTrip⟩] ++ vs) [] ls hJmp0
    rw [List.length_nil, List.nil_append, List.nil_append, List.singleton_append] at hUn
    rw [List.nil_append, hUn]; exact hFalseExit iTrip _ hExitFalse hJEnd
  have hSpF := splatVal64_shift_bytes sc.fillAtom
    (by simpa [hMatch.2.2.1, hMatch.2.2.2] using sc.hSplat)
  dsimp only [mkNormSmallFill]
  rw [wp_let_op1, hBase]; dsimp only [Op.wp]; rw [OpCode.wp_copy]; dsimp only [vals, pushTup]
  have hStBase1 : denoteArg (⟨i64, baseA.val⟩ :: vs) (tArgShift 1 st.base) = some sc.baseA := by
    simpa [tArgShift] using (denoteArg_shiftArgAbove (vsPre := []) (vsNew := [⟨i64, baseA.val⟩])
      (vsPost := vs) st.base).trans hMatch.1
  rw [wp_let_op1, hStBase1]; dsimp only [Op.wp]; rw [OpCode.wp_copy]; dsimp only [vals, pushTup]
  rw [← hPtr0Eq]
  cases hn64 : n64 with
  | zero =>
    have hn64' : trip / (8 >>> st.shift) = 0 := hn64
    rw [hn64']; dsimp only
    have hm1Eq : m.storeBytes ptr0 (List.replicate (n64 * k64) sc.atomBytes).flatten = m := by
      rw [hn64, Nat.zero_mul, List.replicate_zero, List.flatten_nil, storeBytes_nil]
    have hPtr0L : lookupV ((([] : List ((t : Ty) × Val t)) ++ [⟨i64, ptr0⟩, ⟨i64,
      baseA.val⟩]) ++ vs)
        i64 ([] : List ((t : Ty) × Val t)).length = some ptr0 := by
      dsimp [lookupV, listGet?]; rw [castTy_self]
    have hRem := mkNormSmallFill_rem_wp hkEq8 hSplitTrip hBndSc hOkAll' hEndRun [] hPtr0L
    rw [hm1Eq, hn64, Nat.zero_mul] at hRem
    dsimp only [List.nil_append, List.length_nil] at hRem
    exact mkNormSmallFill_rem_dispatch
      (fun tRem vRem stride => mkConstStoreRun tRem vRem stride rem 0 0 fun p2 _ =>
        TFlat.let_ (op1 (.copy (.bits w)) (.imm iTrip))
          (shiftTFlat 1 (2 + p2) (unshiftLabelsTFlat 0 (stripJnzFalse body))))
      (fun code => wp Γ Q X (denote Val Cont code
        ([⟨i64, ptr0⟩, ⟨i64, baseA.val⟩] ++ vs) ls) m)
      hSpF hRem
  | succ r =>
    have hn64' : trip / (8 >>> st.shift) = r + 1 := hn64
    rw [hn64']; dsimp only
    rw [hPtr0Eq] at hOkAll' hEndRun ⊢
    refine mkNormSmallFill_succ_wp _ hBaseOff hMatch.2.2.1 hMatch.2.2.2 rfl hkEq8 hn64 hBndSc
      hOkAll' fun extra1 hPtrEx => ?_
    have hSplit1 : (r + 1) * k64 + rem = trip := hn64 ▸ hSplitTrip
    have hRem := mkNormSmallFill_rem_wp hkEq8 hSplit1 hBndSc hOkAll' hEndRun
      (extra1 ++ [(⟨i64, sc.baseA.val⟩ : (t : Ty) × Val t)]) hPtrEx
    rw [← list_len_add_comm extra1 [(⟨i64, sc.baseA.val⟩ : (t : Ty) × Val t)],
      List.length_singleton] at hRem
    exact mkNormSmallFill_rem_dispatch
      (fun tRem vRem stride =>
        mkConstStoreRun tRem vRem stride rem (1 + extra1.length) ((r + 1) * 8) fun p2 _ =>
          TFlat.let_ (op1 (.copy (.bits w)) (.imm iTrip))
            (shiftTFlat 1 (2 + p2) (unshiftLabelsTFlat 0 (stripJnzFalse body))))
      (fun code => wp Γ Q X (denote Val Cont code
        (extra1 ++ [⟨i64, sc.baseA.val⟩] ++
          [⟨i64, sc.baseA.val⟩, ⟨i64, baseA.val⟩] ++ vs) ls)
        (m.storeBytes sc.baseA.val (List.replicate ((r + 1) * k64) sc.atomBytes).flatten))
      hSpF hRem

private theorem tryNormSmallFillSingle_run_wp {Γ : Env} {rs : List Ty} {Q : Post rs}
    {X : XPost} {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv} {body res : TFlat rs} {m : Mem 64}
    (hC : ZeroPeel.ConstEnvMatch vs cenv) (hB : BaseOffEnvMatch vs benv)
    (is32 isLt : Bool) (initArg bnd : Arg K (.bits (if is32 then 32 else 64)))
    (st : ZeroPeel.StoreSpec) (JLoop : Cont [.bits (if is32 then 32 else 64)])
    (sc : ZeroPeel.ScalarStream) (bndA : Arg Val (.bits (if is32 then 32 else 64)))
    (bv : BitVec (if is32 then 32 else 64)) (key : BaseKey) (off : BitVec 64) (trip : Nat)
    (hdBnd : denoteArg vs bnd = some bndA) (hM : ZeroPeel.StreamMatchesSpec vs sc st)
    (hJInitFn : ∀ iv : BitVec (if is32 then 32 else 64),
      ZeroPeel.resolveConstVal cenv initArg = some iv → JLoop (iv, ()) m)
    (hStepSc : ∀ (i' : BitVec (if is32 then 32 else 64)) (m' : Mem 64),
      (if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true →
      JLoop (i', ()) m' →
      storeOk m' sc.tAtom (sc.ptr (bv64OfW i')) ∧
      JLoop (i' + BitVec.ofNat (if is32 then 32 else 64) 1, ())
        (storeMem m' sc.tAtom (sc.ptr (bv64OfW i')) sc.fillAtom))
    (hFlsExit : ∀ (i' : BitVec (if is32 then 32 else 64)) (m' : Mem 64),
      ¬ ((if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true) →
      JLoop (i', ()) m' →
      wp Γ Q X (denote Val Cont (ZeroPeel.stripJnzFalse body)
        (⟨.bits (if is32 then 32 else 64), i'⟩ :: vs)
        (⟨[.bits (if is32 then 32 else 64)], JLoop⟩ :: ls)) m')
    (hJmp0 : zpJumps 0 (ZeroPeel.stripJnzFalse body) = 0)
    (hOffNone : st.off? = none)
    (hResI : ZeroPeel.resolveConstVal cenv initArg = some 0#(_))
    (hResB : ZeroPeel.resolveConstVal cenv bnd = some bv)
    (hResBase : resolveBaseOff benv st.base = some (key, off))
    (hTrip : ZeroPeel.constTripCount? (if is32 then 32 else 64) isLt 0#(_) bv = some trip)
    (hTripPos : 1 ≤ trip) (hBytes128 : trip * (1 <<< st.shift) ≤ 128)
    (hResEq : res = mkNormSmallFill (if is32 then 32 else 64) 0#(_) trip st
      (baseKeyToArg benv.size key) off (ZeroPeel.stripJnzFalse body)) :
    wp Γ Q X (denote Val Cont res vs ls) m := by
  subst hResEq
  obtain ⟨bndA', hdBnd', hBV⟩ := ZeroPeel.resolveConstVal_correct hC bnd bv hResB
  rw [hdBnd] at hdBnd'; cases hdBnd'
  obtain ⟨_, baseA, hdBase, hBaseOff⟩ := resolveBaseOff_correct hB hM.1 hResBase
  have hJInit := hJInitFn 0#(_) hResI
  subst hBV
  exact mkNormSmallFill_wp (is32 := is32) rfl bndA.val hOffNone hdBase hBaseOff hTrip
    hTripPos (by omega) hM hJmp0 hJInit hStepSc hFlsExit

private theorem tryNormSmallFillSingle_unfold {Γ : Env} {rs ts0 : List Ty} {Q : Post rs}
    {X : XPost} {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {cenv : ZeroPeel.ConstEnv} {body k : TFlat rs} {m : Mem 64}
    (hC : ZeroPeel.ConstEnvMatch vs cenv)
    (hwp : wp Γ Q X (denote Val Cont (.group (@TBlocks.cons rs ts0 [] body .nil) k) vs ls) m)
    {w : Nat} (initArg : Arg K (.bits w))
    (hts : ts0 = [.bits w]) (hk : k = .jump (ts := [.bits w]) 0 (initArg, ())) :
    ∃ JLoop : Cont [.bits w],
      (∀ iv, ZeroPeel.resolveConstVal cenv initArg = some iv → JLoop (iv, ()) m) ∧
      (∀ i' m', JLoop (i', ()) m' →
        wp Γ Q X (denote Val Cont body (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], JLoop⟩ :: ls)) m') := by
  subst hts; subst hk
  have hG := ctx_diagV_of_vs (vs := vs); have hD := ctx_monoD_of_ls (ls := ls)
  have hRelV := ctxRel_refl_vs (vs := vs); have hRelL := ctxRel_refl_ls (ls := ls)
  let bodies : Tup Cont [[.bits w]] → Blocks Val Cont rs [[.bits w]] := fun Js =>
    denoteB Val Cont (.cons (ts := [.bits w]) body .nil) vs (pushTup Js ls)
  have hWfB (Js₁ Js₂ : Tup Cont [[.bits w]]) :
      WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
        (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls)
        (bodies Js₁) (bodies Js₂) :=
    denoteB_wf (.cons (ts := [.bits w]) body .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  rw [denote_group_eq] at hwp
  rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := [.bits w]) 0 (initArg, ())) hRelV
      (ctxRel_pushTup Js₁ Js₂ hRelL))] at hwp
  let JLoop : Cont [.bits w] := (lfp Γ Q X bodies).fst
  have hPushJs : pushTup (lfp Γ Q X bodies) ls = ⟨[.bits w], JLoop⟩ :: ls := by
    cases hEq : lfp Γ Q X bodies with
    | mk jl u => cases u; dsimp only [JLoop]; rw [hEq]; rfl
  refine ⟨JLoop, fun iv hResI => ?_, fun i' m' hJi => ?_⟩
  · obtain ⟨initA, hdInit, hIV⟩ := ZeroPeel.resolveConstVal_correct hC initArg iv hResI
    rw [hPushJs, denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hdInit] at hwp
    rw [← hIV]; simpa [wp_jump, vals] using hwp
  · have hUnr := lfp_unroll_single hG hD hWfB (i', ()) m' hJi
    change wp Γ Q X ((denoteB Val Cont (.cons (ts := [.bits w]) body .nil) vs
      (pushTup (lfp Γ Q X bodies) ls)).get Member.here (i', ())) m' at hUnr
    rwa [hPushJs, denoteB_cons_eq] at hUnr

/-- WP soundness for `tryNormSmallFillSingle`. -/
public theorem tryNormSmallFillSingle_wp {Γ : Env} {rs ts0 : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {cenv : ZeroPeel.ConstEnv} {benv : BaseOffEnv}
    {body k res : TFlat rs} {m : Mem 64}
    (hCtxV : CtxTypes GOuter vs)
    (hC : ZeroPeel.ConstEnvMatch vs cenv)
    (hB : BaseOffEnvMatch vs benv)
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (ht : tryNormSmallFillSingle cenv benv ts0 body k = some res)
    (hwp : wp Γ Q X (denote Val Cont (.group (@TBlocks.cons rs ts0 [] body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont res vs ls) m := by
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true] at hwf
  obtain ⟨hJmp0, hCase⟩ := tryNormSmallFillSingle_eq_some ht
  rcases hCase with ⟨isLt, initArg, bnd, st, bv, key, off, trip, rfl, rfl, hm, hOffNone,
      hResI, hResB, hResBase, _, hTrip, hTripPos, hBytes128, rfl⟩ |
    ⟨initArg, spec, bv, key, off, trip, rfl, rfl, hm, hOffNone,
      hResI, hResB, hResBase, _, hTrip, hTripPos, hBytes128, rfl⟩
  · obtain ⟨JLoop, hJInitFn, hBodyStep⟩ := tryNormSmallFillSingle_unfold hC hwp initArg rfl rfl
    have hEmpty : SymExtEnvWf GOuter [] #[] := ⟨rfl, fun _ h => by cases h⟩
    have hSpecWf := matchMultiFillBody_wf (GOuter := GOuter) (D := [i32] :: DOuter)
      (is32 := true) body hEmpty (by simpa [pushTypes] using hwf.1) hm
    have hBndWf : checkArg GOuter i32 bnd = true := hSpecWf.1.2
    obtain ⟨bndA, hdBnd⟩ :=
      Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hBndWf)
    obtain ⟨isLt', bnd', ss, hFb, hF2, hBodyMatched⟩ :=
      matchMultiFillBody_spec (Γ := Γ) (Q := Q) (X := X) (vsOuter := vs) (ls := ls)
        (is32 := true) (JLoop := JLoop) hCtxV body hEmpty
        (by simpa [pushTypes] using hwf.1) hm
    cases hFb
    cases hF2 with
    | cons hM hNil =>
      cases hNil; rename_i sc
      refine tryNormSmallFillSingle_run_wp hC hB true isLt initArg bnd st JLoop sc bndA bv key off
        trip hdBnd hM hJInitFn ?_ ?_ hJmp0 hOffNone hResI hResB hResBase hTrip
        hTripPos hBytes128 rfl
      · intro i' m' hCmp hJi
        have hSc := hBodyMatched [] i' m' bndA symExtEnvMatch_empty hdBnd hCmp
          (hBodyStep i' m' hJi)
        exact ⟨hSc.1.1, hSc.2⟩
      · intro i' m' hCmp hJi
        exact (matchMultiFillBody_stripJnz_wp (is32 := true) (ls := ⟨[i32], JLoop⟩ :: ls)
          rfl hdBnd body symExtEnvMatch_empty hm (hBodyStep i' m' hJi)).2 hCmp
  · obtain ⟨JLoop, hJInitFn, hBodyStep⟩ := tryNormSmallFillSingle_unfold hC hwp initArg rfl rfl
    have hSpecWf := matchFillBody_wf_empty body (by simpa [pushTypes] using hwf.1) hm
    obtain ⟨bndA, hdBnd⟩ :=
      Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hSpecWf.1)
    obtain ⟨sc, hM, hStepSc, hFlsExit⟩ :=
      ZeroPeel.matchFillBody_steps hCtxV (by simpa [pushTypes] using hwf.1) hm hdBnd hBodyStep
    exact tryNormSmallFillSingle_run_wp hC hB false spec.isLt initArg spec.bound
      { base := spec.base, off? := spec.off?, shift := spec.shift, fill64 := spec.fill64 }
      JLoop sc bndA bv key off trip hdBnd hM hJInitFn hStepSc hFlsExit
      hJmp0 hOffNone hResI hResB hResBase hTrip hTripPos hBytes128 rfl

end CopyWiden
end LeanQbe.T
