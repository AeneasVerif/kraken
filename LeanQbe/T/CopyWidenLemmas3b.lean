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

private theorem disjoint_sameBase_bytes {srcOff dstOff : BitVec 64} {n : Nat}
    (h1 : n ≤ (dstOff - srcOff).toNat) (h2 : n ≤ (srcOff - dstOff).toNat)
    (base : BitVec 64) {i j : Nat} (hi : i < n) (hj : j < n) :
    base + srcOff + BitVec.ofNat 64 i ≠ base + dstOff + BitVec.ofNat 64 j := by
  intro heq
  have hlt64 : n < 2 ^ 64 := Nat.lt_of_le_of_lt h1 (dstOff - srcOff).isLt
  have hDiff : dstOff - srcOff = BitVec.ofNat 64 i - BitVec.ofNat 64 j := by bv_omega
  by_cases hij : j ≤ i
  · have hEqN : (dstOff - srcOff).toNat = i - j := by
      rw [hDiff, BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hij),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have hDiff2 : srcOff - dstOff = BitVec.ofNat 64 j - BitVec.ofNat 64 i := by bv_omega
    have hEqN : (srcOff - dstOff).toNat = j - i := by
      rw [hDiff2, BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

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
            by
            dsimp only [ivTupVal64]
            exact BitVec.setWidth_setWidth_of_le (x := ivTupVal 32 isTwo ivs ivIdx) (by decide)
          have hvEq' : vc.val =
              (if isLt then ((ivTupVal64 32 isTwo ivs ivIdx).setWidth 32).ult bndA.val
               else ((ivTupVal64 32 isTwo ivs ivIdx).setWidth 32).ule bndA.val) := by
            injection hvEq with _ h
          have hFls : vc.val = false := by
            rw [hvEq', hsw32]
            cases isLt
            · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hNotCond ⊢
              rw [BitVec.le_def] at hNotCond
              dsimp only [BitVec.ule]; exact decide_eq_false hNotCond
            · simp only [↓reduceIte, decide_eq_true_eq] at hNotCond ⊢
              rw [BitVec.lt_def] at hNotCond
              dsimp only [BitVec.ult]; exact decide_eq_false hNotCond
          exact hwp.2 hFls
        · simp only [hcondB, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
      | cmpU64 isLt' ivIdx' b' =>
        rw [hcSym] at hm hcOk; dsimp only at hm
        by_cases hcondB : (!is32 && decide (ivIdx' < numIVs isTwo)) = true
        · simp only [hcondB, ↓reduceIte] at hm
          have hisF : is32 = false := by
            have := (Bool.and_eq_true_iff.mp hcondB).1; cases is32 <;> simp_all
          subst hisF
          rcases Option.map_eq_some_iff.mp hm with ⟨⟨sts, p?⟩, _, heq⟩
          cases heq
          rcases hcOk with ⟨bA', _, hbA', hvEq⟩
          rw [hBnd] at hbA'; cases hbA'
          have hvEq' : vc.val =
              (if isLt then (ivTupVal64 64 isTwo ivs ivIdx).ult bndA.val
               else (ivTupVal64 64 isTwo ivs ivIdx).ule bndA.val) := by
            injection hvEq with _ h
          have hFls : vc.val = false := by
            rw [hvEq']; change (if isLt then _ else _) = false
            cases isLt
            · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hNotCond ⊢
              rw [BitVec.le_def] at hNotCond
              dsimp only [BitVec.ule]; exact decide_eq_false hNotCond
            · simp only [↓reduceIte, decide_eq_true_eq] at hNotCond ⊢
              rw [BitVec.lt_def] at hNotCond
              dsimp only [BitVec.ult]; exact decide_eq_false hNotCond
          exact hwp.2 hFls
        · simp only [hcondB, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
      | _ => rw [hcSym] at hm; cases hm
  | _, _, .load .., _, _, hm, _ | _, _, .store .., _, _, hm, _ | _, _, .call .., _, _, hm, _
  | _, _, .jump .., _, _, hm, _ | _, _, .ret .., _, _, hm, _ | _, _, .exit .., _, _, hm, _
  | _, _, .hlt, _, _, hm, _ | _, _, .group .., _, _, hm, _ => by
    dsimp only [matchCopyBody] at hm; cases hm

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
  have hsh : cs.shift = if cs.is64 then 3 else 2 := rfl
  have heb : cs.elemBytes = 1 <<< cs.shift := by
    cases hs64 : cs.is64 <;> simp [ConcCopyStream.elemBytes, ConcCopyStream.shift, hs64]
  have hEbPos : 1 ≤ cs.elemBytes := by
    cases hs64 : cs.is64 <;> simp [ConcCopyStream.elemBytes, hs64]
  have hWGe32 : 32 ≤ w := by rcases hw with rfl | rfl <;> omega
  have h1lt : 1 < 2 ^ w := by rcases hw with rfl | rfl <;> decide
  have hPtrK : ∀ k ≤ trip,
      cs.srcPtr w false (initVal + BitVec.ofNat w k,
        ()) = src0 + BitVec.ofNat 64 (k * cs.elemBytes) ∧
      cs.dstPtr w false (initVal + BitVec.ofNat w k,
        ()) = dst0 + BitVec.ofNat 64 (k * cs.elemBytes) := by
    intro k hk
    have hkLe : k * cs.elemBytes ≤ 128 :=
      Nat.le_trans (Nat.mul_le_mul_right cs.elemBytes hk) hTripBytes
    have hkW : k < 2 ^ w := by
      have : k ≤ trip * cs.elemBytes :=
        Nat.le_trans hk (Nat.le_mul_of_pos_right trip hEbPos)
      have : 128 < 2 ^ w := by rcases hw with rfl | rfl <;> decide
      omega
    have hAddNat : (initVal + BitVec.ofNat w k).toNat = initVal.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkW,
        Nat.mod_eq_of_lt (by omega)]
    have h64 : ivTupVal64 w false (initVal + BitVec.ofNat w k, ()) 0 =
        ivTupVal64 w false (initVal, ()) 0 + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      rcases hw with rfl | rfl
      · dsimp only [ivTupVal64, ivTupVal]
        rw [BitVec.toNat_setWidth, hAddNat, BitVec.toNat_add, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      · dsimp only [ivTupVal64, ivTupVal]
        simp only [BitVec.setWidth_eq]
    have hShMul : BitVec.ofNat 64 k <<< cs.shift = BitVec.ofNat 64 (k * cs.elemBytes) := by
      apply BitVec.eq_of_toNat_eq
      cases hs64 : cs.is64 <;>
        simp only [ConcCopyStream.shift, ConcCopyStream.elemBytes, hs64, ↓reduceIte,
          Bool.false_eq_true, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
            BitVec.toNat_ofNat] at hkLe ⊢
      · rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : k * 2 ^ 2 < 2 ^ 64)]
      · rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : k * 2 ^ 3 < 2 ^ 64)]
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
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], by rw [Nat.zero_mul]; exact loadBytes_eq_some_iff_get?.mpr ⟨rfl,
      fun _ h => by omega⟩,
      by simp, fun _ hj => by omega, ?_⟩
    rw [storeBytes_nil]; simpa using hJInit
  | succ k ih =>
    intro hk
    obtain ⟨bs, hbs, hlen, hdom, hJk⟩ := ih (by omega)
    let ik : BitVec w := initVal + BitVec.ofNat w k
    have hkW : k < 2 ^ w := by
      have : k ≤ trip * cs.elemBytes :=
        Nat.le_trans (by omega) (Nat.le_mul_of_pos_right trip hEbPos)
      have : 128 < 2 ^ w := by rcases hw with rfl | rfl <;> decide
      omega
    have hikNat : ik.toNat = initVal.toNat + k := by
      dsimp only [ik]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkW, Nat.mod_eq_of_lt (by omega)]
    have hStepK := hStep ik (m0.storeBytes dst0 bs) (by omega) hJk
    have hOkK := hStepK.1 cs (List.mem_cons_self ..)
    have ⟨hSrcK, hDstK⟩ := hPtrK k (by omega)
    have hMkDom : ∀ q, ((m0.storeBytes dst0 bs).get? q).isSome = (m0.get? q).isSome :=
      fun q => storeBytes_preserves_dom m0 dst0 bs (fun j hj => hdom j (hlen ▸ hj)) q
    have hMkLoad : (m0.storeBytes dst0 bs).loadBytes (cs.srcPtr w false (ik, ())) cs.elemBytes =
        m0.loadBytes (cs.srcPtr w false (ik, ())) cs.elemBytes := by
      rw [hSrcK]
      apply loadBytes_storeBytes_disjoint m0 _ dst0 cs.elemBytes bs
      intro i hi j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hi' : k * cs.elemBytes + i < trip * cs.elemBytes := by
        have := Nat.mul_le_mul_right cs.elemBytes hk; rw [Nat.succ_mul] at this; omega
      have hj' : j < trip * cs.elemBytes := by
        have := Nat.mul_le_mul_right cs.elemBytes (by omega : k ≤ trip); omega
      exact hDisj (k * cs.elemBytes + i) hi' j hj'
    obtain ⟨bsK, hbsK⟩ := Option.isSome_iff_exists.mp hOkK.1
    have hbsK0 : m0.loadBytes (src0 + BitVec.ofNat 64 (k * cs.elemBytes)) cs.elemBytes = some bsK :=
      by
      rw [← hSrcK, ← hMkLoad]; exact hbsK
    have hlenK := loadBytes_length hbsK0
    refine ⟨bs ++ bsK, ?_, ?_, ?_, ?_⟩
    · rw [Nat.succ_mul, loadBytes_add, hbs, Option.bind_some, hbsK0]; rfl
    · rw [List.length_append, hlen, hlenK, Nat.succ_mul]
    · intro j hj
      rw [Nat.succ_mul] at hj
      by_cases hjk : j < k * cs.elemBytes
      · exact hdom j hjk
      · have hj' : j - k * cs.elemBytes < cs.elemBytes := by omega
        have hget := hOkK.2 (j - k * cs.elemBytes) hj'
        rw [hMkDom, hDstK, BitVec.add_assoc, ← BitVec.ofNat_add,
          Nat.add_sub_of_le (by omega)] at hget
        exact hget
    · have hApp := hStepK.2
      dsimp only [applyCopyBytes] at hApp
      rw [hbsK, hDstK] at hApp; dsimp only at hApp
      have hBound : bs.length + bsK.length ≤ 2 ^ 64 := by
        rw [hlen, hlenK]; have := Nat.mul_le_mul_right cs.elemBytes hk; rw [Nat.succ_mul] at this;
          omega
      rw [← hlen, storeBytes_append m0 dst0 bs bsK hBound] at hApp
      have hAdd1 : ik + BitVec.ofNat w 1 = initVal + BitVec.ofNat w (k + 1) := by
        dsimp only [ik]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rwa [hAdd1] at hApp

private theorem lookupV_local_lvl {vsLocal vsOuter : List ((t : Ty) × Val t)} {lvl : Nat}
    {val : BitVec 64} (hLt : lvl < vsLocal.length)
    (hGet : vsLocal[vsLocal.length - 1 - lvl]? = some ⟨i64, val⟩) :
    denoteArg (vsLocal ++ vsOuter) (.var (vsLocal.length - 1 - lvl)) = some (.var (t := i64) val) :=
      by
  dsimp only [denoteArg, lookupV]
  rw [listGet?_eq_getElem?, List.getElem?_append_left (by omega), hGet]
  dsimp only; rw [castTy_self]

private theorem list_getElem?_append_lvl {vsExtra vsLocal : List ((t : Ty) × Val t)}
    {lvl : Nat} {val : BitVec 64} (hLt : lvl < vsLocal.length)
    (hGet : vsLocal[vsLocal.length - 1 - lvl]? = some ⟨i64, val⟩) :
    (vsExtra ++ vsLocal)[(vsExtra ++ vsLocal).length - 1 - lvl]? = some ⟨i64, val⟩ := by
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
      simp only [denoteArg, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
        Arg.val, pushTup]
      have hSubEq : baseVal - -off0 = ptrVal + BitVec.ofNat 64 0 := by
        rw [BitVec.sub_neg, hAddEq]; simp
      have hRes := hCont [⟨i64, baseVal - -off0⟩] (.var 0) (.var (baseVal - -off0))
        (by dsimp only [List.cons_append, denoteArg, lookupV, listGet?]; rw [castTy_self]) hSubEq
      simpa [List.length_cons, List.length_nil] using hRes
  · rw [wp_let_op2, lookupV_local_lvl hPtrLt hPtrVal]
    simp only [denoteArg, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
      Arg.val, pushTup]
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
  let mCur := m0.storeBytes dst0 (bs.take byteOff)
  have hCurDom : ∀ q, (mCur.get? q).isSome = (m0.get? q).isSome := fun q =>
    storeBytes_preserves_dom m0 dst0 (bs.take byteOff) (fun j hj => hDom j (by
      rw [List.length_take] at hj; omega)) q
  have hSliceM : ∀ k (hk : byteOff + k + 8 ≤ bs.length),
      mCur.loadBytes (src0 + BitVec.ofNat 64 (byteOff + k)) 8 =
        some ((bs.drop (byteOff + k)).take 8) := by
    intro k hk
    rw [loadBytes_storeBytes_disjoint m0 _ dst0 8 (bs.take byteOff) (fun i hi j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [List.length_take] at hj
      exact hDisj (byteOff + k + i) (by omega) j (by omega))]
    exact loadBytes_take_slice m0 src0 bs (byteOff + k) 8 hLoad hk
  have hS0 := hSliceM 0 (by omega); rw [Nat.add_zero] at hS0
  have hS1 := hSliceM 8 (by omega)
  have hS2 := hSliceM 16 (by omega)
  have hS3 := hSliceM 24 (by omega)
  obtain ⟨v0, hlv0⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hS0
  obtain ⟨b0', hb0', _, hst0⟩ := loadVal_nonBool_spec (t := i64) (by decide) rfl hlv0
  change mCur.loadBytes _ 8 = some b0' at hb0'; rw [hS0] at hb0'; cases hb0'
  obtain ⟨v1, hlv1⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hS1
  obtain ⟨b1', hb1', _, hst1⟩ := loadVal_nonBool_spec (t := i64) (by decide) rfl hlv1
  change mCur.loadBytes _ 8 = some b1' at hb1'; rw [hS1] at hb1'; cases hb1'
  obtain ⟨v2, hlv2⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hS2
  obtain ⟨b2', hb2', _, hst2⟩ := loadVal_nonBool_spec (t := i64) (by decide) rfl hlv2
  change mCur.loadBytes _ 8 = some b2' at hb2'; rw [hS2] at hb2'; cases hb2'
  obtain ⟨v3, hlv3⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hS3
  obtain ⟨b3', hb3', _, hst3⟩ := loadVal_nonBool_spec (t := i64) (by decide) rfl hlv3
  change mCur.loadBytes _ 8 = some b3' at hb3'; rw [hS3] at hb3'; cases hb3'
  have hLift : ∀ (vsE : List ((t : Ty) × Val t)) (lvl : Nat) (val : BitVec 64),
      lvl < vsLocal.length → vsLocal[vsLocal.length - 1 - lvl]? = some ⟨i64, val⟩ →
      lvl < (vsE ++ vsLocal).length ∧
      (vsE ++ vsLocal)[(vsE ++ vsLocal).length - 1 - lvl]? = some ⟨i64, val⟩ :=
    fun vsE lvl val hlt hget =>
      ⟨by rw [List.length_append]; omega, list_getElem?_append_lvl hlt hget⟩
  have hLiftN : ∀ (vsE : List ((t : Ty) × Val t)) (N : Option (Nat × BitVec 64)) (pv : BitVec 64),
      (∀ bl off0, N = some (bl, off0) →
        bl < vsLocal.length ∧ ∃ bv, vsLocal[vsLocal.length - 1 - bl]? = some ⟨i64,
          bv⟩ ∧ bv + off0 = pv) →
      ∀ bl off0, N = some (bl, off0) →
        bl < (vsE ++ vsLocal).length ∧
        ∃ bv, (vsE ++ vsLocal)[(vsE ++ vsLocal).length - 1 - bl]? = some ⟨i64,
          bv⟩ ∧ bv + off0 = pv :=
    fun vsE N pv hN bl off0 h =>
      let ⟨hlt, bv, hget, heq⟩ := hN bl off0 h
      ⟨by rw [List.length_append]; omega, bv, list_getElem?_append_lvl hlt hget, heq⟩
  have hStOk : ∀ k (hk : byteOff + k + 8 ≤ bs.length),
      storeOk (m0.storeBytes dst0 (bs.take (byteOff + k))) i64 (dst0 + BitVec.ofNat 64 (byteOff +
        k)) := by
    intro k hk
    rw [storeOk_iff_forall_mem]; intro j hj
    have hj8 : j < 8 := hj
    rw [storeBytes_preserves_dom m0 dst0 (bs.take (byteOff + k)) (fun q hq => hDom q (by
      rw [List.length_take] at hq; omega))]
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using hDom (byteOff + k + j) (by omega)
  dsimp only [emitCopyChunk4]
  refine mkPtrOff_wp hSrcLt hSrcVal hSN fun vs1 a0 a0V ha0 ha0V => ?_
  rw [denote_load_eq, ha0]; dsimp only [wp]; rw [ha0V]
  refine ⟨v0, hlv0, ?_⟩
  let vsL1 := ⟨i64, v0⟩ :: (vs1 ++ vsLocal)
  have hL1 : vsLocal.length + vs1.length + 1 = vsL1.length := by simp [vsL1]; omega
  rw [← List.cons_append, hL1]
  refine mkPtrOff_wp (vsLocal := vsL1) (hLift (⟨i64, v0⟩ :: vs1) srcLvl src0 hSrcLt hSrcVal).1
    (hLift (⟨i64, v0⟩ :: vs1) srcLvl src0 hSrcLt hSrcVal).2 (fun _ _ h => by cases h)
    fun vs2 a1 a1V ha1 ha1V => ?_
  rw [denote_load_eq, ha1]; dsimp only [wp]; rw [ha1V]
  refine ⟨v1, hlv1, ?_⟩
  let vsL2 := ⟨i64, v1⟩ :: (vs2 ++ vsL1)
  have hL2 : vsL1.length + vs2.length + 1 = vsL2.length := by simp [vsL2]; omega
  rw [← List.cons_append, hL2]
  have hEq2 : vsL2 = (⟨i64, v1⟩ :: vs2 ++ ⟨i64, v0⟩ :: vs1) ++ vsLocal := by
    simp [vsL2, vsL1, List.append_assoc]
  refine mkPtrOff_wp (vsLocal := vsL2)
    (by rw [hEq2]; exact (hLift _ srcLvl src0 hSrcLt hSrcVal).1)
    (by rw [hEq2]; exact (hLift _ srcLvl src0 hSrcLt hSrcVal).2)
    (fun _ _ h => by cases h) fun vs3 a2 a2V ha2 ha2V => ?_
  rw [denote_load_eq, ha2]; dsimp only [wp]; rw [ha2V]
  refine ⟨v2, hlv2, ?_⟩
  let vsL3 := ⟨i64, v2⟩ :: (vs3 ++ vsL2)
  have hL3 : vsL2.length + vs3.length + 1 = vsL3.length := by simp [vsL3]; omega
  rw [← List.cons_append, hL3]
  have hEq3 : vsL3 = (⟨i64, v2⟩ :: vs3 ++ ⟨i64, v1⟩ :: vs2 ++ ⟨i64, v0⟩ :: vs1) ++ vsLocal := by
    simp [vsL3, hEq2, List.append_assoc]
  refine mkPtrOff_wp (vsLocal := vsL3)
    (by rw [hEq3]; exact (hLift _ srcLvl src0 hSrcLt hSrcVal).1)
    (by rw [hEq3]; exact (hLift _ srcLvl src0 hSrcLt hSrcVal).2)
    (fun _ _ h => by cases h) fun vs4 a3 a3V ha3 ha3V => ?_
  rw [denote_load_eq, ha3]; dsimp only [wp]; rw [ha3V]
  refine ⟨v3, hlv3, ?_⟩
  let vsL4 := ⟨i64, v3⟩ :: (vs4 ++ vsL3)
  have hL4 : vsL3.length + vs4.length + 1 = vsL4.length := by simp [vsL4]; omega
  rw [← List.cons_append, hL4]
  have hEq4 : vsL4 = (⟨i64, v3⟩ :: vs4 ++ ⟨i64, v2⟩ :: vs3 ++ ⟨i64, v1⟩ :: vs2 ++ ⟨i64,
    v0⟩ :: vs1) ++ vsLocal := by
    simp [vsL4, hEq3, List.append_assoc]
  -- Helper to read v0..v3 from any extension of their defining stack
  have hReadV : ∀ (vsPre : List ((t : Ty) × Val t)) (v : BitVec 64) (vsRest : List ((t : Ty) × Val
    t))
      (idx : Nat), idx = vsPre.length →
      denoteArg ((vsPre ++ ⟨i64,
        v⟩ :: vsRest) ++ vsOuter) (.var idx) = some (.var (t := i64) v) := by
    intro vsPre v vsRest idx hidx; subst hidx
    dsimp only [denoteArg, lookupV]
    rw [List.append_assoc, listGet?_eq_getElem?, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.cons_append, List.getElem?_cons_zero]; dsimp only; rw [castTy_self]
  refine mkPtrOff_wp (vsLocal := vsL4)
    (by rw [hEq4]; exact (hLift _ dstLvl dst0 hDstLt hDstVal).1)
    (by rw [hEq4]; exact (hLift _ dstLvl dst0 hDstLt hDstVal).2)
    (by rw [hEq4]; exact hLiftN _ dstNorm0? dst0 hDN) fun vs5 b0 b0V hb0 hb0V => ?_
  rw [denote_store_eq, hb0]
  have hv0Read : denoteArg ((vs5 ++ vsL4) ++ vsOuter)
      (.var (vsL4.length + vs5.length - 1 - (vsLocal.length + vs1.length))) = some (.var v0) := by
    have hPreEq : vs5 ++ vsL4 =
        (vs5 ++ ⟨i64, v3⟩ :: vs4 ++ ⟨i64, v2⟩ :: vs3 ++ ⟨i64, v1⟩ :: vs2) ++
          ⟨i64, v0⟩ :: (vs1 ++ vsLocal) := by simp [vsL4, vsL3, vsL2, vsL1, List.append_assoc]
    rw [hPreEq]; exact hReadV _ v0 _ _ (by simp [vsL4, vsL3, vsL2, vsL1]; omega)
  rw [hv0Read]; dsimp only [wp, arg_val_var]; rw [hb0V]
  refine ⟨by simpa [mCur] using hStOk 0 (by omega), ?_⟩
  rw [hst0, storeBytes_take_step m0 dst0 bs byteOff 8 (by omega) (by omega)]
  let vsL5 := vs5 ++ vsL4
  have hL5 : vsL4.length + vs5.length = vsL5.length := by simp [vsL5]; omega
  rw [hL5]
  have hEq5 : vsL5 = (vs5 ++ ⟨i64, v3⟩ :: vs4 ++ ⟨i64, v2⟩ :: vs3 ++ ⟨i64, v1⟩ :: vs2 ++
      ⟨i64, v0⟩ :: vs1) ++ vsLocal := by simp [vsL5, hEq4, List.append_assoc]
  refine mkPtrOff_wp (vsLocal := vsL5)
    (by rw [hEq5]; exact (hLift _ dstLvl dst0 hDstLt hDstVal).1)
    (by rw [hEq5]; exact (hLift _ dstLvl dst0 hDstLt hDstVal).2)
    (fun _ _ h => by cases h) fun vs6 b1 b1V hb1 hb1V => ?_
  rw [denote_store_eq, hb1]
  have hv1Read : denoteArg ((vs6 ++ vsL5) ++ vsOuter)
      (.var (vsL5.length + vs6.length - 1 - (vsL1.length + vs2.length))) = some (.var v1) := by
    have hPreEq : vs6 ++ vsL5 =
        (vs6 ++ vs5 ++ ⟨i64, v3⟩ :: vs4 ++ ⟨i64, v2⟩ :: vs3) ++ ⟨i64, v1⟩ :: (vs2 ++ vsL1) := by
      simp [vsL5, vsL4, vsL3, vsL2, List.append_assoc]
    rw [hPreEq]; exact hReadV _ v1 _ _ (by simp [vsL5, vsL4, vsL3, vsL2]; omega)
  rw [hv1Read]; dsimp only [wp, arg_val_var]; rw [hb1V]
  refine ⟨hStOk 8 (by omega), ?_⟩
  rw [hst1, storeBytes_take_step m0 dst0 bs (byteOff + 8) 8 (by omega) (by omega),
    show byteOff + 8 + 8 = byteOff + 16 by omega]
  let vsL6 := vs6 ++ vsL5
  have hL6 : vsL5.length + vs6.length = vsL6.length := by simp [vsL6]; omega
  rw [hL6]
  have hEq6 : vsL6 = (vs6 ++ vs5 ++ ⟨i64, v3⟩ :: vs4 ++ ⟨i64, v2⟩ :: vs3 ++ ⟨i64, v1⟩ :: vs2 ++
      ⟨i64, v0⟩ :: vs1) ++ vsLocal := by simp [vsL6, hEq5, List.append_assoc]
  refine mkPtrOff_wp (vsLocal := vsL6)
    (by rw [hEq6]; exact (hLift _ dstLvl dst0 hDstLt hDstVal).1)
    (by rw [hEq6]; exact (hLift _ dstLvl dst0 hDstLt hDstVal).2)
    (fun _ _ h => by cases h) fun vs7 b2 b2V hb2 hb2V => ?_
  rw [denote_store_eq, hb2]
  have hv2Read : denoteArg ((vs7 ++ vsL6) ++ vsOuter)
      (.var (vsL6.length + vs7.length - 1 - (vsL2.length + vs3.length))) = some (.var v2) := by
    have hPreEq : vs7 ++ vsL6 =
        (vs7 ++ vs6 ++ vs5 ++ ⟨i64, v3⟩ :: vs4) ++ ⟨i64, v2⟩ :: (vs3 ++ vsL2) := by
      simp [vsL6, vsL5, vsL4, vsL3, List.append_assoc]
    rw [hPreEq]; exact hReadV _ v2 _ _ (by simp [vsL6, vsL5, vsL4, vsL3]; omega)
  rw [hv2Read]; dsimp only [wp, arg_val_var]; rw [hb2V]
  refine ⟨hStOk 16 (by omega), ?_⟩
  rw [hst2, storeBytes_take_step m0 dst0 bs (byteOff + 16) 8 (by omega) (by omega),
    show byteOff + 16 + 8 = byteOff + 24 by omega]
  let vsL7 := vs7 ++ vsL6
  have hL7 : vsL6.length + vs7.length = vsL7.length := by simp [vsL7]; omega
  rw [hL7]
  have hEq7 : vsL7 = (vs7 ++ vs6 ++ vs5 ++ ⟨i64, v3⟩ :: vs4 ++ ⟨i64, v2⟩ :: vs3 ++
      ⟨i64, v1⟩ :: vs2 ++ ⟨i64, v0⟩ :: vs1) ++ vsLocal := by simp [vsL7, hEq6, List.append_assoc]
  refine mkPtrOff_wp (vsLocal := vsL7)
    (by rw [hEq7]; exact (hLift _ dstLvl dst0 hDstLt hDstVal).1)
    (by rw [hEq7]; exact (hLift _ dstLvl dst0 hDstLt hDstVal).2)
    (fun _ _ h => by cases h) fun vs8 b3 b3V hb3 hb3V => ?_
  rw [denote_store_eq, hb3]
  have hv3Read : denoteArg ((vs8 ++ vsL7) ++ vsOuter)
      (.var (vsL7.length + vs8.length - 1 - (vsL3.length + vs4.length))) = some (.var v3) := by
    have hPreEq : vs8 ++ vsL7 =
        (vs8 ++ vs7 ++ vs6 ++ vs5) ++ ⟨i64, v3⟩ :: (vs4 ++ vsL3) := by
      simp [vsL7, vsL6, vsL5, vsL4, List.append_assoc]
    rw [hPreEq]; exact hReadV _ v3 _ _ (by simp [vsL7, vsL6, vsL5, vsL4]; omega)
  rw [hv3Read]; dsimp only [wp, arg_val_var]; rw [hb3V]
  refine ⟨hStOk 24 (by omega), ?_⟩
  rw [hst3, storeBytes_take_step m0 dst0 bs (byteOff + 24) 8 (by omega) (by omega),
    show byteOff + 24 + 8 = byteOff + 32 by omega]
  let vsExtraAll := vs8 ++ vs7 ++ vs6 ++ vs5 ++ ⟨i64, v3⟩ :: vs4 ++ ⟨i64, v2⟩ :: vs3 ++
      ⟨i64, v1⟩ :: vs2 ++ ⟨i64, v0⟩ :: vs1
  have hEq8 : vs8 ++ vsL7 = vsExtraAll ++ vsLocal := by
    simp [vsExtraAll, hEq7, List.append_assoc]
  have hL8 : vsL7.length + vs8.length = vsLocal.length + vsExtraAll.length := by
    have : (vs8 ++ vsL7).length = (vsExtraAll ++ vsLocal).length := congrArg List.length hEq8
    simp only [List.length_append] at this; omega
  rw [hEq8, hL8]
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
    simpa [emitCopyChunks4] using hCont []
  | n + 1, byteOff, cont, vsLocal, hSL, hSV, hDL, hDV, hSN, hDN, hLe, hCont => by
    dsimp only [emitCopyChunks4]
    refine emitCopyChunk4_wp hSL hSV hDL hDV hSN hDN hLoad hDom hDisj (by omega) hBnd fun vsE1 => ?_
    have hLen1 : vsLocal.length + vsE1.length = (vsE1 ++ vsLocal).length := by simp; omega
    rw [hLen1]
    refine emitCopyChunks4_wp srcLvl dstLvl srcNorm0? dstNorm0? hLoad hDom hDisj hBnd
      n (byteOff + 32) cont (vsE1 ++ vsLocal)
      (by rw [List.length_append]; omega) (list_getElem?_append_lvl hSL hSV)
      (by rw [List.length_append]; omega) (list_getElem?_append_lvl hDL hDV)
      (fun bl off0 h => let ⟨hlt, bv, hg, heq⟩ := hSN bl off0 h;
        ⟨by rw [List.length_append]; omega, bv, list_getElem?_append_lvl hlt hg, heq⟩)
      (fun bl off0 h => let ⟨hlt, bv, hg, heq⟩ := hDN bl off0 h;
        ⟨by rw [List.length_append]; omega, bv, list_getElem?_append_lvl hlt hg, heq⟩)
      (by omega) fun vsE2 => ?_
    have hRes := hCont (vsE2 ++ vsE1)
    have hOffEq : byteOff + 32 + n * 32 = byteOff + (n + 1) * 32 := by omega
    have hLenEq : (vsE1 ++ vsLocal).length + vsE2.length = vsLocal.length + (vsE2 ++ vsE1).length :=
      by
      simp; omega
    rw [hOffEq, hLenEq, List.append_assoc]
    simpa [List.append_assoc] using hRes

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
    simpa [emitCopyRem64] using hCont []
  | n + 1, byteOff, cont, vsLocal, hSL, hSV, hDL, hDV, hSN, hDN, hLe, hCont => by
    dsimp only [emitCopyRem64]
    have hS : (m0.storeBytes dst0 (bs.take byteOff)).loadBytes (src0 + BitVec.ofNat 64 byteOff) 8 =
        some ((bs.drop byteOff).take 8) := by
      rw [loadBytes_storeBytes_disjoint m0 _ dst0 8 (bs.take byteOff) (fun i hi j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rw [List.length_take] at hj
        exact hDisj (byteOff + i) (by omega) j (by omega))]
      exact loadBytes_take_slice m0 src0 bs byteOff 8 hLoad (by omega)
    obtain ⟨v0, hlv0⟩ := loadVal_of_loadBytes_nonBool (t := i64) (by decide) hS
    obtain ⟨b0', hb0', _, hst0⟩ := loadVal_nonBool_spec (t := i64) (by decide) rfl hlv0
    change (m0.storeBytes dst0 (bs.take byteOff)).loadBytes _ 8 = some b0' at hb0'
    rw [hS] at hb0'; cases hb0'
    refine mkPtrOff_wp hSL hSV hSN fun vs1 a0 a0V ha0 ha0V => ?_
    rw [denote_load_eq, ha0]; dsimp only [wp]; rw [ha0V]
    refine ⟨v0, hlv0, ?_⟩
    let vsL1 := ⟨i64, v0⟩ :: (vs1 ++ vsLocal)
    have hL1 : vsLocal.length + vs1.length + 1 = vsL1.length := by simp [vsL1]; omega
    rw [← List.cons_append, hL1]
    have hEq1 : vsL1 = (⟨i64, v0⟩ :: vs1) ++ vsLocal := by simp [vsL1]
    refine mkPtrOff_wp (vsLocal := vsL1)
      (by rw [hEq1, List.length_append]; omega)
      (by rw [hEq1]; exact list_getElem?_append_lvl hDL hDV)
      (fun bl off0 h => let ⟨hlt, bv, hg, heq⟩ := hDN bl off0 h
        ⟨by rw [hEq1, List.length_append]; omega, bv,
         (by rw [hEq1]; exact list_getElem?_append_lvl hlt hg), heq⟩)
      fun vs2 b0 b0V hb0 hb0V => ?_
    rw [denote_store_eq, hb0]
    have hvRead : denoteArg ((vs2 ++ vsL1) ++ vsOuter)
        (.var (vsL1.length + vs2.length - 1 - (vsLocal.length + vs1.length))) = some (.var v0) := by
      have hIdx : vsL1.length + vs2.length - 1 - (vsLocal.length + vs1.length) = vs2.length := by
        simp [vsL1]; omega
      rw [hIdx]; dsimp only [denoteArg, lookupV]
      rw [List.append_assoc, listGet?_eq_getElem?, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.cons_append, List.getElem?_cons_zero]; dsimp only; rw [castTy_self]
    rw [hvRead]; dsimp only [wp, arg_val_var]; rw [hb0V]
    have hStOk : storeOk (m0.storeBytes dst0 (bs.take byteOff)) i64 (dst0 +
      BitVec.ofNat 64 byteOff) := by
      rw [storeOk_iff_forall_mem]; intro j hj
      have hj8 : j < 8 := hj
      rw [storeBytes_preserves_dom m0 dst0 (bs.take byteOff) (fun q hq => hDom q (by
        rw [List.length_take] at hq; omega))]
      simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using hDom (byteOff + j) (by omega)
    refine ⟨hStOk, ?_⟩
    rw [hst0, storeBytes_take_step m0 dst0 bs byteOff 8 (by omega) (by omega)]
    let vsL2 := vs2 ++ vsL1
    have hL2 : vsL1.length + vs2.length = vsL2.length := by simp [vsL2]; omega
    have hEq2 : vsL2 = (vs2 ++ ⟨i64, v0⟩ :: vs1) ++ vsLocal := by simp [vsL2, hEq1,
      List.append_assoc]
    rw [hL2]
    refine emitCopyRem64_wp srcLvl dstLvl srcNorm0? dstNorm0? hLoad hDom hDisj hBnd
      n (byteOff + 8) cont vsL2
      (by rw [hEq2, List.length_append]; omega)
      (by rw [hEq2]; exact list_getElem?_append_lvl hSL hSV)
      (by rw [hEq2, List.length_append]; omega)
      (by rw [hEq2]; exact list_getElem?_append_lvl hDL hDV)
      (fun bl off0 h => let ⟨hlt, bv, hg, heq⟩ := hSN bl off0 h
        ⟨by rw [hEq2, List.length_append]; omega, bv,
         (by rw [hEq2]; exact list_getElem?_append_lvl hlt hg), heq⟩)
      (fun bl off0 h => let ⟨hlt, bv, hg, heq⟩ := hDN bl off0 h
        ⟨by rw [hEq2, List.length_append]; omega, bv,
         (by rw [hEq2]; exact list_getElem?_append_lvl hlt hg), heq⟩)
      (by omega) fun vsE3 => ?_
    have hRes := hCont (vsE3 ++ (vs2 ++ ⟨i64, v0⟩ :: vs1))
    have hOffEq : byteOff + 8 + n * 8 = byteOff + (n + 1) * 8 := by omega
    have hLenEq : vsL2.length + vsE3.length =
        vsLocal.length + (vsE3 ++ (vs2 ++ ⟨i64, v0⟩ :: vs1)).length := by
      simp [vsL2, vsL1]; omega
    rw [hOffEq, hLenEq]
    simpa [hEq2, List.append_assoc] using hRes

/-- WP soundness for `mkSmallDisjointCopy`. -/
private theorem mkSmallDisjointCopy_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {w : Nat} (hw : w = 32 ∨ w = 64) {isLt : Bool}
    (initVal bndVal : BitVec w) {trip : Nat} {st : CopyStream} {cs : ConcCopyStream}
    {o1 o2 : BitVec 64} {baseArg : Arg K i64} {baseA srcBaseA dstBaseA : Arg Val i64}
    {c1 c2 : BitVec 64} {fls : TFlat rs} {m0 : Mem 64} {JLoop : Cont [.bits w]}
    (hTrip : ZeroPeel.constTripCount? w isLt initVal bndVal = some trip)
    (hTripPos : 1 ≤ trip) (hBytesLe : trip * (1 <<< st.shift) ≤ 128)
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
  have hCmpStep : ∀ i' : BitVec w, i'.toNat < hiCut →
      (if isLt then decide (i' < bndVal) else decide (i' ≤ bndVal)) = true := by
    intro i' hi; dsimp only [hiCut] at hi
    cases isLt <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hi ⊢
    · rw [BitVec.le_def]; omega
    · rw [BitVec.lt_def]; exact hi
  have hTripLtW : trip < 2 ^ w := by
    have : 1 ≤ 1 <<< st.shift := by
      cases hs64 : st.is64 <;> simp [CopyStream.shift, hs64]
    have : trip ≤ trip * (1 <<< st.shift) := Nat.le_mul_of_pos_right trip this
    rcases hw with rfl | rfl <;> omega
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
  have hBody :
      let vs3 : List ((t : Ty) × Val t) := [⟨i64, dst0⟩, ⟨i64, src0⟩, ⟨i64, baseA.val⟩]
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
      exact ⟨by simp [vs3], baseA.val, rfl, hSrc0Eq.symm⟩
    have hDN : ∀ bl off0, dstNorm0? = some (bl, off0) →
        bl < vs3.length ∧ ∃ bv, vs3[vs3.length - 1 - bl]? = some ⟨i64, bv⟩ ∧ bv + off0 = dst0 := by
      intro bl off0 h; dsimp only [dstNorm0?] at h; split at h <;> cases h
      exact ⟨by simp [vs3], baseA.val, rfl, hDst0Eq.symm⟩
    have hm0Eq : m0 = m0.storeBytes dst0 (bs.take 0) := by rw [List.take_zero, storeBytes_nil]
    rw [hm0Eq]
    refine emitCopyChunks4_wp 1 2 srcNorm0? dstNorm0? hLoad' hDom' hDisj' (by omega)
      chunks4 0 _ vs3 (by simp [vs3]) rfl (by simp [vs3]) rfl hSN hDN
      (by dsimp [chunks4, nBytes]; omega)
      fun vsE1 => ?_
    let vsL1 := vsE1 ++ vs3
    have hL1 : vs3.length + vsE1.length = vsL1.length := by simp [vsL1]; omega
    rw [hL1]
    refine emitCopyRem64_wp 1 2 srcNorm0? dstNorm0? hLoad' hDom' hDisj' (by omega)
      rem64 (0 + chunks4 * 32) _ vsL1
      (by simp [vsL1, vs3]) (list_getElem?_append_lvl (vsLocal := vs3) (by simp [vs3]) rfl)
      (by simp [vsL1, vs3]) (list_getElem?_append_lvl (vsLocal := vs3) (by simp [vs3]) rfl)
      (fun bl off0 h => let ⟨hlt, bv, hg, heq⟩ := hSN bl off0 h;
        ⟨by rw [show vsL1.length = vsE1.length + vs3.length by simp [vsL1]]; omega,
         bv, list_getElem?_append_lvl hlt hg, heq⟩)
      (fun bl off0 h => let ⟨hlt, bv, hg, heq⟩ := hDN bl off0 h;
        ⟨by rw [show vsL1.length = vsE1.length + vs3.length by simp [vsL1]]; omega,
         bv, list_getElem?_append_lvl hlt hg, heq⟩)
      (by dsimp [chunks4, rem64, nBytes]; omega) fun vsE2 => ?_
    let vsL2 := vsE2 ++ vsL1
    have hL2 : vsL1.length + vsE2.length = vsL2.length := by simp [vsL2]; omega
    rw [hL2]
    have hEq2 : vsL2 = (vsE2 ++ vsE1) ++ vs3 := by simp [vsL2, vsL1, List.append_assoc]
    have hDiv4 : 4 ∣ nBytes := by
      dsimp only [nBytes]; cases hs64 : st.is64 <;> simp [CopyStream.shift, hs64]
      · exact ⟨trip, by omega⟩
      · exact ⟨2 * trip, by omega⟩
    let off2 := 0 + chunks4 * 32 + rem64 * 8
    split
    · next hRem32 =>
      have hMod4 : nBytes % 8 = 4 := beq_iff_eq.mp hRem32
      have hOff4 : off2 + 4 = bs.length := by
        dsimp only [off2, chunks4, rem64]; omega
      have hS4 : (m0.storeBytes dst0 (bs.take off2)).loadBytes (src0 + BitVec.ofNat 64 off2) 4 =
          some ((bs.drop off2).take 4) := by
        rw [loadBytes_storeBytes_disjoint m0 _ dst0 4 (bs.take off2) (fun i hi j hj => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rw [List.length_take] at hj
          exact hDisj' (off2 + i) (by omega) j (by omega))]
        exact loadBytes_take_slice m0 src0 bs off2 4 hLoad' (by omega)
      obtain ⟨v32, hlv32⟩ := loadVal_of_loadBytes_nonBool (t := i32) (by decide) hS4
      obtain ⟨b4', hb4', _, hst4⟩ := loadVal_nonBool_spec (t := i32) (by decide) rfl hlv32
      change (m0.storeBytes dst0 (bs.take off2)).loadBytes _ 4 = some b4' at hb4'
      rw [hS4] at hb4'; cases hb4'
      refine mkPtrOff_wp (vsLocal := vsL2)
        (by rw [hEq2]; simp [vs3]; omega)
        (by rw [hEq2]; exact list_getElem?_append_lvl (by simp [vs3]) rfl)
        (fun bl off0 h => let ⟨hlt, bv, hg, heq⟩ := hSN bl off0 h
          ⟨by rw [hEq2, List.length_append]; omega, bv,
           (by rw [hEq2]; exact list_getElem?_append_lvl hlt hg), heq⟩)
        fun vs3' a32 a32V ha32 ha32V => ?_
      rw [denote_load_eq, ha32]; dsimp only [wp]; rw [ha32V]
      refine ⟨v32, hlv32, ?_⟩
      let vsL3 := ⟨i32, v32⟩ :: (vs3' ++ vsL2)
      have hL3 : vsL2.length + vs3'.length + 1 = vsL3.length := by simp [vsL3]; omega
      rw [← List.cons_append, hL3]
      have hEq3 : vsL3 = (⟨i32, v32⟩ :: vs3' ++ vsE2 ++ vsE1) ++ vs3 := by
        simp [vsL3, hEq2, List.append_assoc]
      refine mkPtrOff_wp (vsLocal := vsL3)
        (by rw [hEq3]; simp [vs3]; omega)
        (by rw [hEq3]; exact list_getElem?_append_lvl (by simp [vs3]) rfl)
        (fun bl off0 h => let ⟨hlt, bv, hg, heq⟩ := hDN bl off0 h
          ⟨by rw [hEq3, List.length_append]; omega, bv,
           (by rw [hEq3]; exact list_getElem?_append_lvl hlt hg), heq⟩)
        fun vs4' b32 b32V hb32 hb32V => ?_
      rw [denote_store_eq, hb32]
      have hvRead : denoteArg ((vs4' ++ vsL3) ++ vsOuter)
          (.var (vsL3.length + vs4'.length - 1 - (vsL2.length + vs3'.length))) = some (.var v32) :=
            by
        have hIdx : vsL3.length + vs4'.length - 1 - (vsL2.length + vs3'.length) = vs4'.length := by
          simp [vsL3]; omega
        rw [hIdx]; dsimp only [denoteArg, lookupV]
        rw [List.append_assoc, listGet?_eq_getElem?, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.cons_append, List.getElem?_cons_zero]; dsimp only; rw [castTy_self]
      rw [hvRead]; dsimp only [wp, arg_val_var]; rw [hb32V]
      have hStOk : storeOk (m0.storeBytes dst0 (bs.take off2)) i32 (dst0 + BitVec.ofNat 64 off2) :=
        by
        rw [storeOk_iff_forall_mem]; intro j hj
        have hj4 : j < 4 := hj
        rw [storeBytes_preserves_dom m0 dst0 (bs.take off2) (fun q hq => hDom' q (by
          rw [List.length_take] at hq; omega))]
        simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using hDom' (off2 + j) (by omega)
      refine ⟨hStOk, ?_⟩
      rw [hst4, storeBytes_take_step m0 dst0 bs off2 4 (by omega) (by omega), hOff4,
        List.take_length]
      have hL4 : vsL3.length + vs4'.length = (vs4' ++ vsL3).length := by simp; omega
      rw [hL4]; exact hEnd (vs4' ++ vsL3)
    · next hNotRem32 =>
      have hMod0 : nBytes % 8 = 0 := by
        rcases hDiv4 with ⟨k, hk⟩
        have hNe4 : nBytes % 8 ≠ 4 := by
          intro h4; exact hNotRem32 (beq_iff_eq.mpr h4)
        omega
      have hOffEq : off2 = bs.length := by dsimp only [off2, chunks4, rem64]; omega
      rw [show (0 + chunks4 * 32 + rem64 * 8) = bs.length from hOffEq, List.take_length]
      exact hEnd vsL2
  dsimp only [mkSmallDisjointCopy]
  rw [wp_let_op1, hBase]; dsimp only [OpCode.wp, vals, pushTup]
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
      rw [wp_let_op1, hDst2 src0]; dsimp only [OpCode.wp, vals, pushTup]
      have hEq : dstBaseA.val = dst0 := by rw [← hDst0Adj, hZ', BitVec.add_zero]
      rw [hEq]; exact hB
    · rw [wp_let_op2, hDst2 src0]
      simp only [denoteArg, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2, pushTup]
      change wp Γ Q X (denote Val Cont bodyT (⟨i64,
        dstBaseA.val + ((initVal.setWidth 64 + o2) <<< st.shift)⟩ :: _) _) m0
      rw [hDst0Adj]; exact hB
  split
  · next hZ =>
    have hZ' : (initVal.setWidth 64 + o1) <<< st.shift = 0#64 := beq_iff_eq.mp hZ
    rw [wp_let_op1, hSrc1]; dsimp only [OpCode.wp, vals, pushTup]
    have hEq : srcBaseA.val = src0 := by rw [← hSrc0Adj, hZ', BitVec.add_zero]
    rw [hEq]; exact hBindDst _ hBody
  · rw [wp_let_op2, hSrc1]
    simp only [denoteArg, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2, pushTup]
    change wp Γ Q X (denote Val Cont _ (⟨i64,
      srcBaseA.val + ((initVal.setWidth 64 + o1) <<< st.shift)⟩ :: _) _) m0
    rw [hSrc0Adj]; exact hBindDst _ hBody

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
  dsimp only [trySmallDisjointCopy] at ht
  split at ht
  · cases ht
  · next hJmpB =>
    have hJmp0 : zpJumps 0 (ZeroPeel.stripJnzFalse body) = 0 := by simp at hJmpB; omega
    split at ht
    · next iv bv k1 c1 k2 c2 o1 o2 hResI hResB hRes1 hRes2 hO1 hO2 =>
      split at ht
      · next hKEq =>
        have hkEq : k1 = k2 := beq_iff_eq.mp hKEq; subst hkEq
        split at ht
        · next trip hTrip =>
          split at ht
          · next hCond =>
            cases ht
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
            obtain ⟨⟨⟨⟨hTripPos, _⟩, hBytesLe⟩, hDisj1⟩, hDisj2⟩ := hCond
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
            have hRelV := ctxRel_refl_vs (vs := vsOuter);
              have hRelL := ctxRel_refl_ls (ls := lsOuter)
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
              have hDisj1Step : ∀ s ∈ [cs], RangeDisjFrom (stepDstRanges w false (i', ()) [cs])
                  (s.srcPtr w false (i', ())) s.elemBytes := by
                intro s hs p hp a ha b hb
                simp only [List.mem_singleton] at hs; subst hs
                simp only [stepDstRanges, List.map_cons, List.map_nil, List.mem_singleton] at hp
                subst hp
                have hPtrDiff : cs.dstPtr w false (i', ()) - cs.srcPtr w false (i', ()) =
                    (c2 + ((iv.setWidth 64 + o2) <<< st.shift)) -
                    (c1 + ((iv.setWidth 64 + o1) <<< st.shift)) := by
                  have hIvEq : ivTupVal64 w false (i', ()) cs.srcIvIdx =
                      ivTupVal64 w false (i', ()) cs.dstIvIdx := by
                    dsimp [ivTupVal64, ivTupVal]
                  have hShAdd : ∀ a b : BitVec 64,
                      (a + b) <<< st.shift = (a <<< st.shift) + (b <<< st.shift) := fun a b => by
                    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow,
                      BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_mul]
                  dsimp only [ConcCopyStream.dstPtr, ConcCopyStream.srcPtr]
                  rw [hIvEq]; dsimp only [cs, ConcCopyStream.shift, CopyStream.shift]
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
                  rw [BitVec.add_assoc baseA.val, BitVec.add_assoc baseA.val, hCancel]
                  rw [bv64_add_left_comm c2 x1 y2, bv64_add_left_comm c1 x1 y1, hCancel]
                  rw [bv64_add_left_comm c2 x2 y2, bv64_add_left_comm c1 x2 y1, hCancel]
                have hEbLe : cs.elemBytes ≤ trip * cs.elemBytes :=
                  Nat.le_mul_of_pos_left _ hTripPos
                have hebEq' : cs.elemBytes = 1 <<< st.shift := by
                  cases hs64 : st.is64 <;> simp [cs, ConcCopyStream.elemBytes, CopyStream.shift,
                    hs64]
                have hTripEb : trip * cs.elemBytes = trip * (1 <<< st.shift) := by rw [hebEq']
                have h1' : cs.elemBytes ≤ (cs.dstPtr w false (i', ()) - cs.srcPtr w false (i',
                  ())).toNat := by
                  rw [hPtrDiff]; omega
                have h2' : cs.elemBytes ≤ (cs.srcPtr w false (i', ()) - cs.dstPtr w false (i',
                  ())).toNat := by
                  have hNeg : cs.srcPtr w false (i', ()) - cs.dstPtr w false (i', ()) =
                      (c1 + ((iv.setWidth 64 + o1) <<< st.shift)) -
                      (c2 + ((iv.setWidth 64 + o2) <<< st.shift)) := by
                    rw [← bv64_neg_sub (cs.dstPtr w false (i', ())) (cs.srcPtr w false (i', ())),
                      hPtrDiff, bv64_neg_sub]
                  rw [hNeg]; omega
                have := disjoint_sameBase_bytes h1' h2' 0#64 ha hb
                simpa using this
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
          · cases ht
        · cases ht
      · cases ht
    · cases ht

/-! ## Section 4: Post-`Canon` Small Constant-Trip Fill WP -/

/-- WP soundness for `mkNormSmallFill` (`initVal = 0`, `st.off? = none`, `st.base = base +
constOff`). -/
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
  have hTripSpec :
      (isLt = false → bndVal.toNat + 1 < 2 ^ w) ∧
      (if isLt then trip = bndVal.toNat else trip = bndVal.toNat + 1) := by
    dsimp only [ZeroPeel.constTripCount?] at hTrip
    cases isLt <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
      Nat.zero_mod] at hTrip ⊢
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
  have hSumCut : (0#w : BitVec w).toNat + trip = hiCut := by
    dsimp only [hiCut]; cases isLt <;> simpa using hTripSpec.2
  have hCmpStep : ∀ i' : BitVec w, i'.toNat < hiCut →
      (if isLt then decide (i' < bndVal) else decide (i' ≤ bndVal)) = true := by
    intro i' hi; dsimp only [hiCut] at hi
    cases isLt <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hi ⊢
    · rw [BitVec.le_def]; omega
    · rw [BitVec.lt_def]; exact hi
  have hShPos : 1 ≤ 1 <<< st.shift := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow
  let iTrip := 0#w + BitVec.ofNat w trip
  have hTripLtW : trip < 2 ^ w := by
    have : trip ≤ trip * (1 <<< st.shift) := Nat.le_mul_of_pos_right trip hShPos
    rcases hwEq with rfl | rfl <;> omega
  have hITripNat : iTrip.toNat = hiCut := by
    dsimp only [iTrip]
    rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTripLtW]
    have := hSumCut; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add] at this
    exact this
  have hExitFalse :
      ¬ ((if isLt then decide (iTrip < bndVal) else decide (iTrip ≤ bndVal)) = true) := by
    dsimp only [hiCut] at hITripNat
    cases isLt <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hITripNat ⊢
    · rw [BitVec.le_def]; omega
    · rw [BitVec.lt_def]; omega
  have hShLe3 : st.shift ≤ 3 := hMatch.2.2.1 ▸ sc.hShLe
  have hTripLe32 : trip ≤ 2 ^ 32 :=
    Nat.le_trans (Nat.le_mul_of_pos_right trip hShPos) hBytesSmall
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
    rw [hO0]; cases hwEq with
    | inl h32 => subst h32; simp
    | inr h64 => subst h64; simp
  let k64 := 8 >>> st.shift
  let n64 := trip / k64
  let rem := trip % k64
  have hk64Pos : 1 ≤ k64 := by
    dsimp only [k64]; have : st.shift = 0 ∨ st.shift = 1 ∨ st.shift = 2 ∨ st.shift = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have hkEq8 : k64 * sc.tAtom.bytes = 8 := by
    dsimp only [k64]; rw [← hMatch.2.2.1]; exact sc.hK64Mul
  have hSplitTrip : n64 * k64 + rem = trip := by
    simpa [Nat.mul_comm] using Nat.div_add_mod trip k64
  let memFinal := m.storeBytes ptr0 (List.replicate trip sc.atomBytes).flatten
  have hEndRun : ∀ (vsPre : List ((t : Ty) × Val t)),
      wp Γ Q X (denote Val Cont
        (TFlat.let_ (op1 (.copy (.bits w)) (.imm iTrip))
          (shiftTFlat 1 vsPre.length (unshiftLabelsTFlat 0 (stripJnzFalse body))))
        (vsPre ++ vs) ls) memFinal := by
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
    rw [List.nil_append, hUn]; exact hFalseExit iTrip memFinal hExitFalse hJEnd
  have hSpF := splatVal64_shift_bytes sc.fillAtom
    (by simpa [hMatch.2.2.1, hMatch.2.2.2] using sc.hSplat)
  have hRemRun : ∀ (vsEx1 : List ((t : Ty) × Val t)) (hPtr1 : lookupV ((vsEx1 ++ [⟨i64, ptr0⟩, ⟨i64,
    baseA.val⟩]) ++ vs) i64 vsEx1.length = some ptr0),
      let mem1 := m.storeBytes ptr0 (List.replicate (n64 * k64) sc.atomBytes).flatten
      ∀ (tRem : Ty) (vRem : Val tRem) (stride : Nat),
        (⟨sc.tAtom, sc.fillAtom⟩ : (u : Ty) × Val u) = ⟨tRem, vRem⟩ →
        stride = tRem.bytes →
        wp Γ Q X (denote Val Cont
          (mkConstStoreRun tRem vRem stride rem vsEx1.length (n64 * 8) fun p2 _ =>
            TFlat.let_ (op1 (.copy (.bits w)) (.imm iTrip))
              (shiftTFlat 1 (2 + p2) (unshiftLabelsTFlat 0 (stripJnzFalse body))))
          ((vsEx1 ++ [⟨i64, ptr0⟩, ⟨i64, baseA.val⟩]) ++ vs) ls) mem1 := by
    intro vsEx1 hPtr1 mem1 tRem vRem stride hSig hStr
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
      have hmem := (storeOk_iff_forall_mem m sc.tAtom _).1
        (hOkAll _ (Nat.lt_of_lt_of_le hq hn64Mul)) (j % sc.tAtom.bytes) (Nat.mod_lt _ sc.bytes_pos)
      have hsp : sc.tAtom.bytes * (j / sc.tAtom.bytes) + j % sc.tAtom.bytes = j :=
        Nat.div_add_mod j sc.tAtom.bytes
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, hsp] at hmem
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
      ((vsEx1 ++ [⟨i64, ptr0⟩, ⟨i64, baseA.val⟩]) ++ vs) ls hPtr1 hBndR hOkRem _ ?_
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
        (extra2 ++ vsEx1 ++ [(⟨i64, ptr0⟩ : (t : Ty) × Val t), ⟨i64, baseA.val⟩]).length := by
      simp; omega
    rw [hL, show extra2 ++ (vsEx1 ++ [⟨i64, ptr0⟩, ⟨i64, baseA.val⟩] ++ vs) =
        (extra2 ++ vsEx1 ++ [⟨i64, ptr0⟩, ⟨i64, baseA.val⟩]) ++ vs by simp [List.append_assoc]]
    exact hEndRun (extra2 ++ vsEx1 ++ [⟨i64, ptr0⟩, ⟨i64, baseA.val⟩])
  -- Execute outer base + st.base bindings
  dsimp only [mkNormSmallFill]
  rw [wp_let_op1, hBase]; dsimp only [OpCode.wp, vals, pushTup]
  have hStBase1 : denoteArg (⟨i64, baseA.val⟩ :: vs) (tArgShift 1 st.base) = some sc.baseA := by
    simpa [tArgShift] using (denoteArg_shiftArgAbove (vsPre := []) (vsNew := [⟨i64, baseA.val⟩])
      (vsPost := vs) st.base).trans hMatch.1
  rw [wp_let_op1, hStBase1]; dsimp only [OpCode.wp, vals, pushTup]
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
    have hStep0 := fun tRem vRem stride hSig hStr => by
      have h0 := hRemRun [] hPtr0L tRem vRem stride hSig hStr
      rw [hm1Eq, hn64, Nat.zero_mul] at h0
      exact h0
    split
    · next hSh =>
      simpa only [List.nil_append, List.cons_append, List.length_nil] using
        hStep0 (.bits 8) (st.fill64.setWidth 8) 1 (hSpF.1 hSh) rfl
    · next hSh =>
      simpa only [List.nil_append, List.cons_append, List.length_nil] using
        hStep0 (.bits 16) (st.fill64.setWidth 16) 2 (hSpF.2.1 hSh) rfl
    · next hSh =>
      simpa only [List.nil_append, List.cons_append, List.length_nil] using
        hStep0 (.bits 32) (st.fill64.setWidth 32) 4 (hSpF.2.2.1 hSh) rfl
    · next _ h0 h1 h2 =>
      have hGe3 : st.shift ≥ 3 := by
        cases hS : st.shift with
        | zero => exact absurd hS h0
        | succ n => cases n with
          | zero => exact absurd hS h1
          | succ m => cases m with
            | zero => exact absurd hS h2
            | succ _ => omega
      have ⟨_, hSig⟩ := hSpF.2.2.2 hGe3
      simpa only [List.nil_append, List.cons_append, List.length_nil] using
        hStep0 i64 st.fill64 8 hSig rfl
  | succ r =>
    have hn64' : trip / (8 >>> st.shift) = r + 1 := hn64
    rw [hn64']; dsimp only
    have hn64Mul : n64 * k64 ≤ trip := by omega
    have hOkWide : ∀ j < n64, storeOk m i64 (ptr0 + BitVec.ofNat 64 (0 + 8 * j)) := by
      simpa only [Nat.zero_add] using storeOk_split_8 m sc.tAtom ptr0 n64 k64 hkEq8
        sc.bytes_pos (fun j hj => hOkAll j (Nat.lt_of_lt_of_le hj hn64Mul))
    have hOk0 : storeOk m i64 ptr0 := by simpa using hOkWide 0 (by omega)
    rw [wp_let_op2]
    have hVar1 : denoteArg (⟨i64, ptr0⟩ :: ⟨i64,
      baseA.val⟩ :: vs) (.var 1) = some (.var baseA.val) := by
      dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
    rw [hVar1]
    simp only [denoteArg, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2,
      arg_val_var, pushTup]
    have hSubPtr : baseA.val - (Arg.imm (t := i64) (-constOff)).val = ptr0 := by
      change baseA.val - -constOff = ptr0
      rw [BitVec.sub_neg, hPtr0Eq, hBaseOff]
    rw [hSubPtr, denote_store_eq]
    have hVar0 : denoteArg (⟨i64, ptr0⟩ :: ⟨i64, ptr0⟩ :: ⟨i64, baseA.val⟩ :: vs) (.var 0) =
        some (.var (t := i64) ptr0) := by
      dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
    rw [hVar0]; dsimp only [denoteArg, wp, arg_val_var, Arg.val]
    refine ⟨hOk0, ?_⟩
    let wBytes :=
      Int.toBytes i64.bytes (BitVec.setWidth (8 * i64.bytes) (toBits i64 st.fill64)).toInt
    have hSt0Eq : storeMem m i64 ptr0 st.fill64 = m.storeBytes ptr0 wBytes := by
      dsimp only [storeMem, wBytes]; rw [mem_storeInt_def]
    have hWBytesEq : wBytes = (List.replicate k64 sc.atomBytes).flatten := by
      dsimp only [wBytes, k64]
      have hSw : BitVec.setWidth (8 * i64.bytes) (toBits i64 st.fill64) = st.fill64 := rfl
      rw [hSw, ← hMatch.2.2.2]
      change Int.toBytes 8 sc.fill64.toInt = _
      rw [← sc.hWideBytes, ← hMatch.2.2.1]; rfl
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
      have : n64 ≤ trip := Nat.div_le_self _ _
      have : n64 * 8 ≤ trip * 8 := Nat.mul_le_mul_right 8 this
      omega
    have hPtr1' : lookupV (⟨i64, ptr0⟩ :: ⟨i64, ptr0⟩ :: ⟨i64,
      baseA.val⟩ :: vs) i64 1 = some ptr0 := by
      dsimp [lookupV, listGet?]; rw [castTy_self]
    refine mkConstStoreRun_wp i64 st.fill64 8 rfl (by decide) r 1 8
      (⟨i64, ptr0⟩ :: ⟨i64, ptr0⟩ :: ⟨i64, baseA.val⟩ :: vs) ls hPtr1' hBndR hOkR _ ?_
    intro extra1
    have hMemAfter : (storeMem m i64 ptr0 st.fill64).storeBytes (ptr0 + BitVec.ofNat 64 8)
        (List.replicate r wBytes).flatten =
        m.storeBytes ptr0 (List.replicate (n64 * k64) sc.atomBytes).flatten := by
      rw [hSt0Eq, ← hWLen, storeBytes_append m ptr0 wBytes (List.replicate r wBytes).flatten (by
        rw [hWLen, length_flatten_replicate, hWLen]; exact hBndR)]
      rw [← List.flatten_cons, ← List.replicate_succ, ← hn64, hWBytesEq, flatten_replicate_flatten]
    rw [hMemAfter]
    let ptrEntry : (t : Ty) × Val t := ⟨i64, ptr0⟩
    have hPtrEx : lookupV (((extra1 ++ [ptrEntry]) ++ [ptrEntry, ⟨i64, baseA.val⟩]) ++ vs)
        i64 (extra1 ++ [ptrEntry]).length = some ptr0 := by
      rw [List.append_assoc, List.append_assoc]
      simpa using (lookupV_append_extra (extra1 ++ [ptrEntry])
        (ptrEntry :: ⟨i64, baseA.val⟩ :: vs) (t := i64) (idx := 0)).trans
        (by dsimp [ptrEntry, lookupV, listGet?]; rw [castTy_self])
    have hLenEx : (extra1 ++ [ptrEntry]).length = 1 + extra1.length := by simp; omega
    have hOffEx : 8 + r * 8 = n64 * 8 := by omega
    have hStackEq : extra1 ++ ptrEntry :: ptrEntry :: ⟨i64, baseA.val⟩ :: vs =
        ((extra1 ++ [ptrEntry]) ++ [ptrEntry, ⟨i64, baseA.val⟩]) ++ vs := by
      simp [List.append_assoc]
    rw [hStackEq, hOffEx, ← hLenEx]
    split
    · next hSh =>
      exact hRemRun (extra1 ++
        [ptrEntry]) hPtrEx (.bits 8) (st.fill64.setWidth 8) 1 (hSpF.1 hSh) rfl
    · next hSh =>
      exact hRemRun (extra1 ++
        [ptrEntry]) hPtrEx (.bits 16) (st.fill64.setWidth 16) 2 (hSpF.2.1 hSh) rfl
    · next hSh =>
      exact hRemRun (extra1 ++
        [ptrEntry]) hPtrEx (.bits 32) (st.fill64.setWidth 32) 4 (hSpF.2.2.1 hSh) rfl
    · next _ h0 h1 h2 =>
      have hGe3 : st.shift ≥ 3 := by
        cases hS : st.shift with
        | zero => exact absurd hS h0
        | succ n => cases n with
          | zero => exact absurd hS h1
          | succ m => cases m with
            | zero => exact absurd hS h2
            | succ _ => omega
      have ⟨_, hSig⟩ := hSpF.2.2.2 hGe3
      exact hRemRun (extra1 ++ [ptrEntry]) hPtrEx i64 st.fill64 8 hSig rfl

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
  have hRun : ∀ (is32 isLt : Bool)
      (initArg bnd : Arg K (.bits (if is32 then 32 else 64))) (st : ZeroPeel.StoreSpec)
      (JLoop : Cont [.bits (if is32 then 32 else 64)]) (sc : ZeroPeel.ScalarStream)
      (bndA : Arg Val (.bits (if is32 then 32 else 64)))
      (bv : BitVec (if is32 then 32 else 64)) (key : BaseKey) (off : BitVec 64) (trip : Nat),
      denoteArg vs bnd = some bndA →
      ZeroPeel.StreamMatchesSpec vs sc st →
      (∀ (iv : BitVec (if is32 then 32 else 64)),
        ZeroPeel.resolveConstVal cenv initArg = some iv → JLoop (iv, ()) m) →
      (∀ (i' : BitVec (if is32 then 32 else 64)) (m' : Mem 64),
        (if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true →
        JLoop (i', ()) m' →
        storeOk m' sc.tAtom (sc.ptr (bv64OfW i')) ∧
        JLoop (i' + BitVec.ofNat (if is32 then 32 else 64) 1, ())
          (storeMem m' sc.tAtom (sc.ptr (bv64OfW i')) sc.fillAtom)) →
      (∀ (i' : BitVec (if is32 then 32 else 64)) (m' : Mem 64),
        ¬ ((if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true) →
        JLoop (i', ()) m' →
        wp Γ Q X (denote Val Cont (ZeroPeel.stripJnzFalse body)
          (⟨.bits (if is32 then 32 else 64), i'⟩ :: vs)
          (⟨[.bits (if is32 then 32 else 64)], JLoop⟩ :: ls)) m') →
      zpJumps 0 (ZeroPeel.stripJnzFalse body) = 0 →
      st.off? = none →
      ZeroPeel.resolveConstVal cenv initArg = some 0#(_) →
      ZeroPeel.resolveConstVal cenv bnd = some bv →
      resolveBaseOff benv st.base = some (key, off) →
      ZeroPeel.constTripCount? (if is32 then 32 else 64) isLt 0#(_) bv = some trip →
      1 ≤ trip → trip * (1 <<< st.shift) ≤ 128 →
      res = mkNormSmallFill (if is32 then 32 else 64) 0#(_) trip st
        (baseKeyToArg benv.size key) off (ZeroPeel.stripJnzFalse body) →
      wp Γ Q X (denote Val Cont res vs ls) m := by
    intro is32 isLt initArg bnd st JLoop sc bndA bv key off trip
      hdBnd hM hJInitFn hStepSc hFlsExit hJmp0 hOffNone hResI hResB hResBase hTrip
      hTripPos hBytes128 hResEq
    subst hResEq
    obtain ⟨bndA', hdBnd', hBV⟩ := ZeroPeel.resolveConstVal_correct hC bnd bv hResB
    rw [hdBnd] at hdBnd'; cases hdBnd'
    obtain ⟨_, baseA, hdBase, hBaseOff⟩ := resolveBaseOff_correct hB hM.1 hResBase
    have hJInit := hJInitFn 0#(_) hResI
    subst hBV
    exact mkNormSmallFill_wp (is32 := is32) rfl bndA.val hOffNone hdBase hBaseOff hTrip
      hTripPos (by omega) hM hJmp0 hJInit hStepSc hFlsExit
  have hUnfold : ∀ (w : Nat) (initArg : Arg K (.bits w)),
      ts0 = [.bits w] → k = .jump (ts := [.bits w]) 0 (initArg, ()) →
      ∃ JLoop : Cont [.bits w],
        (∀ iv, ZeroPeel.resolveConstVal cenv initArg = some iv → JLoop (iv, ()) m) ∧
        (∀ i' m', JLoop (i', ()) m' →
          wp Γ Q X (denote Val Cont body (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], JLoop⟩ :: ls)) m') := by
    intro w initArg hts hk; subst hts; subst hk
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
  dsimp only [tryNormSmallFillSingle] at ht
  split at ht
  · next initArg =>
    cases hm : ZeroPeel.matchMultiFillBody true #[] body with
    | none => rw [hm] at ht; cases ht
    | some p =>
      rw [hm] at ht; rcases p with ⟨fb, stores⟩
      cases fb with
      | b32 isLt bnd =>
        cases stores with
        | nil => cases ht
        | cons st rest =>
          cases rest with
          | nil =>
            dsimp only at ht
            split at ht
            · cases ht
            · next hCond0 =>
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hCond0
              have hJmp0 : zpJumps 0 (ZeroPeel.stripJnzFalse body) = 0 := by omega
              have hOffNone : st.off? = none := by cases hO : st.off? <;> simp_all
              split at ht
              · next iv bv key off hResI hResB hResBase =>
                split at ht
                · next hZeroOff =>
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hZeroOff
                  rcases hZeroOff with ⟨rfl, _⟩
                  split at ht
                  · next trip hTrip =>
                    split at ht
                    · next hTripBnd =>
                      cases ht
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hTripBnd
                      obtain ⟨JLoop, hJInitFn, hBodyStep⟩ := hUnfold 32 initArg rfl rfl
                      have hEmpty : SymExtEnvWf GOuter [] #[] := ⟨rfl, fun _ h => by cases h⟩
                      have hSpecWf := matchMultiFillBody_wf (GOuter := GOuter) (D :=
                        [i32] :: DOuter)
                        (is32 := true) body hEmpty (by simpa [pushTypes] using hwf.1) hm
                      have hBndWf : checkArg GOuter i32 bnd = true :=
                        by simpa [FillBoundWf] using hSpecWf.1
                      obtain ⟨bndA, hdBnd⟩ :=
                        Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hBndWf)
                      obtain ⟨isLt', bnd', ss, hFb, hF2, hBodyMatched⟩ :=
                        matchMultiFillBody_spec (Γ := Γ) (Q := Q) (X := X) (vsOuter := vs) (ls :=
                          ls)
                          (is32 := true) (JLoop := JLoop) hCtxV body hEmpty
                          (by simpa [pushTypes] using hwf.1) hm
                      cases hFb
                      cases hF2 with
                      | cons hM hNil =>
                        cases hNil; rename_i sc
                        refine hRun true isLt initArg bnd st JLoop sc bndA bv key off trip
                          hdBnd hM hJInitFn ?_ ?_ hJmp0 hOffNone hResI hResB hResBase hTrip
                          hTripBnd.1 hTripBnd.2 rfl
                        · intro i' m' hCmp hJi
                          have hSc := hBodyMatched [] i' m' bndA symExtEnvMatch_empty hdBnd hCmp
                            (hBodyStep i' m' hJi)
                          exact ⟨hSc.1.1, hSc.2⟩
                        · intro i' m' hCmp hJi
                          exact (matchMultiFillBody_stripJnz_wp (is32 := true) (ls := ⟨[i32],
                            JLoop⟩ :: ls)
                            rfl hdBnd body symExtEnvMatch_empty hm (hBodyStep i' m' hJi)).2 hCmp
                    · cases ht
                  · cases ht
                · cases ht
              · cases ht
          | cons _ _ => cases ht
      | b64 _ _ => cases ht
  · next initArg =>
    cases hm : ZeroPeel.matchFillBody #[] body with
    | none => rw [hm] at ht; cases ht
    | some spec =>
      rw [hm] at ht; dsimp only at ht
      split at ht
      · cases ht
      · next hCond0 =>
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hCond0
        have hJmp0 : zpJumps 0 (ZeroPeel.stripJnzFalse body) = 0 := by omega
        have hOffNone : spec.off? = none := by cases hO : spec.off? <;> simp_all
        split at ht
        · next iv bv key off hResI hResB hResBase =>
          split at ht
          · next hZeroOff =>
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hZeroOff
            rcases hZeroOff with ⟨rfl, _⟩
            split at ht
            · next trip hTrip =>
              split at ht
              · next hTripBnd =>
                cases ht
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hTripBnd
                obtain ⟨JLoop, hJInitFn, hBodyStep⟩ := hUnfold 64 initArg rfl rfl
                have hSpecWf := matchFillBody_wf_empty body (by simpa [pushTypes] using hwf.1) hm
                obtain ⟨bndA, hdBnd⟩ :=
                  Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hSpecWf.1)
                obtain ⟨sc, hM, hStepSc, hFlsExit⟩ :=
                  ZeroPeel.matchFillBody_steps hCtxV (by simpa [pushTypes] using hwf.1) hm hdBnd
                    hBodyStep
                exact hRun false spec.isLt initArg spec.bound
                  { base := spec.base, off? := spec.off?, shift := spec.shift,
                    fill64 := spec.fill64 }
                  JLoop sc bndA bv key off trip hdBnd hM hJInitFn hStepSc hFlsExit
                  hJmp0 hOffNone hResI hResB hResBase hTrip hTripBnd.1 hTripBnd.2 rfl
              · cases ht
            · cases ht
          · cases ht
        · cases ht
  · cases ht

end CopyWiden
end LeanQbe.T
