/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Compile
public import LeanQbe.T.Frontend.Hare.CompileWf
public import LeanQbe.T.Frontend.Hare.Sem
public import LeanQbe.T.Frontend.Hare.Lemmas
public import LeanQbe.T.WPLemmas
import LeanQbe.T.OpsLemmas

/-!
# Operator & Memory Lowering Soundness (`Hare.CompileSoundOps`)

Proves total-correctness preservation (`<= std3`, `0` sorry) for Hare operator, cast,
tagged-union, structural equality, and LP64 partial memory lowering (`emitUnOp_wp`,
`emitBinOp_wp`, `emitCastOp_wp`, `emitIsType_wp`, `emitEqBranch_wp`, `emitLoadHare_wp`,
`emitStoreHare_wp`).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

namespace LeanQbe.T.Frontend.Hare

open LeanQbe.T (Ty Arg Tup TRel Member Sym Cont Env XPost Fn Func ModuleOk vals
  loadVal storeOk storeMem sdivDefined op2)

/-- Shorthand for `LeanQbe.T.Post` inside the `Hare` namespace. -/
public abbrev QPost : List Ty → Type := LeanQbe.T.Post

/-! ## 1. Specification Translation & Compiler Simulation Relations -/

@[expose] public section

/-- Lift a Hare `AbortPost` into a `LeanQbe.T.XPost` targeting `"hare_abort"` with `[i32]` code. -/
def abortToXPost (E : AbortPost) : XPost :=
  fun g cs ys m =>
    ∃ a : AbortReason,
      g = hareAbortSym ∧
      (⟨cs, ys⟩ : (cs : List Ty) × Tup QVal cs) = ⟨[qi32], (a.code, ())⟩ ∧
      E a m

/-- Consequence-closed translation of a Hare `FnSpec` to a `LeanQbe.T.Spec`. -/
def fnSpecToT {as : List HareTy} {r : HareTy} (S : FnSpec as r) :
    LeanQbe.T.Spec (HareTy.toQbeTysList as) r.toQbeTys :=
  fun xs m Q X =>
    ∃ (args : Tup Val as) (P : Post r) (E : AbortPost),
      ValRelList as args xs ∧ S args m P E ∧
      (∀ v rv m', ValRel r v rv → P v m' → Q rv m') ∧
      (∀ a m', E a m' → X hareAbortSym [qi32] (a.code, ()) m')

/-- Simulation relation between a Hare `FnSpec` and its compiled target symbol in `Γ`. -/
def FnOk (Γ : Env) : ∀ (as : List HareTy) (r : HareTy), FnSpec as r → HFn as r → Prop :=
  fun as r S sym =>
    ∀ args xs m P E, ValRelList as args xs → S args m P E →
      Γ sym (HareTy.toQbeTysList as) r.toQbeTys xs m
        (fun rv m' => ∃ v, ValRel r v rv ∧ P v m') (abortToXPost E)

/-- Simulation relation between a Hare `Label` and a compiled `HLabel Cont`. -/
def LabelSim : ∀ (t : HareTy), Label t → HLabel Cont t → Prop :=
  fun t lH lT =>
    lH.1 = lT.depth ∧ ∀ v xs m, ValRel t v xs → lH.2 v m → lT.lbl xs m

/-- Simulation relation between a Hare `DeferWp` and a compiled cleanup transformer. -/
def DeferSim (Γ : Env) {rs : List Ty} (Qret : QPost rs) (X : XPost)
    (dH : DeferWp) (dT : QExpr QVal Cont rs → QExpr QVal Cont rs) : Prop :=
  ∀ (K : Mem 64 → Prop) (next : QExpr QVal Cont rs),
    (∀ m, K m → LeanQbe.T.wp Γ Qret X next m) →
    ∀ m, dH K m → LeanQbe.T.wp Γ Qret X (dT next) m

/-- Packaged Hare function specification with its emitted target symbol name. -/
structure AnyHareSpec where
  sym : Sym
  as : List HareTy
  r : HareTy
  spec : FnSpec as r

/-- Ordered module-WP witness recording every `letFn`'s emitted symbol and `FnSpec`. -/
def Module.WpWith {exports : List FnSig} :
    List AnyHareSpec → List Sym → Module Val Label FnSpec exports →
    Tup (fun sig : FnSig => FnSpec sig.1 sig.2) exports → Prop
  | S :: Fs, seen, .letFn (as := as) (r := r) name body rest, specs =>
      let sym := freshSym seen name
      ∃ (F : FnSpec as r),
        S = ⟨sym, as, r, F⟩ ∧
        (∀ args m Q A, F args m Q A → Func.wpBody body args m Q A) ∧
        Module.WpWith Fs (sym :: seen) (rest F) specs
  | [], _, .export_ fns, specs =>
      TRel (fun _ spec f => ∀ args m Q A, spec args m Q A → f args m Q A) specs fns
  | _, _, _, _ => False

/-- Contract environment built from an ordered list of compiled Hare function specs. -/
def envOfSpecs (Fs : List AnyHareSpec) : Env :=
  fun f as bs xs m Q X =>
    ∃ S ∈ Fs, f = S.sym ∧
      ∃ (has : HareTy.toQbeTysList S.as = as) (hbs : S.r.toQbeTys = bs),
        fnSpecToT S.spec (has ▸ xs) m (fun rv m' => Q (hbs ▸ rv) m') X

/-- Single-function contract environment for `Func.toModule`. -/
def fnEnv (name : Sym) {as : List HareTy} {r : HareTy} (S : FnSpec as r) : Env :=
  envOfSpecs [⟨name, as, r, S⟩]

end

/-! ## 2. Bitvector, Shift (§6.7.39), and Join-Point Helper Lemmas -/

public theorem withJoin_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    {t : HareTy} {k : HVar QVal t → QExpr QVal Cont rs}
    {b : (HVar QVal t → QExpr QVal Cont rs) → QExpr QVal Cont rs}
    (hb : ∀ (j : Cont t.toQbeTys),
      (∀ xs m', LeanQbe.T.wp Γ Qret X (k (tupVarsToArgs xs)) m' → j xs m') →
      LeanQbe.T.wp Γ Qret X (b (fun v => .jump j v)) m) :
    LeanQbe.T.wp Γ Qret X (withJoin t k b) m :=
  fun (j, ()) ⟨hc, _⟩ => hb j hc

public theorem withJoinUnit_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    {next : QExpr QVal Cont rs} {b : QExpr QVal Cont rs → QExpr QVal Cont rs}
    (hb : ∀ (j : Cont []),
      (∀ m', LeanQbe.T.wp Γ Qret X next m' → j () m') →
      LeanQbe.T.wp Γ Qret X (b (.jump j ())) m) :
    LeanQbe.T.wp Γ Qret X (withJoinUnit next b) m :=
  fun (j, ()) ⟨hc, _⟩ => hb j (fun m' h => hc () m' h)

public theorem withJoinBool2_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} {onEq onNe : QExpr QVal Cont rs}
    {b : QExpr QVal Cont rs → QExpr QVal Cont rs → QExpr QVal Cont rs}
    (hb : ∀ (jEq jNe : Cont []),
      (∀ m', LeanQbe.T.wp Γ Qret X onEq m' → jEq () m') →
      (∀ m', LeanQbe.T.wp Γ Qret X onNe m' → jNe () m') →
      LeanQbe.T.wp Γ Qret X (b (.jump jEq ()) (.jump jNe ())) m) :
    LeanQbe.T.wp Γ Qret X (withJoinBool2 onEq onNe b) m :=
  fun (jEq, jNe, ()) ⟨h1, h2, _⟩ =>
    hb jEq jNe (fun m' h => h1 () m' h) (fun m' h => h2 () m' h)

private theorem emitAddOff_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    {base : Arg QVal qi64} (off : Nat) {k : Arg QVal qi64 → QExpr QVal Cont rs}
    (hk : ∀ a : Arg QVal qi64, a.val = base.val + BitVec.ofNat 64 off →
      LeanQbe.T.wp Γ Qret X (k a) m) :
    LeanQbe.T.wp Γ Qret X (emitAddOff base off k) m := by
  unfold emitAddOff
  by_cases h : (off == 0) = true
  · rw [ite_eq_left h]
    have h0 : off = 0 := beq_iff_eq.mp h
    subst h0; exact hk base (by simp)
  · rw [ite_eq_right h]; exact hk _ rfl

private theorem signExtend_eq_setWidth_of_le {m n : Nat} (h : n ≤ m) (x : BitVec m) :
    x.signExtend n = x.setWidth n := by
  ext i hi
  simp only [BitVec.getElem_signExtend, BitVec.getElem_setWidth]
  simp [Nat.lt_of_lt_of_le hi h]

private theorem emitIntWidthCast_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} (signed : Bool) (w1 w2 : Nat) (x : Arg QVal (.bits w1))
    {k : Arg QVal (.bits w2) → QExpr QVal Cont rs}
    (hk : ∀ r : Arg QVal (.bits w2),
      r.val = (if signed then x.val.signExtend w2 else x.val.setWidth w2) →
      LeanQbe.T.wp Γ Qret X (k r) m) :
    LeanQbe.T.wp Γ Qret X (emitIntWidthCast signed w1 w2 x k) m := by
  unfold emitIntWidthCast
  by_cases h : w1 = w2
  · subst h; rw [dite_eq_left rfl]; apply hk x; cases signed <;> simp
  · rw [dite_eq_right h]
    by_cases hlt : w1 < w2
    · rw [ite_eq_left hlt]; cases signed <;> exact hk _ rfl
    · rw [ite_eq_right hlt]
      refine hk _ ?_
      cases signed
      · rfl
      · exact (signExtend_eq_setWidth_of_le (Nat.le_of_not_lt hlt) x.val).symm

private theorem intTy_bounds (it : IntTy) :
    0 < it.width ∧ it.width ≤ 64 ∧ it.width < 2 ^ it.width ∧ 64 < 2 ^ (it.width - 1) := by
  cases it <;> decide

private theorem bv_slt_zero_iff {w : Nat} (b : BitVec w) : b.slt 0#w = true ↔ b.toInt < 0 := by
  simp [BitVec.slt]

private theorem bv_toInt_toNat_eq_toNat {w : Nat} {b : BitVec w} (h : 0 ≤ b.toInt) :
    b.toInt.toNat = b.toNat := by
  have := b.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  split at h <;> omega

private theorem bv_ult_true {w : Nat} {a b : BitVec w} (h : a.ult b = true) :
    a.toNat < b.toNat := by simpa [BitVec.ult] using h

private theorem bv_ult_false {w : Nat} {a b : BitVec w} (h : a.ult b = false) :
    ¬ a.toNat < b.toNat := by simpa [BitVec.ult] using h

private theorem bv_and_ule_true {a b c : BitVec 64} (h : (a.ule b && b.ule c) = true) :
    a.toNat ≤ b.toNat ∧ b.toNat ≤ c.toNat := by
  rw [Bool.and_eq_true] at h
  exact ⟨by simpa [BitVec.ule] using h.1, by simpa [BitVec.ule] using h.2⟩

private theorem bv_and_ule_false {a b c : BitVec 64} (h : (a.ule b && b.ule c) = false) :
    ¬ (a.toNat ≤ b.toNat ∧ b.toNat ≤ c.toNat) := fun ⟨h1, h2⟩ => by
  have ht : (a.ule b && b.ule c) = true := by
    rw [Bool.and_eq_true]
    exact ⟨by simpa [BitVec.ule] using h1, by simpa [BitVec.ule] using h2⟩
  rw [ht] at h; cases h

public theorem wp_cmp_eq_jnz {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    {w : Nat} (a b : Arg QVal (.bits w)) (t e : QExpr QVal Cont rs)
    (ht : a.val = b.val → LeanQbe.T.wp Γ Qret X t m)
    (hf : a.val ≠ b.val → LeanQbe.T.wp Γ Qret X e m) :
    LeanQbe.T.wp Γ Qret X
      (.let_ (op2 (.cmp .eq (.bits w)) a b) fun (c, ()) => .jnz (.var c) t e) m :=
  ⟨fun h => ht (of_decide_eq_true h), fun h => hf (of_decide_eq_false h)⟩

public theorem wp_cmp_ult_jnz {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    {w : Nat} (a b : Arg QVal (.bits w)) (t e : QExpr QVal Cont rs)
    (ht : a.val.toNat < b.val.toNat → LeanQbe.T.wp Γ Qret X t m)
    (hf : ¬ a.val.toNat < b.val.toNat → LeanQbe.T.wp Γ Qret X e m) :
    LeanQbe.T.wp Γ Qret X
      (.let_ (op2 (.cmp .ult (.bits w)) a b) fun (c, ()) => .jnz (.var c) t e) m :=
  ⟨fun h => ht (bv_ult_true h), fun h => hf (bv_ult_false h)⟩

public theorem varRel_tupVarsToArgs {t : HareTy} {v : Val t} {rv : Tup QVal t.toQbeTys}
    (h : ValRel t v rv) : VarRel t v (tupVarsToArgs rv) := by
  rw [VarRel, vals_tupVarsToArgs]; exact h

public theorem wp_jnz_and_ule {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} (lo hi l : Arg QVal qi64) (t e : QExpr QVal Cont rs)
    (ht : lo.val.toNat ≤ hi.val.toNat ∧ hi.val.toNat ≤ l.val.toNat → LeanQbe.T.wp Γ Qret X t m)
    (hf : ¬ (lo.val.toNat ≤ hi.val.toNat ∧ hi.val.toNat ≤ l.val.toNat) →
      LeanQbe.T.wp Γ Qret X e m) :
    LeanQbe.T.wp Γ Qret X
      (.let_ (op2 (.cmp .ule qi64) lo hi) fun (ok1, ()) =>
       .let_ (op2 (.cmp .ule qi64) hi l) fun (ok2, ()) =>
       .let_ (op2 (.and .bool) (.var ok1) (.var ok2)) fun (ok, ()) =>
       .jnz (.var ok) t e) m :=
  ⟨fun h => ht (bv_and_ule_true h), fun h => hf (bv_and_ule_false h)⟩

public theorem abortToXPost_elim {X : XPost} {E : AbortPost}
    (h : ∀ a m', E a m' → X hareAbortSym [qi32] (a.code, ()) m')
    {g : Sym} {cs : List Ty} {ys : Tup QVal cs} {m' : Mem 64}
    (hx : abortToXPost E g cs ys m') : X g cs ys m' := by
  obtain ⟨a, rfl, hsig, he⟩ := hx; cases hsig; exact h a m' he

private theorem bv_neg_toNat_of_neg {w : Nat} {b : BitVec w} (hw : 0 < w)
    (hneg : b.toInt < 0) (hlt : (-b.toInt).toNat < 2 ^ (w - 1)) :
    (-b).toNat = (-b.toInt).toNat := by
  have := b.isLt
  have hpow : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
    cases w with | zero => omega | succ k => simp [Nat.pow_succ, Nat.mul_two]
  have hbnat : b.toInt = (b.toNat : Int) - ((2 ^ w : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond] at hneg ⊢
    by_cases h2 : 2 * b.toNat < 2 ^ w <;> simp [h2] at hneg ⊢ <;> omega
  rw [BitVec.toNat_neg, show 2 ^ w - b.toNat = (-b.toInt).toNat by omega]
  exact Nat.mod_eq_of_lt (by omega)

private def evalShiftDir (isLeft : Bool) (lt : IntTy) (v : BitVec lt.width) (n : Nat) :
    BitVec lt.width :=
  if isLeft then evalShlExact lt v n else evalShrExact lt v n

private theorem emitShiftRaw_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} (isLeft : Bool) (lt : IntTy) (a c : Arg QVal lt.toQbeTy)
    {k : Arg QVal lt.toQbeTy → QExpr QVal Cont rs}
    (hk : ∀ r : Arg QVal lt.toQbeTy,
      r.val = evalShiftDir isLeft lt a.val (c.val.toNat % lt.width) →
      LeanQbe.T.wp Γ Qret X (k r) m) :
    LeanQbe.T.wp Γ Qret X (emitShiftRaw isLeft lt a c k) m := by
  unfold emitShiftRaw
  cases isLeft
  · cases hs : lt.isSigned <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact hk _ (by dsimp only [LeanQbe.T.lift2, evalShiftDir, evalShrExact, Arg.val]; simp [hs])
  · simp only [↓reduceIte]
    exact hk _ (by dsimp only [LeanQbe.T.lift2, evalShiftDir, evalShlExact, Arg.val]; simp)

private theorem setWidth_mod_eq {w1 w2 : Nat} (x : BitVec w1) {n : Nat}
    (hx : x.toNat = n) (hlt : n < w2) (hw2 : w2 < 2 ^ w2) :
    (x.setWidth w2).toNat % w2 = n := by
  rw [BitVec.toNat_setWidth, hx, Nat.mod_eq_of_lt (Nat.lt_trans hlt hw2), Nat.mod_eq_of_lt hlt]

private theorem emitShift_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    (isLeft : Bool) (lt rt : IntTy) (a : Arg QVal lt.toQbeTy) (b : Arg QVal rt.toQbeTy)
    {k : Arg QVal lt.toQbeTy → QExpr QVal Cont rs}
    (hop : if isLeft then shlWp lt rt a.val b.val (fun r => ∀ x : Arg QVal lt.toQbeTy, x.val = r →
            LeanQbe.T.wp Γ Qret X (k x) m)
           else shrWp lt rt a.val b.val (fun r => ∀ x : Arg QVal lt.toQbeTy, x.val = r →
            LeanQbe.T.wp Γ Qret X (k x) m)) :
    LeanQbe.T.wp Γ Qret X (emitShift isLeft lt rt a b k) m := by
  have ⟨_, hle64, hltPow, _⟩ := intTy_bounds lt
  have ⟨hrtPos, _, _, h64lt⟩ := intTy_bounds rt
  unfold emitShift
  cases hrs : rt.isSigned
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine emitIntWidthCast_wp false rt.width lt.width b fun c hc =>
      emitShiftRaw_wp isLeft lt a c fun r hr => ?_
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    cases isLeft <;> dsimp only [shrWp, shlWp, evalShiftDir] at hop hr <;>
      simp only [hrs, Bool.false_eq_true, ↓reduceIte] at hop hr <;>
      exact hop r.val (fun hlt => by rwa [hc, setWidth_mod_eq b.val rfl hlt hltPow] at hr) r rfl
  · simp only [↓reduceIte]
    refine withJoin_wp fun j hj => ⟨fun hslt => ?_, fun hnslt => ?_⟩
    · have hneg : b.val.toInt < 0 := (bv_slt_zero_iff b.val).mp hslt
      have hnotge : ¬ 0 ≤ b.val.toInt := Int.not_le.mpr hneg
      refine emitIntWidthCast_wp false rt.width lt.width (.var (-b.val)) fun c hc =>
        emitShiftRaw_wp (!isLeft) lt a c fun r hr => hj (r.val, ()) m ?_
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      cases isLeft <;> dsimp only [shrWp, shlWp, evalShiftDir] at hop hr <;>
        simp only [hrs, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotge]
          at hop hr <;>
        refine hop r.val (fun hlt => ?_) _ rfl <;>
        (have hnb := bv_neg_toNat_of_neg hrtPos hneg (by omega)
         rw [hc] at hr; exact setWidth_mod_eq (-b.val) hnb hlt hltPow ▸ hr)
    · have hge : 0 ≤ b.val.toInt := by
        have : ¬ b.val.toInt < 0 := fun h => by
          have hs := (bv_slt_zero_iff b.val).mpr h
          change b.val.slt 0#rt.width = false at hnslt; rw [hs] at hnslt; cases hnslt
        omega
      refine emitIntWidthCast_wp false rt.width lt.width b fun c hc =>
        emitShiftRaw_wp isLeft lt a c fun r hr => hj (r.val, ()) m ?_
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      have hbn := (bv_toInt_toNat_eq_toNat hge).symm
      cases isLeft <;> dsimp only [shrWp, shlWp, evalShiftDir] at hop hr <;>
        simp only [hrs, Bool.false_eq_true, ↓reduceIte, hge] at hop hr <;>
        exact hop r.val (fun hlt => by rwa [hc, setWidth_mod_eq b.val hbn hlt hltPow] at hr) _ rfl

private theorem hareCmp_eq_qbeCmp {w : Nat} (signed : Bool) (o : HareCmp) (a b : BitVec w) :
    (o.toQbeCmp signed).evalBits a b = o.evalBits signed a b := by
  cases o <;> cases signed <;>
    dsimp only [HareCmp.toQbeCmp, LeanQbe.T.CmpOp.evalBits, HareCmp.evalBits, bne]
  all_goals first | rfl | (by_cases h : a = b <;> simp [h])

private theorem mul_stride_eq_priv (idx : BitVec 64) (s : Nat) :
    idx * BitVec.ofNat 64 s = BitVec.ofNat 64 (idx.toNat * s) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod]

public theorem mul_stride_eq (idx : BitVec 64) (s : Nat) :
    idx * BitVec.ofNat 64 s = BitVec.ofNat 64 (idx.toNat * s) :=
  mul_stride_eq_priv idx s

/-! ## 3. Operator & Equality Emitter Soundness (`HareTy.induct` De-Mutualized) -/

public theorem emitUnOp_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    {a b : HareTy} (op : UnOp a b) {vx : Val a} {x : HVar QVal a} (hx : VarRel a vx x)
    {k : HVar QVal b → QExpr QVal Cont rs}
    (hop : op.wp vx (fun r => ∀ y : HVar QVal b, VarRel b r y → LeanQbe.T.wp Γ Qret X (k y) m)) :
    LeanQbe.T.wp Γ Qret X (emitUnOp op x k) m := by
  cases op <;> (
    rcases x with ⟨x1, ⟨⟩⟩
    have hx' : x1.val = vx := hx
    rw [← hx'] at hop
    exact hop _ rfl)

public theorem emitBinOp_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    {a b c : HareTy} (op : BinOp a b c)
    {vx : Val a} {x : HVar QVal a} (hx : VarRel a vx x)
    {vy : Val b} {y : HVar QVal b} (hy : VarRel b vy y)
    {k : HVar QVal c → QExpr QVal Cont rs}
    (hop : op.wp vx vy (fun r => ∀ z : HVar QVal c, VarRel c r z →
      LeanQbe.T.wp Γ Qret X (k z) m)) :
    LeanQbe.T.wp Γ Qret X (emitBinOp op x y k) m := by
  cases op with
  | add _ | sub _ | mul _ | bitAnd _ | bitOr _ | bitXor _ =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx := hx; have hy' : y1.val = vy := hy
      rw [← hx', ← hy'] at hop; exact hop _ rfl
  | div it | rem it =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx := hx; have hy' : y1.val = vy := hy
      rw [← hx', ← hy'] at hop
      dsimp only [emitBinOp, BinOp.wp, divWp, remWp] at hop ⊢
      cases hs : it.isSigned <;>
        (simp only [hs, Bool.false_eq_true, ↓reduceIte] at hop ⊢; exact ⟨hop.1, hop.2 _ rfl⟩)
  | shl lt rt =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx := hx; have hy' : y1.val = vy := hy
      rw [← hx', ← hy'] at hop
      exact emitShift_wp true lt rt x1 y1 (shlWp_mono (fun _ hr z hz => hr (z, ()) hz) hop)
  | shr lt rt =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx := hx; have hy' : y1.val = vy := hy
      rw [← hx', ← hy'] at hop
      exact emitShift_wp false lt rt x1 y1 (shrWp_mono (fun _ hr z hz => hr (z, ()) hz) hop)
  | intCmp o it =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx := hx; have hy' : y1.val = vy := hy
      rw [← hx', ← hy'] at hop; exact hop _ (hareCmp_eq_qbeCmp it.isSigned o x1.val y1.val)
  | boolXor | boolNe | boolEq =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx := hx; have hy' : y1.val = vy := hy
      rw [← hx', ← hy'] at hop; exact hop _ (by cases x1.val <;> cases y1.val <;> rfl)
  | runeCmp o =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx := hx; have hy' : y1.val = vy := hy
      exact hop _ (by rw [hx', hy']; exact hareCmp_eq_qbeCmp false o vx vy)
  | ptrEq _ =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx.addr := hx; have hy' : y1.val = vy.addr := hy
      exact hop _ (by rw [hx', hy']; exact hareCmp_eq_qbeCmp false .eq vx.addr vy.addr)
  | ptrNe _ =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx.addr := hx; have hy' : y1.val = vy.addr := hy
      exact hop _ (by rw [hx', hy']; exact hareCmp_eq_qbeCmp false .ne vx.addr vy.addr)
  | nullablePtrEq _ =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = nullablePtrAddr vx := hx; have hy' : y1.val = nullablePtrAddr vy := hy
      exact hop _ (by rw [hx', hy']; exact hareCmp_eq_qbeCmp false .eq _ _)
  | nullablePtrNe _ =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = nullablePtrAddr vx := hx; have hy' : y1.val = nullablePtrAddr vy := hy
      exact hop _ (by rw [hx', hy']; exact hareCmp_eq_qbeCmp false .ne _ _)

private theorem emitTaggedNarrow_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} {ts : List HareTy} :
    ∀ {t : HareTy} (idx : Member t ts) {v : ValTagged ts}
      {x : Tup (Arg QVal) (HareTy.toQbeTysTagged ts)},
      ValRelTagged ts v (vals x) →
      ∀ {k : HVar QVal t → QExpr QVal Cont rs},
        (match ValTagged.prj idx v with
         | some u => ∀ y : HVar QVal t, VarRel t u y → LeanQbe.T.wp Γ Qret X (k y) m
         | none => X hareAbortSym [qi32] (AbortReason.typeAssertFail.code, ()) m) →
        LeanQbe.T.wp Γ Qret X (emitTaggedNarrow idx x k) m := by
  induction ts with
  | nil => intro _ idx; nomatch idx
  | cons hd tl ih =>
      intro _ idx v x hrel _ hop
      cases tl with
      | nil =>
          cases idx with
          | here => cases v with | inl _ => exact hop _ hrel | inr e => nomatch e
          | there idx' => nomatch idx'
      | cons u ms =>
          rcases x with ⟨_, rest⟩
          cases idx with
          | here =>
              cases v with
              | inl _ =>
                  have hrel' : _ ∧ ValRel hd _ (tupSplit (as := hd.toQbeTys)
                      (bs := HareTy.toQbeTysTagged (u :: ms)) (vals rest)).1 := hrel
                  rw [vals_tupSplit (as := hd.toQbeTys)
                    (bs := HareTy.toQbeTysTagged (u :: ms)) rest] at hrel'
                  exact ⟨fun _ => hop _ hrel'.2, fun hf => (by rw [hrel'.1] at hf; cases hf)⟩
              | inr _ => exact ⟨fun ht => (by rw [hrel.1] at ht; cases ht), fun _ => hop⟩
          | there idx' =>
              cases v with
              | inl _ => exact ⟨fun _ => hop, fun hf => (by rw [hrel.1] at hf; cases hf)⟩
              | inr r =>
                  have hrel' : _ ∧ ValRelTagged (u :: ms) r (tupSplit (as := hd.toQbeTys)
                      (bs := HareTy.toQbeTysTagged (u :: ms)) (vals rest)).2 := hrel
                  rw [vals_tupSplit (as := hd.toQbeTys)
                    (bs := HareTy.toQbeTysTagged (u :: ms)) rest] at hrel'
                  exact ⟨fun ht => (by rw [hrel'.1] at ht; cases ht),
                    fun _ => ih idx' hrel'.2 hop⟩

public theorem emitCastOp_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    {a b : HareTy} (op : CastOp a b) {vx : Val a} {x : HVar QVal a} (hx : VarRel a vx x)
    {k : HVar QVal b → QExpr QVal Cont rs}
    (hop : op.wp vx
      (fun r => ∀ y : HVar QVal b, VarRel b r y → LeanQbe.T.wp Γ Qret X (k y) m)
      (fun ar => X hareAbortSym [qi32] (ar.code, ()) m)) :
    LeanQbe.T.wp Γ Qret X (emitCastOp op x k) m := by
  cases op with
  | intCast src dst =>
      rcases x with ⟨x1, ⟨⟩⟩; have hx' : x1.val = vx := hx; rw [← hx'] at hop
      exact emitIntWidthCast_wp src.isSigned src.width dst.width x1 fun r hr => hop (r, ()) hr
  | uintptrToNullablePtr _ =>
      rcases x with ⟨x1, ⟨⟩⟩; have hx' : x1.val = vx := hx
      refine hop (x1, ()) ?_
      show x1.val = nullablePtrAddr (nullablePtrOfAddr vx)
      rw [hx', nullablePtrAddr_ofAddr]
  | uintptrToPtr _ => exact hop.2 x hx
  | nullToNullable _ => exact hop (.imm 0#64, ()) rfl
  | nullableToPtr _ =>
      rcases x with ⟨x1, ⟨⟩⟩
      have hx' : x1.val = nullablePtrAddr vx := hx
      cases vx with
      | none =>
          dsimp only [nullablePtrAddr] at hx'
          exact wp_cmp_eq_jnz x1 (.imm 0#64) _ _ (fun _ => hop) (fun hne => absurd hx' hne)
      | some nn =>
          dsimp only [nullablePtrAddr] at hx'
          exact wp_cmp_eq_jnz x1 (.imm 0#64) _ _
            (fun heq => absurd (hx'.symm.trans heq) nn.ne_zero) (fun _ => hop (x1, ()) hx')
  | taggedWiden idx => exact hop _ (valRel_injectTaggedArgs idx hx)
  | taggedNarrow idx => exact emitTaggedNarrow_wp idx hx hop
  | _ => exact hop x hx

private theorem emitIsType_wp_priv {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} {ts : List HareTy} :
    ∀ {t : HareTy} (idx : Member t ts) {v : ValTagged ts}
      {x : Tup (Arg QVal) (HareTy.toQbeTysTagged ts)},
      ValRelTagged ts v (vals x) →
      ∀ {k : Arg QVal .bool → QExpr QVal Cont rs},
        (∀ b : Arg QVal .bool, b.val = ValTagged.isMember idx v → LeanQbe.T.wp Γ Qret X (k b) m) →
        LeanQbe.T.wp Γ Qret X (emitIsType idx x k) m := by
  induction ts with
  | nil => intro _ idx; nomatch idx
  | cons hd tl ih =>
      intro _ idx v x hrel _ hk
      cases tl with
      | nil =>
          cases idx with
          | here => cases v with | inl _ => exact hk (.imm true) rfl | inr e => nomatch e
          | there idx' => nomatch idx'
      | cons u ms =>
          rcases x with ⟨_, rest⟩
          cases idx with
          | here => cases v <;> exact hk _ hrel.1
          | there idx' =>
              cases v with
              | inl _ =>
                  exact withJoin_wp fun j hj =>
                    ⟨fun _ => hj (false, ()) m (hk _ rfl),
                     fun hf => (by rw [hrel.1] at hf; cases hf)⟩
              | inr r =>
                  have hrel' : _ ∧ ValRelTagged (u :: ms) r (tupSplit (as := hd.toQbeTys)
                      (bs := HareTy.toQbeTysTagged (u :: ms)) (vals rest)).2 := hrel
                  rw [vals_tupSplit (as := hd.toQbeTys)
                    (bs := HareTy.toQbeTysTagged (u :: ms)) rest] at hrel'
                  exact withJoin_wp fun j hj =>
                    ⟨fun ht => (by rw [hrel'.1] at ht; cases ht),
                     fun _ => ih idx' hrel'.2 fun b hb => hj (b.val, ()) m (hk _ hb)⟩

public theorem emitIsType_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    {ts : List HareTy} {t : HareTy} (idx : Member t ts)
    {v : ValTagged ts} {x : Tup (Arg QVal) (HareTy.toQbeTysTagged ts)}
    (hrel : ValRelTagged ts v (vals x)) {k : Arg QVal .bool → QExpr QVal Cont rs}
    (hk : ∀ b : Arg QVal .bool, b.val = ValTagged.isMember idx v →
      LeanQbe.T.wp Γ Qret X (k b) m) :
    LeanQbe.T.wp Γ Qret X (emitIsType idx x k) m :=
  emitIsType_wp_priv idx hrel hk

private abbrev EqBranchWpProp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    (t : HareTy) : Prop :=
  ∀ {v : Val t} {x : HVar QVal t} (pat : Val t) {onEq onNe : QExpr QVal Cont rs},
    ValRel t v (vals x) →
    (v = pat → LeanQbe.T.wp Γ Qret X onEq m) →
    (v ≠ pat → LeanQbe.T.wp Γ Qret X onNe m) →
    LeanQbe.T.wp Γ Qret X (emitEqBranch t x pat onEq onNe) m

private theorem emitEqBranchTuple_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} (ts : List HareTy) (ih : ∀ t ∈ ts, @EqBranchWpProp Γ rs Qret X m t) :
    ∀ {v : ValTuple ts} {x : Tup (Arg QVal) (HareTy.toQbeTysList ts)} (pat : ValTuple ts)
      {onEq onNe : QExpr QVal Cont rs},
      ValRelTuple ts v (vals x) →
      (v = pat → LeanQbe.T.wp Γ Qret X onEq m) →
      (v ≠ pat → LeanQbe.T.wp Γ Qret X onNe m) →
      LeanQbe.T.wp Γ Qret X (emitEqBranchTuple ts x pat onEq onNe) m := by
  induction ts with
  | nil => intro () () () _ _ _ heq _; exact heq rfl
  | cons hd tl ihtl =>
      intro (v, vs) xs (p, ps) _ _ hrel heq hne
      dsimp only [ValRelTuple, HareTy.toQbeTysList] at hrel
      rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) xs] at hrel
      exact ih hd (.head _) p hrel.1
        (fun hv => ihtl (fun t ht => ih t (.tail _ ht)) ps hrel.2
          (fun hvs => heq (by subst hv; subst hvs; rfl))
          (fun hvs => hne fun h => hvs (congrArg Prod.snd h)))
        (fun hv => hne fun h => hv (congrArg Prod.fst h))

private theorem emitEqBranchStruct_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} (fs : StructFields) (ih : ∀ f ∈ fs, @EqBranchWpProp Γ rs Qret X m f.2) :
    ∀ {v : ValStruct fs} {x : Tup (Arg QVal) (HareTy.toQbeTysFields fs)} (pat : ValStruct fs)
      {onEq onNe : QExpr QVal Cont rs},
      ValRelStruct fs v (vals x) →
      (v = pat → LeanQbe.T.wp Γ Qret X onEq m) →
      (v ≠ pat → LeanQbe.T.wp Γ Qret X onNe m) →
      LeanQbe.T.wp Γ Qret X (emitEqBranchStruct fs x pat onEq onNe) m := by
  induction fs with
  | nil => intro () () () _ _ _ heq _; exact heq rfl
  | cons f tl ihtl =>
      rcases f with ⟨_, hd⟩
      intro (v, vs) xs (p, ps) _ _ hrel heq hne
      dsimp only [ValRelStruct, HareTy.toQbeTysFields] at hrel
      rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysFields tl) xs] at hrel
      exact ih (_, hd) (.head _) p hrel.1
        (fun hv => ihtl (fun f' hf' => ih f' (.tail _ hf')) ps hrel.2
          (fun hvs => heq (by subst hv; subst hvs; rfl))
          (fun hvs => hne fun h => hvs (congrArg Prod.snd h)))
        (fun hv => hne fun h => hv (congrArg Prod.fst h))

private theorem emitEqBranchTagged_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} (ms : List HareTy) (ih : ∀ t ∈ ms, @EqBranchWpProp Γ rs Qret X m t) :
    ∀ {v : ValTagged ms} {x : Tup (Arg QVal) (HareTy.toQbeTysTagged ms)} (pat : ValTagged ms)
      {onEq onNe : QExpr QVal Cont rs},
      ValRelTagged ms v (vals x) →
      (v = pat → LeanQbe.T.wp Γ Qret X onEq m) →
      (v ≠ pat → LeanQbe.T.wp Γ Qret X onNe m) →
      LeanQbe.T.wp Γ Qret X (emitEqBranchTagged ms x pat onEq onNe) m := by
  induction ms with
  | nil => intro _ () pat; nomatch pat
  | cons hd tl ihtl =>
      intro v x pat _ _ hrel heq hne
      cases tl with
      | nil =>
          cases v with
          | inl _ =>
              cases pat with
              | inl p =>
                  exact ih hd (.head _) p hrel (fun h => heq (congrArg Sum.inl h))
                    (fun h => hne fun e => h (Sum.inl.inj e))
              | inr e => nomatch e
          | inr e => nomatch e
      | cons u rest =>
          rcases x with ⟨_, xrest⟩
          cases v with
          | inl _ =>
              cases pat with
              | inl p =>
                  have hrel' : _ ∧ ValRel hd _ (tupSplit (as := hd.toQbeTys)
                      (bs := HareTy.toQbeTysTagged (u :: rest)) (vals xrest)).1 := hrel
                  rw [vals_tupSplit (as := hd.toQbeTys)
                    (bs := HareTy.toQbeTysTagged (u :: rest)) xrest] at hrel'
                  exact ⟨fun _ => ih hd (.head _) p hrel'.2
                      (fun h => heq (congrArg Sum.inl h)) (fun h => hne fun e => h (Sum.inl.inj e)),
                    fun hf => (by rw [hrel'.1] at hf; cases hf)⟩
              | inr _ =>
                  exact ⟨fun _ => hne (fun h => by cases h),
                    fun hf => (by rw [hrel.1] at hf; cases hf)⟩
          | inr r =>
              cases pat with
              | inl _ =>
                  exact ⟨fun ht => (by rw [hrel.1] at ht; cases ht),
                    fun _ => hne (fun h => by cases h)⟩
              | inr p =>
                  have hrel' : _ ∧ ValRelTagged (u :: rest) r (tupSplit (as := hd.toQbeTys)
                      (bs := HareTy.toQbeTysTagged (u :: rest)) (vals xrest)).2 := hrel
                  rw [vals_tupSplit (as := hd.toQbeTys)
                    (bs := HareTy.toQbeTysTagged (u :: rest)) xrest] at hrel'
                  exact ⟨fun ht => (by rw [hrel'.1] at ht; cases ht),
                    fun _ => ihtl (fun t ht => ih t (.tail _ ht)) p hrel'.2
                      (fun h => heq (congrArg Sum.inr h))
                      (fun h => hne fun e => h (Sum.inr.inj e))⟩

private theorem emitEqBranch_wp_priv {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} (t : HareTy) : @EqBranchWpProp Γ rs Qret X m t := by
  induction t using HareTy.induct with
  | int _ | rune =>
      intro _ (x1, ()) pat _ _ hrel heq hne
      have hx : x1.val = _ := hrel
      exact wp_cmp_eq_jnz x1 (.imm pat) _ _
        (fun ht => heq (hx.symm.trans ht)) (fun hf => hne fun h => hf (hx.trans h))
  | bool =>
      intro v (x1, ()) pat _ _ hrel heq hne
      have hx : x1.val = v := hrel
      cases pat
      · exact ⟨fun ht => hne (by rw [← hx, ht]; decide), fun hf => heq (hx.symm.trans hf)⟩
      · exact ⟨fun ht => heq (hx.symm.trans ht), fun hf => hne (by rw [← hx, hf]; decide)⟩
  | void | done | null => intro () () () _ _ _ heq _; exact heq rfl
  | never => intro _ () pat; nomatch pat
  | ptr _ =>
      intro ⟨a, _⟩ (x1, ()) ⟨pa, _⟩ _ _ hrel heq hne
      have hx : x1.val = a := hrel
      exact wp_cmp_eq_jnz x1 (.imm pa) _ _
        (fun ht => by have ha := hx.symm.trans ht; subst ha; exact heq rfl)
        (fun hf => hne fun h => by cases h; exact hf hx)
  | nullablePtr _ =>
      intro v (x1, ()) pat _ _ hrel heq hne
      have hx : x1.val = nullablePtrAddr v := hrel
      exact wp_cmp_eq_jnz x1 (.imm (nullablePtrAddr pat)) _ _
        (fun ht => heq (by
          simpa [nullablePtrOfAddr_addr] using congrArg nullablePtrOfAddr (hx.symm.trans ht)))
        (fun hf => hne fun h => hf (h ▸ hx))
  | slice _ =>
      intro ⟨d, l, c⟩ (xd, xl, xc, ()) ⟨pd, pl, pc⟩ _ _ ⟨hd, hl, hc⟩ heq hne
      refine wp_cmp_eq_jnz xd (.imm (nullablePtrAddr pd)) _ _ (fun ht1 => ?_)
        (fun hf1 => hne fun h => by cases h; exact hf1 hd)
      have hde : d = pd := by
        simpa [SliceVal.dataAddr, nullablePtrOfAddr_addr] using
          congrArg nullablePtrOfAddr (hd.symm.trans ht1)
      refine wp_cmp_eq_jnz xl (.imm pl) _ _ (fun ht2 => ?_)
        (fun hf2 => hne fun h => by cases h; exact hf2 hl)
      have hle : l = pl := hl.symm.trans ht2
      refine wp_cmp_eq_jnz xc (.imm pc) _ _ (fun ht3 => ?_)
        (fun hf3 => hne fun h => by cases h; exact hf3 hc)
      have hce : c = pc := hc.symm.trans ht3
      subst hde; subst hle; subst hce; exact heq rfl
  | err _ ih | alias _ _ ih => intro _ _ pat _ _ hrel heq hne; exact ih pat hrel heq hne
  | tuple ts ih =>
      intro _ _ pat _ _ hrel heq hne; exact emitEqBranchTuple_wp ts ih pat hrel heq hne
  | struct _ _ fs ih =>
      intro _ _ pat _ _ hrel heq hne; exact emitEqBranchStruct_wp fs ih pat hrel heq hne
  | tagged ms ih =>
      intro _ _ pat _ _ hrel heq hne; exact emitEqBranchTagged_wp ms ih pat hrel heq hne

public theorem emitEqBranch_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    (t : HareTy) {v : Val t} {x : HVar QVal t} (pat : Val t) {onEq onNe : QExpr QVal Cont rs}
    (hrel : ValRel t v (vals x))
    (heq : v = pat → LeanQbe.T.wp Γ Qret X onEq m)
    (hne : v ≠ pat → LeanQbe.T.wp Γ Qret X onNe m) :
    LeanQbe.T.wp Γ Qret X (emitEqBranch t x pat onEq onNe) m :=
  emitEqBranch_wp_priv t pat hrel heq hne

/-! ## 4. LP64 Memory Load & Store Soundness (`HareTy.induct` De-Mutualized) -/

private abbrev LoadHareWpProp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    (t : HareTy) : Prop :=
  ∀ (a : Arg QVal qi64) {v : Val t} {k : HVar QVal t → QExpr QVal Cont rs},
    loadHare m t a.val = some v →
    (∀ x : HVar QVal t, VarRel t v x → LeanQbe.T.wp Γ Qret X (k x) m) →
    LeanQbe.T.wp Γ Qret X (emitLoadHare t a k) m

private theorem emitLoadTuple_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} (ts : List HareTy) (ih : ∀ t ∈ ts, @LoadHareWpProp Γ rs Qret X m t)
    (base : Arg QVal qi64) :
    ∀ (cursor : Nat) {v : ValTuple ts}
      {k : Tup (Arg QVal) (HareTy.toQbeTysList ts) → QExpr QVal Cont rs},
      loadTuple m base.val cursor ts = some v →
      (∀ x, ValRelTuple ts v (vals x) → LeanQbe.T.wp Γ Qret X (k x) m) →
      LeanQbe.T.wp Γ Qret X (emitLoadTuple base cursor ts k) m := by
  induction ts with
  | nil => intro _ () _ _ hk; exact hk () trivial
  | cons hd tl ihtl =>
      intro cursor _ _ hload hk
      dsimp only [loadTuple] at hload
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hload
      obtain ⟨x, hx, xs, hxs, rfl⟩ := hload
      refine emitAddOff_wp (alignUp cursor hd.align) fun ea hea => ?_
      rw [← hea] at hx
      refine ih hd (.head _) ea hx fun vx hvx =>
        ihtl (fun t ht => ih t (.tail _ ht)) (alignUp cursor hd.align + hd.byteSize) hxs
          fun vxs hvxs => hk (tupAppend vx vxs) ?_
      dsimp only [ValRelTuple, HareTy.toQbeTysList]
      rw [vals_tupAppend (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) vx vxs,
        tupSplit_tupAppend]
      exact ⟨hvx, hvxs⟩

private theorem emitLoadStruct_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} (packed : Bool) (fs : StructFields)
    (ih : ∀ f ∈ fs, @LoadHareWpProp Γ rs Qret X m f.2) (base : Arg QVal qi64) :
    ∀ (cursor : Nat) {v : ValStruct fs}
      {k : Tup (Arg QVal) (HareTy.toQbeTysFields fs) → QExpr QVal Cont rs},
      loadStruct m packed base.val cursor fs = some v →
      (∀ x, ValRelStruct fs v (vals x) → LeanQbe.T.wp Γ Qret X (k x) m) →
      LeanQbe.T.wp Γ Qret X (emitLoadStruct packed base cursor fs k) m := by
  induction fs with
  | nil => intro _ () _ _ hk; exact hk () trivial
  | cons f tl ihtl =>
      rcases f with ⟨_, hd⟩
      intro cursor _ _ hload hk
      dsimp only [loadStruct] at hload
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hload
      obtain ⟨x, hx, xs, hxs, rfl⟩ := hload
      let off := if packed then cursor else alignUp cursor hd.align
      refine emitAddOff_wp off fun ea hea => ?_
      rw [← hea] at hx
      refine ih (_, hd) (.head _) ea hx fun vx hvx =>
        ihtl (fun f' hf' => ih f' (.tail _ hf')) (off + hd.byteSize) hxs fun vxs hvxs =>
          hk (tupAppend vx vxs) ?_
      dsimp only [ValRelStruct, HareTy.toQbeTysFields]
      rw [vals_tupAppend (as := hd.toQbeTys) (bs := HareTy.toQbeTysFields tl) vx vxs,
        tupSplit_tupAppend]
      exact ⟨hvx, hvxs⟩

private theorem emitLoadTagged_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} (ms : List HareTy) (ih : ∀ t ∈ ms, @LoadHareWpProp Γ rs Qret X m t)
    (base : Arg QVal qi64) (tag : Arg QVal qi32) :
    ∀ {v : ValTagged ms} {k : Tup (Arg QVal) (HareTy.toQbeTysTagged ms) → QExpr QVal Cont rs},
      loadTagged m base.val tag.val ms = some v →
      (∀ x, ValRelTagged ms v (vals x) → LeanQbe.T.wp Γ Qret X (k x) m) →
      LeanQbe.T.wp Γ Qret X (emitLoadTagged base tag ms k) m := by
  induction ms with
  | nil => intro _ _ hload _; cases hload
  | cons hd tl ihtl =>
      intro v _ hload hk
      dsimp only [loadTagged] at hload
      cases tl with
      | nil =>
          dsimp only [loadTagged] at hload
          cases heq : (hd.typeId == tag.val)
          · simp [heq] at hload
          · simp only [heq, ↓reduceIte, Option.map_eq_some_iff] at hload
            obtain ⟨x, hx, rfl⟩ := hload
            exact wp_cmp_eq_jnz (.imm hd.typeId) tag _ _
              (fun _ => emitAddOff_wp (alignUp 4 hd.align) fun ea hea =>
                ih hd (.head _) ea (hea ▸ hx) fun vx hvx => hk vx hvx)
              (fun hne => absurd (beq_iff_eq.mp heq) hne)
      | cons u rest =>
          cases heq : (hd.typeId == tag.val)
          · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hload
            obtain ⟨r, hr, rfl⟩ := hload
            have htid : hd.typeId ≠ tag.val := fun h => by
              rw [beq_iff_eq.mpr h] at heq; cases heq
            refine wp_cmp_eq_jnz (.imm hd.typeId) tag _ _ (fun he => absurd he htid)
              (fun _ => ihtl (fun t ht => ih t (.tail _ ht)) hr fun vr hvr => hk _ ?_)
            dsimp only [ValRelTagged, HareTy.toQbeTysTagged, vals]
            rw [vals_tupAppend (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: rest)),
              tupSplit_tupAppend]
            exact ⟨rfl, hvr⟩
          · simp only [heq, ↓reduceIte, Option.map_eq_some_iff] at hload
            obtain ⟨x, hx, rfl⟩ := hload
            refine wp_cmp_eq_jnz (.imm hd.typeId) tag _ _
              (fun _ => emitAddOff_wp (alignUp 4 hd.align) fun ea hea =>
                ih hd (.head _) ea (hea ▸ hx) fun vx hvx => hk _ ?_)
              (fun hne => absurd (beq_iff_eq.mp heq) hne)
            dsimp only [ValRelTagged, HareTy.toQbeTysTagged, vals]
            rw [vals_tupAppend (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: rest)),
              tupSplit_tupAppend]
            exact ⟨rfl, hvx⟩

private theorem emitLoadHare_wp_priv {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} (t : HareTy) : @LoadHareWpProp Γ rs Qret X m t := by
  induction t using HareTy.induct with
  | int _ | bool | rune => intro _ v _ hload hk; exact ⟨v, hload, hk _ rfl⟩
  | void | done | null => intro _ () _ _ hk; exact hk () trivial
  | never => intro _ v; nomatch v
  | ptr _ =>
      intro _ _ _ hload hk
      dsimp only [loadHare] at hload
      simp only [Option.bind_eq_some_iff] at hload
      obtain ⟨bits, hl, hp⟩ := hload
      by_cases h0 : bits = 0#64
      · rw [dite_eq_left h0] at hp; cases hp
      · rw [dite_eq_right h0] at hp; cases hp; exact ⟨bits, hl, hk _ rfl⟩
  | nullablePtr _ =>
      intro _ _ _ hload hk
      dsimp only [loadHare] at hload
      simp only [Option.map_eq_some_iff] at hload
      obtain ⟨bits, hl, rfl⟩ := hload
      exact ⟨bits, hl, hk _ (nullablePtrAddr_ofAddr bits).symm⟩
  | slice _ =>
      intro _ _ _ hload hk
      dsimp only [loadHare] at hload
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hload
      obtain ⟨d, hd, l, hl, c, hc, rfl⟩ := hload
      exact ⟨d, hd, l, hl, c, hc, hk _ ⟨(nullablePtrAddr_ofAddr d).symm, rfl, rfl⟩⟩
  | err _ ih | alias _ _ ih => intro a _ _ hload hk; exact ih a hload hk
  | tuple ts ih => intro a _ _ hload hk; exact emitLoadTuple_wp ts ih a 0 hload hk
  | struct _ pk fs ih => intro a _ _ hload hk; exact emitLoadStruct_wp pk fs ih a 0 hload hk
  | tagged ms ih =>
      intro a _ _ hload hk
      dsimp only [loadHare] at hload
      simp only [Option.bind_eq_some_iff] at hload
      obtain ⟨tag, htag, hpay⟩ := hload
      exact withJoin_wp fun j hj => ⟨tag, htag,
        emitLoadTagged_wp ms ih a (.var tag) hpay fun x hx =>
          hj (vals x) m (hk (tupVarsToArgs (vals x)) (by rwa [VarRel, vals_tupVarsToArgs]))⟩

public theorem emitLoadHare_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    (t : HareTy) (a : Arg QVal qi64) {v : Val t} {k : HVar QVal t → QExpr QVal Cont rs}
    (hload : loadHare m t a.val = some v)
    (hk : ∀ x : HVar QVal t, VarRel t v x → LeanQbe.T.wp Γ Qret X (k x) m) :
    LeanQbe.T.wp Γ Qret X (emitLoadHare t a k) m :=
  emitLoadHare_wp_priv t a hload hk

private abbrev StoreHareWpProp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    (t : HareTy) : Prop :=
  ∀ {m : Mem 64} (a : Arg QVal qi64) {v : Val t} {x : HVar QVal t} {k : QExpr QVal Cont rs},
    ValRel t v (vals x) → storeOkHare m t a.val v →
    LeanQbe.T.wp Γ Qret X k (storeMemHare m t a.val v) →
    LeanQbe.T.wp Γ Qret X (emitStoreHare t a x k) m

private theorem emitStoreTuple_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    (ts : List HareTy) (ih : ∀ t ∈ ts, @StoreHareWpProp Γ rs Qret X t) (base : Arg QVal qi64) :
    ∀ (cursor : Nat) {m : Mem 64} {v : ValTuple ts}
      {x : Tup (Arg QVal) (HareTy.toQbeTysList ts)} {k : QExpr QVal Cont rs},
      ValRelTuple ts v (vals x) → storeOkTuple m base.val cursor ts v →
      LeanQbe.T.wp Γ Qret X k (storeMemTuple m base.val cursor ts v) →
      LeanQbe.T.wp Γ Qret X (emitStoreTuple base cursor ts x k) m := by
  induction ts with
  | nil => intro _ _ () () _ _ _ hk; exact hk
  | cons hd tl ihtl =>
      intro cursor m (v, vs) xs _ hrel ⟨h1, h2⟩ hk
      dsimp only [ValRelTuple, HareTy.toQbeTysList] at hrel
      rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) xs] at hrel
      let off := alignUp cursor hd.align
      refine emitAddOff_wp off fun ea hea => ih hd (.head _) ea hrel.1 (hea.symm ▸ h1) ?_
      have h2' := storeOkTuple_of_subset (storeMemHare_subset hd m ea.val v) base.val _ tl vs h2
      rw [hea] at h2' ⊢
      exact ihtl (fun t ht => ih t (.tail _ ht)) (off + hd.byteSize) hrel.2 h2' hk

private theorem emitStoreStruct_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    (packed : Bool) (fs : StructFields) (ih : ∀ f ∈ fs, @StoreHareWpProp Γ rs Qret X f.2)
    (base : Arg QVal qi64) :
    ∀ (cursor : Nat) {m : Mem 64} {v : ValStruct fs}
      {x : Tup (Arg QVal) (HareTy.toQbeTysFields fs)} {k : QExpr QVal Cont rs},
      ValRelStruct fs v (vals x) → storeOkStruct m packed base.val cursor fs v →
      LeanQbe.T.wp Γ Qret X k (storeMemStruct m packed base.val cursor fs v) →
      LeanQbe.T.wp Γ Qret X (emitStoreStruct packed base cursor fs x k) m := by
  induction fs with
  | nil => intro _ _ () () _ _ _ hk; exact hk
  | cons f tl ihtl =>
      rcases f with ⟨_, hd⟩
      intro cursor m (v, vs) xs _ hrel ⟨h1, h2⟩ hk
      dsimp only [ValRelStruct, HareTy.toQbeTysFields] at hrel
      rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysFields tl) xs] at hrel
      let off := if packed then cursor else alignUp cursor hd.align
      refine emitAddOff_wp off fun ea hea => ih (_, hd) (.head _) ea hrel.1 (hea.symm ▸ h1) ?_
      have h2' := storeOkStruct_of_subset (storeMemHare_subset hd m ea.val v)
        packed base.val _ tl vs h2
      rw [hea] at h2' ⊢
      exact ihtl (fun f' hf' => ih f' (.tail _ hf')) (off + hd.byteSize) hrel.2 h2' hk

private theorem emitStoreTagged_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    (ms : List HareTy) (ih : ∀ t ∈ ms, @StoreHareWpProp Γ rs Qret X t) (base : Arg QVal qi64) :
    ∀ {m : Mem 64} {v : ValTagged ms} {x : Tup (Arg QVal) (HareTy.toQbeTysTagged ms)}
      {k : QExpr QVal Cont rs},
      ValRelTagged ms v (vals x) → storeOk m qi32 base.val → storeOkTagged m base.val ms v →
      LeanQbe.T.wp Γ Qret X k
        (storeMemTagged (storeMem m qi32 base.val (ValTagged.activeTypeId v)) base.val ms v) →
      LeanQbe.T.wp Γ Qret X (emitStoreTagged base ms x k) m := by
  induction ms with
  | nil => intro _ v; nomatch v
  | cons hd tl ihtl =>
      intro m v x _ hrel htag hpay hk
      cases tl with
      | nil =>
          cases v with
          | inl v =>
              refine ⟨htag, emitAddOff_wp (alignUp 4 hd.align) fun ea hea => ?_⟩
              have hpay' := storeOkHare_of_subset
                (storeMem_subset (t := qi32) (a := base.val) (v := hd.typeId)) hd _ v hpay
              exact ih hd (.head _) ea hrel (hea.symm ▸ hpay') (hea.symm ▸ hk)
          | inr e => nomatch e
      | cons u rest =>
          rcases x with ⟨_, xrest⟩
          cases v with
          | inl v =>
              have hrel' : _ ∧ ValRel hd v (tupSplit (as := hd.toQbeTys)
                  (bs := HareTy.toQbeTysTagged (u :: rest)) (vals xrest)).1 := hrel
              rw [vals_tupSplit (as := hd.toQbeTys)
                (bs := HareTy.toQbeTysTagged (u :: rest)) xrest] at hrel'
              refine ⟨fun _ => ⟨htag, emitAddOff_wp (alignUp 4 hd.align) fun ea hea => ?_⟩,
                fun hf => by rw [hrel'.1] at hf; cases hf⟩
              have hpay' := storeOkHare_of_subset
                (storeMem_subset (t := qi32) (a := base.val) (v := hd.typeId)) hd _ v hpay
              exact ih hd (.head _) ea hrel'.2 (hea.symm ▸ hpay') (hea.symm ▸ hk)
          | inr r =>
              have hrel' : _ ∧ ValRelTagged (u :: rest) r (tupSplit (as := hd.toQbeTys)
                  (bs := HareTy.toQbeTysTagged (u :: rest)) (vals xrest)).2 := hrel
              rw [vals_tupSplit (as := hd.toQbeTys)
                (bs := HareTy.toQbeTysTagged (u :: rest)) xrest] at hrel'
              exact ⟨fun ht => (by rw [hrel'.1] at ht; cases ht),
                fun _ => ihtl (fun t ht => ih t (.tail _ ht)) hrel'.2 htag hpay hk⟩

private theorem emitStoreHare_wp_priv {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    (t : HareTy) : @StoreHareWpProp Γ rs Qret X t := by
  induction t using HareTy.induct with
  | int _ | bool | rune | ptr _ | nullablePtr _ =>
      intro _ _ _ (_, ()) _ hrel hok hk
      exact ⟨hok, by rw [show _ = _ from hrel]; exact hk⟩
  | void | done => intro _ _ () () _ _ _ hk; exact hk
  | never => intro _ _ v; nomatch v
  | null => intro _ _ () () _ _ hok hk; exact ⟨hok, hk⟩
  | slice _ =>
      intro m a _ (xd, xl, xc, ()) _ ⟨hd, hl, hc⟩ ⟨h1, h2, h3⟩ hk
      refine ⟨h1, LeanQbe.T.storeOk_storeMem _ _ _ _ _ _ h2,
        LeanQbe.T.storeOk_storeMem _ _ _ _ _ _ (LeanQbe.T.storeOk_storeMem _ _ _ _ _ _ h3), ?_⟩
      change LeanQbe.T.wp Γ Qret X _
        (storeMem (storeMem (storeMem m qi64 a.val xd.val) qi64 (a.val + 8#64) xl.val)
          qi64 (a.val + 16#64) xc.val)
      rw [hd, hl, hc]; exact hk
  | err _ ih | alias _ _ ih => intro _ a _ _ _ hrel hok hk; exact ih a hrel hok hk
  | tuple ts ih => intro _ a _ _ _ hrel hok hk; exact emitStoreTuple_wp ts ih a 0 hrel hok hk
  | struct _ pk fs ih =>
      intro _ a _ _ _ hrel hok hk; exact emitStoreStruct_wp pk fs ih a 0 hrel hok hk
  | tagged ms ih =>
      intro _ a _ _ _ hrel ⟨htag, hpay⟩ hk
      exact withJoinUnit_wp fun j hj => emitStoreTagged_wp ms ih a hrel htag hpay (hj _ hk)

public theorem emitStoreHare_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    (t : HareTy) {m : Mem 64} (a : Arg QVal qi64) {v : Val t} {x : HVar QVal t}
    {k : QExpr QVal Cont rs}
    (hrel : ValRel t v (vals x)) (hok : storeOkHare m t a.val v)
    (hk : LeanQbe.T.wp Γ Qret X k (storeMemHare m t a.val v)) :
    LeanQbe.T.wp Γ Qret X (emitStoreHare t a x k) m :=
  emitStoreHare_wp_priv t a hrel hok hk

end LeanQbe.T.Frontend.Hare
