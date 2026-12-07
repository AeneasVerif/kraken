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

Proves total-correctness preservation from Hare Core PHOAS semantics (`Hare.Sem`)
to `LeanQbe.T.WP` and `LeanQbe.T.ModuleOk` (`<= std3`, `0` sorry, `0` warnings):

- **Operator & Memory Lowering Soundness:**
  * Wrapping arithmetic, §6.7.37 `div`/`rem`, §6.7.39 signed negative-count shift flipping
    (`emitShift_wp`), all 16 `CastOp`s (`emitCastOp_wp`), tagged-union `isType` & `match_`,
    structural `switch_` equality (`emitEqBranch_wp`), and exact LP64 partial memory
    `loadHare` / `storeOkHare` / `storeMemHare` (`emitLoadHare_wp`, `emitStoreHare_wp`).
- **Expression Correctness (`Expr.toT_wp`):**
  Every well-formed `Hare.Expr.Wp` transfers to `LeanQbe.T.wp`, preserving exact return
  value (via `ValRel`), `Kraken.Mem 64`, lexical block-scoped LIFO `defer_` unwinding,
  and exact `AbortReason` exit codes via `XPost` at `"hare_abort"`.
- **Function & Module Correctness (`Func.toT_wp`, `Func.toModule_ok`, `ClosedModule.toT_ok`):**
  * `Func.toT_wp`: every well-formed `Func` transfers `f.wp` to `LeanQbe.T.Func.wp`.
  * `Func.toModule_ok`: every well-formed `Func` yields `LeanQbe.T.ModuleOk`.
  * **`ClosedModule.toT_ok`**: every well-formed `ClosedModule` satisfying `M.Wp specs`
    compiles to a verified `LeanQbe.T.ModuleOk Γ M.toT` whose exported symbols satisfy
    `specs` under `Γ`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare

open LeanQbe.T (Ty Arg Tup TRel Member Sym Cont Env XPost Fn Func ModuleOk vals
  loadVal storeOk storeMem sdivDefined)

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
      ValRelList as args xs ∧
      S args m P E ∧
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

public section

/-! ## 2. Bitvector, Shift (§6.7.39), and Join-Point Helper Lemmas -/

theorem withJoin_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    {t : HareTy} {k : HVar QVal t → QExpr QVal Cont rs}
    {b : (HVar QVal t → QExpr QVal Cont rs) → QExpr QVal Cont rs}
    (hb : ∀ (j : Cont t.toQbeTys),
      (∀ xs m', LeanQbe.T.wp Γ Qret X (k (tupVarsToArgs xs)) m' → j xs m') →
      LeanQbe.T.wp Γ Qret X (b (fun v => .jump j v)) m) :
    LeanQbe.T.wp Γ Qret X (withJoin t k b) m :=
  fun (j, ()) ⟨hc, _⟩ => hb j hc

theorem withJoinUnit_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    {next : QExpr QVal Cont rs} {b : QExpr QVal Cont rs → QExpr QVal Cont rs}
    (hb : ∀ (j : Cont []),
      (∀ m', LeanQbe.T.wp Γ Qret X next m' → j () m') →
      LeanQbe.T.wp Γ Qret X (b (.jump j ())) m) :
    LeanQbe.T.wp Γ Qret X (withJoinUnit next b) m :=
  fun (j, ()) ⟨hc, _⟩ => hb j (fun m' h => hc () m' h)

theorem withJoinBool2_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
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
  split
  · next h =>
      have h0 : off = 0 := by simpa using h
      subst h0
      exact hk base (by simp)
  · exact hk _ rfl

private theorem signExtend_eq_setWidth_of_le {m n : Nat} (h : n ≤ m) (x : BitVec m) :
    x.signExtend n = x.setWidth n := by
  ext i hi
  simp only [BitVec.getElem_signExtend, BitVec.getElem_setWidth]
  have him : i < m := Nat.lt_of_lt_of_le hi h
  simp [him]

private theorem emitIntWidthCast_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} (signed : Bool) (w1 w2 : Nat) (x : Arg QVal (.bits w1))
    {k : Arg QVal (.bits w2) → QExpr QVal Cont rs}
    (hk : ∀ r : Arg QVal (.bits w2),
      r.val = (if signed then x.val.signExtend w2 else x.val.setWidth w2) →
      LeanQbe.T.wp Γ Qret X (k r) m) :
    LeanQbe.T.wp Γ Qret X (emitIntWidthCast signed w1 w2 x k) m := by
  unfold emitIntWidthCast
  split
  · next h =>
      subst h
      apply hk x
      cases signed <;> simp
  · next hne =>
      split
      · next hlt =>
          have hle : w1 ≤ w2 := Nat.le_of_lt hlt
          cases signed
          · exact ⟨hle, hk _ rfl⟩
          · exact ⟨hle, hk _ rfl⟩
      · next hnotlt =>
          have hle : w2 ≤ w1 := by omega
          refine ⟨hle, hk _ ?_⟩
          cases signed
          · rfl
          · exact (signExtend_eq_setWidth_of_le hle x.val).symm

private theorem intTy_width_lt_pow (it : IntTy) : it.width < 2 ^ it.width := by
  cases it <;> decide

private theorem intTy_width_le_64 (it : IntTy) : it.width ≤ 64 := by
  cases it <;> decide

private theorem intTy_64_lt_half_pow (it : IntTy) : 64 < 2 ^ (it.width - 1) := by
  cases it <;> decide

private theorem intTy_width_pos (it : IntTy) : 0 < it.width := by
  cases it <;> decide

private theorem bv_slt_zero_iff {w : Nat} (b : BitVec w) :
    b.slt 0#w = true ↔ b.toInt < 0 := by
  simp [BitVec.slt]

private theorem bv_toInt_toNat_eq_toNat {w : Nat} {b : BitVec w} (h : 0 ≤ b.toInt) :
    b.toInt.toNat = b.toNat := by
  have hlt : b.toNat < 2 ^ w := b.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  split at h
  · omega
  · omega

theorem wp_cmp_eq_jnz {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    {w : Nat} (a b : Arg QVal (.bits w)) (t e : QExpr QVal Cont rs)
    (ht : a.val = b.val → LeanQbe.T.wp Γ Qret X t m)
    (hf : a.val ≠ b.val → LeanQbe.T.wp Γ Qret X e m) :
    LeanQbe.T.wp Γ Qret X
      (.let_ (op2 (.cmp .eq (.bits w)) a b) fun (c, ()) => .jnz (.var c) t e) m := by
  dsimp only [LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.OpCode.wp, LeanQbe.T.vals,
    LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits, LeanQbe.T.Ty.hasFloat, Bool.false_eq_true,
    ↓reduceIte, Arg.val]
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => hf (of_decide_eq_false h)⟩

theorem wp_cmp_ult_jnz {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    {w : Nat} (a b : Arg QVal (.bits w)) (t e : QExpr QVal Cont rs)
    (ht : a.val.toNat < b.val.toNat → LeanQbe.T.wp Γ Qret X t m)
    (hf : ¬ a.val.toNat < b.val.toNat → LeanQbe.T.wp Γ Qret X e m) :
    LeanQbe.T.wp Γ Qret X
      (.let_ (op2 (.cmp .ult (.bits w)) a b) fun (c, ()) => .jnz (.var c) t e) m :=
  ⟨fun h => ht (by have h' : a.val.ult b.val = true := h; simpa [BitVec.ult] using h'),
   fun h => hf (by have h' : a.val.ult b.val = false := h; simpa [BitVec.ult] using h')⟩

theorem varRel_tupVarsToArgs {t : HareTy} {v : Val t} {rv : Tup QVal t.toQbeTys}
    (h : ValRel t v rv) : VarRel t v (tupVarsToArgs rv) := by
  rw [VarRel, vals_tupVarsToArgs]
  exact h

theorem wp_jnz_and_ule {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} (lo hi l : Arg QVal qi64) (t e : QExpr QVal Cont rs)
    (ht : lo.val.toNat ≤ hi.val.toNat ∧ hi.val.toNat ≤ l.val.toNat → LeanQbe.T.wp Γ Qret X t m)
    (hf : ¬ (lo.val.toNat ≤ hi.val.toNat ∧ hi.val.toNat ≤ l.val.toNat) →
      LeanQbe.T.wp Γ Qret X e m) :
    LeanQbe.T.wp Γ Qret X
      (.let_ (op2 (.cmp .ule qi64) lo hi) fun (ok1, ()) =>
       .let_ (op2 (.cmp .ule qi64) hi l) fun (ok2, ()) =>
       .let_ (op2 (.and .bool) (.var ok1) (.var ok2)) fun (ok, ()) =>
       .jnz (.var ok) t e) m :=
  ⟨fun h => ht (by
     have h' : (lo.val.ule hi.val && hi.val.ule l.val) = true := h
     rw [Bool.and_eq_true] at h'
     exact ⟨by simpa [BitVec.ule] using h'.1, by simpa [BitVec.ule] using h'.2⟩),
   fun h => hf fun ⟨h1, h2⟩ => by
     have h' : (lo.val.ule hi.val && hi.val.ule l.val) = false := h
     have ht' : (lo.val.ule hi.val && hi.val.ule l.val) = true := by
       rw [Bool.and_eq_true]
       exact ⟨by simpa [BitVec.ule] using h1, by simpa [BitVec.ule] using h2⟩
     rw [ht'] at h'; cases h'⟩

theorem abortToXPost_elim {X : XPost} {E : AbortPost}
    (h : ∀ a m', E a m' → X hareAbortSym [qi32] (a.code, ()) m')
    {g : Sym} {cs : List Ty} {ys : Tup QVal cs} {m' : Mem 64}
    (hx : abortToXPost E g cs ys m') : X g cs ys m' := by
  obtain ⟨a, rfl, hsig, he⟩ := hx
  cases hsig
  exact h a m' he

private theorem bv_neg_toNat_of_neg {w : Nat} {b : BitVec w} (hw : 0 < w)
    (hneg : b.toInt < 0) (hlt : (-b.toInt).toNat < 2 ^ (w - 1)) :
    (-b).toNat = (-b.toInt).toNat := by
  have hltW : b.toNat < 2 ^ w := b.isLt
  have hpow : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
    cases w with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_two]
  have hbnat : b.toInt = (b.toNat : Int) - ((2 ^ w : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond] at hneg ⊢
    by_cases h2 : 2 * b.toNat < 2 ^ w
    · simp [h2] at hneg; omega
    · simp [h2]
  have hsub : 2 ^ w - b.toNat = (-b.toInt).toNat := by omega
  rw [BitVec.toNat_neg, hsub]
  exact Nat.mod_eq_of_lt (by omega)

private theorem emitShiftRaw_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} (isLeft : Bool) (lt : IntTy) (a c : Arg QVal lt.toQbeTy)
    {k : Arg QVal lt.toQbeTy → QExpr QVal Cont rs}
    (hk : ∀ r : Arg QVal lt.toQbeTy,
      r.val = (if isLeft then evalShlExact lt a.val (c.val.toNat % lt.width)
               else evalShrExact lt a.val (c.val.toNat % lt.width)) →
      LeanQbe.T.wp Γ Qret X (k r) m) :
    LeanQbe.T.wp Γ Qret X (emitShiftRaw isLeft lt a c k) m := by
  unfold emitShiftRaw
  cases isLeft
  · cases hs : lt.isSigned
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hk _ (by simp [LeanQbe.T.lift2, evalShrExact, hs, Arg.val])
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hk _ (by simp [LeanQbe.T.lift2, evalShrExact, hs, Arg.val])
  · simp only [↓reduceIte]
    exact hk _ (by simp [LeanQbe.T.lift2, evalShlExact, Arg.val])

private theorem emitShift_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    (isLeft : Bool) (lt rt : IntTy) (a : Arg QVal lt.toQbeTy) (b : Arg QVal rt.toQbeTy)
    {k : Arg QVal lt.toQbeTy → QExpr QVal Cont rs}
    (hop : if isLeft then shlWp lt rt a.val b.val (fun r => ∀ x : Arg QVal lt.toQbeTy, x.val = r →
            LeanQbe.T.wp Γ Qret X (k x) m)
           else shrWp lt rt a.val b.val (fun r => ∀ x : Arg QVal lt.toQbeTy, x.val = r →
            LeanQbe.T.wp Γ Qret X (k x) m)) :
    LeanQbe.T.wp Γ Qret X (emitShift isLeft lt rt a b k) m := by
  have hltPow : lt.width < 2 ^ lt.width := intTy_width_lt_pow lt
  have hle64 : lt.width ≤ 64 := intTy_width_le_64 lt
  have h64lt : 64 < 2 ^ (rt.width - 1) := intTy_64_lt_half_pow rt
  have hrtPos : 0 < rt.width := intTy_width_pos rt
  unfold emitShift
  cases hrs : rt.isSigned
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine emitIntWidthCast_wp false rt.width lt.width b fun c hc =>
      emitShiftRaw_wp isLeft lt a c fun r hr => ?_
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    cases isLeft
    · dsimp only [shrWp] at hop
      simp only [hrs, Bool.false_eq_true, ↓reduceIte] at hop
      refine hop r.val (fun hlt => ?_) r rfl
      have hcNat : c.val.toNat % lt.width = b.val.toNat := by
        rw [hc, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hlt hltPow),
          Nat.mod_eq_of_lt hlt]
      simpa [hcNat] using hr
    · dsimp only [shlWp] at hop
      simp only [hrs, Bool.false_eq_true, ↓reduceIte] at hop
      refine hop r.val (fun hlt => ?_) r rfl
      have hcNat : c.val.toNat % lt.width = b.val.toNat := by
        rw [hc, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hlt hltPow),
          Nat.mod_eq_of_lt hlt]
      simpa [hcNat] using hr
  · simp only [↓reduceIte]
    refine withJoin_wp fun j hj => ?_
    dsimp only [LeanQbe.T.wp, LeanQbe.T.Op.wp, LeanQbe.T.OpCode.wp, LeanQbe.T.vals,
      LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits, LeanQbe.T.Ty.hasFloat, Bool.false_eq_true,
      ↓reduceIte, Arg.val]
    constructor
    · intro hslt
      have hneg : b.val.toInt < 0 := (bv_slt_zero_iff b.val).mp hslt
      have hnotge : ¬ 0 ≤ b.val.toInt := by omega
      change LeanQbe.T.wp Γ Qret X
        (emitIntWidthCast false rt.width lt.width (.var (-b.val)) fun c =>
          emitShiftRaw (!isLeft) lt a c fun r => .jump j (r, ())) m
      refine emitIntWidthCast_wp false rt.width lt.width (.var (-b.val)) fun c hc =>
        emitShiftRaw_wp (!isLeft) lt a c fun r hr => hj (r.val, ()) m ?_
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      cases isLeft
      · dsimp only [shrWp] at hop
        simp only [hrs, ↓reduceIte, hnotge] at hop
        refine hop r.val (fun hlt => ?_) _ rfl
        have hnb : (-b.val).toNat = (-b.val.toInt).toNat :=
          bv_neg_toNat_of_neg hrtPos hneg (by omega)
        have hcNat : c.val.toNat % lt.width = (-b.val.toInt).toNat := by
          rw [hc]
          change ((-b.val).setWidth lt.width).toNat % lt.width = _
          rw [BitVec.toNat_setWidth, hnb, Nat.mod_eq_of_lt (Nat.lt_trans hlt hltPow),
            Nat.mod_eq_of_lt hlt]
        simpa [hcNat] using hr
      · dsimp only [shlWp] at hop
        simp only [hrs, ↓reduceIte, hnotge] at hop
        refine hop r.val (fun hlt => ?_) _ rfl
        have hnb : (-b.val).toNat = (-b.val.toInt).toNat :=
          bv_neg_toNat_of_neg hrtPos hneg (by omega)
        have hcNat : c.val.toNat % lt.width = (-b.val.toInt).toNat := by
          rw [hc]
          change ((-b.val).setWidth lt.width).toNat % lt.width = _
          rw [BitVec.toNat_setWidth, hnb, Nat.mod_eq_of_lt (Nat.lt_trans hlt hltPow),
            Nat.mod_eq_of_lt hlt]
        simpa [hcNat] using hr
    · intro hnslt
      have hge : 0 ≤ b.val.toInt := by
        have : ¬ b.val.toInt < 0 := fun h => by
          have hs : b.val.slt 0#rt.width = true := (bv_slt_zero_iff b.val).mpr h
          change b.val.slt 0#rt.width = false at hnslt
          rw [hs] at hnslt
          cases hnslt
        omega
      refine emitIntWidthCast_wp false rt.width lt.width b fun c hc =>
        emitShiftRaw_wp isLeft lt a c fun r hr => hj (r.val, ()) m ?_
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      cases isLeft
      · dsimp only [shrWp] at hop
        simp only [hrs, ↓reduceIte, hge] at hop
        refine hop r.val (fun hlt => ?_) _ rfl
        have hbn : b.val.toInt.toNat = b.val.toNat := bv_toInt_toNat_eq_toNat hge
        have hcNat : c.val.toNat % lt.width = b.val.toInt.toNat := by
          rw [hc, BitVec.toNat_setWidth, ← hbn, Nat.mod_eq_of_lt (Nat.lt_trans hlt hltPow),
            Nat.mod_eq_of_lt hlt]
        simpa [hcNat] using hr
      · dsimp only [shlWp] at hop
        simp only [hrs, ↓reduceIte, hge] at hop
        refine hop r.val (fun hlt => ?_) _ rfl
        have hbn : b.val.toInt.toNat = b.val.toNat := bv_toInt_toNat_eq_toNat hge
        have hcNat : c.val.toNat % lt.width = b.val.toInt.toNat := by
          rw [hc, BitVec.toNat_setWidth, ← hbn, Nat.mod_eq_of_lt (Nat.lt_trans hlt hltPow),
            Nat.mod_eq_of_lt hlt]
        simpa [hcNat] using hr

private theorem hareCmp_eq_qbeCmp {w : Nat} (signed : Bool) (o : HareCmp) (a b : BitVec w) :
    (o.toQbeCmp signed).evalBits a b = o.evalBits signed a b := by
  cases o <;> cases signed <;>
    simp only [HareCmp.toQbeCmp, LeanQbe.T.CmpOp.evalBits, HareCmp.evalBits, bne]
  all_goals first | rfl | (by_cases h : a = b <;> simp [h])

theorem mul_stride_eq (idx : BitVec 64) (s : Nat) :
    idx * BitVec.ofNat 64 s = BitVec.ofNat 64 (idx.toNat * s) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod]

/-! ## 3. Operator & Equality Emitter Soundness -/

theorem emitUnOp_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    {a b : HareTy} (op : UnOp a b) {vx : Val a} {x : HVar QVal a} (hx : VarRel a vx x)
    {k : HVar QVal b → QExpr QVal Cont rs}
    (hop : op.wp vx (fun r => ∀ y : HVar QVal b, VarRel b r y → LeanQbe.T.wp Γ Qret X (k y) m)) :
    LeanQbe.T.wp Γ Qret X (emitUnOp op x k) m := by
  cases op with
  | intNeg _ | bitNot _ | boolNot =>
      rcases x with ⟨x1, ⟨⟩⟩
      have hx' : x1.val = vx := hx
      rw [← hx'] at hop
      exact hop _ rfl

theorem emitBinOp_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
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
      rw [← hx', ← hy'] at hop
      exact hop _ rfl
  | div it =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx := hx; have hy' : y1.val = vy := hy
      rw [← hx', ← hy'] at hop
      dsimp only [emitBinOp, BinOp.wp, divWp] at hop ⊢
      cases hs : it.isSigned
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hop ⊢
        exact ⟨hop.1, hop.2 _ rfl⟩
      · simp only [hs, ↓reduceIte] at hop ⊢
        exact ⟨hop.1, hop.2 _ rfl⟩
  | rem it =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx := hx; have hy' : y1.val = vy := hy
      rw [← hx', ← hy'] at hop
      dsimp only [emitBinOp, BinOp.wp, remWp] at hop ⊢
      cases hs : it.isSigned
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hop ⊢
        exact ⟨hop.1, hop.2 _ rfl⟩
      · simp only [hs, ↓reduceIte] at hop ⊢
        exact ⟨hop.1, hop.2 _ rfl⟩
  | shl lt rt =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx := hx; have hy' : y1.val = vy := hy
      rw [← hx', ← hy'] at hop
      exact emitShift_wp true lt rt x1 y1
        (shlWp_mono (fun r hr z hz => hr (z, ()) hz) hop)
  | shr lt rt =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx := hx; have hy' : y1.val = vy := hy
      rw [← hx', ← hy'] at hop
      exact emitShift_wp false lt rt x1 y1
        (shrWp_mono (fun r hr z hz => hr (z, ()) hz) hop)
  | intCmp o it =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx := hx; have hy' : y1.val = vy := hy
      rw [← hx', ← hy'] at hop
      exact hop _ (hareCmp_eq_qbeCmp it.isSigned o x1.val y1.val)
  | boolXor | boolNe =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx := hx; have hy' : y1.val = vy := hy
      rw [← hx', ← hy'] at hop
      exact hop _ (by cases x1.val <;> cases y1.val <;> rfl)
  | boolEq =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx := hx; have hy' : y1.val = vy := hy
      rw [← hx', ← hy'] at hop
      exact hop _ (by cases x1.val <;> cases y1.val <;> rfl)
  | runeCmp o =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = vx.bits := hx; have hy' : y1.val = vy.bits := hy
      exact hop _ (by rw [hx', hy']; exact hareCmp_eq_qbeCmp false o vx.bits vy.bits)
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
      exact hop _ (by
        rw [hx', hy']
        exact hareCmp_eq_qbeCmp false .eq (nullablePtrAddr vx) (nullablePtrAddr vy))
  | nullablePtrNe _ =>
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩
      have hx' : x1.val = nullablePtrAddr vx := hx; have hy' : y1.val = nullablePtrAddr vy := hy
      exact hop _ (by
        rw [hx', hy']
        exact hareCmp_eq_qbeCmp false .ne (nullablePtrAddr vx) (nullablePtrAddr vy))

private theorem emitTaggedNarrow_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {m : Mem 64} :
    ∀ {ts : List HareTy} {t : HareTy} (idx : Member t ts)
      {v : ValTagged ts} {x : Tup (Arg QVal) (HareTy.toQbeTysTagged ts)},
      ValRelTagged ts v (vals x) →
      ∀ {k : HVar QVal t → QExpr QVal Cont rs},
        (match ValTagged.prj idx v with
         | some u => ∀ y : HVar QVal t, VarRel t u y → LeanQbe.T.wp Γ Qret X (k y) m
         | none => X hareAbortSym [qi32] (AbortReason.typeAssertFail.code, ()) m) →
        LeanQbe.T.wp Γ Qret X (emitTaggedNarrow idx x k) m
  | [_], _, .here, .inl _, _, hrel, _, hop => hop _ hrel
  | [_], _, .here, .inr e, _, _, _, _ => nomatch e
  | [_], _, .there idx, _, _, _, _, _ => nomatch idx
  | hd :: u :: ms, _, .here, .inl _, (_, rest), hrel, _, hop => by
      have hrel' : _ ∧ ValRel hd _ (tupSplit (as := hd.toQbeTys)
          (bs := HareTy.toQbeTysTagged (u :: ms)) (vals rest)).1 := hrel
      rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)) rest] at hrel'
      exact ⟨fun _ => hop _ hrel'.2, fun hf => by rw [hrel'.1] at hf; cases hf⟩
  | _ :: _ :: _, _, .here, .inr _, (_, _), hrel, _, hop =>
      ⟨fun ht => (by rw [hrel.1] at ht; cases ht), fun _ => hop⟩
  | _ :: _ :: _, _, .there _, .inl _, (_, _), hrel, _, hop =>
      ⟨fun _ => hop, fun hf => (by rw [hrel.1] at hf; cases hf)⟩
  | hd :: u :: ms, _, .there idx, .inr r, (_, rest), hrel, _, hop => by
      have hrel' : _ ∧ ValRelTagged (u :: ms) r (tupSplit (as := hd.toQbeTys)
          (bs := HareTy.toQbeTysTagged (u :: ms)) (vals rest)).2 := hrel
      rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)) rest] at hrel'
      exact ⟨fun ht => (by rw [hrel'.1] at ht; cases ht),
        fun _ => emitTaggedNarrow_wp idx hrel'.2 hop⟩

theorem emitCastOp_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64}
    {a b : HareTy} (op : CastOp a b) {vx : Val a} {x : HVar QVal a} (hx : VarRel a vx x)
    {k : HVar QVal b → QExpr QVal Cont rs}
    (hop : op.wp vx
      (fun r => ∀ y : HVar QVal b, VarRel b r y → LeanQbe.T.wp Γ Qret X (k y) m)
      (fun ar => X hareAbortSym [qi32] (ar.code, ()) m)) :
    LeanQbe.T.wp Γ Qret X (emitCastOp op x k) m := by
  cases op with
  | intCast src dst =>
      rcases x with ⟨x1, ⟨⟩⟩
      have hx' : x1.val = vx := hx
      rw [← hx'] at hop
      exact emitIntWidthCast_wp src.isSigned src.width dst.width x1 fun r hr => hop (r, ()) hr
  | runeToU32 => exact hop x hx
  | u32ToRune =>
      obtain ⟨_, hq⟩ := hop
      exact hq x hx
  | ptrToUintptr _ => exact hop x hx
  | nullablePtrToUintptr _ => exact hop x hx
  | uintptrToNullablePtr _ =>
      rcases x with ⟨x1, ⟨⟩⟩
      have hx' : x1.val = vx := hx
      refine hop (x1, ()) ?_
      show x1.val = nullablePtrAddr (nullablePtrOfAddr vx)
      rw [hx', nullablePtrAddr_ofAddr]
  | uintptrToPtr _ =>
      rcases x with ⟨x1, ⟨⟩⟩
      have hx' : x1.val = vx := hx
      dsimp only [CastOp.wp] at hop
      exact wp_cmp_eq_jnz x1 (.imm 0#64) _ _
        (fun heq => by
          have h0 : vx = 0#64 := hx'.symm.trans heq
          simp only [h0, ↓reduceDIte] at hop
          exact hop)
        (fun hne => by
          have h0 : vx ≠ 0#64 := fun h => hne (hx'.trans h)
          simp only [h0, ↓reduceDIte] at hop
          exact hop (x1, ()) hx')
  | ptrToNullable _ => exact hop x hx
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
            (fun heq => absurd (hx'.symm.trans heq) nn.ne_zero)
            (fun _ => hop (x1, ()) hx')
  | errWrap _ | errUnwrap _ | aliasWrap _ _ | aliasUnwrap _ _ => exact hop x hx
  | taggedWiden idx => exact hop _ (valRel_injectTaggedArgs idx hx)
  | taggedNarrow idx => exact emitTaggedNarrow_wp idx hx hop

theorem emitIsType_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {m : Mem 64} :
    ∀ {ts : List HareTy} {t : HareTy} (idx : Member t ts)
      {v : ValTagged ts} {x : Tup (Arg QVal) (HareTy.toQbeTysTagged ts)},
      ValRelTagged ts v (vals x) →
      ∀ {k : Arg QVal .bool → QExpr QVal Cont rs},
        (∀ b : Arg QVal .bool, b.val = ValTagged.isMember idx v → LeanQbe.T.wp Γ Qret X (k b) m) →
        LeanQbe.T.wp Γ Qret X (emitIsType idx x k) m
  | [_], _, .here, .inl _, _, _, _, hk => hk (.imm true) rfl
  | [_], _, .here, .inr e, _, _, _, _ => nomatch e
  | [_], _, .there idx, _, _, _, _, _ => nomatch idx
  | _ :: _ :: _, _, .here, .inl _, (_, _), hrel, _, hk => hk _ hrel.1
  | _ :: _ :: _, _, .here, .inr _, (_, _), hrel, _, hk => hk _ hrel.1
  | _ :: _ :: _, _, .there _, .inl _, (_, _), hrel, _, hk =>
      withJoin_wp fun j hj =>
        ⟨fun _ => hj (false, ()) m (hk _ rfl),
         fun hf => by rw [hrel.1] at hf; cases hf⟩
  | hd :: u :: ms, _, .there idx, .inr r, (_, rest), hrel, _, hk => by
      have hrel' : _ ∧ ValRelTagged (u :: ms) r (tupSplit (as := hd.toQbeTys)
          (bs := HareTy.toQbeTysTagged (u :: ms)) (vals rest)).2 := hrel
      rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)) rest] at hrel'
      refine withJoin_wp fun j hj =>
        ⟨fun ht => (by rw [hrel'.1] at ht; cases ht),
         fun _ => emitIsType_wp idx hrel'.2 fun b hb => hj (b.val, ()) m (hk _ hb)⟩

mutual
  theorem emitEqBranch_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
      {m : Mem 64} :
      ∀ (t : HareTy) {v : Val t} {x : HVar QVal t} (pat : Val t)
        {onEq onNe : QExpr QVal Cont rs},
        ValRel t v (vals x) →
        (v = pat → LeanQbe.T.wp Γ Qret X onEq m) →
        (v ≠ pat → LeanQbe.T.wp Γ Qret X onNe m) →
        LeanQbe.T.wp Γ Qret X (emitEqBranch t x pat onEq onNe) m
    | .int _, _, (x1, ()), pat, _, _, hrel, heq, hne => by
        have hx : x1.val = _ := hrel
        exact wp_cmp_eq_jnz x1 (.imm pat) _ _
          (fun ht => heq (hx.symm.trans ht))
          (fun hf => hne fun h => hf (hx.trans h))
    | .bool, v, (x1, ()), pat, _, _, hrel, heq, hne => by
        have hx : x1.val = v := hrel
        cases pat
        · refine ⟨fun ht => hne ?_, fun hf => heq ?_⟩
          · rw [← hx, ht]; decide
          · exact hx.symm.trans hf
        · refine ⟨fun ht => heq ?_, fun hf => hne ?_⟩
          · exact hx.symm.trans ht
          · rw [← hx, hf]; decide
    | .rune, ⟨bits, _⟩, (x1, ()), ⟨pbits, _⟩, _, _, hrel, heq, hne => by
        have hx : x1.val = bits := hrel
        exact wp_cmp_eq_jnz x1 (.imm pbits) _ _
          (fun ht => by have hb : bits = pbits := hx.symm.trans ht; subst hb; exact heq rfl)
          (fun hf => hne fun h => by cases h; exact hf hx)
    | .void, (), (), (), _, _, _, heq, _ => heq rfl
    | .done, (), (), (), _, _, _, heq, _ => heq rfl
    | .never, _, (), pat, _, _, _, _, _ => nomatch pat
    | .null, (), (), (), _, _, _, heq, _ => heq rfl
    | .ptr _, ⟨a, _⟩, (x1, ()), ⟨pa, _⟩, _, _, hrel, heq, hne => by
        have hx : x1.val = a := hrel
        exact wp_cmp_eq_jnz x1 (.imm pa) _ _
          (fun ht => by have ha : a = pa := hx.symm.trans ht; subst ha; exact heq rfl)
          (fun hf => hne fun h => by cases h; exact hf hx)
    | .nullablePtr _, v, (x1, ()), pat, _, _, hrel, heq, hne => by
        have hx : x1.val = nullablePtrAddr v := hrel
        exact wp_cmp_eq_jnz x1 (.imm (nullablePtrAddr pat)) _ _
          (fun ht => heq (by
            simpa [nullablePtrOfAddr_addr] using congrArg nullablePtrOfAddr (hx.symm.trans ht)))
          (fun hf => hne fun h => hf (h ▸ hx))
    | .slice _, ⟨d, l, c⟩, (xd, xl, xc, ()), ⟨pd, pl, pc⟩, _, _, hrel, heq, hne => by
        rcases hrel with ⟨hd, hl, hc⟩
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
    | .err t, _, _, pat, _, _, hrel, heq, hne => emitEqBranch_wp t pat hrel heq hne
    | .alias _ t, _, _, pat, _, _, hrel, heq, hne => emitEqBranch_wp t pat hrel heq hne
    | .tuple ts, _, _, pat, _, _, hrel, heq, hne => emitEqBranchTuple_wp ts pat hrel heq hne
    | .struct _ _ fs, _, _, pat, _, _, hrel, heq, hne => emitEqBranchStruct_wp fs pat hrel heq hne
    | .tagged ms, _, _, pat, _, _, hrel, heq, hne => emitEqBranchTagged_wp ms pat hrel heq hne

  private theorem emitEqBranchTuple_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
      {m : Mem 64} :
      ∀ (ts : List HareTy) {v : ValTuple ts} {x : Tup (Arg QVal) (HareTy.toQbeTysList ts)}
        (pat : ValTuple ts) {onEq onNe : QExpr QVal Cont rs},
        ValRelTuple ts v (vals x) →
        (v = pat → LeanQbe.T.wp Γ Qret X onEq m) →
        (v ≠ pat → LeanQbe.T.wp Γ Qret X onNe m) →
        LeanQbe.T.wp Γ Qret X (emitEqBranchTuple ts x pat onEq onNe) m
    | [], (), (), (), _, _, _, heq, _ => heq rfl
    | hd :: tl, (v, vs), xs, (p, ps), _, _, hrel, heq, hne => by
        dsimp only [ValRelTuple, HareTy.toQbeTysList] at hrel
        rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) xs] at hrel
        exact emitEqBranch_wp hd p hrel.1
          (fun hv => emitEqBranchTuple_wp tl ps hrel.2
            (fun hvs => heq (by subst hv; subst hvs; rfl))
            (fun hvs => hne (fun h => hvs (congrArg Prod.snd h))))
          (fun hv => hne (fun h => hv (congrArg Prod.fst h)))

  private theorem emitEqBranchStruct_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
      {m : Mem 64} :
      ∀ (fs : StructFields) {v : ValStruct fs} {x : Tup (Arg QVal) (HareTy.toQbeTysFields fs)}
        (pat : ValStruct fs) {onEq onNe : QExpr QVal Cont rs},
        ValRelStruct fs v (vals x) →
        (v = pat → LeanQbe.T.wp Γ Qret X onEq m) →
        (v ≠ pat → LeanQbe.T.wp Γ Qret X onNe m) →
        LeanQbe.T.wp Γ Qret X (emitEqBranchStruct fs x pat onEq onNe) m
    | [], (), (), (), _, _, _, heq, _ => heq rfl
    | (_, hd) :: tl, (v, vs), xs, (p, ps), _, _, hrel, heq, hne => by
        dsimp only [ValRelStruct, HareTy.toQbeTysFields] at hrel
        rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysFields tl) xs] at hrel
        exact emitEqBranch_wp hd p hrel.1
          (fun hv => emitEqBranchStruct_wp tl ps hrel.2
            (fun hvs => heq (by subst hv; subst hvs; rfl))
            (fun hvs => hne (fun h => hvs (congrArg Prod.snd h))))
          (fun hv => hne (fun h => hv (congrArg Prod.fst h)))

  private theorem emitEqBranchTagged_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
      {m : Mem 64} :
      ∀ (ms : List HareTy) {v : ValTagged ms} {x : Tup (Arg QVal) (HareTy.toQbeTysTagged ms)}
        (pat : ValTagged ms) {onEq onNe : QExpr QVal Cont rs},
        ValRelTagged ms v (vals x) →
        (v = pat → LeanQbe.T.wp Γ Qret X onEq m) →
        (v ≠ pat → LeanQbe.T.wp Γ Qret X onNe m) →
        LeanQbe.T.wp Γ Qret X (emitEqBranchTagged ms x pat onEq onNe) m
    | [], _, (), pat, _, _, _, _, _ => nomatch pat
    | [t], .inl _, _, .inl p, _, _, hrel, heq, hne =>
        emitEqBranch_wp t p hrel (fun h => heq (congrArg Sum.inl h))
          (fun h => hne (fun e => h (Sum.inl.inj e)))
    | [_], .inr e, _, _, _, _, _, _, _ => nomatch e
    | [_], _, _, .inr e, _, _, _, _, _ => nomatch e
    | hd :: u :: ms, .inl _, (_, rest), .inl p, _, _, hrel, heq, hne => by
        have hrel' : _ ∧ ValRel hd _ (tupSplit (as := hd.toQbeTys)
            (bs := HareTy.toQbeTysTagged (u :: ms)) (vals rest)).1 := hrel
        rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)) rest] at hrel'
        exact ⟨fun _ => emitEqBranch_wp hd p hrel'.2
            (fun h => heq (congrArg Sum.inl h)) (fun h => hne (fun e => h (Sum.inl.inj e))),
          fun hf => by rw [hrel'.1] at hf; cases hf⟩
    | _ :: _ :: _, .inr _, (_, _), .inl _, _, _, hrel, _, hne =>
        ⟨fun ht => (by rw [hrel.1] at ht; cases ht), fun _ => hne (fun h => by cases h)⟩
    | _ :: _ :: _, .inl _, (_, _), .inr _, _, _, hrel, _, hne =>
        ⟨fun _ => hne (fun h => by cases h), fun hf => (by rw [hrel.1] at hf; cases hf)⟩
    | hd :: u :: ms, .inr r, (_, rest), .inr p, _, _, hrel, heq, hne => by
        have hrel' : _ ∧ ValRelTagged (u :: ms) r (tupSplit (as := hd.toQbeTys)
            (bs := HareTy.toQbeTysTagged (u :: ms)) (vals rest)).2 := hrel
        rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)) rest] at hrel'
        exact ⟨fun ht => (by rw [hrel'.1] at ht; cases ht),
          fun _ => emitEqBranchTagged_wp (u :: ms) p hrel'.2
            (fun h => heq (congrArg Sum.inr h)) (fun h => hne (fun e => h (Sum.inr.inj e)))⟩
end

/-! ## 4. LP64 Memory Load & Store Soundness (`emitLoadHare_wp`, `emitStoreHare_wp`) -/

mutual
  theorem emitLoadHare_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
      {m : Mem 64} :
      ∀ (t : HareTy) (a : Arg QVal qi64) {v : Val t} {k : HVar QVal t → QExpr QVal Cont rs},
        loadHare m t a.val = some v →
        (∀ x : HVar QVal t, VarRel t v x → LeanQbe.T.wp Γ Qret X (k x) m) →
        LeanQbe.T.wp Γ Qret X (emitLoadHare t a k) m
    | .int _, _, v, _, hload, hk => ⟨v, hload, hk _ rfl⟩
    | .bool, _, v, _, hload, hk => ⟨v, hload, hk _ rfl⟩
    | .rune, _, v, _, hload, hk => by
        simp only [loadHare, Option.bind_eq_some_iff] at hload
        obtain ⟨bits, hl, hv⟩ := hload
        split at hv
        · cases hv; exact ⟨bits, hl, hk _ rfl⟩
        · cases hv
    | .void, _, (), _, _, hk => hk () trivial
    | .done, _, (), _, _, hk => hk () trivial
    | .never, _, v, _, _, _ => nomatch v
    | .null, _, (), _, _, hk => hk () trivial
    | .ptr _, _, p, _, hload, hk => by
        simp only [loadHare, Option.bind_eq_some_iff] at hload
        obtain ⟨bits, hl, hp⟩ := hload
        split at hp
        · cases hp
        · cases hp; exact ⟨bits, hl, hk _ rfl⟩
    | .nullablePtr _, _, p, _, hload, hk => by
        simp only [loadHare, Option.map_eq_some_iff] at hload
        obtain ⟨bits, hl, rfl⟩ := hload
        exact ⟨bits, hl, hk _ (nullablePtrAddr_ofAddr bits).symm⟩
    | .slice _, _, s, _, hload, hk => by
        simp only [loadHare, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hload
        obtain ⟨d, hd, l, hl, c, hc, rfl⟩ := hload
        exact ⟨d, hd, l, hl, c, hc, hk _ ⟨(nullablePtrAddr_ofAddr d).symm, rfl, rfl⟩⟩
    | .err t, a, _, _, hload, hk => emitLoadHare_wp t a hload hk
    | .alias _ t, a, _, _, hload, hk => emitLoadHare_wp t a hload hk
    | .tuple ts, a, _, _, hload, hk => emitLoadTuple_wp a 0 ts hload hk
    | .struct _ pk fs, a, _, _, hload, hk => emitLoadStruct_wp pk a 0 fs hload hk
    | .tagged ms, a, _, _, hload, hk => by
        simp only [loadHare, Option.bind_eq_some_iff] at hload
        obtain ⟨tag, htag, hpay⟩ := hload
        refine withJoin_wp fun j hj => ⟨tag, htag, ?_⟩
        exact emitLoadTagged_wp a (.var tag) ms hpay fun x hx =>
          hj (vals x) m (hk (tupVarsToArgs (vals x)) (by rwa [VarRel, vals_tupVarsToArgs]))

  private theorem emitLoadTuple_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
      {m : Mem 64} (base : Arg QVal qi64) :
      ∀ (cursor : Nat) (ts : List HareTy) {v : ValTuple ts}
        {k : Tup (Arg QVal) (HareTy.toQbeTysList ts) → QExpr QVal Cont rs},
        loadTuple m base.val cursor ts = some v →
        (∀ x, ValRelTuple ts v (vals x) → LeanQbe.T.wp Γ Qret X (k x) m) →
        LeanQbe.T.wp Γ Qret X (emitLoadTuple base cursor ts k) m
    | _, [], (), _, _, hk => hk () trivial
    | cursor, hd :: tl, v, _, hload, hk => by
        simp only [loadTuple, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hload
        obtain ⟨x, hx, xs, hxs, rfl⟩ := hload
        dsimp only [emitLoadTuple]
        refine emitAddOff_wp (alignUp cursor hd.align) fun ea hea => ?_
        rw [← hea] at hx
        refine emitLoadHare_wp hd ea hx fun vx hvx =>
          emitLoadTuple_wp base (alignUp cursor hd.align + hd.byteSize) tl hxs fun vxs hvxs =>
            hk (tupAppend vx vxs) ?_
        dsimp only [ValRelTuple, HareTy.toQbeTysList]
        rw [vals_tupAppend (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) vx vxs,
          tupSplit_tupAppend]
        exact ⟨hvx, hvxs⟩

  private theorem emitLoadStruct_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
      {m : Mem 64} (packed : Bool) (base : Arg QVal qi64) :
      ∀ (cursor : Nat) (fs : StructFields) {v : ValStruct fs}
        {k : Tup (Arg QVal) (HareTy.toQbeTysFields fs) → QExpr QVal Cont rs},
        loadStruct m packed base.val cursor fs = some v →
        (∀ x, ValRelStruct fs v (vals x) → LeanQbe.T.wp Γ Qret X (k x) m) →
        LeanQbe.T.wp Γ Qret X (emitLoadStruct packed base cursor fs k) m
    | _, [], (), _, _, hk => hk () trivial
    | cursor, (_, hd) :: tl, v, _, hload, hk => by
        simp only [loadStruct, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hload
        obtain ⟨x, hx, xs, hxs, rfl⟩ := hload
        dsimp only [emitLoadStruct]
        let off := if packed then cursor else alignUp cursor hd.align
        refine emitAddOff_wp off fun ea hea => ?_
        rw [← hea] at hx
        refine emitLoadHare_wp hd ea hx fun vx hvx =>
          emitLoadStruct_wp packed base (off + hd.byteSize) tl hxs fun vxs hvxs =>
            hk (tupAppend vx vxs) ?_
        dsimp only [ValRelStruct, HareTy.toQbeTysFields]
        rw [vals_tupAppend (as := hd.toQbeTys) (bs := HareTy.toQbeTysFields tl) vx vxs,
          tupSplit_tupAppend]
        exact ⟨hvx, hvxs⟩

  private theorem emitLoadTagged_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
      {m : Mem 64} (base : Arg QVal qi64) (tag : Arg QVal qi32) :
      ∀ (ms : List HareTy) {v : ValTagged ms}
        {k : Tup (Arg QVal) (HareTy.toQbeTysTagged ms) → QExpr QVal Cont rs},
        loadTagged m base.val tag.val ms = some v →
        (∀ x, ValRelTagged ms v (vals x) → LeanQbe.T.wp Γ Qret X (k x) m) →
        LeanQbe.T.wp Γ Qret X (emitLoadTagged base tag ms k) m
    | [], _, _, hload, _ => by cases hload
    | [t], v, _, hload, hk => by
        dsimp only [loadTagged] at hload
        cases heq : (t.typeId == tag.val)
        · simp [heq] at hload
        · simp only [heq, ↓reduceIte, Option.map_eq_some_iff] at hload
          obtain ⟨x, hx, rfl⟩ := hload
          have htid : t.typeId = tag.val := beq_iff_eq.mp heq
          exact wp_cmp_eq_jnz (.imm t.typeId) tag _ _
            (fun _ => emitAddOff_wp (alignUp 4 t.align) fun ea hea =>
              emitLoadHare_wp t ea (hea ▸ hx) fun vx hvx => hk vx hvx)
            (fun hne => absurd htid hne)
    | hd :: u :: ms, v, _, hload, hk => by
        dsimp only [loadTagged] at hload
        cases heq : (hd.typeId == tag.val)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hload
          obtain ⟨r, hr, rfl⟩ := hload
          have htid : hd.typeId ≠ tag.val := fun h => by
            have : (hd.typeId == tag.val) = true := beq_iff_eq.mpr h
            rw [this] at heq; cases heq
          refine wp_cmp_eq_jnz (.imm hd.typeId) tag _ _
            (fun he => absurd he htid)
            (fun _ => emitLoadTagged_wp base tag (u :: ms) hr fun vr hvr => hk _ ?_)
          simp only [ValRelTagged, HareTy.toQbeTysTagged, vals]
          rw [vals_tupAppend (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)),
            tupSplit_tupAppend]
          exact ⟨rfl, hvr⟩
        · simp only [heq, ↓reduceIte, Option.map_eq_some_iff] at hload
          obtain ⟨x, hx, rfl⟩ := hload
          have htid : hd.typeId = tag.val := beq_iff_eq.mp heq
          refine wp_cmp_eq_jnz (.imm hd.typeId) tag _ _
            (fun _ => emitAddOff_wp (alignUp 4 hd.align) fun ea hea =>
              emitLoadHare_wp hd ea (hea ▸ hx) fun vx hvx => hk _ ?_)
            (fun hne => absurd htid hne)
          simp only [ValRelTagged, HareTy.toQbeTysTagged, vals]
          rw [vals_tupAppend (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)),
            tupSplit_tupAppend]
          exact ⟨rfl, hvx⟩
end

private theorem storeMem_subset_sound {m : Mem 64} {t : Ty} {a : BitVec 64} {v : QVal t} :
    ∀ k, k ∈ m → k ∈ storeMem m t a v := by
  intro k hk
  simp only [storeMem, LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def,
    Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
  exact Or.inl hk

mutual
  theorem emitStoreHare_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} :
      ∀ (t : HareTy) {m : Mem 64} (a : Arg QVal qi64) {v : Val t} {x : HVar QVal t}
        {k : QExpr QVal Cont rs},
        ValRel t v (vals x) → storeOkHare m t a.val v →
        LeanQbe.T.wp Γ Qret X k (storeMemHare m t a.val v) →
        LeanQbe.T.wp Γ Qret X (emitStoreHare t a x k) m
    | .int _, _, _, _, (_, ()), _, hrel, hok, hk => ⟨hok, by rw [show _ = _ from hrel]; exact hk⟩
    | .bool, _, _, _, (_, ()), _, hrel, hok, hk => ⟨hok, by rw [show _ = _ from hrel]; exact hk⟩
    | .rune, _, _, _, (_, ()), _, hrel, hok, hk => ⟨hok, by rw [show _ = _ from hrel]; exact hk⟩
    | .void, _, _, (), (), _, _, _, hk => hk
    | .done, _, _, (), (), _, _, _, hk => hk
    | .never, _, _, v, (), _, _, _, _ => nomatch v
    | .null, _, _, (), (), _, _, hok, hk => ⟨hok, hk⟩
    | .ptr _, _, _, _, (_, ()), _, hrel, hok, hk => ⟨hok, by rw [show _ = _ from hrel]; exact hk⟩
    | .nullablePtr _, _, _, _, (_, ()), _, hrel, hok, hk =>
        ⟨hok, by rw [show _ = _ from hrel]; exact hk⟩
    | .slice _, m, a, s, (xd, xl, xc, ()), _, hrel, ⟨h1, h2, h3⟩, hk => by
        rcases hrel with ⟨hd, hl, hc⟩
        refine ⟨h1, ?_⟩
        have h2' : storeOk (storeMem m qi64 a.val xd.val) qi64 (a.val + 8#64) :=
          LeanQbe.T.storeOk_storeMem _ _ _ _ _ _ h2
        have h3' : storeOk (storeMem (storeMem m qi64 a.val xd.val) qi64 (a.val + 8#64) xl.val)
            qi64 (a.val + 16#64) :=
          LeanQbe.T.storeOk_storeMem _ _ _ _ _ _ (LeanQbe.T.storeOk_storeMem _ _ _ _ _ _ h3)
        refine ⟨h2', h3', ?_⟩
        change LeanQbe.T.wp Γ Qret X _
          (storeMem (storeMem (storeMem m qi64 a.val xd.val) qi64 (a.val + 8#64) xl.val)
            qi64 (a.val + 16#64) xc.val)
        rw [hd, hl, hc]
        exact hk
    | .err t, _, a, _, _, _, hrel, hok, hk => emitStoreHare_wp t a hrel hok hk
    | .alias _ t, _, a, _, _, _, hrel, hok, hk => emitStoreHare_wp t a hrel hok hk
    | .tuple ts, _, a, _, _, _, hrel, hok, hk => emitStoreTuple_wp a 0 ts hrel hok hk
    | .struct _ pk fs, _, a, _, _, _, hrel, hok, hk => emitStoreStruct_wp pk a 0 fs hrel hok hk
    | .tagged ms, m, a, v, x, k, hrel, ⟨htag, hpay⟩, hk =>
        withJoinUnit_wp fun j hj =>
          emitStoreTagged_wp a ms hrel htag hpay (hj _ hk)

  private theorem emitStoreTuple_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
      (base : Arg QVal qi64) :
      ∀ (cursor : Nat) (ts : List HareTy) {m : Mem 64} {v : ValTuple ts}
        {x : Tup (Arg QVal) (HareTy.toQbeTysList ts)} {k : QExpr QVal Cont rs},
        ValRelTuple ts v (vals x) → storeOkTuple m base.val cursor ts v →
        LeanQbe.T.wp Γ Qret X k (storeMemTuple m base.val cursor ts v) →
        LeanQbe.T.wp Γ Qret X (emitStoreTuple base cursor ts x k) m
    | _, [], _, (), (), _, _, _, hk => hk
    | cursor, hd :: tl, m, (v, vs), xs, _, hrel, ⟨h1, h2⟩, hk => by
        dsimp only [ValRelTuple, HareTy.toQbeTysList] at hrel
        rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) xs] at hrel
        let off := alignUp cursor hd.align
        refine emitAddOff_wp off fun ea hea =>
          emitStoreHare_wp hd ea hrel.1 (hea.symm ▸ h1) ?_
        have h2' : storeOkTuple (storeMemHare m hd ea.val v) base.val (off + hd.byteSize) tl vs :=
          storeOkTuple_of_subset (storeMemHare_subset hd m ea.val v) base.val _ tl vs h2
        rw [hea] at h2' ⊢
        exact emitStoreTuple_wp base (off + hd.byteSize) tl hrel.2 h2' hk

  private theorem emitStoreStruct_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
      (packed : Bool) (base : Arg QVal qi64) :
      ∀ (cursor : Nat) (fs : StructFields) {m : Mem 64} {v : ValStruct fs}
        {x : Tup (Arg QVal) (HareTy.toQbeTysFields fs)} {k : QExpr QVal Cont rs},
        ValRelStruct fs v (vals x) → storeOkStruct m packed base.val cursor fs v →
        LeanQbe.T.wp Γ Qret X k (storeMemStruct m packed base.val cursor fs v) →
        LeanQbe.T.wp Γ Qret X (emitStoreStruct packed base cursor fs x k) m
    | _, [], _, (), (), _, _, _, hk => hk
    | cursor, (_, hd) :: tl, m, (v, vs), xs, _, hrel, ⟨h1, h2⟩, hk => by
        dsimp only [ValRelStruct, HareTy.toQbeTysFields] at hrel
        rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysFields tl) xs] at hrel
        let off := if packed then cursor else alignUp cursor hd.align
        refine emitAddOff_wp off fun ea hea =>
          emitStoreHare_wp hd ea hrel.1 (hea.symm ▸ h1) ?_
        have h2' : storeOkStruct (storeMemHare m hd ea.val v) packed base.val
            (off + hd.byteSize) tl vs :=
          storeOkStruct_of_subset (storeMemHare_subset hd m ea.val v) packed base.val _ tl vs h2
        rw [hea] at h2' ⊢
        exact emitStoreStruct_wp packed base (off + hd.byteSize) tl hrel.2 h2' hk

  private theorem emitStoreTagged_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
      (base : Arg QVal qi64) :
      ∀ (ms : List HareTy) {m : Mem 64} {v : ValTagged ms}
        {x : Tup (Arg QVal) (HareTy.toQbeTysTagged ms)} {k : QExpr QVal Cont rs},
        ValRelTagged ms v (vals x) → storeOk m qi32 base.val → storeOkTagged m base.val ms v →
        LeanQbe.T.wp Γ Qret X k
          (storeMemTagged (storeMem m qi32 base.val (ValTagged.activeTypeId v)) base.val ms v) →
        LeanQbe.T.wp Γ Qret X (emitStoreTagged base ms x k) m
    | [], _, v, (), _, _, _, _, _ => nomatch v
    | [t], m, .inl v, x, _, hrel, htag, hpay, hk => by
        refine ⟨htag, emitAddOff_wp (alignUp 4 t.align) fun ea hea => ?_⟩
        have hpay' : storeOkHare (storeMem m qi32 base.val t.typeId) t
            (base.val + BitVec.ofNat 64 (alignUp 4 t.align)) v :=
          storeOkHare_of_subset
            (storeMem_subset_sound (t := qi32) (a := base.val) (v := t.typeId)) t _ v hpay
        exact emitStoreHare_wp t ea hrel (hea.symm ▸ hpay') (hea.symm ▸ hk)
    | [_], _, .inr e, _, _, _, _, _, _ => nomatch e
    | hd :: u :: ms, m, .inl v, (_, rest), _, hrel, htag, hpay, hk => by
        have hrel' : _ ∧ ValRel hd v (tupSplit (as := hd.toQbeTys)
            (bs := HareTy.toQbeTysTagged (u :: ms)) (vals rest)).1 := hrel
        rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)) rest] at hrel'
        refine ⟨fun _ => ⟨htag, emitAddOff_wp (alignUp 4 hd.align) fun ea hea => ?_⟩,
          fun hf => (by rw [hrel'.1] at hf; cases hf)⟩
        have hpay' : storeOkHare (storeMem m qi32 base.val hd.typeId) hd
            (base.val + BitVec.ofNat 64 (alignUp 4 hd.align)) v :=
          storeOkHare_of_subset
            (storeMem_subset_sound (t := qi32) (a := base.val) (v := hd.typeId)) hd _ v hpay
        exact emitStoreHare_wp hd ea hrel'.2 (hea.symm ▸ hpay') (hea.symm ▸ hk)
    | hd :: u :: ms, _, .inr r, (_, rest), _, hrel, htag, hpay, hk => by
        have hrel' : _ ∧ ValRelTagged (u :: ms) r (tupSplit (as := hd.toQbeTys)
            (bs := HareTy.toQbeTysTagged (u :: ms)) (vals rest)).2 := hrel
        rw [vals_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)) rest] at hrel'
        exact ⟨fun ht => (by rw [hrel'.1] at ht; cases ht),
          fun _ => emitStoreTagged_wp base (u :: ms) hrel'.2 htag hpay hk⟩
end

end

end LeanQbe.T.Frontend.Hare
