module

public import LeanQbe.T.Gvn
public import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas

/-!
# Correctness of lexical GVN / CSE

* `OpCode.wp_self`: any satisfied `OpCode.wp` delivers outputs that satisfy every other valid
  postcondition of the same opcode & operands (handling deterministic ops, UB `False`, and
  nondeterministic IEEE float NaNs uniformly).
* `gvn_wp`: source `wp` implies GVN-optimized `wp`, proved via `Wf.induct`.
* `gvn_wf`: `Wf` is preserved, proved via `Wf.induct`.
* `Func.gvn_spec`, `Func.gvn_wf`: closed-function specifications.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## Universal self-characterization `OpCode.wp_self` -/

theorem floatResultWp_self (f : Fmt) (res : Float.Model.UnpackedFloat)
    {P : BitVec f.width → Prop} (hw : floatResultWp f res P) :
    floatResultWp f res (fun r => P r ∧ ∀ Q, floatResultWp f res Q → Q r) := by
  unfold floatResultWp at hw ⊢
  split at hw
  · next hnan =>
    simp only [hnan, ↓reduceIte]
    exact fun r hr => ⟨hw r hr, fun Q hQ => hQ r hr⟩
  · next hnan =>
    simp only [hnan, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    exact ⟨hw, fun Q hQ => hQ⟩

theorem liftFloatRel1_self
    (op : Float.Model.Format → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (t : Ty) (a : Val t) (P : Val t → Prop) (hw : liftFloatRel1 op t a P) :
    liftFloatRel1 op t a (fun r => P r ∧ ∀ Q, liftFloatRel1 op t a Q → Q r) :=
  liftFloatRel1_pred op
    (fun t a P => liftFloatRel1 op t a (fun r => P r ∧ ∀ Q, liftFloatRel1 op t a Q → Q r))
    (fun t a _ _ h hp => liftFloatRel1_mono op t a _ _ (fun r hr => ⟨h r hr.1, hr.2⟩) hp)
    (fun f _a _ hw => floatResultWp_self f _ hw)
    (fun _a _ hw => ⟨hw, fun _ hQ => hQ⟩)
    (fun _ _a _ hw => ⟨hw, fun _ hQ => hQ⟩)
    (fun s u a₁ a₂ _ hm => liftFloatRel1_mono op s a₁ _ _ (fun r₁ hr₁ =>
      liftFloatRel1_mono op u a₂ _ _ (fun _r₂ hr₂ =>
        ⟨hr₂.1, fun Q hQ => hr₂.2 (fun y => Q (r₁, y))
          (hr₁.2 (fun x => liftFloatRel1 op u a₂ fun y => Q (x, y)) hQ)⟩) hr₁.1) hm)
    t a P hw

theorem liftFloatRel2_self
    (op : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (t : Ty) (a b : Val t) (P : Val t → Prop) (hw : liftFloatRel2 op t a b P) :
    liftFloatRel2 op t a b (fun r => P r ∧ ∀ Q, liftFloatRel2 op t a b Q → Q r) :=
  liftFloatRel2_pred op
    (fun t a b P => liftFloatRel2 op t a b (fun r => P r ∧ ∀ Q, liftFloatRel2 op t a b Q → Q r))
    (fun t a b _ _ h hp => liftFloatRel2_mono op t a b _ _ (fun r hr => ⟨h r hr.1, hr.2⟩) hp)
    (fun f _a _b _ hw => floatResultWp_self f _ hw)
    (fun _a _b _ hw => ⟨hw, fun _ hQ => hQ⟩)
    (fun _ _a _b _ hw => ⟨hw, fun _ hQ => hQ⟩)
    (fun s u a₁ a₂ b₁ b₂ _ hm => liftFloatRel2_mono op s a₁ b₁ _ _ (fun r₁ hr₁ =>
      liftFloatRel2_mono op u a₂ b₂ _ _ (fun _r₂ hr₂ =>
        ⟨hr₂.1, fun Q hQ => hr₂.2 (fun y => Q (r₁, y))
          (hr₁.2 (fun x => liftFloatRel2 op u a₂ b₂ fun y => Q (x, y)) hQ)⟩) hr₁.1) hm)
    t a b P hw

theorem liftFloatRel3_self
    (op : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (t : Ty) (a b c : Val t) (P : Val t → Prop) (hw : liftFloatRel3 op t a b c P) :
    liftFloatRel3 op t a b c (fun r => P r ∧ ∀ Q, liftFloatRel3 op t a b c Q → Q r) :=
  liftFloatRel3_pred op
    (fun t a b c P =>
      liftFloatRel3 op t a b c (fun r => P r ∧ ∀ Q, liftFloatRel3 op t a b c Q → Q r))
    (fun t a b c _ _ h hp =>
      liftFloatRel3_mono op t a b c _ _ (fun r hr => ⟨h r hr.1, hr.2⟩) hp)
    (fun f _a _b _c _ hw => floatResultWp_self f _ hw)
    (fun _a _b _c _ hw => ⟨hw, fun _ hQ => hQ⟩)
    (fun _ _a _b _c _ hw => ⟨hw, fun _ hQ => hQ⟩)
    (fun s u a₁ a₂ b₁ b₂ c₁ c₂ _ hm => liftFloatRel3_mono op s a₁ b₁ c₁ _ _ (fun r₁ hr₁ =>
      liftFloatRel3_mono op u a₂ b₂ c₂ _ _ (fun _r₂ hr₂ =>
        ⟨hr₂.1, fun Q hQ => hr₂.2 (fun y => Q (r₁, y))
          (hr₁.2 (fun x => liftFloatRel3 op u a₂ b₂ c₂ fun y => Q (x, y)) hQ)⟩) hr₁.1) hm)
    t a b c P hw

theorem convertFloat_self (src dst : Fmt) (b : BitVec src.width)
    {P : BitVec dst.width → Prop} (hw : convertFloat src dst b P) :
    convertFloat src dst b (fun r => P r ∧ ∀ Q, convertFloat src dst b Q → Q r) := by
  unfold convertFloat at hw ⊢
  cases hu : unpackFloat src b with
  | notANumber =>
    simp only [hu] at hw ⊢
    exact fun r hr => ⟨hw r hr, fun Q hQ => hQ r hr⟩
  | finite _ _ _ _ =>
    simp only [hu] at hw ⊢
    exact ⟨hw, fun Q hQ => hQ⟩
  | infinity _ =>
    simp only [hu] at hw ⊢
    exact ⟨hw, fun Q hQ => hQ⟩
  | zero _ =>
    simp only [hu] at hw ⊢
    exact ⟨hw, fun Q hQ => hQ⟩

theorem convertFloatTree_self : ∀ (s d : Ty) (a : Val s) {P : Val d → Prop},
    convertFloatTree s d a P →
    convertFloatTree s d a (fun r => P r ∧ ∀ Q, convertFloatTree s d a Q → Q r)
  | .float f, .float g, a, _, hw => convertFloat_self f g a hw
  | .pair s1 s2, .pair d1 d2, (a1, a2), _, hw =>
    have hm := convertFloatTree_mono s1 d1 a1
      (fun _ h1 => convertFloatTree_self s2 d2 a2 h1) hw
    convertFloatTree_mono s1 d1 a1 (fun r1 hr1 =>
      convertFloatTree_mono s2 d2 a2 (fun _r2 hr2 =>
        ⟨hr2.1, fun Q hQ => hr2.2 (fun y => Q (r1, y))
          (hr1.2 (fun x => convertFloatTree s2 d2 a2 fun y => Q (x, y)) hQ)⟩) hr1.1)
      (convertFloatTree_self s1 d1 a1 hm)
  | .bool, _, _, _, hw | .bits _, _, _, _, hw
  | .float _, .bool, _, _, hw | .float _, .bits _, _, _, hw
  | .float _, .pair _ _, _, _, hw
  | .pair _ _, .bool, _, _, hw | .pair _ _, .bits _, _, _, hw
  | .pair _ _, .float _, _, _, hw => ⟨hw, fun _ hQ => hQ⟩

private theorem cond_and_self {c : Prop} {rs : List Ty} {r : Tup Val rs}
    (P : Tup Val rs → Prop) (hw : c ∧ P r) :
    c ∧ P r ∧ ∀ Q : Tup Val rs → Prop, (c ∧ Q r) → Q r :=
  ⟨hw.1, hw.2, fun _ hQ => hQ.2⟩

private theorem fptoui_self {f : Fmt} {n : Nat} {a : BitVec f.width}
    {P : Tup Val [.bits n] → Prop} (hw : OpCode.wp (.fptoui f n) (a, ()) P) :
    OpCode.wp (.fptoui f n) (a, ())
      (fun r => P r ∧ ∀ Q, OpCode.wp (.fptoui f n) (a, ()) Q → Q r) := by
  simp only [OpCode.wp_fptoui] at hw ⊢
  cases htr : truncToInt (unpackFloat f a) with
  | none =>
    rw [htr] at hw; exact fun v => ⟨hw v, fun _ hQ => hQ v⟩
  | some z =>
    rw [htr] at hw; dsimp only at hw ⊢
    by_cases hr : 0 ≤ z ∧ z < (2 ^ n : Int)
    · simp only [hr] at hw ⊢; exact ⟨hw, fun _ hQ => hQ⟩
    · simp only [hr, ↓reduceIte] at hw ⊢
      exact fun v => ⟨hw v, fun _ hQ => hQ v⟩

private theorem fptosi_self {f : Fmt} {n : Nat} {a : BitVec f.width}
    {P : Tup Val [.bits n] → Prop} (hw : OpCode.wp (.fptosi f n) (a, ()) P) :
    OpCode.wp (.fptosi f n) (a, ())
      (fun r => P r ∧ ∀ Q, OpCode.wp (.fptosi f n) (a, ()) Q → Q r) := by
  simp only [OpCode.wp_fptosi] at hw ⊢
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte] at hw ⊢
    exact fun v => ⟨hw v, fun _ hQ => hQ v⟩
  · simp only [hn, ↓reduceIte] at hw ⊢
    cases htr : truncToInt (unpackFloat f a) with
    | none =>
      rw [htr] at hw; exact fun v => ⟨hw v, fun _ hQ => hQ v⟩
    | some z =>
      rw [htr] at hw; dsimp only at hw ⊢
      by_cases hr : -(2 ^ (n - 1) : Int) ≤ z ∧ z < (2 ^ (n - 1) : Int)
      · simp only [hr] at hw ⊢; exact ⟨hw, fun _ hQ => hQ⟩
      · simp only [hr, ↓reduceIte] at hw ⊢
        exact fun v => ⟨hw v, fun _ hQ => hQ v⟩

local macro "op_wp_self_tac" P:ident "," hw:ident : tactic => `(tactic| (
  (try subst_vars) <;>
    first
    | exact fptoui_self $hw
    | exact fptosi_self $hw
    | (dsimp only [OpCode.wp] at $hw ⊢;
       first
       | exact ⟨$hw, fun _ hQ => hQ⟩
       | exact cond_and_self $P $hw
       | exact liftFloatRel1_mono _ _ _ _ _
           (fun _ hr => ⟨hr.1, fun Q hQ => hr.2 (fun x => Q (x, ())) hQ⟩)
           (liftFloatRel1_self _ _ _ _ $hw)
       | exact liftFloatRel2_mono _ _ _ _ _ _
           (fun _ hr => ⟨hr.1, fun Q hQ => hr.2 (fun x => Q (x, ())) hQ⟩)
           (liftFloatRel2_self _ _ _ _ _ $hw)
       | exact liftFloatRel3_mono _ _ _ _ _ _ _
           (fun _ hr => ⟨hr.1, fun Q hQ => hr.2 (fun x => Q (x, ())) hQ⟩)
           (liftFloatRel3_self _ _ _ _ _ _ $hw)
       | exact convertFloat_mono _ _ _
           (fun _ hr => ⟨hr.1, fun Q hQ => hr.2 (fun x => Q (x, ())) hQ⟩)
           (convertFloat_self _ _ _ $hw)
       | exact convertFloatTree_mono _ _ _
           (fun _ hr => ⟨hr.1, fun Q hQ => hr.2 (fun x => Q (x, ())) hQ⟩)
           (convertFloatTree_self _ _ _ $hw))))

/-- Any satisfied `OpCode.wp` witnesses outputs satisfying every other valid postcondition `Q`. -/
theorem OpCode.wp_self : {sig rs : List Ty} → (c : OpCode sig rs) → (args : Tup Val sig) →
    {P : Tup Val rs → Prop} →
    c.wp args P → c.wp args (fun r => P r ∧ ∀ Q, c.wp args Q → Q r) := by
  intro sig rs c args P hw
  cases c <;> op_wp_self_tac P, hw

/-! ## Valuation updates, `GoodG`, `GoodT`, and `GvnTbl.find_mem` -/

@[expose] def tupGev (ρ : FEnv) : {ts : List Ty} → Tup (Arg K) ts → Tup Val ts
  | [], () => ()
  | _ :: _, (a, as) => (FKey.fev ρ a, tupGev ρ as)

@[expose] def TupKeyLt (b : Nat) : {ts : List Ty} → Tup (Arg K) ts → Prop
  | [], () => True
  | _ :: _, (a, as) => FKey.FLt b a ∧ TupKeyLt b as

theorem TupKeyLt.mono {b b' : Nat} (h : b ≤ b') :
    {ts : List Ty} → {as : Tup (Arg K) ts} → TupKeyLt b as → TupKeyLt b' as
  | [], (), _ => trivial
  | _ :: _, (_, _), ⟨ha, has⟩ => ⟨FKey.FLt.le h ha, TupKeyLt.mono h has⟩

theorem tupGev_fupdTup (ρ : FEnv) {b : Nat} {ts : List Ty} (xs : Tup Val ts) :
    {sig : List Ty} → {as : Tup (Arg K) sig} → TupKeyLt b as →
    tupGev (fupdTup ρ b xs) as = tupGev ρ as
  | [], (), _ => rfl
  | _ :: _, (_, _), ⟨ha, has⟩ =>
    Prod.ext (FKey.fev_fupdTup xs ha) (tupGev_fupdTup ρ xs has)

@[expose] def gvalVals : {ts : List Ty} → Tup (GVal Val) ts → Tup Val ts
  | [], () => ()
  | _ :: _, ((v, _), xs) => (v, gvalVals xs)

@[expose] def TupGValGood (ρ : (t : Ty) → Nat → Val t) (b : Nat) :
    {ts : List Ty} → Tup (GVal Val) ts → Prop
  | [], () => True
  | t :: _, ((v, id), xs) => id < b ∧ ρ t id = v ∧ TupGValGood ρ b xs

theorem TupGValGood.upd {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    {ts : List Ty} (ys : Tup Val ts) :
    {rs : List Ty} → {gs : Tup (GVal Val) rs} →
    TupGValGood ρ b gs → TupGValGood (fupdTup ρ b ys) (b + ts.length) gs
  | [], (), _ => trivial
  | _ :: _, ((_, _), _), ⟨hlt, heq, hgs⟩ =>
    ⟨by omega, (fupdTup_lt ρ ys hlt).trans heq, TupGValGood.upd ys hgs⟩

theorem GvnBucket.find_mem :
    {V : Ty → Type} → (bkt : GvnBucket V) → {sig rs : List Ty} → {code : OpCode sig rs} →
    {args : Tup (Arg K) sig} → {res : Tup (GVal V) rs} →
    GvnBucket.find bkt sig rs code args = some res →
    ⟨⟨sig, rs, code, args⟩, res⟩ ∈ bkt
  | _, [], _, _, _, _, _, h => nomatch h
  | _, ⟨k', v⟩ :: rest, sig, rs, code, args, res, h => by
    dsimp only [GvnBucket.find] at h
    cases hk : gvnKeyDecEq k' ⟨sig, rs, code, args⟩ with
    | isTrue heq =>
      rw [hk] at h
      dsimp only at h
      cases h
      subst heq
      exact List.mem_cons_self
    | isFalse _ =>
      rw [hk] at h
      dsimp only at h
      exact List.mem_cons_of_mem _ (GvnBucket.find_mem rest h)

theorem GvnTbl.find_mem {V : Ty → Type} (tbl : GvnTbl V) {sig rs : List Ty}
    {code : OpCode sig rs} {args : Tup (Arg K) sig} {res : Tup (GVal V) rs}
    (h : tbl.find sig rs code args = some res) :
    ⟨⟨sig, rs, code, args⟩, res⟩ ∈ Trie.getD tbl (gvnHash code args) [] := by
  unfold GvnTbl.find at h
  exact GvnBucket.find_mem _ h

@[expose] def GoodG (ρ : (t : Ty) → Nat → Val t) (b : Nat) (G : Ctx (GVal Val) Val) : Prop :=
  ∀ p ∈ G, p.2.1.1 = p.2.2 ∧ p.2.1.2 < b ∧ ρ p.1 p.2.1.2 = p.2.2

theorem GoodG.cons {ρ : (t : Ty) → Nat → Val t} {b : Nat} {G : Ctx (GVal Val) Val}
    (hG : GoodG ρ b G) {t : Ty} {g : GVal Val t} {v : Val t}
    (h1 : g.1 = v) (h2 : g.2 < b) (h3 : ρ t g.2 = v) :
    GoodG ρ b (⟨t, g, v⟩ :: G)
  | _, .head _ => ⟨h1, h2, h3⟩
  | _, .tail _ hp => hG _ hp

theorem GoodG.upd_all {ρ : (t : Ty) → Nat → Val t} {b : Nat} {G : Ctx (GVal Val) Val}
    (hG : GoodG ρ b G) {ts : List Ty} (xs : Tup Val ts) :
    GoodG (fupdTup ρ b xs) (b + ts.length) G := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hG p hp
  exact ⟨h1, by omega, (fupdTup_lt ρ xs h2).trans h3⟩

theorem GoodG.append {ρ : (t : Ty) → Nat → Val t} {b : Nat} {G₁ G₂ : Ctx (GVal Val) Val}
    (h1 : GoodG ρ b G₁) (h2 : GoodG ρ b G₂) : GoodG ρ b (G₁ ++ G₂) := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h1 p hp
  · exact h2 p hp

private theorem GoodG.freshGVals_only (ρ : (t : Ty) → Nat → Val t) :
    {ts : List Ty} → (xs : Tup Val ts) → (b : Nat) →
    GoodG (fupdTup ρ b xs) (b + ts.length) (Tup.zip (freshGVals ts xs b) xs)
  | [], (), _ => fun _ hp => nomatch hp
  | _ :: ts, (x, xs), b => by
    simp only [freshGVals, tupFreshWith, Tup.zip, fupdTup, List.length_cons]
    intro p hp
    cases hp with
    | head =>
      dsimp only
      refine ⟨rfl, by omega, ?_⟩
      rw [fupdTup_lt (fupd ρ b x) xs (by omega), fupd_eq]
    | tail _ hp =>
      have ih := GoodG.freshGVals_only (fupd ρ b x) xs (b + 1) p hp
      rw [show b + 1 + ts.length = b + (ts.length + 1) by omega] at ih
      exact ih

theorem GoodG.freshGVals {ρ : (t : Ty) → Nat → Val t} {b : Nat} {G : Ctx (GVal Val) Val}
    (hG : GoodG ρ b G) {ts : List Ty} (xs : Tup Val ts) :
    GoodG (fupdTup ρ b xs) (b + ts.length) (Tup.zip (freshGVals ts xs b) xs ++ G) :=
  (GoodG.freshGVals_only ρ xs b).append (hG.upd_all xs)

theorem GoodG.freshOne {ρ : (t : Ty) → Nat → Val t} {b : Nat} {G : Ctx (GVal Val) Val}
    (hG : GoodG ρ b G) {t : Ty} (v : Val t) :
    GoodG (fupd ρ b v) (b + 1) (⟨t, (v, b), v⟩ :: G) :=
  (hG.upd_all (ts := [t]) (v, ())).cons rfl (Nat.lt_succ_self b)
    (by simp [fupdTup, fupd_eq])

theorem GoodG.append_tup_gval {ρ : (t : Ty) → Nat → Val t} {b : Nat} {G : Ctx (GVal Val) Val}
    (hG : GoodG ρ b G) :
    {rs : List Ty} → {gs : Tup (GVal Val) rs} →
    TupGValGood ρ b gs → GoodG ρ b (Tup.zip gs (gvalVals gs) ++ G)
  | [], (), _ => hG
  | _ :: _, ((_, _), _), ⟨hlt, heq, hgs⟩ =>
    (GoodG.append_tup_gval hG hgs).cons rfl hlt heq

theorem TupGValGood.freshGVals (ρ : (t : Ty) → Nat → Val t) :
    {ts : List Ty} → (xs : Tup Val ts) → (b : Nat) →
    TupGValGood (fupdTup ρ b xs) (b + ts.length) (freshGVals ts xs b)
  | [], (), _ => trivial
  | _ :: ts, (x, xs), b => by
    unfold LeanQbe.T.freshGVals
    dsimp only [tupFreshWith, TupGValGood, fupdTup]; simp only [List.length_cons]
    refine ⟨by omega, ?_, ?_⟩
    · rw [fupdTup_lt (fupd ρ b x) xs (by omega), fupd_eq]
    · have ih := TupGValGood.freshGVals (fupd ρ b x) xs (b + 1)
      rw [show b + 1 + ts.length = b + (ts.length + 1) by omega] at ih
      exact ih

theorem gvalVals_freshGVals :
    {ts : List Ty} → (xs : Tup Val ts) → (b : Nat) → gvalVals (freshGVals ts xs b) = xs
  | [], (), _ => rfl
  | _ :: _, (_, _), b => Prod.ext rfl (gvalVals_freshGVals _ (b + 1))

theorem ArgRel.gout_val {ρ : (t : Ty) → Nat → Val t} {b : Nat} {G : Ctx (GVal Val) Val}
    (hG : GoodG ρ b G) {t : Ty} {a₁ : Arg (GVal Val) t} {a₂ : Arg Val t} :
    ArgRel G t a₁ a₂ → a₁.gout.val = a₂.val
  | .var h => (hG _ h).1
  | .imm _ => rfl

theorem ArgRel.gkey_lt {ρ : FEnv} {b : Nat} {G : Ctx (GVal Val) Val}
    (hG : GoodG ρ b G) {t : Ty} {a₁ : Arg (GVal Val) t} {a₂ : Arg Val t} :
    ArgRel G t a₁ a₂ → FKey.FLt b a₁.gkey
  | .var h => (hG _ h).2.1
  | .imm _ => trivial

theorem ArgRel.gkey_ev {ρ : FEnv} {b : Nat} {G : Ctx (GVal Val) Val}
    (hG : GoodG ρ b G) {t : Ty} {a₁ : Arg (GVal Val) t} {a₂ : Arg Val t} :
    ArgRel G t a₁ a₂ → FKey.fev ρ a₁.gkey = a₂.val
  | .var h => (hG _ h).2.2
  | .imm _ => rfl

theorem TRel.gout_vals {ρ : (t : Ty) → Nat → Val t} {b : Nat} {G : Ctx (GVal Val) Val}
    (hG : GoodG ρ b G) {ts : List Ty} {as₁ : Tup (Arg (GVal Val)) ts} {as₂ : Tup (Arg Val) ts}
    (h : TRel (ArgRel G) as₁ as₂) : vals (tupGOut as₁) = vals as₂ :=
  TRel.tupMapArg_vals (fun _ => Arg.gout) (fun ha => ha.gout_val hG) h

theorem TRel.gkey_lt {ρ : (t : Ty) → Nat → Val t} {b : Nat} {G : Ctx (GVal Val) Val}
    (hG : GoodG ρ b G) :
    {ts : List Ty} → {as₁ : Tup (Arg (GVal Val)) ts} → {as₂ : Tup (Arg Val) ts} →
    TRel (ArgRel G) as₁ as₂ → TupKeyLt b (tupGKey as₁)
  | [], (), (), .nil => trivial
  | _ :: _, (_, _), (_, _), .cons h hs => ⟨h.gkey_lt hG, TRel.gkey_lt hG hs⟩

theorem TRel.gkey_vals {ρ : (t : Ty) → Nat → Val t} {b : Nat} {G : Ctx (GVal Val) Val}
    (hG : GoodG ρ b G) :
    {ts : List Ty} → {as₁ : Tup (Arg (GVal Val)) ts} → {as₂ : Tup (Arg Val) ts} →
    TRel (ArgRel G) as₁ as₂ → tupGev ρ (tupGKey as₁) = vals as₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h hs => Prod.ext (h.gkey_ev hG) (TRel.gkey_vals hG hs)

@[expose] def GoodEntry (ρ : (t : Ty) → Nat → Val t) (b : Nat) (e : GvnEntry Val) : Prop :=
  TupKeyLt b e.1.2.2.2 ∧
  TupGValGood ρ b e.2 ∧
  ∀ P : Tup Val e.1.2.1 → Prop, e.1.2.2.1.wp (tupGev ρ e.1.2.2.2) P → P (gvalVals e.2)

@[expose] def GoodT (ρ : (t : Ty) → Nat → Val t) (b : Nat) (tbl : GvnTbl Val) : Prop :=
  ∀ h e, e ∈ Trie.getD tbl h [] → GoodEntry ρ b e

theorem GoodT.empty (ρ : (t : Ty) → Nat → Val t) (b : Nat) : GoodT ρ b .empty :=
  fun _ _ he => nomatch he

theorem GoodT.upd_all {ρ : (t : Ty) → Nat → Val t} {b : Nat} {tbl : GvnTbl Val}
    (hT : GoodT ρ b tbl) {ts : List Ty} (xs : Tup Val ts) :
    GoodT (fupdTup ρ b xs) (b + ts.length) tbl := by
  intro h ⟨⟨sig, rs, code, kArgs⟩, cached⟩ hmem
  obtain ⟨hlt, hgs, hwp⟩ := hT h _ hmem
  refine ⟨hlt.mono (Nat.le_add_right _ _), hgs.upd xs, fun P hP => ?_⟩
  dsimp only at hP ⊢
  rw [tupGev_fupdTup ρ xs hlt] at hP
  exact hwp P hP

theorem GoodT.insert {ρ : (t : Ty) → Nat → Val t} {b : Nat} {tbl : GvnTbl Val}
    {sig rs : List Ty} {code : OpCode sig rs} {args : Tup (Arg K) sig} {v : Tup (GVal Val) rs}
    (hT : GoodT ρ b tbl) (he : GoodEntry ρ b ⟨⟨sig, rs, code, args⟩, v⟩) :
    GoodT ρ b (tbl.insert sig rs code args v) := by
  intro h e hmem
  unfold GvnTbl.insert at hmem
  simp only [Trie.getD, Trie.find?_insert] at hmem
  split at hmem
  · cases hmem with
    | head => exact he
    | tail _ hmem' => exact hT _ _ hmem'
  · exact hT h e hmem

/-! ## `gvn_wp` via `Wf.induct` -/

theorem gvnB_get {V₁ : Ty → Type} {L₁ : List Ty → Type} {rs : List Ty} (b : Nat) (tbl : GvnTbl V₁) :
    {sig : List (List Ty)} → {ts : List Ty} → (bs : Blocks (GVal V₁) L₁ rs sig) →
    (i : Member ts sig) → (xs : Tup V₁ ts) →
    (gvnB b tbl bs).get i xs = gvn (b + ts.length) tbl (bs.get i (freshGVals ts xs b))
  | _, _, .cons _ _, .here, _ => rfl
  | _, _, .cons _ bs, .there i, xs => gvnB_get b tbl bs i xs

/-- Weakest-precondition preservation for `gvn`, proved via `Wf.induct`. -/
private theorem gvn_let {V : Ty → Type} {L : List Ty → Type} {sig ts rs : List Ty}
    (next : Nat) (tbl : GvnTbl V) (code : OpCode sig ts) (args : Tup (Arg (GVal V)) sig)
    (k : Tup (GVal V) ts → Expr (GVal V) L rs) :
    gvn next tbl (.let_ ⟨code, args⟩ k) =
      if code.isEffectful then
        .let_ ⟨code, tupGOut args⟩ fun xs =>
          let gs := freshGVals ts xs next
          gvn (next + ts.length) tbl (k gs)
      else
        match tbl.find sig ts code (tupGKey args) with
        | some cached => gvn next tbl (k cached)
        | none =>
          .let_ ⟨code, tupGOut args⟩ fun xs =>
            let gs := freshGVals ts xs next
            gvn (next + ts.length) (tbl.insert sig ts code (tupGKey args) gs) (k gs) := by
  delta gvn; dsimp only [Expr.brecOn, Expr.rec, gvn._f]
  cases code.isEffectful
  · cases tbl.find sig ts code (tupGKey args) <;> rfl
  · rfl

private theorem gvn_wp_aux {Γ : Env} {rs : List Ty}
    {G : Ctx (GVal Val) Val} {D : Ctx Cont Cont}
    {e₁ : Expr (GVal Val) Cont rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {Q : Post rs} {X : XPost},
    (∀ p ∈ D, p.2.1 = p.2.2) →
    ∀ b ρ tbl, GoodG ρ b G → GoodT ρ b tbl → ∀ m, wp Γ Q X e₂ m → wp Γ Q X (gvn b tbl e₁) m := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop _ ih =>
    intro Q X hD b ρ tbl hG hT m hw
    dsimp only [wp] at hw
    cases hop with
    | @mk sig _ code args₁ args₂ hargs =>
      dsimp only [Op.wp] at hw
      rw [gvn_let]
      cases heff : code.isEffectful with
      | true =>
        simp only [↓reduceIte, wp, Op.wp]
        rw [hargs.gout_vals hG]
        refine OpCode.wp_mono code _ (fun xs hkx => ?_) hw
        exact ih (freshGVals ts xs b) xs hD (b + ts.length) (fupdTup ρ b xs) tbl
          (hG.freshGVals xs) (hT.upd_all xs) m hkx
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hfind : tbl.find sig ts code (tupGKey args₁) with
        | some cached =>
          dsimp only
          have hmem := GvnTbl.find_mem tbl hfind
          obtain ⟨_, hgs, hwp⟩ := hT (gvnHash code (tupGKey args₁)) _ hmem
          dsimp only at hgs hwp
          rw [← hargs.gkey_vals hG] at hw
          exact ih cached (gvalVals cached) hD b ρ tbl (hG.append_tup_gval hgs) hT m
            (hwp (fun ys => wp Γ Q X (k₂ ys) m) hw)
        | none =>
          dsimp only [wp, Op.wp]
          have hw' := OpCode.wp_self code (vals args₂) hw
          rw [← hargs.gout_vals hG] at hw'
          refine OpCode.wp_mono code _ (fun xs ⟨hk2, hself⟩ => ?_) hw'
          have hlt := hargs.gkey_lt hG
          have hkev := hargs.gkey_vals hG
          refine ih (freshGVals ts xs b) xs hD (b + ts.length) (fupdTup ρ b xs) _
            (hG.freshGVals xs) ?_ m hk2
          refine (hT.upd_all xs).insert ?_
          refine ⟨hlt.mono (Nat.le_add_right _ _), TupGValGood.freshGVals ρ xs b, fun P hP => ?_⟩
          dsimp only at hP ⊢
          rw [tupGev_fupdTup ρ xs hlt, hkev, ← hargs.gout_vals hG] at hP
          rw [gvalVals_freshGVals]
          exact hself P hP
  | roAddr _ _ _ | fnAddr _ _ _ | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ hw
    exact False.elim hw
  | load t ha _ ih =>
    intro Q X hD b ρ tbl hG hT m hw
    dsimp only [wp, gvn] at hw ⊢
    rcases hw with ⟨v, hv, hk⟩
    exact ⟨v, ha.gout_val hG ▸ hv,
      ih (v, b) v hD (b + 1) (fupd ρ b v) tbl (hG.freshOne v)
        (by simpa [fupdTup] using hT.upd_all (ts := [t]) (v, ())) m hk⟩
  | store hv ha _ ih =>
    intro Q X hD b ρ tbl hG hT m hw
    dsimp only [wp, gvn] at hw ⊢
    rw [ha.gout_val hG, hv.gout_val hG]
    exact ⟨hw.1, ih hD b ρ tbl hG hT _ hw.2⟩
  | call f hargs _ ih =>
    intro Q X hD b ρ tbl hG hT m hw
    dsimp only [wp, gvn] at hw ⊢
    rcases hw with ⟨P, E, hΓ, hP, hE⟩
    rw [hargs.gout_vals hG]
    exact ⟨P, E, hΓ, fun r m' hp =>
      ih (freshGVals _ r b) r hD (b + _) (fupdTup ρ b r) tbl (hG.freshGVals r)
        (hT.upd_all r) m' (hP r m' hp), hE⟩
  | callTable ctbl hidx hargs _ ih =>
    intro Q X hD b ρ tbl hG hT m hw
    dsimp only [wp, gvn] at hw ⊢
    rcases hw with ⟨f, hf, P, E, hΓ, hP, hE⟩
    rw [hidx.gout_val hG, hargs.gout_vals hG]
    exact ⟨f, hf, P, E, hΓ, fun r m' hp =>
      ih (freshGVals _ r b) r hD (b + _) (fupdTup ρ b r) tbl (hG.freshGVals r)
        (hT.upd_all r) m' (hP r m' hp), hE⟩
  | @stackalloc _ _ size align ts _ _ _ k₂ _ _ ihb ihk =>
    intro Q X hD b ρ tbl hG hT m ⟨hok, hw⟩
    dsimp only [gvn, wp]
    refine ⟨hok, fun p bs hal hlen m_all hm done hdone => ?_⟩
    have hdone₂ : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k₂ res) m') →
        done res m_out :=
      fun res m_out ⟨m', hm', hkr⟩ =>
        hdone res m_out ⟨m', hm',
          ihk (freshGVals ts res b) res hD (b + ts.length) (fupdTup ρ b res) tbl
            (hG.freshGVals res) (hT.upd_all res) m' hkr⟩
    have hD_done : ∀ q ∈ ([⟨ts, done, done⟩] : Ctx Cont Cont), q.2.1 = q.2.2 := by
      intro q hq; rcases List.mem_singleton.1 hq with rfl; rfl
    exact ihb (p, b) p done done hD_done (b + 1) (fupd ρ b (t := i64) p) tbl
      (hG.freshOne (t := i64) p)
      (by simpa [fupdTup] using hT.upd_all (ts := [i64]) (p, ())) m_all
      (hw p bs hal hlen m_all hm done hdone₂)
  | jnz hc _ _ iht ihe =>
    intro Q X hD b ρ tbl hG hT m hw
    dsimp only [wp, gvn] at hw ⊢
    rw [hc.gout_val hG]
    exact ⟨fun h => iht hD b ρ tbl hG hT m (hw.1 h), fun h => ihe hD b ρ tbl hG hT m (hw.2 h)⟩
  | jump hj hargs =>
    intro Q X hD b ρ tbl hG _ m hw
    have hj' := hD _ hj; dsimp only at hj'
    dsimp only [wp, gvn] at hw ⊢
    rw [hj', hargs.gout_vals hG]
    exact hw
  | ret hvs =>
    intro Q X _ b ρ tbl hG _ m hw
    dsimp only [wp, gvn] at hw ⊢
    rw [hvs.gout_vals hG]
    exact hw
  | exit f hargs =>
    intro Q X _ b ρ tbl hG _ m hw
    dsimp only [wp, gvn] at hw ⊢
    rw [hargs.gout_vals hG]
    exact hw
  | hlt =>
    intro _ _ _ _ _ _ _ _ _ hw
    exact hw
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro Q X hD b ρ tbl hG hT m hw
    dsimp only [wp, gvn] at hw ⊢
    intro Js hclosed
    refine ihk Js Js (tup_zip_self_eq hD Js) b ρ tbl hG hT m (hw Js ?_)
    rw [closed_iff] at hclosed ⊢
    intro ts i xs m' hb
    have hgvn := ihb Js Js i (freshGVals ts xs b) xs (tup_zip_self_eq hD Js)
      (b + ts.length) (fupdTup ρ b xs) tbl (hG.freshGVals xs) (hT.upd_all xs) m' hb
    rw [← gvnB_get b tbl (b₁ Js) i xs] at hgvn
    exact hclosed i xs m' hgvn

theorem gvn_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (GVal Val) Val} {D : Ctx Cont Cont}
    {e₁ : Expr (GVal Val) Cont rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) :
    (∀ p ∈ D, p.2.1 = p.2.2) →
    ∀ b ρ tbl, GoodG ρ b G → GoodT ρ b tbl → ∀ m, wp Γ Q X e₂ m → wp Γ Q X (gvn b tbl e₁) m :=
  gvn_wp_aux hwf

/-! ## Relational well-formedness for `gvn` (`RelG`, `RelT`, `gvn_wf`) -/

section
variable {V₁ V₂ : Ty → Type}

@[expose] def RelGVal (G' : Ctx V₁ V₂) (t : Ty) (g₁ : GVal V₁ t) (g₂ : GVal V₂ t) : Prop :=
  ⟨t, g₁.1, g₂.1⟩ ∈ G' ∧ g₁.2 = g₂.2

theorem RelGVal.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂)
    {t : Ty} {g₁ : GVal V₁ t} {g₂ : GVal V₂ t} (h : RelGVal G₁ t g₁ g₂) : RelGVal G₂ t g₁ g₂ :=
  ⟨hsub _ h.1, h.2⟩

@[expose] def RelG (G' : Ctx V₁ V₂) (G : Ctx (GVal V₁) (GVal V₂)) : Prop :=
  ∀ p ∈ G, RelGVal G' p.1 p.2.1 p.2.2

theorem RelG.cons {G' : Ctx V₁ V₂} {G : Ctx (GVal V₁) (GVal V₂)} (hG : RelG G' G)
    {t : Ty} {g₁ : GVal V₁ t} {g₂ : GVal V₂ t} (hg : RelGVal G' t g₁ g₂) :
    RelG G' (⟨t, g₁, g₂⟩ :: G)
  | _, .head _ => hg
  | _, .tail _ hp => hG _ hp

theorem RelG.append {G' : Ctx V₁ V₂} {G H : Ctx (GVal V₁) (GVal V₂)}
    (h1 : RelG G' G) (h2 : RelG G' H) : RelG G' (H ++ G) := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h2 p hp
  · exact h1 p hp

theorem RelG.weaken {G' G'' : Ctx V₁ V₂} {G : Ctx (GVal V₁) (GVal V₂)}
    (hG : RelG G' G) (hsub : ∀ p ∈ G', p ∈ G'') : RelG G'' G :=
  fun p hp => (hG p hp).weaken hsub

theorem RelG.append_tup {G' : Ctx V₁ V₂} {G : Ctx (GVal V₁) (GVal V₂)} (hG : RelG G' G) :
    {ts : List Ty} → {r₁ : Tup (GVal V₁) ts} → {r₂ : Tup (GVal V₂) ts} →
    TRel (RelGVal G') r₁ r₂ → RelG G' (Tup.zip r₁ r₂ ++ G)
  | [], (), (), .nil => hG
  | _ :: _, (_, _), (_, _), .cons h hs => (RelG.append_tup hG hs).cons h

private theorem RelG.freshGVals_only {ts : List Ty} (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) (b : Nat) :
    RelG (Tup.zip xs₁ xs₂) (Tup.zip (freshGVals ts xs₁ b) (freshGVals ts xs₂ b)) :=
  mem_tup_zip_tupFreshWith (fun x n => (x, n)) (fun x n => (x, n))
    (P := RelGVal) (fun hsub _ _ _ h => h.weaken hsub)
    (fun _ _ _ => ⟨List.mem_cons_self, rfl⟩)
    xs₁ xs₂ b

theorem RelG.freshGVals {G' : Ctx V₁ V₂} {G : Ctx (GVal V₁) (GVal V₂)} (hG : RelG G' G)
    {ts : List Ty} (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) (b : Nat) :
    RelG (Tup.zip xs₁ xs₂ ++ G')
      (Tup.zip (freshGVals ts xs₁ b) (freshGVals ts xs₂ b) ++ G) :=
  (hG.weaken fun _ hq => List.mem_append_right _ hq).append
    ((RelG.freshGVals_only xs₁ xs₂ b).weaken fun _ hq => List.mem_append_left G' hq)

theorem TRel.weaken_gval {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂) :
    {ts : List Ty} → {r₁ : Tup (GVal V₁) ts} → {r₂ : Tup (GVal V₂) ts} →
    TRel (RelGVal G₁) r₁ r₂ → TRel (RelGVal G₂) r₁ r₂
  | [], (), (), .nil => .nil
  | _ :: _, (_, _), (_, _), .cons h hs => .cons (h.weaken hsub) (TRel.weaken_gval hsub hs)

theorem RelG.freshOne {G' : Ctx V₁ V₂} {G : Ctx (GVal V₁) (GVal V₂)} (hG : RelG G' G)
    {t : Ty} (v₁ : V₁ t) (v₂ : V₂ t) (b : Nat) :
    RelG (⟨t, v₁, v₂⟩ :: G') (⟨t, (v₁, b), (v₂, b)⟩ :: G) :=
  (hG.weaken fun _ hq => List.mem_cons_of_mem _ hq).cons ⟨List.mem_cons_self, rfl⟩

theorem TRel.freshGVals_rel {G' : Ctx V₁ V₂} {ts : List Ty}
    (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) (b : Nat) :
    TRel (RelGVal (Tup.zip xs₁ xs₂ ++ G')) (freshGVals ts xs₁ b) (freshGVals ts xs₂ b) :=
  TRel_tupFreshWith (fun x n => (x, n)) (fun x n => (x, n))
    (P := RelGVal) (fun hsub _ _ _ h => h.weaken hsub)
    (fun _ _ _ => ⟨List.mem_cons_self, rfl⟩)
    xs₁ xs₂ b

theorem ArgRel.gout {G' : Ctx V₁ V₂} {G : Ctx (GVal V₁) (GVal V₂)} (hG : RelG G' G)
    {t : Ty} {a₁ : Arg (GVal V₁) t} {a₂ : Arg (GVal V₂) t} :
    ArgRel G t a₁ a₂ → ArgRel G' t a₁.gout a₂.gout
  | .var h => .var (hG _ h).1
  | .imm c => .imm c

theorem ArgRel.gkey_eq {G' : Ctx V₁ V₂} {G : Ctx (GVal V₁) (GVal V₂)} (hG : RelG G' G)
    {t : Ty} {a₁ : Arg (GVal V₁) t} {a₂ : Arg (GVal V₂) t} :
    ArgRel G t a₁ a₂ → a₁.gkey = a₂.gkey
  | .var h => congrArg Arg.var (hG _ h).2
  | .imm _ => rfl

theorem TRel.gout {G' : Ctx V₁ V₂} {G : Ctx (GVal V₁) (GVal V₂)} (hG : RelG G' G)
    {ts : List Ty} {as₁ : Tup (Arg (GVal V₁)) ts} {as₂ : Tup (Arg (GVal V₂)) ts}
    (h : TRel (ArgRel G) as₁ as₂) : TRel (ArgRel G') (tupGOut as₁) (tupGOut as₂) :=
  TRel.tupMapArg_rel (fun _ => Arg.gout) (fun _ => Arg.gout) (fun ha => ha.gout hG) h

theorem TRel.gkey_eq {G' : Ctx V₁ V₂} {G : Ctx (GVal V₁) (GVal V₂)} (hG : RelG G' G) :
    {ts : List Ty} → {as₁ : Tup (Arg (GVal V₁)) ts} → {as₂ : Tup (Arg (GVal V₂)) ts} →
    TRel (ArgRel G) as₁ as₂ → tupGKey as₁ = tupGKey as₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h hs =>
    Prod.ext (h.gkey_eq hG) (TRel.gkey_eq hG hs)

inductive RelBucket (G' : Ctx V₁ V₂) : GvnBucket V₁ → GvnBucket V₂ → Prop
  | nil : RelBucket G' [] []
  | cons (k : GvnKey) {v₁ : Tup (GVal V₁) k.2.1} {v₂ : Tup (GVal V₂) k.2.1}
      {r₁ : GvnBucket V₁} {r₂ : GvnBucket V₂} :
      TRel (RelGVal G') v₁ v₂ → RelBucket G' r₁ r₂ → RelBucket G' (⟨k, v₁⟩ :: r₁) (⟨k, v₂⟩ :: r₂)

theorem RelBucket.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂) :
    {b₁ : GvnBucket V₁} → {b₂ : GvnBucket V₂} → RelBucket G₁ b₁ b₂ → RelBucket G₂ b₁ b₂
  | _, _, .nil => .nil
  | _, _, .cons k hv hr => .cons k (hv.weaken_gval hsub) (hr.weaken hsub)

@[expose] def RelT (G' : Ctx V₁ V₂) (t₁ : GvnTbl V₁) (t₂ : GvnTbl V₂) : Prop :=
  ∀ h, RelBucket G' (Trie.getD t₁ h []) (Trie.getD t₂ h [])

theorem RelT.empty {G' : Ctx V₁ V₂} : RelT G' .empty .empty := fun _ => .nil

theorem RelT.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂)
    {t₁ : GvnTbl V₁} {t₂ : GvnTbl V₂} (hT : RelT G₁ t₁ t₂) : RelT G₂ t₁ t₂ :=
  fun h => (hT h).weaken hsub

theorem RelT.insert {G' : Ctx V₁ V₂} {t₁ : GvnTbl V₁} {t₂ : GvnTbl V₂}
    {sig rs : List Ty} {code : OpCode sig rs} {args : Tup (Arg K) sig}
    {v₁ : Tup (GVal V₁) rs} {v₂ : Tup (GVal V₂) rs}
    (hT : RelT G' t₁ t₂) (hv : TRel (RelGVal G') v₁ v₂) :
    RelT G' (t₁.insert sig rs code args v₁) (t₂.insert sig rs code args v₂) := by
  intro h
  unfold GvnTbl.insert
  simp only [Trie.getD, Trie.find?_insert]
  split
  · exact .cons ⟨sig, rs, code, args⟩ hv (hT _)
  · exact hT h

inductive GvnFindRel (G' : Ctx V₁ V₂) (rs : List Ty) :
    Option (Tup (GVal V₁) rs) → Option (Tup (GVal V₂) rs) → Prop
  | none : GvnFindRel G' rs none none
  | some {r₁ : Tup (GVal V₁) rs} {r₂ : Tup (GVal V₂) rs} :
      TRel (RelGVal G') r₁ r₂ → GvnFindRel G' rs (some r₁) (some r₂)

theorem RelBucket.find_rel {G' : Ctx V₁ V₂} :
    {b₁ : GvnBucket V₁} → {b₂ : GvnBucket V₂} → RelBucket G' b₁ b₂ →
    (sig rs : List Ty) → (code : OpCode sig rs) → (args : Tup (Arg K) sig) →
    GvnFindRel G' rs (GvnBucket.find b₁ sig rs code args) (GvnBucket.find b₂ sig rs code args)
  | _, _, .nil, _, _, _, _ => .none
  | _, _, .cons k hv hr, sig, rs, code, args => by
    dsimp only [GvnBucket.find]
    cases hk : gvnKeyDecEq k ⟨sig, rs, code, args⟩ with
    | isTrue heq =>
      dsimp only
      subst heq
      exact .some hv
    | isFalse _ =>
      dsimp only
      exact hr.find_rel sig rs code args

theorem RelT.find_rel {G' : Ctx V₁ V₂} {t₁ : GvnTbl V₁} {t₂ : GvnTbl V₂} (hT : RelT G' t₁ t₂)
    (sig rs : List Ty) (code : OpCode sig rs) (args : Tup (Arg K) sig) :
    GvnFindRel G' rs (t₁.find sig rs code args) (t₂.find sig rs code args) := by
  unfold GvnTbl.find
  exact RelBucket.find_rel (hT (gvnHash code args)) sig rs code args

end

/-- Well-formedness preservation for `gvn`, proved via `Wf.induct`. -/
theorem gvn_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (GVal V₁) (GVal V₂)} {D : Ctx L₁ L₂}
    {e₁ : Expr (GVal V₁) L₁ rs} {e₂ : Expr (GVal V₂) L₂ rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {G' : Ctx V₁ V₂}, RelG G' G → ∀ b tbl₁ tbl₂, RelT G' tbl₁ tbl₂ →
      Wf G' D (gvn b tbl₁ e₁) (gvn b tbl₂ e₂) := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop _ ih =>
    intro G' hG b tbl₁ tbl₂ hT
    cases hop with
    | @mk sig _ code args₁ args₂ hargs =>
      have hkey : tupGKey args₁ = tupGKey args₂ := TRel.gkey_eq hG hargs
      have hfind := hT.find_rel sig ts code (tupGKey args₂)
      rw [gvn_let, gvn_let, hkey]
      cases code.isEffectful with
      | true =>
        simp only [↓reduceIte]
        refine .let_ (.mk code (TRel.gout hG hargs)) fun xs₁ xs₂ => ?_
        have hsub : ∀ p ∈ G', p ∈ (Tup.zip xs₁ xs₂ ++ G') := fun _ hq => List.mem_append_right _ hq
        exact ih _ _ (hG.freshGVals xs₁ xs₂ b) (b + ts.length) tbl₁ tbl₂ (hT.weaken hsub)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        generalize hfl1 : tbl₁.find sig ts code (tupGKey args₂) = r₁ at hfind
        generalize hfl2 : tbl₂.find sig ts code (tupGKey args₂) = r₂ at hfind
        cases hfind with
        | some hr => exact ih _ _ (hG.append_tup hr) b tbl₁ tbl₂ hT
        | none =>
          refine .let_ (.mk code (TRel.gout hG hargs)) fun xs₁ xs₂ => ?_
          have hsub : ∀ p ∈ G', p ∈ (Tup.zip xs₁ xs₂ ++ G') :=
            fun _ hq => List.mem_append_right _ hq
          refine ih _ _ (hG.freshGVals xs₁ xs₂ b) (b + ts.length) _ _ ?_
          exact (hT.weaken hsub).insert (TRel.freshGVals_rel xs₁ xs₂ b)
  | roAddr sym _ ih =>
    intro G' hG b tbl₁ tbl₂ hT
    refine .roAddr sym fun v₁ v₂ => ?_
    exact ih _ _ (hG.freshOne v₁ v₂ b) (b + 1) tbl₁ tbl₂
      (hT.weaken fun _ hq => List.mem_cons_of_mem _ hq)
  | fnAddr sym _ ih =>
    intro G' hG b tbl₁ tbl₂ hT
    refine .fnAddr sym fun v₁ v₂ => ?_
    exact ih _ _ (hG.freshOne v₁ v₂ b) (b + 1) tbl₁ tbl₂
      (hT.weaken fun _ hq => List.mem_cons_of_mem _ hq)
  | load t ha _ ih =>
    intro G' hG b tbl₁ tbl₂ hT
    refine .load t (ha.gout hG) fun v₁ v₂ => ?_
    exact ih _ _ (hG.freshOne v₁ v₂ b) (b + 1) tbl₁ tbl₂
      (hT.weaken fun _ hq => List.mem_cons_of_mem _ hq)
  | store hv ha _ ih =>
    intro G' hG b tbl₁ tbl₂ hT
    exact .store (hv.gout hG) (ha.gout hG) (ih hG b tbl₁ tbl₂ hT)
  | call f hargs _ ih =>
    intro G' hG b tbl₁ tbl₂ hT
    refine .call f (TRel.gout hG hargs) fun xs₁ xs₂ => ?_
    exact ih _ _ (hG.freshGVals xs₁ xs₂ b) (b + _) tbl₁ tbl₂
      (hT.weaken fun _ hq => List.mem_append_right _ hq)
  | callTable ctbl hidx hargs _ ih =>
    intro G' hG b tbl₁ tbl₂ hT
    refine .callTable ctbl (hidx.gout hG) (TRel.gout hG hargs) fun xs₁ xs₂ => ?_
    exact ih _ _ (hG.freshGVals xs₁ xs₂ b) (b + _) tbl₁ tbl₂
      (hT.weaken fun _ hq => List.mem_append_right _ hq)
  | callInd hfn hargs _ ih =>
    intro G' hG b tbl₁ tbl₂ hT
    refine .callInd (hfn.gout hG) (TRel.gout hG hargs) fun xs₁ xs₂ => ?_
    exact ih _ _ (hG.freshGVals xs₁ xs₂ b) (b + _) tbl₁ tbl₂
      (hT.weaken fun _ hq => List.mem_append_right _ hq)
  | stackalloc size align _ _ ihb ihk =>
    intro G' hG b tbl₁ tbl₂ hT
    exact .stackalloc size align
      (fun p₁ p₂ d₁ d₂ => ihb _ _ d₁ d₂ (hG.freshOne p₁ p₂ b) (b + 1) tbl₁ tbl₂
        (hT.weaken fun _ hq => List.mem_cons_of_mem _ hq))
      (fun xs₁ xs₂ => ihk _ _ (hG.freshGVals xs₁ xs₂ b) (b + _) tbl₁ tbl₂
        (hT.weaken fun _ hq => List.mem_append_right _ hq))
  | jnz hc _ _ iht ihe =>
    intro G' hG b tbl₁ tbl₂ hT
    exact .jnz (hc.gout hG) (iht hG b tbl₁ tbl₂ hT) (ihe hG b tbl₁ tbl₂ hT)
  | jump hj hargs =>
    intro G' hG _ _ _ _
    exact .jump hj (TRel.gout hG hargs)
  | ret hvs =>
    intro G' hG _ _ _ _
    exact .ret (TRel.gout hG hvs)
  | exit f hargs =>
    intro G' hG _ _ _ _
    exact .exit f (TRel.gout hG hargs)
  | hlt =>
    intro _ _ _ _ _ _
    exact .hlt
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro G' hG b tbl₁ tbl₂ hT
    refine .group (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => ?_)
      (fun Js₁ Js₂ => ihk Js₁ Js₂ hG b tbl₁ tbl₂ hT)
    rw [gvnB_get, gvnB_get]
    exact ihb Js₁ Js₂ i _ _ (hG.freshGVals xs₁ xs₂ b) (b + _) tbl₁ tbl₂
      (hT.weaken fun _ hq => List.mem_append_right _ hq)

/-! ## Closed functions -/

theorem Func.gvn_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) : (Func.gvn f).Wf := by
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  have hwf := hf (GVal V₁) (GVal V₂) L₁ L₂ (freshGVals as xs₁ 0) (freshGVals as xs₂ 0)
  have hrel : RelG (Tup.zip xs₁ xs₂)
      (Tup.zip (freshGVals as xs₁ 0) (freshGVals as xs₂ 0)) := by
    simpa using RelG.freshGVals (G := []) (G' := []) (fun _ hp => nomatch hp) xs₁ xs₂ 0
  exact LeanQbe.T.gvn_wf hwf hrel as.length .empty .empty RelT.empty

/-- GVN/CSE refines function contracts: any source contract holds on `Func.gvn f`. -/
theorem Func.gvn_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.gvn f) xs m Q X := by
  have hwf := hf (GVal Val) Val Cont Cont (freshGVals as xs 0) xs
  have hgood : GoodG (fupdTup (fun _ _ => default) 0 xs) as.length
      (Tup.zip (freshGVals as xs 0) xs) := by
    simpa using GoodG.freshGVals (ρ := fun _ _ => default) (b := 0) (G := [])
      (fun _ hp => nomatch hp) xs
  exact LeanQbe.T.gvn_wp hwf (fun _ hp => nomatch hp) as.length _ .empty hgood
    (GoodT.empty _ _) m h

end LeanQbe.T
