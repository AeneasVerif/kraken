module

public import LeanQbe.T.LegalOpWpLemmas2
public import LeanQbe.T.LegalMemLemmas1

/-!
# Legalization `legalExpr_wp`, `Func.legal_wp`, and `Func.legal_spec` (Part 4b)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

section LegalWp

/-! ### Source support reification, `legalExpr_wp`, `Func.legal_wp`, `Func.legal_spec` -/

private inductive ExprSupports (target : LegalTarget) (allowTables : Bool) :
    {rs : List Ty} → Expr Val Cont rs → Prop
  | let_ {rs ts : List Ty} (op : Op Val ts) (k : Tup Val ts → Expr Val Cont rs) :
    target.supportsOpCode op.code = true →
    (∀ xs, ExprSupports target allowTables (k xs)) →
    ExprSupports target allowTables (.let_ op k)
  | roAddr {rs : List Ty} (sym : Sym) (k : Val i64 → Expr Val Cont rs) :
    (∀ p, ExprSupports target allowTables (k p)) →
    ExprSupports target allowTables (.roAddr sym k)
  | load {rs : List Ty} (t : Ty) (a : Arg Val i64) (k : Val t → Expr Val Cont rs) :
    target.supportsTy t = true → t.bytes ≤ 2 ^ 64 →
    (∀ v, ExprSupports target allowTables (k v)) →
    ExprSupports target allowTables (.load t a k)
  | store {rs : List Ty} {t : Ty} (v : Arg Val t) (a : Arg Val i64) (k : Expr Val Cont rs) :
    target.supportsTy t = true → t.bytes ≤ 2 ^ 64 →
    ExprSupports target allowTables k →
    ExprSupports target allowTables (.store v a k)
  | call {rs as bs : List Ty} {hint : InlineHint} (f : Sym) (args : Tup (Arg Val) as)
      (k : Tup Val bs → Expr Val Cont rs) :
    as.all target.supportsTy = true → bs.all target.supportsTy = true →
    (∀ xs, ExprSupports target allowTables (k xs)) →
    ExprSupports target allowTables (.call f (hint := hint) args k)
  | callTable {rs as bs : List Ty} (tbl : CallTable) (idx : Arg Val i32)
      (args : Tup (Arg Val) as) (k : Tup Val bs → Expr Val Cont rs) :
    allowTables = true → 32 ∈ target.bitWidths →
    as.all target.supportsTy = true → bs.all target.supportsTy = true →
    (∀ xs, ExprSupports target allowTables (k xs)) →
    ExprSupports target allowTables (.callTable tbl idx args k)
  | stackalloc {rs ts : List Ty} (size align : Nat)
      (body : Val i64 → Cont ts → Expr Val Cont rs) (k : Tup Val ts → Expr Val Cont rs) :
    ts.all target.supportsTy = true →
    (∀ p d, ExprSupports target allowTables (body p d)) →
    (∀ xs, ExprSupports target allowTables (k xs)) →
    ExprSupports target allowTables (.stackalloc size align body k)
  | jnz {rs : List Ty} (c : Arg Val .bool) (t e : Expr Val Cont rs) :
    ExprSupports target allowTables t → ExprSupports target allowTables e →
    ExprSupports target allowTables (.jnz c t e)
  | jump {rs ts : List Ty} (j : Cont ts) (args : Tup (Arg Val) ts) :
    ts.all target.supportsTy = true →
    ExprSupports target allowTables (.jump j args)
  | ret {rs : List Ty} (vs : Tup (Arg Val) rs) :
    rs.all target.supportsTy = true →
    ExprSupports target allowTables (.ret vs)
  | exit {rs as : List Ty} (f : Sym) (args : Tup (Arg Val) as) :
    as.all target.supportsTy = true →
    ExprSupports target allowTables (.exit f args)
  | hlt {rs : List Ty} :
    ExprSupports target allowTables (.hlt (rs := rs))
  | group {rs : List Ty} {sig : List (List Ty)}
      (bodies : Tup Cont sig → Blocks Val Cont rs sig)
      (k : Tup Cont sig → Expr Val Cont rs) :
    (sig.all (·.all target.supportsTy)) = true →
    (∀ Js {ts} (i : Member ts sig) xs, ExprSupports target allowTables ((bodies Js).get i xs)) →
    (∀ Js, ExprSupports target allowTables (k Js)) →
    ExprSupports target allowTables (.group bodies k)

private theorem toTBlocks_supp_get (target : LegalTarget) (allowTables : Bool) {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : Blocks K KL rs sig) {ts} (i : Member ts sig) (nv nl : Nat),
      (if allowTables then (toTBlocks bs nv nl).supportsSourceTables target
       else (toTBlocks bs nv nl).supportsSource target) = true →
      ts.all target.supportsTy = true ∧
      (if allowTables then
          (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl).supportsSourceTables target
       else (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl).supportsSource target) =
        true
  | _, .cons _ _, _, .here, _, _, h => by
    cases allowTables <;>
      simp only [toTBlocks, TBlocks.supportsSource, TBlocks.supportsSourceTables,
        ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true] at h ⊢ <;>
      exact ⟨h.1.1, h.1.2⟩
  | _, .cons _ bs, _, .there i, nv, nl, h => by
    cases allowTables <;>
      simp only [toTBlocks, TBlocks.supportsSource, TBlocks.supportsSourceTables,
        ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true] at h <;>
      exact toTBlocks_supp_get target _ bs i nv nl (by simpa using h.2)

private theorem exprSupports_of_wf_toTFlat_with (target : LegalTarget) (allowTables : Bool) :
    {rs : List Ty} → {G : Ctx K Val} → {D : Ctx KL Cont} →
    {eK : Expr K KL rs} → {eV : Expr Val Cont rs} →
    Wf G D eK eV →
    ∀ nv nl,
      (if allowTables then (toTFlat eK nv nl).supportsSourceTables target
       else (toTFlat eK nv nl).supportsSource target) = true →
      ExprSupports target allowTables eV := by
  intro rs G D eK eV hwf
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop hk ih =>
    intro nv nl hs
    rcases hop with ⟨code, _⟩
    cases allowTables <;>
      simp only [toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables,
        ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true] at hs <;>
      exact ExprSupports.let_ _ k₂ hs.1 fun xs =>
        ih (Tup.levels ts nv) xs (nv + ts.length) nl (by simpa using hs.2)
  | @roAddr G D sym k₁ k₂ hk ih =>
    intro nv nl hs
    cases allowTables <;>
      simp only [toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables,
        ↓reduceIte, Bool.false_eq_true] at hs <;>
      exact ExprSupports.roAddr sym k₂ fun p =>
        ih nv p (nv + 1) nl (by simpa using hs)
  | @load G D t a₁ a₂ k₁ k₂ ha hk ih =>
    intro nv nl hs
    cases allowTables <;>
      simp only [toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables,
        ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      exact ExprSupports.load t a₂ k₂ hs.1.1 hs.1.2 fun v =>
        ih nv v (nv + 1) nl (by simpa using hs.2)
  | @store G D t v₁ v₂ a₁ a₂ k₁ k₂ hv ha hk ih =>
    intro nv nl hs
    cases allowTables <;>
      simp only [toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables,
        ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      exact ExprSupports.store v₂ a₂ k₂ hs.1.1 hs.1.2 (ih nv nl (by simpa using hs.2))
  | @call G D f as bs _ args₁ args₂ k₁ k₂ hargs hk ih =>
    intro nv nl hs
    cases allowTables <;>
      simp only [toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables,
        ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true] at hs <;>
      exact ExprSupports.call f args₂ k₂ hs.1.1 hs.1.2 fun xs =>
        ih (Tup.levels bs nv) xs (nv + bs.length) nl (by simpa using hs.2)
  | @callTable G D tbl as bs idx₁ idx₂ args₁ args₂ k₁ k₂ _ _ _ ih =>
    intro nv nl hs
    cases allowTables with
    | false => simp [toTFlat, TFlat.supportsSource] at hs
    | true =>
      simp only [toTFlat, TFlat.supportsSourceTables, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hs
      exact ExprSupports.callTable tbl idx₂ args₂ k₂ rfl hs.1.1.1 hs.1.1.2 hs.1.2 fun xs =>
        ih (Tup.levels bs nv) xs (nv + bs.length) nl (by simpa using hs.2)
  | @stackalloc G D size align ts body₁ body₂ k₁ k₂ _ _ ihb ihk =>
    intro nv nl hs
    cases allowTables <;>
      simp only [toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables,
        ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true] at hs <;>
      exact ExprSupports.stackalloc size align body₂ k₂ hs.1.1
        (fun p d => ihb nv p 0 d (nv + 1) 1 (by simpa using hs.1.2))
        (fun xs => ihk (Tup.levels ts nv) xs (nv + ts.length) nl (by simpa using hs.2))
  | @jnz G D c₁ c₂ t₁ t₂ e₁ e₂ hc ht he iht ihe =>
    intro nv nl hs
    cases allowTables <;>
      simp only [toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables,
        ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true] at hs <;>
      exact ExprSupports.jnz c₂ t₂ e₂ (iht nv nl (by simpa using hs.1))
        (ihe nv nl (by simpa using hs.2))
  | @jump G D ts j₁ j₂ args₁ args₂ hj hargs =>
    intro nv nl hs
    cases allowTables <;>
      simp only [toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables,
        ↓reduceIte, Bool.false_eq_true] at hs <;>
      exact ExprSupports.jump (rs := rs) j₂ args₂ hs
  | @ret G D vs₁ vs₂ hvs =>
    intro nv nl hs
    cases allowTables <;>
      simp only [toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables,
        ↓reduceIte, Bool.false_eq_true] at hs <;>
      exact ExprSupports.ret vs₂ hs
  | @exit G D f as args₁ args₂ hargs =>
    intro nv nl hs
    cases allowTables <;>
      simp only [toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables,
        ↓reduceIte, Bool.false_eq_true] at hs <;>
      exact ExprSupports.exit (rs := rs) f args₂ hs
  | @hlt G D =>
    intro _ _ _
    exact ExprSupports.hlt
  | @group G D sig b₁ b₂ k₁ k₂ hb hk ihb ihk =>
    intro nv nl hs
    cases allowTables <;>
      simp only [toTFlat, TFlat.supportsSource, TFlat.supportsSourceTables,
        ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true] at hs <;>
      refine ExprSupports.group b₂ k₂ hs.1.1 (fun Js ts i xs => ?_) (fun Js => ?_)
    · have hget := toTBlocks_supp_get target false (b₁ (Tup.levels sig nl)) i nv (nl + sig.length)
        (by simpa using hs.1.2)
      exact ihb (Tup.levels sig nl) Js i (Tup.levels ts nv) xs (nv + ts.length) (nl + sig.length)
        hget.2
    · exact ihk (Tup.levels sig nl) Js nv (nl + sig.length) (by simpa using hs.2)
    · have hget := toTBlocks_supp_get target true (b₁ (Tup.levels sig nl)) i nv (nl + sig.length)
        (by simpa using hs.1.2)
      exact ihb (Tup.levels sig nl) Js i (Tup.levels ts nv) xs (nv + ts.length) (nl + sig.length)
        hget.2
    · exact ihk (Tup.levels sig nl) Js nv (nl + sig.length) (by simpa using hs.2)

private theorem exprSupports_of_reify_tables (target : LegalTarget) {as rs : List Ty}
    (f : Func as rs) (hf : f.Wf) (hsupp : f.supportsSourceTables target = true)
    (xs : Tup Val as) :
    ExprSupports target true (f Val Cont xs) := by
  simp only [Func.supportsSourceTables, Bool.and_eq_true] at hsupp
  exact exprSupports_of_wf_toTFlat_with target true (hf K Val KL Cont (Tup.levels as 0) xs)
    as.length 0 (by simpa using hsupp.2)

private theorem exprSupports_of_reify (target : LegalTarget) {as rs : List Ty}
    (f : Func as rs) (hf : f.Wf) (hsupp : f.supportsSource target = true)
    (xs : Tup Val as) :
    ExprSupports target false (f Val Cont xs) := by
  simp only [Func.supportsSource, Bool.and_eq_true] at hsupp
  exact exprSupports_of_wf_toTFlat_with target false (hf K Val KL Cont (Tup.levels as 0) xs)
    as.length 0 (by simpa using hsupp.2)

private theorem cast_legalArg_i64_val (target : LegalTarget) (_hv : target.valid = true)
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G)
    {a₁ : Arg Val i64} {a₂ : Arg (LVar target Val) i64} (ha : ArgRel G i64 a₁ a₂)
    (h64 : target.widenWidth 64 = 64) :
    (castArgBits h64 (legalArg target a₂).fst).val = a₁.val := by
  have hval := valsTup_legalArg target hG ha
  dsimp only [encodeVal, LegalTarget.legalTys, valsTup, Tup.map] at hval
  have hfst : (legalArg target a₂).fst.val = a₁.val.setWidth (target.widenWidth 64) :=
    congrArg Prod.fst hval
  rw [val_castArgBits, cast_eq_setWidth h64, hfst, BitVec.setWidth_setWidth_of_le _ (by omega),
    BitVec.setWidth_eq]

private theorem cast_legalArg_i32_val (target : LegalTarget)
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G)
    {a₁ : Arg Val i32} {a₂ : Arg (LVar target Val) i32} (ha : ArgRel G i32 a₁ a₂)
    (h32 : target.widenWidth 32 = 32) :
    (castArgBits h32 (legalArg target a₂).fst).val = a₁.val := by
  have hval := valsTup_legalArg target hG ha
  dsimp only [encodeVal, LegalTarget.legalTys, valsTup, Tup.map] at hval
  have hfst : (legalArg target a₂).fst.val = a₁.val.setWidth (target.widenWidth 32) :=
    congrArg Prod.fst hval
  rw [val_castArgBits, cast_eq_setWidth h32, hfst, BitVec.setWidth_setWidth_of_le _ (by omega),
    BitVec.setWidth_eq]

private theorem legalExpr_wp (target : LegalTarget) (allowTables : Bool)
    (hv : target.valid = true)
    {Γsrc Γtgt : Env} (hEnv : EnvRefines target Γsrc Γtgt)
    {rs : List Ty} :
    ∀ {G : Ctx Val (LVar target Val)} {D : Ctx Cont (LLab target Cont)}
      {e₁ : Expr Val Cont rs} {e₂ : Expr (LVar target Val) (LLab target Cont) rs},
      Wf G D e₁ e₂ →
      CGoodWp target G → DGoodWp target D →
      ExprSupports target allowTables e₁ →
      ∀ {Q : Post rs} {X : XPost} {m : Mem 64},
        wp Γsrc Q X e₁ m →
        wp Γtgt (legalPost target Q) (legalXPost target X)
          (legalExpr target e₂ allowTables) m := by
  intro G D e₁ e₂ hwf
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop hk ih =>
    intro hG hD hSupp Q X m hwp
    rw [wp_let] at hwp
    dsimp only [legalExpr]
    cases hSupp with | let_ _ _ hs_op hs_k =>
    refine legalOp_wp target hv hG hop hs_op hwp fun r lr hrel hr => ?_
    exact ih r lr (CGoodWp.pushTRel target hG hrel) hD (hs_k r) hr
  | @roAddr G D sym k₁ k₂ hk ih =>
    intro _ _ _ _ _ _ hwp
    exact False.elim hwp
  | @load G D t a₁ a₂ k₁ k₂ ha hk ih =>
    intro hG hD hSupp Q X m hwp
    rw [wp_load] at hwp
    rcases hwp with ⟨v, hLoad, hwpk⟩
    cases hSupp with | load _ _ _ hst hble hs_k =>
    have h64mem : 64 ∈ target.bitWidths := by
      simp only [LegalTarget.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1.1.2
    have h64 : target.widenWidth 64 = 64 := widenWidth_eq_self_of_mem target h64mem
    dsimp only [legalExpr]
    rw [dite_eq_left h64]
    have hap : (castArgBits h64 (legalArg target a₂).fst).val = a₁.val :=
      cast_legalArg_i64_val target hv hG ha h64
    refine legalLoad_wp target hv t hst hble (ptr := castArgBits h64 (legalArg target a₂).fst)
      (by rwa [hap]) fun lr hlr => ?_
    refine ih v lr ?_ hD (hs_k v) hwpk
    intro t' x' lv' hm
    rcases List.mem_cons.1 hm with hhead | htail
    · cases hhead; exact hlr
    · exact hG _ _ _ htail
  | @store G D t v₁ v₂ a₁ a₂ k₁ k₂ hv_rel ha hk ih =>
    intro hG hD hSupp Q X m hwp
    rw [wp_store] at hwp
    rcases hwp with ⟨hOk, hwpk⟩
    cases hSupp with | store _ _ _ hst hble hs_k =>
    have h64mem : 64 ∈ target.bitWidths := by
      simp only [LegalTarget.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1.1.2
    have h64 : target.widenWidth 64 = 64 := widenWidth_eq_self_of_mem target h64mem
    dsimp only [legalExpr]
    rw [dite_eq_left h64]
    have hap : (castArgBits h64 (legalArg target a₂).fst).val = a₁.val :=
      cast_legalArg_i64_val target hv hG ha h64
    refine legalStore_wp target hv t hst hble (xs := legalArg target v₂)
      (ptr := castArgBits h64 (legalArg target a₂).fst) (v := v₁.val)
      (valsTup_legalArg target hG hv_rel) (by rwa [hap]) ?_
    rw [hap]
    exact ih hG hD hs_k hwpk
  | @call G D f as bs _ args₁ args₂ k₁ k₂ hargs hk ih =>
    intro hG hD hSupp Q X m hwp
    cases hSupp with | call _ _ _ _ _ hs_k =>
    dsimp only [legalExpr]
    dsimp only [wp, wp._f] at hwp ⊢
    rcases hwp with ⟨P, E, hCall, hPost, hExit⟩
    refine ⟨legalPost target P, legalXPost target E, ?_, ?_, ?_⟩
    · have hJoin := valsTup_joinArgs target hG hargs
      rw [valsTup_eq_vals] at hJoin
      rw [valsTup_eq_vals] at hJoin
      rw [hJoin]
      exact hEnv f as bs (vals args₁) m P E hCall
    · rintro ys m' ⟨xs, rfl, hP⟩
      exact ih xs (splitParams target bs (encodeTup target bs xs))
        (CGoodWp.pushSplit target hG bs xs) hD (hs_k xs) (hPost xs m' hP)
    · rintro g cs' ys m' ⟨cs, hcs, xs, rfl, hE⟩
      exact ⟨cs, hcs, xs, rfl, hExit g cs xs m' hE⟩
  | @callTable G D tbl as bs idx₁ idx₂ args₁ args₂ k₁ k₂ hidx hargs hk ih =>
    intro hG hD hSupp Q X m hwp
    cases hSupp with | callTable _ _ _ _ hall h32 _ _ hs_k =>
    subst hall
    have h32w : target.widenWidth 32 = 32 := widenWidth_eq_self_of_mem target h32
    dsimp only [legalExpr]
    simp only [↓reduceIte]
    rw [dite_eq_left h32w]
    dsimp only [wp, wp._f] at hwp ⊢
    rcases hwp with ⟨f, hget, P, E, hCall, hPost, hExit⟩
    have hidxVal : (castArgBits h32w (legalArg target idx₂).fst).val = idx₁.val :=
      cast_legalArg_i32_val target hG hidx h32w
    refine ⟨f, by rwa [hidxVal], legalPost target P, legalXPost target E, ?_, ?_, ?_⟩
    · have hJoin := valsTup_joinArgs target hG hargs
      rw [valsTup_eq_vals] at hJoin
      rw [valsTup_eq_vals] at hJoin
      rw [hJoin]
      exact hEnv f as bs (vals args₁) m P E hCall
    · rintro ys m' ⟨xs, rfl, hP⟩
      exact ih xs (splitParams target bs (encodeTup target bs xs))
        (CGoodWp.pushSplit target hG bs xs) hD (hs_k xs) (hPost xs m' hP)
    · rintro g cs' ys m' ⟨cs, hcs, xs, rfl, hE⟩
      exact ⟨cs, hcs, xs, rfl, hExit g cs xs m' hE⟩
  | @stackalloc G D size align ts body₁ body₂ k₁ k₂ _ _ ihb ihk =>
    intro hG hD hSupp Q X m hwp
    cases hSupp with | stackalloc _ _ _ _ _ hs_b hs_k =>
    have h64mem : 64 ∈ target.bitWidths := by
      simp only [LegalTarget.valid, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.1.2
    have h64 : target.widenWidth 64 = 64 := widenWidth_eq_self_of_mem target h64mem
    dsimp only [legalExpr]
    rw [dite_eq_left h64]
    dsimp only [wp, wp._f] at hwp ⊢
    rcases hwp with ⟨hok, hbody⟩
    refine ⟨hok, fun p bs hal hlen m_all hm_all done_tgt hdone_tgt => ?_⟩
    let done_src : Cont ts := fun res m_out => done_tgt (encodeTup target ts res) m_out
    have hdone_src : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γsrc Q X (k₁ res) m') →
        done_src res m_out := by
      rintro res m_out ⟨m', hm', hkr⟩
      exact hdone_tgt (encodeTup target ts res) m_out ⟨m', hm',
        ihk res (splitParams target ts (encodeTup target ts res))
          (CGoodWp.pushSplit target hG ts res) hD (hs_k res) hkr⟩
    have hG' : CGoodWp target (⟨i64, p, (castArgBits h64.symm (.var p), ())⟩ :: G) := by
      intro t' x' lv' hm
      rcases List.mem_cons.1 hm with hhead | htail
      · cases hhead
        dsimp only [encodeVal, LegalTarget.legalTys, valsTup, Tup.map]
        have h1 : (castArgBits h64.symm (Arg.var p)).val = p.setWidth (target.widenWidth 64) := by
          rw [val_castArgBits, cast_eq_setWidth h64.symm]; rfl
        exact Prod.ext h1 rfl
      · exact hG _ _ _ htail
    have hD' : DGoodWp target [⟨ts, done_src, done_tgt⟩] := by
      intro ts' j₁ j₂ hj xs m' h1
      cases List.mem_singleton.1 hj
      exact h1
    have hbw := ihb p (castArgBits h64.symm (.var p), ()) done_src done_tgt hG' hD'
      (hs_b p done_src) (hbody p bs hal hlen m_all hm_all done_src hdone_src)
    refine wp_mono ?_ ?_ _ m_all hbw
    · rintro r m_out ⟨xs, rfl, m', hm', hq⟩
      exact ⟨m', hm', xs, rfl, hq⟩
    · rintro g cs' ys m_out ⟨cs, hcs, xs, rfl, hxm⟩
      exact Std.ExtHashMap.sep_mono (fun m' hx => ⟨cs, hcs, xs, rfl, hx⟩) (fun _ hr => hr) hxm
  | @jnz G D c₁ c₂ t₁ t₂ e₁ e₂ hc ht he iht ihe =>
    intro hG hD hSupp Q X m hwp
    cases hSupp with | jnz _ _ _ hst hse =>
    rw [wp_jnz] at hwp
    dsimp only [legalExpr]
    rw [wp_jnz]
    have hcv := valsTup_legalArg target hG hc
    dsimp only [encodeVal, LegalTarget.legalTys, valsTup, Tup.map] at hcv
    have hceq : (legalArg target c₂).fst.val = c₁.val := congrArg Prod.fst hcv
    rw [hceq]
    exact ⟨fun h => iht hG hD hst (hwp.1 h), fun h => ihe hG hD hse (hwp.2 h)⟩
  | @jump G D ts j₁ j₂ args₁ args₂ hj hargs =>
    intro hG hD _ Q X m hwp
    rw [wp_jump] at hwp
    dsimp only [legalExpr]
    rw [wp_jump]
    have hJoin := valsTup_joinArgs target hG hargs
    rw [valsTup_eq_vals, valsTup_eq_vals] at hJoin
    rw [hJoin]
    exact hD ts j₁ j₂ hj (vals args₁) m hwp
  | @ret G D vs₁ vs₂ hvs =>
    intro hG _ _ Q X m hwp
    rw [wp_ret] at hwp
    dsimp only [legalExpr]
    rw [wp_ret]
    have hJoin := valsTup_joinArgs target hG hvs
    rw [valsTup_eq_vals, valsTup_eq_vals] at hJoin
    exact ⟨vals vs₁, hJoin.symm, hwp⟩
  | @exit G D f as args₁ args₂ hargs =>
    intro hG _ _ Q X m hwp
    rw [wp_exit] at hwp
    dsimp only [legalExpr]
    rw [wp_exit]
    have hJoin := valsTup_joinArgs target hG hargs
    rw [valsTup_eq_vals, valsTup_eq_vals] at hJoin
    exact ⟨as, rfl, vals args₁, hJoin.symm, hwp⟩
  | @hlt G D =>
    intro _ _ _ _ _ _ hwp
    cases hwp
  | @group G D sig b₁ b₂ k₁ k₂ hb hk ihb ihk =>
    intro hG hD hSupp Q X m hwp
    cases hSupp with | group _ _ _ hs_b hs_k =>
    dsimp only [legalExpr]
    dsimp only [wp, wp._f] at hwp ⊢
    intro Js2 hClosed2
    have hD' :
      DGoodWp target
      (Tup.zip (unlegalTupCont target Js2) (tupLiftMap target.legalSig Cont Js2) ++ D) :=
      DGoodWp.pushUnlegal target hD Js2
    have hClosed1 : Closed Γsrc Q X (b₁ (unlegalTupCont target Js2)) (unlegalTupCont target Js2) :=
      by
      rw [closed_iff]
      intro ts i xs m' hbody1
      rw [unlegalTupCont_get]
      rw [closed_iff] at hClosed2
      apply hClosed2 (Member.map target.legalSig i) (encodeTup target ts xs) m'
      rw [legalBlocks_get]
      exact ihb (unlegalTupCont target Js2) (tupLiftMap target.legalSig Cont Js2) i xs
        (splitParams target ts (encodeTup target ts xs))
        (CGoodWp.pushSplit target hG ts xs) hD' (hs_b (unlegalTupCont target Js2) i xs) hbody1
    exact ihk (unlegalTupCont target Js2) (tupLiftMap target.legalSig Cont Js2)
      hG hD' (hs_k (unlegalTupCont target Js2)) (hwp (unlegalTupCont target Js2) hClosed1)

/-- Table-aware `Func.legal` semantic preservation under any target environment refining `Γsrc`. -/
theorem Func.legal_tables_wp_of_refines (target : LegalTarget) {as rs : List Ty} (f : Func as rs)
    (hf : f.Wf) (hsupp : f.supportsSourceTables target = true)
    {Γsrc Γtgt : Env} (hEnv : EnvRefines target Γsrc Γtgt)
    (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost) :
    Func.wp Γsrc f xs m Q X →
    Func.wp Γtgt (f.legal target true) (encodeTup target as xs) m (legalPost target Q)
      (legalXPost target X) := by
  intro hwp
  have hv : target.valid = true := by
    simp only [Func.supportsSourceTables, Bool.and_eq_true] at hsupp
    exact hsupp.1.1.1
  dsimp only [Func.wp, Func.legal]
  exact legalExpr_wp target true hv hEnv
    (hf Val (LVar target Val) Cont (LLab target Cont) xs
      (splitParams target as (encodeTup target as xs)))
    (by
      simpa using CGoodWp.pushSplit target
        (fun _ _ _ hm => False.elim (List.not_mem_nil hm)) as xs)
    (fun _ _ _ hm => False.elim (List.not_mem_nil hm))
    (exprSupports_of_reify_tables target f hf hsupp xs)
    hwp

/-- `Func.legal` semantic preservation under any target environment refining `Γsrc`. -/
theorem Func.legal_wp_of_refines (target : LegalTarget) {as rs : List Ty} (f : Func as rs)
    (hf : f.Wf) (hsupp : f.supportsSource target = true)
    {Γsrc Γtgt : Env} (hEnv : EnvRefines target Γsrc Γtgt)
    (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost) :
    Func.wp Γsrc f xs m Q X →
    Func.wp Γtgt (f.legal target) (encodeTup target as xs) m (legalPost target Q)
      (legalXPost target X) := by
  intro hwp
  have hv : target.valid = true := by
    simp only [Func.supportsSource, Bool.and_eq_true] at hsupp
    exact hsupp.1.1.1
  dsimp only [Func.wp, Func.legal]
  exact legalExpr_wp target false hv hEnv
    (hf Val (LVar target Val) Cont (LLab target Cont) xs
      (splitParams target as (encodeTup target as xs)))
    (by
      simpa using CGoodWp.pushSplit target
        (fun _ _ _ hm => False.elim (List.not_mem_nil hm)) as xs)
    (fun _ _ _ hm => False.elim (List.not_mem_nil hm))
    (exprSupports_of_reify target f hf hsupp xs)
    hwp

/-- Table-aware legalization semantic preservation for `Func.legal ... true` with `legalEnv`. -/
theorem Func.legal_tables_wp (target : LegalTarget) {as rs : List Ty} (f : Func as rs)
    (hf : f.Wf) (hsupp : f.supportsSourceTables target = true)
    (Γ : Env) (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost) :
    Func.wp Γ f xs m Q X →
    Func.wp (legalEnv target Γ) (f.legal target true) (encodeTup target as xs) m
      (legalPost target Q) (legalXPost target X) :=
  Func.legal_tables_wp_of_refines target f hf hsupp (envRefines_legalEnv target Γ) xs m Q X

/-- Main legalization semantic preservation theorem for `Func.legal` with canonical `legalEnv`. -/
theorem Func.legal_wp (target : LegalTarget) {as rs : List Ty} (f : Func as rs)
    (hf : f.Wf) (hsupp : f.supportsSource target = true)
    (Γ : Env) (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost) :
    Func.wp Γ f xs m Q X →
    Func.wp (legalEnv target Γ) (f.legal target) (encodeTup target as xs) m
      (legalPost target Q) (legalXPost target X) :=
  Func.legal_wp_of_refines target f hf hsupp (envRefines_legalEnv target Γ) xs m Q X

/-- Table-aware specification-style consequence of `Func.legal_tables_wp` in `Func.spec` form. -/
theorem Func.legal_tables_spec (target : LegalTarget) {as rs : List Ty} (f : Func as rs)
    (hf : f.Wf) (hsupp : f.supportsSourceTables target = true)
    (Γ : Env) (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost) :
    Func.spec Γ f xs m Q X →
    Func.spec (legalEnv target Γ) (f.legal target true) (encodeTup target as xs) m
      (legalPost target Q) (legalXPost target X) :=
  Func.legal_tables_wp target f hf hsupp Γ xs m Q X

/-- Specification-style consequence of `Func.legal_wp` in `Func.spec` form. -/
theorem Func.legal_spec (target : LegalTarget) {as rs : List Ty} (f : Func as rs)
    (hf : f.Wf) (hsupp : f.supportsSource target = true)
    (Γ : Env) (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost) :
    Func.spec Γ f xs m Q X →
    Func.spec (legalEnv target Γ) (f.legal target) (encodeTup target as xs) m
      (legalPost target Q) (legalXPost target X) :=
  Func.legal_wp target f hf hsupp Γ xs m Q X

/-- Table-aware specification preservation for closed `Fn` units via `Fn.legal ... true`. -/
theorem Fn.legal_tables_spec (target : LegalTarget) (fn : Fn)
    (hf : fn.body.Wf) (hsupp : fn.body.supportsSourceTables target = true)
    (Γ : Env) (xs : Tup Val fn.as) (m : Mem 64) (Q : Post fn.rs) (X : XPost) :
    Func.spec Γ fn.body xs m Q X →
    Func.spec (legalEnv target Γ) (fn.legal target true).body (encodeTup target fn.as xs) m
      (legalPost target Q) (legalXPost target X) :=
  Func.legal_tables_wp target fn.body hf hsupp Γ xs m Q X

/-- Specification preservation for closed `Fn` units via `Fn.legal`. -/
theorem Fn.legal_spec (target : LegalTarget) (fn : Fn)
    (hf : fn.body.Wf) (hsupp : fn.body.supportsSource target = true)
    (Γ : Env) (xs : Tup Val fn.as) (m : Mem 64) (Q : Post fn.rs) (X : XPost) :
    Func.spec Γ fn.body xs m Q X →
    Func.spec (legalEnv target Γ) (fn.legal target).body (encodeTup target fn.as xs) m
      (legalPost target Q) (legalXPost target X) :=
  Func.legal_wp target fn.body hf hsupp Γ xs m Q X

/-- `v256 → 2×v128` legalization semantic preservation under `LegalTarget.simd128`. -/
theorem Legal.legal_v256_to_v128_spec {as rs : List Ty} (f : Func as rs)
    (hf : f.Wf) (hsupp : f.supportsSource LegalTarget.simd128 = true)
    (Γ : Env) (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost) :
    Func.spec Γ f xs m Q X →
    Func.spec (legalEnv LegalTarget.simd128 Γ) (f.legal LegalTarget.simd128)
      (encodeTup LegalTarget.simd128 as xs) m
      (legalPost LegalTarget.simd128 Q) (legalXPost LegalTarget.simd128 X) :=
  Func.legal_spec LegalTarget.simd128 f hf hsupp Γ xs m Q X

end LegalWp

end LeanQbe.T
