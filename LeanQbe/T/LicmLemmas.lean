module

public import LeanQbe.T.Licm
public import LeanQbe.T.GvnLemmas
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Legal
public import LeanQbe.T.LicmRoLemmas
public import LeanQbe.T.PassFlatKit
import LeanQbe.T.LegalPassKit

/-!
# Correctness of Loop-Invariant Code Motion (`Func.licm`)

* `OpCode.isLicmPure_spec`: every `OpCode` accepted by `isLicmPure` is unconditionally total and
  deterministic (`∃ r, ∀ post, c.wp args post ↔ post r`), allowing sound hoisting out of loops
  and conditional branches without side conditions or trip-count guards.
* `EnvWp` / `resolveArgs_wp` / `emitHoists_wp` / `licmSweep_wp`: WP preservation for arbitrary
  (untrusted) `HoistPlan`s, reusing `GoodG` and `GoodT` from `GvnLemmas`.
* `EnvRel` / `resolveArgs_rel` / `emitHoists_wf` / `licmSweep_wf`: relational `Wf` preservation
  for arbitrary `HoistPlan`s, reusing `RelG` and `RelT` from `GvnLemmas` and `castTy_rel` from
  `FlatLemmas`.
* `Func.licm_supportsSource`: `Func.licm` preserves `Func.supportsSource target` for any
  `LegalTarget` and well-formed `f`.
* `Func.licm_wf`, `Func.licm_spec`, `Fn.licm_wf`, `Fn.licm_spec`: closed-function specifications.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## Pure total determinism (`OpCode.isLicmPure_spec`) -/

/-- Every `OpCode` accepted by `OpCode.isLicmPure` is unconditionally total and deterministic. -/
theorem OpCode.isLicmPure_spec : {as rs : List Ty} → (c : OpCode as rs) →
    c.isLicmPure = true → (args : Tup Val as) →
    ∃ r : Tup Val rs, ∀ post : Tup Val rs → Prop, c.wp args post ↔ post r
  | _, _, .copy _, _, (_, ()) | _, _, .add _, _, (_, _, ()) | _, _, .sub _, _, (_, _, ())
  | _, _, .mul _, _, (_, _, ()) | _, _, .neg _, _, (_, ())
  | _, _, .and _, _, (_, _, ()) | _, _, .or _, _, (_, _, ()) | _, _, .xor _, _, (_, _, ())
  | _, _, .not _, _, (_, ()) | _, _, .ternlog _ _, _, (_, _, _, ())
  | _, _, .shl _, _, (_, _, ()) | _, _, .lshr _, _, (_, _, ()) | _, _, .ashr _, _, (_, _, ())
  | _, _, .rotl _, _, (_, _, ()) | _, _, .rotr _, _, (_, _, ())
  | _, _, .fshl _, _, (_, _, _, ()) | _, _, .fshr _, _, (_, _, _, ())
  | _, _, .bswap _, _, (_, ()) | _, _, .clz _, _, (_, ()) | _, _, .cls _, _, (_, ())
  | _, _, .rbit _, _, (_, ()) | _, _, .ctz _, _, (_, ()) | _, _, .popcnt _, _, (_, ())
  | _, _, .cmp _ _ _ rfl, _, (_, _, ()) | _, _, .select _, _, (_, _, _, ())
  | _, _, .blend _ _ rfl, _, (_, _, _, ())
  | _, _, .zext _ _, _, (_, ()) | _, _, .sext _ _, _, (_, ()) | _, _, .trunc _ _, _, (_, ())
  | _, _, .ofBool _, _, (_, ()) | _, _, .addc _, _, (_, _, _, ()) | _, _, .subb _, _, (_, _, _, ())
  | _, _, .umulw _, _, (_, _, ()) | _, _, .smulw _, _, (_, _, ())
  | _, _, .udiv0 _, _, (_, _, ()) | _, _, .sdiv0 _, _, (_, _, ())
  | _, _, .urem0 _, _, (_, _, ()) | _, _, .srem0 _, _, (_, _, ())
  | _, _, .bitcast _ _ _, _, (_, ())
  | _, _, .shufd _ _, _, (_, ()) | _, _, .shufb _, _, (_, _, ())
  | _, _, .alignr _ _, _, (_, _, ()) | _, _, .blendw _ _, _, (_, _, ())
  | _, _, .sha256rnds2, _, (_, _, _, ()) | _, _, .sha256msg1, _, (_, _, ())
  | _, _, .sha256msg2, _, (_, _, ())
  | _, _, .pcmpMask _ _, _, (_, _, ()) | _, _, .vmovemask _, _, (_, ())
  | _, _, .splat _ _, _, (_, ()) | _, _, .insertLane _ _ _, _, (_, _, ())
  | _, _, .extractLane _ _ _, _, (_, ()) | _, _, .perm128 _ _, _, (_, _, ())
  | _, _, .permd _ _, _, (_, _, ()) => ⟨_, fun _ => Iff.rfl⟩
  | _, _, .udiv _, h, _ | _, _, .sdiv _, h, _ | _, _, .urem _, h, _ | _, _, .srem _, h, _
  | _, _, .mkpair _ _, h, _
  | _, _, .unpair _ _, h, _ | _, _, .fadd _, h, _ | _, _, .fsub _, h, _
  | _, _, .fmul _, h, _ | _, _, .fdiv _, h, _ | _, _, .ffma _, h, _ | _, _, .fsqrt _, h, _
  | _, _, .fneg _, h, _ | _, _, .fabs _, h, _ | _, _, .fcmp _ _ _ _, h, _
  | _, _, .fptoui _ _, h, _ | _, _, .fptosi _ _, h, _ | _, _, .uitofp _ _, h, _
  | _, _, .sitofp _ _, h, _ | _, _, .fcvt _ _, h, _ | _, _, .prefetch _, h, _
  | _, _, .declassify _, h, _ => nomatch h

/-! ## Lexical environment WP invariants (`EnvWp`, `resolveArgs_wp`, `emitHoists_wp`) -/

/-- Every entry in `env : VEnv Val` has level `< b` and agrees with valuation `ρ`. -/
abbrev EnvWp (ρ : FEnv) (b : Nat) (env : VEnv Val) : Prop :=
  PassFlatKit.TrieEnvWp ρ b env

theorem EnvWp.empty (ρ : FEnv) (b : Nat) : EnvWp ρ b .empty :=
  PassFlatKit.TrieEnvWp.empty ρ b

theorem EnvWp.insert_fresh {ρ : FEnv} {b : Nat} {env : VEnv Val} (hE : EnvWp ρ b env)
    {t : Ty} (v : Val t) : EnvWp (fupd ρ b v) (b + 1) (env.insert b ⟨t, v⟩) :=
  PassFlatKit.TrieEnvWp.insert_fresh hE v

theorem EnvWp.insertTup {ρ : FEnv} {b : Nat} {env : VEnv Val} (hE : EnvWp ρ b env)
    {ts : List Ty} (xs : Tup Val ts) :
    EnvWp (fupdTup ρ b xs) (b + ts.length) (envInsertTup env b xs) := by
  rw [envInsertTup_eq_flat]
  exact PassFlatKit.TrieEnvWp.insertTup hE xs

theorem resolveArg_wp {ρ : FEnv} {b : Nat} {env : VEnv Val} (hE : EnvWp ρ b env)
    {t : Ty} {a : Arg K t} {a' : Arg Val t} (h : resolveArg env a = some a') :
    FKey.FLt b a ∧ a'.val = FKey.fev ρ a := by
  cases a with
  | imm c => cases h; exact ⟨trivial, rfl⟩
  | var lvl =>
    dsimp only [resolveArg] at h
    cases hfind : env.find? lvl with
    | none => simp [hfind] at h
    | some p =>
      rcases p with ⟨t', v⟩
      simp only [hfind] at h
      cases hcast : castTy t' t v with
      | none => simp [hcast] at h
      | some v' =>
        simp only [hcast, Option.some.injEq] at h
        subst h
        obtain ⟨rfl, rfl⟩ := castTy_some_eq hcast
        obtain ⟨hlt, hev⟩ := hE lvl ⟨t', v⟩ hfind
        exact ⟨hlt, hev.symm⟩

theorem resolveArgs_wp {ρ : FEnv} {b : Nat} {env : VEnv Val} (hE : EnvWp ρ b env) :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {vArgs : Tup (Arg Val) ts} →
    resolveArgs env args = some vArgs →
    TupKeyLt b args ∧ vals vArgs = tupGev ρ args
  | [], (), (), _ => ⟨trivial, rfl⟩
  | _ :: _, (a, as), _, h => by
    dsimp only [resolveArgs] at h
    cases ha : resolveArg env a with
    | none => simp [ha] at h
    | some a' =>
      cases has : resolveArgs env as with
      | none => simp [ha, has] at h
      | some as' =>
        simp only [ha, has, Option.some.injEq] at h
        subst h
        obtain ⟨hlt1, hv1⟩ := resolveArg_wp hE ha
        obtain ⟨hlt2, hv2⟩ := resolveArgs_wp hE has
        exact ⟨⟨hlt1, hlt2⟩, Prod.ext hv1 hv2⟩

theorem emitHoists_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {G : Ctx (GVal Val) Val}
    (cont : Nat → VEnv Val → GvnTbl Val → Expr Val Cont rs) :
    ∀ (hoists : List HoistOp) (b : Nat) (ρ : FEnv) (env : VEnv Val) (tbl : GvnTbl Val),
      GoodG ρ b G → EnvWp ρ b env → GoodT ρ b tbl →
      (∀ b' ρ' env' tbl', GoodG ρ' b' G → EnvWp ρ' b' env' → GoodT ρ' b' tbl' →
        wp Γ Q X (cont b' env' tbl') m) →
      wp Γ Q X (emitHoists hoists b env tbl cont) m
  | [], b, ρ, env, tbl, hG, hE, hT, hcont => hcont b ρ env tbl hG hE hT
  | h :: rest, b, ρ, env, tbl, hG, hE, hT, hcont => by
    dsimp only [emitHoists]
    cases hp : h.code.isLicmPure with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact emitHoists_wp cont rest b ρ env tbl hG hE hT hcont
    | true =>
      simp only [↓reduceIte]
      cases hfind : tbl.find h.sig h.ts h.code h.args with
      | some _ => exact emitHoists_wp cont rest b ρ env tbl hG hE hT hcont
      | none =>
        cases hres : resolveArgs env h.args with
        | none => exact emitHoists_wp cont rest b ρ env tbl hG hE hT hcont
        | some vArgs =>
          obtain ⟨hlt, hvals⟩ := resolveArgs_wp hE hres
          obtain ⟨r, hr⟩ := OpCode.isLicmPure_spec h.code hp (vals vArgs)
          dsimp only [wp, Op.wp]
          apply (hr _).2
          have hT' : GoodT (fupdTup ρ b r) (b + h.ts.length)
              (tbl.insert h.sig h.ts h.code h.args (freshGVals h.ts r b)) := by
            refine (hT.upd_all r).insert ⟨hlt.mono (Nat.le_add_right _ _),
              TupGValGood.freshGVals ρ r b, fun P hP => ?_⟩
            dsimp only at hP ⊢
            rw [tupGev_fupdTup ρ r hlt, ← hvals] at hP
            rw [gvalVals_freshGVals]
            exact (hr P).1 hP
          exact emitHoists_wp cont rest (b + h.ts.length) (fupdTup ρ b r)
            (envInsertTup env b r) _ (hG.upd_all r) (hE.insertTup r) hT' hcont

/-! ## `licmSweep_wp` via `Wf.induct` -/

/-- Positional projection of `HoistBlocks` at block index `i`. -/
def HoistBlocks.get {sig : List (List Ty)} {ts : List Ty} :
    HoistBlocks → Member ts sig → HoistPlan
  | .nil, _ => .leaf
  | .cons ph _, .here => ph
  | .cons _ pt, .there i => pt.get i

theorem licmSweepB_get_eq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (b : Nat) (env : VEnv V) (tbl : GvnTbl V) :
    {sig : List (List Ty)} → (bsPlan : HoistBlocks) → (bs : Blocks (GVal V) L rs sig) →
    ∀ {ts : List Ty} (i : Member ts sig) (xs : Tup V ts),
      (licmSweepB b env tbl bsPlan bs).get i xs =
        licmSweep (b + ts.length) (envInsertTup env b xs) tbl (bsPlan.get i)
          (bs.get i (freshGVals ts xs b))
  | _ :: _, .nil, .cons _ _, _, .here, _ => rfl
  | _ :: _, .cons _ _, .cons _ _, _, .here, _ => rfl
  | _ :: _, .nil, .cons _ bs, _, .there i, xs => licmSweepB_get_eq b env tbl .nil bs i xs
  | _ :: _, .cons _ pt, .cons _ bs, _, .there i, xs => licmSweepB_get_eq b env tbl pt bs i xs

/-- Weakest-precondition preservation for `licmSweep` under any untrusted `HoistPlan`. -/
private theorem licmSweep_let {V : Ty → Type} {L : List Ty → Type} {sig ts rs : List Ty}
    (next : Nat) (env : VEnv V) (tbl : GvnTbl V) (plan : HoistPlan)
    (code : OpCode sig ts) (args : Tup (Arg (GVal V)) sig)
    (k : Tup (GVal V) ts → Expr (GVal V) L rs) :
    licmSweep next env tbl plan (.let_ ⟨code, args⟩ k) =
      let kPlan := match plan with | .node1 p => p | _ => .leaf
      match tbl.find sig ts code (tupGKey args) with
      | some cached => licmSweep next env tbl kPlan (k cached)
      | none =>
        .let_ ⟨code, tupGOut args⟩ fun xs =>
          licmSweep (next + ts.length) (envInsertTup env next xs) tbl kPlan
            (k (freshGVals ts xs next)) := by
  delta licmSweep; dsimp only [Expr.brecOn, Expr.rec, licmSweep._f]
  cases plan <;> (cases tbl.find sig ts code (tupGKey args) <;> rfl)

private theorem licmSweep_wp_aux {Γ : Env} {rs : List Ty}
    {G : Ctx (GVal Val) Val} {D : Ctx Cont Cont}
    {e₁ : Expr (GVal Val) Cont rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) :
    (∀ p ∈ D, p.2.1 = p.2.2) →
    ∀ b ρ env tbl plan, GoodG ρ b G → EnvWp ρ b env → GoodT ρ b tbl →
      ∀ {Q : Post rs} {X : XPost} m, wp Γ Q X e₂ m → wp Γ Q X (licmSweep b env tbl plan e₁) m := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop _ ih =>
    intro hD b ρ env tbl plan hG hE hT Q X m hw
    dsimp only [wp] at hw
    cases hop with
    | @mk sig _ code args₁ args₂ hargs =>
      dsimp only [Op.wp] at hw
      rw [licmSweep_let]
      dsimp only
      cases hfind : tbl.find sig ts code (tupGKey args₁) with
      | some cached =>
        dsimp only
        have hmem := GvnTbl.find_mem tbl hfind
        obtain ⟨_, hgs, hwp⟩ := hT (gvnHash code (tupGKey args₁)) _ hmem
        dsimp only at hgs hwp
        rw [← hargs.gkey_vals hG] at hw
        exact ih cached (gvalVals cached) hD b ρ env tbl _ (hG.append_tup_gval hgs) hE hT m
          (hwp (fun ys => wp Γ Q X (k₂ ys) m) hw)
      | none =>
        dsimp only [wp, Op.wp]
        rw [hargs.gout_vals hG]
        exact OpCode.wp_mono code (vals args₂) (fun xs hk2 =>
          ih (freshGVals ts xs b) xs hD (b + ts.length) (fupdTup ρ b xs)
            (envInsertTup env b xs) tbl _ (hG.freshGVals xs) (hE.insertTup xs)
            (hT.upd_all xs) m hk2) hw
  | roAddr _ _ _ | fnAddr _ _ _ | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hw
    exact False.elim hw
  | load t ha _ ih =>
    intro hD b ρ env tbl plan hG hE hT Q X m hw
    dsimp only [wp, licmSweep] at hw ⊢
    rcases hw with ⟨v, hv, hk⟩
    exact ⟨v, ha.gout_val hG ▸ hv,
      ih (v, b) v hD (b + 1) (fupd ρ b v) (env.insert b ⟨t, v⟩) tbl _
        (hG.freshOne v) (hE.insert_fresh v)
        (by simpa [fupdTup] using hT.upd_all (ts := [t]) (v, ())) m hk⟩
  | store hv ha _ ih =>
    intro hD b ρ env tbl plan hG hE hT Q X m hw
    dsimp only [wp, licmSweep] at hw ⊢
    rw [ha.gout_val hG, hv.gout_val hG]
    exact ⟨hw.1, ih hD b ρ env tbl _ hG hE hT _ hw.2⟩
  | call f hargs _ ih =>
    intro hD b ρ env tbl plan hG hE hT Q X m hw
    dsimp only [wp, licmSweep] at hw ⊢
    rcases hw with ⟨P, E, hΓ, hP, hE_ex⟩
    rw [hargs.gout_vals hG]
    exact ⟨P, E, hΓ, fun r m' hp =>
      ih (freshGVals _ r b) r hD (b + _) (fupdTup ρ b r) (envInsertTup env b r) tbl _
        (hG.freshGVals r) (hE.insertTup r) (hT.upd_all r) m' (hP r m' hp), hE_ex⟩
  | callTable ctbl hidx hargs _ ih =>
    intro hD b ρ env tbl plan hG hE hT Q X m hw
    dsimp only [wp, licmSweep] at hw ⊢
    rcases hw with ⟨f, hf, P, E, hΓ, hP, hE_ex⟩
    rw [hidx.gout_val hG, hargs.gout_vals hG]
    exact ⟨f, hf, P, E, hΓ, fun r m' hp =>
      ih (freshGVals _ r b) r hD (b + _) (fupdTup ρ b r) (envInsertTup env b r) tbl _
        (hG.freshGVals r) (hE.insertTup r) (hT.upd_all r) m' (hP r m' hp), hE_ex⟩
  | @stackalloc _ _ size align ts _ _ _ k₂ _ _ ihb ihk =>
    intro hD b ρ env tbl plan hG hE hT Q X m ⟨hok, hw⟩
    dsimp only [wp, licmSweep]
    refine ⟨hok, fun p bs hal hlen m_all hm done hd₂ => ?_⟩
    have hd₁ : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k₂ res) m') →
        done res m_out :=
      fun res m_out ⟨m', hm', hk⟩ =>
        hd₂ res m_out ⟨m', hm',
          ihk (freshGVals _ res b) res hD (b + _) (fupdTup ρ b res) (envInsertTup env b res) tbl _
            (hG.freshGVals res) (hE.insertTup res) (hT.upd_all res) m' hk⟩
    have hDb : ∀ q ∈ ([⟨ts, done, done⟩] : Ctx Cont Cont), q.2.1 = q.2.2 := by
      intro q hq; cases hq with | head => rfl | tail _ h' => exact nomatch h'
    exact ihb (p, b) p done done hDb (b + 1) (fupd ρ b (t := i64) p) (env.insert b ⟨i64, p⟩) tbl _
      (hG.freshOne (t := i64) p) (hE.insert_fresh (t := i64) p)
      (by simpa [fupdTup] using hT.upd_all (ts := [i64]) (p, ())) m_all
      (hw p bs hal hlen m_all hm done hd₁)
  | jnz hc _ _ iht ihe =>
    intro hD b ρ env tbl plan hG hE hT Q X m hw
    dsimp only [wp, licmSweep] at hw ⊢
    rw [hc.gout_val hG]
    exact ⟨fun h => iht hD b ρ env tbl _ hG hE hT m (hw.1 h),
           fun h => ihe hD b ρ env tbl _ hG hE hT m (hw.2 h)⟩
  | jump hj hargs =>
    intro hD b ρ env tbl plan hG _ _ Q X m hw
    have hj' := hD _ hj; dsimp only at hj'
    dsimp only [wp, licmSweep] at hw ⊢
    rw [hj', hargs.gout_vals hG]
    exact hw
  | ret hvs =>
    intro _ b ρ env tbl plan hG _ _ Q X m hw
    dsimp only [wp, licmSweep] at hw ⊢
    rw [hvs.gout_vals hG]
    exact hw
  | exit f hargs =>
    intro _ b ρ env tbl plan hG _ _ Q X m hw
    dsimp only [wp, licmSweep] at hw ⊢
    rw [hargs.gout_vals hG]
    exact hw
  | hlt =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hw
    exact hw
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro hD b ρ env tbl plan hG hE hT Q X m hw
    dsimp only [licmSweep]
    refine emitHoists_wp _ _ b ρ env tbl hG hE hT fun b' ρ' env' tbl' hG' hE' hT' => ?_
    dsimp only [wp] at hw ⊢
    intro Js hclosed
    refine ihk Js Js (tup_zip_self_eq hD Js) b' ρ' env' tbl' _ hG' hE' hT' m (hw Js ?_)
    rw [closed_iff] at hclosed ⊢
    intro ts i xs m' hb
    exact hclosed i xs m' (by
      rw [licmSweepB_get_eq]
      exact ihb Js Js i (freshGVals ts xs b') xs (tup_zip_self_eq hD Js)
        (b' + ts.length) (fupdTup ρ' b' xs) (envInsertTup env' b' xs) tbl' _
        (hG'.freshGVals xs) (hE'.insertTup xs) (hT'.upd_all xs) m' hb)

theorem licmSweep_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (GVal Val) Val} {D : Ctx Cont Cont}
    {e₁ : Expr (GVal Val) Cont rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G D e₁ e₂) :
    (∀ p ∈ D, p.2.1 = p.2.2) →
    ∀ b ρ env tbl plan, GoodG ρ b G → EnvWp ρ b env → GoodT ρ b tbl →
      ∀ m, wp Γ Q X e₂ m → wp Γ Q X (licmSweep b env tbl plan e₁) m :=
  fun hD b ρ env tbl plan hG hE hT m hw =>
    licmSweep_wp_aux hwf hD b ρ env tbl plan hG hE hT m hw

/-! ## Relational well-formedness (`EnvRel`, `resolveArgs_rel`, `emitHoists_wf`, `licmSweep_wf`) -/

section
variable {V₁ V₂ : Ty → Type}

theorem emitHoists_wf {L₁ L₂ : List Ty → Type} {rs : List Ty} {D : Ctx L₁ L₂}
    {G : Ctx (GVal V₁) (GVal V₂)}
    (cont₁ : Nat → VEnv V₁ → GvnTbl V₁ → Expr V₁ L₁ rs)
    (cont₂ : Nat → VEnv V₂ → GvnTbl V₂ → Expr V₂ L₂ rs) :
    ∀ (hoists : List HoistOp) (b : Nat) {G' : Ctx V₁ V₂}
      (env₁ : VEnv V₁) (env₂ : VEnv V₂) (tbl₁ : GvnTbl V₁) (tbl₂ : GvnTbl V₂),
      RelG G' G → EnvRel G' env₁ env₂ → RelT G' tbl₁ tbl₂ →
      (∀ b' {G'' : Ctx V₁ V₂} env₁' env₂' tbl₁' tbl₂',
        RelG G'' G → EnvRel G'' env₁' env₂' → RelT G'' tbl₁' tbl₂' →
        Wf G'' D (cont₁ b' env₁' tbl₁') (cont₂ b' env₂' tbl₂')) →
      Wf G' D (emitHoists hoists b env₁ tbl₁ cont₁) (emitHoists hoists b env₂ tbl₂ cont₂)
  | [], b, _, env₁, env₂, tbl₁, tbl₂, hG, hE, hT, hcont => hcont b env₁ env₂ tbl₁ tbl₂ hG hE hT
  | h :: rest, b, G', env₁, env₂, tbl₁, tbl₂, hG, hE, hT, hcont => by
    dsimp only [emitHoists]
    cases h.code.isLicmPure with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact emitHoists_wf cont₁ cont₂ rest b env₁ env₂ tbl₁ tbl₂ hG hE hT hcont
    | true =>
      simp only [↓reduceIte]
      have hfind := hT.find_rel h.sig h.ts h.code h.args
      generalize hfl1 : tbl₁.find h.sig h.ts h.code h.args = r₁ at hfind
      generalize hfl2 : tbl₂.find h.sig h.ts h.code h.args = r₂ at hfind
      cases hfind with
      | some _ => exact emitHoists_wf cont₁ cont₂ rest b env₁ env₂ tbl₁ tbl₂ hG hE hT hcont
      | none =>
        have hres := resolveArgs_rel hE h.args
        cases e₁ : resolveArgs env₁ h.args <;> cases e₂ : resolveArgs env₂ h.args <;>
          rw [e₁, e₂] at hres <;> simp only [ORel] at hres ⊢
        · exact emitHoists_wf cont₁ cont₂ rest b env₁ env₂ tbl₁ tbl₂ hG hE hT hcont
        · refine .let_ (.mk h.code hres) fun xs₁ xs₂ => ?_
          have hsub : ∀ p ∈ G', p ∈ Tup.zip xs₁ xs₂ ++ G' := fun _ hq => List.mem_append_right _ hq
          exact emitHoists_wf cont₁ cont₂ rest (b + h.ts.length)
            (envInsertTup env₁ b xs₁) (envInsertTup env₂ b xs₂) _ _
            (hG.weaken hsub) (hE.insertTup xs₁ xs₂ b)
            ((hT.weaken hsub).insert (TRel.freshGVals_rel xs₁ xs₂ b)) hcont

end

/-- Relational well-formedness preservation for `licmSweep` under any untrusted `HoistPlan`. -/
theorem licmSweep_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (GVal V₁) (GVal V₂)} {D : Ctx L₁ L₂}
    {e₁ : Expr (GVal V₁) L₁ rs} {e₂ : Expr (GVal V₂) L₂ rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {G' : Ctx V₁ V₂}, RelG G' G →
      ∀ b env₁ env₂ tbl₁ tbl₂ plan, EnvRel G' env₁ env₂ → RelT G' tbl₁ tbl₂ →
        Wf G' D (licmSweep b env₁ tbl₁ plan e₁) (licmSweep b env₂ tbl₂ plan e₂) := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop _ ih =>
    intro G' hG b env₁ env₂ tbl₁ tbl₂ plan hE hT
    cases hop with
    | @mk sig _ code args₁ args₂ hargs =>
      have hkey : tupGKey args₁ = tupGKey args₂ := TRel.gkey_eq hG hargs
      have hfind := hT.find_rel sig ts code (tupGKey args₂)
      rw [licmSweep_let, licmSweep_let, hkey]
      dsimp only
      generalize hfl1 : tbl₁.find sig ts code (tupGKey args₂) = r₁ at hfind
      generalize hfl2 : tbl₂.find sig ts code (tupGKey args₂) = r₂ at hfind
      cases hfind with
      | some hr => exact ih _ _ (hG.append_tup hr) b env₁ env₂ tbl₁ tbl₂ _ hE hT
      | none =>
        refine .let_ (.mk code (TRel.gout hG hargs)) fun xs₁ xs₂ => ?_
        have hsub : ∀ p ∈ G', p ∈ Tup.zip xs₁ xs₂ ++ G' := fun _ hq => List.mem_append_right _ hq
        exact ih _ _ (hG.freshGVals xs₁ xs₂ b) (b + ts.length)
          (envInsertTup env₁ b xs₁) (envInsertTup env₂ b xs₂) tbl₁ tbl₂ _
          (hE.insertTup xs₁ xs₂ b) (hT.weaken hsub)
  | roAddr sym _ ih =>
    intro G' hG b env₁ env₂ tbl₁ tbl₂ plan hE hT
    refine .roAddr sym fun v₁ v₂ => ?_
    have hsub : ∀ p ∈ G', p ∈ (⟨i64, v₁, v₂⟩ :: G') := fun _ hq => List.mem_cons_of_mem _ hq
    exact ih _ _ (hG.freshOne v₁ v₂ b) (b + 1) (env₁.insert b ⟨i64, v₁⟩) (env₂.insert b ⟨i64, v₂⟩)
      tbl₁ tbl₂ _ ((hE.weaken hsub).insert b List.mem_cons_self) (hT.weaken hsub)
  | fnAddr sym _ ih =>
    intro G' hG b env₁ env₂ tbl₁ tbl₂ plan hE hT
    refine .fnAddr sym fun v₁ v₂ => ?_
    have hsub : ∀ p ∈ G', p ∈ (⟨i64, v₁, v₂⟩ :: G') := fun _ hq => List.mem_cons_of_mem _ hq
    exact ih _ _ (hG.freshOne v₁ v₂ b) (b + 1) (env₁.insert b ⟨i64, v₁⟩) (env₂.insert b ⟨i64, v₂⟩)
      tbl₁ tbl₂ _ ((hE.weaken hsub).insert b List.mem_cons_self) (hT.weaken hsub)
  | load t ha _ ih =>
    intro G' hG b env₁ env₂ tbl₁ tbl₂ plan hE hT
    refine .load t (ha.gout hG) fun v₁ v₂ => ?_
    have hsub : ∀ p ∈ G', p ∈ (⟨t, v₁, v₂⟩ :: G') := fun _ hq => List.mem_cons_of_mem _ hq
    exact ih _ _ (hG.freshOne v₁ v₂ b) (b + 1) (env₁.insert b ⟨t, v₁⟩) (env₂.insert b ⟨t, v₂⟩)
      tbl₁ tbl₂ _ ((hE.weaken hsub).insert b List.mem_cons_self) (hT.weaken hsub)
  | store hv ha _ ih =>
    intro G' hG b env₁ env₂ tbl₁ tbl₂ plan hE hT
    exact .store (hv.gout hG) (ha.gout hG) (ih hG b env₁ env₂ tbl₁ tbl₂ _ hE hT)
  | call f hargs _ ih =>
    intro G' hG b env₁ env₂ tbl₁ tbl₂ plan hE hT
    refine .call f (TRel.gout hG hargs) fun xs₁ xs₂ => ?_
    have hsub : ∀ p ∈ G', p ∈ Tup.zip xs₁ xs₂ ++ G' := fun _ hq => List.mem_append_right _ hq
    exact ih _ _ (hG.freshGVals xs₁ xs₂ b) (b + _) (envInsertTup env₁ b xs₁)
      (envInsertTup env₂ b xs₂) tbl₁ tbl₂ _ (hE.insertTup xs₁ xs₂ b) (hT.weaken hsub)
  | callTable ctbl hidx hargs _ ih =>
    intro G' hG b env₁ env₂ tbl₁ tbl₂ plan hE hT
    refine .callTable ctbl (hidx.gout hG) (TRel.gout hG hargs) fun xs₁ xs₂ => ?_
    have hsub : ∀ p ∈ G', p ∈ Tup.zip xs₁ xs₂ ++ G' := fun _ hq => List.mem_append_right _ hq
    exact ih _ _ (hG.freshGVals xs₁ xs₂ b) (b + _) (envInsertTup env₁ b xs₁)
      (envInsertTup env₂ b xs₂) tbl₁ tbl₂ _ (hE.insertTup xs₁ xs₂ b) (hT.weaken hsub)
  | callInd hfn hargs _ ih =>
    intro G' hG b env₁ env₂ tbl₁ tbl₂ plan hE hT
    refine .callInd (hfn.gout hG) (TRel.gout hG hargs) fun xs₁ xs₂ => ?_
    have hsub : ∀ p ∈ G', p ∈ Tup.zip xs₁ xs₂ ++ G' := fun _ hq => List.mem_append_right _ hq
    exact ih _ _ (hG.freshGVals xs₁ xs₂ b) (b + _) (envInsertTup env₁ b xs₁)
      (envInsertTup env₂ b xs₂) tbl₁ tbl₂ _ (hE.insertTup xs₁ xs₂ b) (hT.weaken hsub)
  | stackalloc size align _ _ ihb ihk =>
    intro G' hG b env₁ env₂ tbl₁ tbl₂ plan hE hT
    refine .stackalloc size align (fun p₁ p₂ d₁ d₂ => ?_) (fun xs₁ xs₂ => ?_)
    · have hsub : ∀ p ∈ G', p ∈ (⟨i64, p₁, p₂⟩ :: G') := fun _ hq => List.mem_cons_of_mem _ hq
      exact ihb _ _ d₁ d₂ (hG.freshOne p₁ p₂ b) (b + 1) (env₁.insert b ⟨i64, p₁⟩)
        (env₂.insert b ⟨i64, p₂⟩) tbl₁ tbl₂ _
        ((hE.weaken hsub).insert b List.mem_cons_self) (hT.weaken hsub)
    · have hsub : ∀ p ∈ G', p ∈ Tup.zip xs₁ xs₂ ++ G' := fun _ hq => List.mem_append_right _ hq
      exact ihk _ _ (hG.freshGVals xs₁ xs₂ b) (b + _) (envInsertTup env₁ b xs₁)
        (envInsertTup env₂ b xs₂) tbl₁ tbl₂ _ (hE.insertTup xs₁ xs₂ b) (hT.weaken hsub)
  | jnz hc _ _ iht ihe =>
    intro G' hG b env₁ env₂ tbl₁ tbl₂ plan hE hT
    exact .jnz (hc.gout hG) (iht hG b env₁ env₂ tbl₁ tbl₂ _ hE hT)
      (ihe hG b env₁ env₂ tbl₁ tbl₂ _ hE hT)
  | jump hj hargs =>
    intro G' hG _ _ _ _ _ _ _ _
    exact .jump hj (TRel.gout hG hargs)
  | ret hvs =>
    intro G' hG _ _ _ _ _ _ _ _
    exact .ret (TRel.gout hG hvs)
  | exit f hargs =>
    intro G' hG _ _ _ _ _ _ _ _
    exact .exit f (TRel.gout hG hargs)
  | hlt =>
    intro _ _ _ _ _ _ _ _ _ _
    exact .hlt
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro G' hG b env₁ env₂ tbl₁ tbl₂ plan hE hT
    dsimp only [licmSweep]
    refine emitHoists_wf _ _ _ b env₁ env₂ tbl₁ tbl₂ hG hE hT
      fun b' G'' env₁' env₂' tbl₁' tbl₂' hG' hE' hT' => ?_
    refine .group (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => ?_)
      (fun Js₁ Js₂ => ihk Js₁ Js₂ hG' b' env₁' env₂' tbl₁' tbl₂' _ hE' hT')
    rw [licmSweepB_get_eq, licmSweepB_get_eq]
    have hsub : ∀ p ∈ G'', p ∈ Tup.zip xs₁ xs₂ ++ G'' := fun _ hq => List.mem_append_right _ hq
    exact ihb Js₁ Js₂ i _ _ (hG'.freshGVals xs₁ xs₂ b') (b' + _)
      (envInsertTup env₁' b' xs₁) (envInsertTup env₂' b' xs₂) tbl₁' tbl₂' _
      (hE'.insertTup xs₁ xs₂ b') (hT'.weaken hsub)

/-! ## `supportsSource` preservation (`Func.licm_supportsSource`) -/

/-- Check that a hoisted op's `OpCode` is supported by `target`. -/
def HoistOp.supports (target : LegalTarget) (h : HoistOp) : Bool :=
  target.supportsOpCode h.code

mutual
/-- Check that every hoisted op in `HoistPlan` is supported by `target`. -/
def HoistPlan.supports (target : LegalTarget) : HoistPlan → Bool
  | .leaf => true
  | .node1 k => k.supports target
  | .node2 t e => t.supports target && e.supports target
  | .groupNode hs bs k =>
    hs.all (HoistOp.supports target) && bs.supports target && k.supports target

/-- Block-list companion of `HoistPlan.supports`. -/
def HoistBlocks.supports (target : LegalTarget) : HoistBlocks → Bool
  | .nil => true
  | .cons h t => h.supports target && t.supports target
end

private theorem HoistBlocks.supports_get {target : LegalTarget} :
    {sig : List (List Ty)} → {ts : List Ty} → (bs : HoistBlocks) → (i : Member ts sig) →
    bs.supports target = true → (bs.get i).supports target = true
  | _ :: _, _, .nil, _, _ => rfl
  | _ :: _, _, .cons _ _, .here, h => (Bool.and_eq_true _ _ ▸ h).1
  | _ :: _, _, .cons _ pt, .there i, h =>
    HoistBlocks.supports_get pt i (Bool.and_eq_true _ _ ▸ h).2

mutual
private theorem scanTFlat_supports (target : LegalTarget) {rs : List Ty} :
    (tf : TFlat rs) → (senv : List (Option Nat)) → (rt : Licm.ReachTree) → (st : Licm.ScanState) →
    tf.supportsSource target = true →
    st.hoistsRev.all (HoistOp.supports target) = true →
    (Licm.scanTFlat senv rt tf st).hoistsRev.all (HoistOp.supports target) = true
  | .let_ op k, senv, rt, st, hsupp, hacc => by
    simp only [TFlat.supportsSource, Bool.and_eq_true] at hsupp
    dsimp only [Licm.scanTFlat]
    cases rt <;> dsimp only <;>
    · split
      · split
        · split
          · exact scanTFlat_supports target k _ _ st hsupp.2 hacc
          · split
            · refine scanTFlat_supports target k _ _ _ hsupp.2 ?_
              simp only [List.all_cons, Bool.and_eq_true]
              exact ⟨hsupp.1, hacc⟩
            · exact scanTFlat_supports target k _ _ st hsupp.2 hacc
        · exact scanTFlat_supports target k _ _ st hsupp.2 hacc
      · exact scanTFlat_supports target k _ _ st hsupp.2 hacc
  | .roAddr _ k, senv, rt, st, hsupp, hacc => by
    dsimp only [TFlat.supportsSource] at hsupp
    exact scanTFlat_supports target k _ _ st hsupp hacc
  | .fnAddr _ _, _, _, _, hsupp, _ => by
    dsimp only [TFlat.supportsSource] at hsupp; cases hsupp
  | .load _ _ k, senv, rt, st, hsupp, hacc => by
    simp only [TFlat.supportsSource, Bool.and_eq_true] at hsupp
    exact scanTFlat_supports target k _ _ st hsupp.2 hacc
  | .store _ _ k, senv, rt, st, hsupp, hacc => by
    simp only [TFlat.supportsSource, Bool.and_eq_true] at hsupp
    exact scanTFlat_supports target k _ _ st hsupp.2 hacc
  | .call _ _ _ k _, senv, rt, st, hsupp, hacc => by
    simp only [TFlat.supportsSource, Bool.and_eq_true] at hsupp
    exact scanTFlat_supports target k _ _ st hsupp.2 hacc
  | .stackalloc _ _ _ _ k, senv, rt, st, hsupp, hacc => by
    simp only [TFlat.supportsSource, Bool.and_eq_true] at hsupp
    exact scanTFlat_supports target k _ _ st hsupp.2 hacc
  | .jnz _ t e, senv, rt, st, hsupp, hacc => by
    simp only [TFlat.supportsSource, Bool.and_eq_true] at hsupp
    dsimp only [Licm.scanTFlat]
    exact scanTFlat_supports target e senv _ _ hsupp.2
      (scanTFlat_supports target t senv _ st hsupp.1 hacc)
  | .jump _ _, _, _, _, _, hacc | .ret _, _, _, _, _, hacc
  | .exit _ _, _, _, _, _, hacc | .hlt, _, _, _, _, hacc => hacc
  | .group bodies k, senv, rt, st, hsupp, hacc => by
    simp only [TFlat.supportsSource, Bool.and_eq_true] at hsupp
    dsimp only [Licm.scanTFlat]
    exact scanTFlat_supports target k senv _ _ hsupp.2
      (scanTBlocksAll_supports target bodies senv _ st hsupp.1.2 hacc)

private theorem scanTBlocksAll_supports (target : LegalTarget) {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → (senv : List (Option Nat)) →
    (rbs : Licm.ReachBlocks) → (st : Licm.ScanState) →
    tb.supportsSource target = true →
    st.hoistsRev.all (HoistOp.supports target) = true →
    (Licm.scanTBlocksAll senv rbs tb st).hoistsRev.all (HoistOp.supports target) = true
  | _, .nil, _, _, _, _, hacc => hacc
  | _ :: _, .cons b bs, senv, rbs, st, hsupp, hacc => by
    simp only [TBlocks.supportsSource, Bool.and_eq_true] at hsupp
    simp only [Licm.scanTBlocksAll]
    exact scanTBlocksAll_supports target bs senv _ _ hsupp.2
      (scanTFlat_supports target b _ _ st hsupp.1.2 hacc)
end

private theorem scanLoopBlocks_supports (target : LegalTarget) (loopMask : List Nat)
    {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → (senv : List (Option Nat)) →
    (rbs : Licm.ReachBlocks) → (st : Licm.ScanState) →
    tb.supportsSource target = true →
    st.hoistsRev.all (HoistOp.supports target) = true →
    (Licm.scanLoopBlocks loopMask senv rbs tb st).hoistsRev.all (HoistOp.supports target) = true
  | [], .nil, _, _, _, _, hacc => hacc
  | _ :: _, .cons b bs, senv, rbs, st, hsupp, hacc => by
    simp only [TBlocks.supportsSource, Bool.and_eq_true] at hsupp
    cases rbs <;> (
      refine scanLoopBlocks_supports target loopMask bs senv _ _ hsupp.2 ?_
      split
      · exact scanTFlat_supports target b _ _ st hsupp.1.2 hacc
      · exact hacc)

mutual
private theorem analyzeTFlat_supports (target : LegalTarget) {rs : List Ty} :
    (tf : TFlat rs) → (next : Nat) → (env : List Nat) → (tbl : Licm.PlanTbl) →
    tf.supportsSource target = true →
    (Licm.analyzeTFlat next env tbl tf).supports target = true
  | .let_ _ k, next, env, tbl, hsupp => by
    simp only [TFlat.supportsSource, Bool.and_eq_true] at hsupp
    simp only [Licm.analyzeTFlat]
    split <;> exact analyzeTFlat_supports target k _ _ tbl hsupp.2
  | .roAddr _ k, next, env, tbl, hsupp => by
    dsimp only [TFlat.supportsSource] at hsupp
    exact analyzeTFlat_supports target k _ _ tbl hsupp
  | .fnAddr _ _, _, _, _, hsupp => by
    dsimp only [TFlat.supportsSource] at hsupp; cases hsupp
  | .load _ _ k, next, env, tbl, hsupp => by
    simp only [TFlat.supportsSource, Bool.and_eq_true] at hsupp
    exact analyzeTFlat_supports target k _ _ tbl hsupp.2
  | .store _ _ k, next, env, tbl, hsupp => by
    simp only [TFlat.supportsSource, Bool.and_eq_true] at hsupp
    exact analyzeTFlat_supports target k _ _ tbl hsupp.2
  | .call _ _ _ k _, next, env, tbl, hsupp => by
    simp only [TFlat.supportsSource, Bool.and_eq_true] at hsupp
    exact analyzeTFlat_supports target k _ _ tbl hsupp.2
  | .stackalloc _ _ _ body k, next, env, tbl, hsupp => by
    simp only [TFlat.supportsSource, Bool.and_eq_true] at hsupp
    simp only [Licm.analyzeTFlat, HoistPlan.supports, Bool.and_eq_true]
    exact ⟨analyzeTFlat_supports target body _ _ tbl hsupp.1.2,
           analyzeTFlat_supports target k _ _ tbl hsupp.2⟩
  | .jnz _ t e, next, env, tbl, hsupp => by
    simp only [TFlat.supportsSource, Bool.and_eq_true] at hsupp
    simp only [Licm.analyzeTFlat, HoistPlan.supports, Bool.and_eq_true]
    exact ⟨analyzeTFlat_supports target t next env tbl hsupp.1,
           analyzeTFlat_supports target e next env tbl hsupp.2⟩
  | .jump _ _, _, _, _, _ | .ret _, _, _, _, _ | .exit _ _, _, _, _, _ | .hlt, _, _, _, _ => rfl
  | .group bodies k, next, env, tbl, hsupp => by
    simp only [TFlat.supportsSource, Bool.and_eq_true] at hsupp
    simp only [Licm.analyzeTFlat]
    split
    · simp only [HoistPlan.supports, List.all_nil, Bool.true_and, Bool.and_eq_true]
      exact ⟨analyzeTBlocks_supports target bodies next env tbl hsupp.1.2,
             analyzeTFlat_supports target k next env tbl hsupp.2⟩
    · simp only [HoistPlan.supports, Bool.and_eq_true]
      have hhs := scanLoopBlocks_supports target (Licm.computeLoopMask bodies) bodies
        (env.map some) (Licm.buildReachB (Licm.computeLoopMask bodies) bodies).2
        ⟨next, tbl, []⟩ hsupp.1.2 rfl
      refine ⟨⟨?_, analyzeTBlocks_supports target bodies _ env _ hsupp.1.2⟩,
        analyzeTFlat_supports target k _ env _ hsupp.2⟩
      simpa [List.all_reverse] using hhs

private theorem analyzeTBlocks_supports (target : LegalTarget) {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → (next : Nat) → (env : List Nat) →
    (tbl : Licm.PlanTbl) → tb.supportsSource target = true →
    (Licm.analyzeTBlocks next env tbl tb).supports target = true
  | _, .nil, _, _, _, _ => rfl
  | _, .cons b bs, next, env, tbl, hsupp => by
    simp only [TBlocks.supportsSource, Bool.and_eq_true] at hsupp
    simp only [Licm.analyzeTBlocks, HoistBlocks.supports, Bool.and_eq_true]
    exact ⟨analyzeTFlat_supports target b _ _ tbl hsupp.1.2,
           analyzeTBlocks_supports target bs next env tbl hsupp.2⟩
end

private theorem emitHoists_supportsSource (target : LegalTarget) {rs : List Ty}
    (cont : Nat → VEnv K → GvnTbl K → Expr K KL rs) :
    ∀ (hoists : List HoistOp) (b nv nl : Nat) (env : VEnv K) (tbl : GvnTbl K),
      hoists.all (HoistOp.supports target) = true →
      (∀ b' nv' env' tbl', (toTFlat (cont b' env' tbl') nv' nl).supportsSource target = true) →
      (toTFlat (emitHoists hoists b env tbl cont) nv nl).supportsSource target = true
  | [], b, nv, _, env, tbl, _, hcont => hcont b nv env tbl
  | h :: rest, b, nv, nl, env, tbl, hhs, hcont => by
    simp only [List.all_cons, Bool.and_eq_true] at hhs
    dsimp only [emitHoists]
    cases h.code.isLicmPure with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact emitHoists_supportsSource target cont rest b nv nl env tbl hhs.2 hcont
    | true =>
      simp only [↓reduceIte]
      cases tbl.find h.sig h.ts h.code h.args with
      | some _ =>
        exact emitHoists_supportsSource target cont rest b nv nl env tbl hhs.2 hcont
      | none =>
        cases resolveArgs env h.args with
        | none =>
          exact emitHoists_supportsSource target cont rest b nv nl env tbl hhs.2 hcont
        | some _ =>
          dsimp only [toTFlat, TFlat.supportsSource]; simp only [Bool.and_eq_true]
          exact ⟨hhs.1,
            emitHoists_supportsSource target cont rest (b + h.ts.length) (nv + h.ts.length) nl
              _ _ hhs.2 hcont⟩

private theorem HoistPlan.supports_node1 {target : LegalTarget} {plan : HoistPlan}
    (hplan : plan.supports target = true) :
    (match plan with | .node1 p => p | _ => .leaf).supports target = true := by
  cases plan <;> simp [HoistPlan.supports] at hplan ⊢; exact hplan

private theorem licmSweep_supportsSource (target : LegalTarget) {rs : List Ty}
    {G : Ctx K (GVal K)} {D : Ctx KL KL}
    {e₁ : Expr K KL rs} {e₂ : Expr (GVal K) KL rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ b env tbl plan nv₁ nl₁ nv₂ nl₂,
      (toTFlat e₁ nv₁ nl₁).supportsSource target = true →
      plan.supports target = true →
      (toTFlat (licmSweep b env tbl plan e₂) nv₂ nl₂).supportsSource target = true := by
  induction hwf using Wf.induct with
  | @let_ _ _ ts op₁ op₂ _ _ hop _ ih =>
    intro b env tbl plan nv₁ nl₁ nv₂ nl₂ hsupp hplan
    cases hop with
    | mk code _ =>
      simp only [t_step_simp] at hsupp
      rw [licmSweep_let]
      dsimp only
      have hp' := HoistPlan.supports_node1 hplan
      cases tbl.find _ ts code (tupGKey _) with
      | some cached =>
        exact ih (Tup.levels ts nv₁) cached b env tbl _ (nv₁ + ts.length) nl₁ nv₂ nl₂ hsupp.2 hp'
      | none =>
        simp only [t_step_simp]
        exact ⟨hsupp.1,
          ih (Tup.levels ts nv₁) (freshGVals ts (Tup.levels ts nv₂) b)
            (b + ts.length) _ tbl _ (nv₁ + ts.length) nl₁ (nv₂ + ts.length) nl₂ hsupp.2 hp'⟩
  | roAddr _ _ ih =>
    intro b env tbl plan nv₁ nl₁ nv₂ nl₂ hsupp hplan
    dsimp only [licmSweep]; simp only [t_step_simp] at hsupp ⊢
    exact ih nv₁ (nv₂, b) (b + 1) _ tbl _ (nv₁ + 1) nl₁ (nv₂ + 1) nl₂ hsupp
      (HoistPlan.supports_node1 hplan)
  | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ _ _ hsupp _; simp only [t_step_simp] at hsupp; cases hsupp
  | load _ _ _ ih =>
    intro b env tbl plan nv₁ nl₁ nv₂ nl₂ hsupp hplan
    dsimp only [licmSweep]; simp only [t_step_simp] at hsupp ⊢
    exact ⟨hsupp.1, ih nv₁ (nv₂, b) (b + 1) _ tbl _ (nv₁ + 1) nl₁ (nv₂ + 1) nl₂ hsupp.2
      (HoistPlan.supports_node1 hplan)⟩
  | store _ _ _ ih =>
    intro b env tbl plan nv₁ nl₁ nv₂ nl₂ hsupp hplan
    dsimp only [licmSweep]; simp only [t_step_simp] at hsupp ⊢
    exact ⟨hsupp.1, ih b env tbl _ nv₁ nl₁ nv₂ nl₂ hsupp.2 (HoistPlan.supports_node1 hplan)⟩
  | call _ _ _ ih =>
    intro b env tbl plan nv₁ nl₁ nv₂ nl₂ hsupp hplan
    dsimp only [licmSweep]; simp only [t_step_simp] at hsupp ⊢
    exact ⟨hsupp.1,
      ih (Tup.levels _ nv₁) (freshGVals _ (Tup.levels _ nv₂) b) (b + _) _ tbl _
        (nv₁ + _) nl₁ (nv₂ + _) nl₂ hsupp.2 (HoistPlan.supports_node1 hplan)⟩
  | callTable _ _ _ _ _ | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ hsupp _
    dsimp only [toTFlat] at hsupp; simp only [t_step_simp] at hsupp; cases hsupp
  | @stackalloc _ _ _ _ ts _ _ _ _ _ _ ihb ihk =>
    intro b env tbl plan nv₁ nl₁ nv₂ nl₂ hsupp hplan
    simp only [t_step_simp] at hsupp
    have hp2 :
        let p := match plan with | .node2 pt pe => (pt, pe) | _ => (.leaf, .leaf)
        p.1.supports target = true ∧ p.2.supports target = true := by
      cases plan <;> simp only [HoistPlan.supports, Bool.and_eq_true] at hplan ⊢
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
      · exact hplan
      · exact ⟨trivial, trivial⟩
    dsimp only [licmSweep]; simp only [t_step_simp]
    exact ⟨hsupp.1,
      ihb nv₁ (nv₂, b) 0 0 (b + 1) _ tbl _ (nv₁ + 1) 1 (nv₂ + 1) 1 hsupp.2.1 hp2.1,
      ihk (Tup.levels ts nv₁) (freshGVals ts (Tup.levels ts nv₂) b) (b + ts.length) _ tbl _
        (nv₁ + ts.length) nl₁ (nv₂ + ts.length) nl₂ hsupp.2.2 hp2.2⟩
  | jnz _ _ _ iht ihe =>
    intro b env tbl plan nv₁ nl₁ nv₂ nl₂ hsupp hplan
    simp only [t_step_simp] at hsupp
    have hp2 :
        let p := match plan with | .node2 pt pe => (pt, pe) | _ => (.leaf, .leaf)
        p.1.supports target = true ∧ p.2.supports target = true := by
      cases plan <;> simp only [HoistPlan.supports, Bool.and_eq_true] at hplan ⊢
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
      · exact hplan
      · exact ⟨trivial, trivial⟩
    dsimp only [licmSweep]; simp only [t_step_simp]
    exact ⟨iht b env tbl _ nv₁ nl₁ nv₂ nl₂ hsupp.1 hp2.1,
           ihe b env tbl _ nv₁ nl₁ nv₂ nl₂ hsupp.2 hp2.2⟩
  | jump _ _ =>
    intro _ _ _ _ _ _ _ _ hsupp _; exact hsupp
  | ret _ =>
    intro _ _ _ _ _ _ _ _ hsupp _; exact hsupp
  | exit _ _ =>
    intro _ _ _ _ _ _ _ _ hsupp _; exact hsupp
  | hlt =>
    intro _ _ _ _ _ _ _ _ _ _; rfl
  | @group _ _ sig b₁ b₂ _ _ _ _ ihb ihk =>
    intro b env tbl plan nv₁ nl₁ nv₂ nl₂ hsupp hplan
    dsimp only [toTFlat, TFlat.supportsSource] at hsupp; simp only [Bool.and_eq_true] at hsupp
    have hpg :
        let p := match plan with | .groupNode hs bsP kP => (hs, bsP, kP) | _ => ([], .nil, .leaf)
        p.1.all (HoistOp.supports target) = true ∧ p.2.1.supports target = true ∧
          p.2.2.supports target = true := by
      cases plan <;> simp only [HoistPlan.supports, Bool.and_eq_true] at hplan ⊢
      · exact ⟨rfl, rfl, trivial⟩
      · exact ⟨rfl, rfl, trivial⟩
      · exact ⟨rfl, rfl, trivial⟩
      · exact ⟨hplan.1.1, hplan.1.2, hplan.2⟩
    dsimp only [licmSweep]
    refine emitHoists_supportsSource target _ _ b nv₂ nl₂ env tbl hpg.1 fun b' nv' env' tbl' => ?_
    dsimp only [toTFlat, TFlat.supportsSource]; simp only [Bool.and_eq_true]
    refine ⟨⟨hsupp.1.1, toTBlocks_supportsSource_of_get target nv' (nl₂ + sig.length) _ hsupp.1.1
      fun {ts} i => ?_⟩,
      ihk (Tup.levels sig nl₁) (Tup.levels sig nl₂) b' env' tbl' _ nv₁ (nl₁ + sig.length)
        nv' (nl₂ + sig.length) hsupp.2 hpg.2.2⟩
    rw [licmSweepB_get_eq]
    exact ihb (Tup.levels sig nl₁) (Tup.levels sig nl₂) i
      (Tup.levels ts nv₁) (freshGVals ts (Tup.levels ts nv') b')
      (b' + ts.length) (envInsertTup env' b' (Tup.levels ts nv')) tbl' _
      (nv₁ + ts.length) (nl₁ + sig.length) (nv' + ts.length) (nl₂ + sig.length)
      (toTBlocks_supportsSource_get target nv₁ (nl₁ + sig.length) (b₁ (Tup.levels sig nl₁))
        hsupp.1.2 i)
      (HoistBlocks.supports_get _ i hpg.2.1)

/-! ## Pure-pass closed-function theorems (`Func.licmPure_*`) -/

/-- `Func.licmPure` preserves relational well-formedness. -/
theorem Func.licmPure_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.licmPure f).Wf := by
  dsimp only [Func.licmPure]
  split
  · intro V₁ V₂ L₁ L₂ xs₁ xs₂
    have hwf := hf (GVal V₁) (GVal V₂) L₁ L₂ (freshGVals as xs₁ 0) (freshGVals as xs₂ 0)
    have hrel : RelG (Tup.zip xs₁ xs₂)
        (Tup.zip (freshGVals as xs₁ 0) (freshGVals as xs₂ 0)) := by
      simpa using RelG.freshGVals (G := []) (G' := []) (fun _ hp => nomatch hp) xs₁ xs₂ 0
    have hE : EnvRel (Tup.zip xs₁ xs₂) (envInsertTup .empty 0 xs₁) (envInsertTup .empty 0 xs₂) := by
      simpa using EnvRel.insertTup (G' := []) EnvRel.empty xs₁ xs₂ 0
    exact licmSweep_wf hwf hrel as.length _ _ .empty .empty _ hE RelT.empty
  · exact hf

/-- `Func.licmPure` refines function contracts. -/
theorem Func.licmPure_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.licmPure f) xs m Q X := by
  dsimp only [Func.licmPure]
  split
  · have hwf := hf (GVal Val) Val Cont Cont (freshGVals as xs 0) xs
    let ρ0 : FEnv := fun _ _ => default
    have hgood : GoodG (fupdTup ρ0 0 xs) as.length (Tup.zip (freshGVals as xs 0) xs) := by
      simpa using GoodG.freshGVals (ρ := ρ0) (b := 0) (G := []) (fun _ hp => nomatch hp) xs
    have hE : EnvWp (fupdTup ρ0 0 xs) as.length (envInsertTup .empty 0 xs) := by
      simpa using EnvWp.insertTup (EnvWp.empty ρ0 0) xs
    exact licmSweep_wp hwf (fun _ hp => nomatch hp) as.length _ _ .empty _ hgood hE
      (GoodT.empty _ _) m h
  · exact h

/-- `Func.licmPure` preserves `Func.supportsSource target` for any `LegalTarget` and `f.Wf`. -/
theorem Func.licmPure_supportsSource (target : LegalTarget) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) (hsupp : f.supportsSource target = true) :
    (Func.licmPure f).supportsSource target = true := by
  dsimp only [Func.licmPure]
  split
  · simp only [Func.supportsSource, Bool.and_eq_true] at hsupp ⊢
    refine ⟨hsupp.1, ?_⟩
    have hplan : (Licm.buildHoistPlan as.length (reifyFunc f)).supports target = true :=
      analyzeTFlat_supports target (reifyFunc f) as.length (Licm.pushLevels as.length 0 [])
        .empty hsupp.2
    exact licmSweep_supportsSource target
      (hf K (GVal K) KL KL (Tup.levels as 0) (freshGVals as (Tup.levels as 0) 0))
      as.length (envInsertTup .empty 0 (Tup.levels as 0)) .empty _ as.length 0 as.length 0
      hsupp.2 hplan
  · exact hsupp

/-- `Func.licm` preserves relational well-formedness. -/
theorem Func.licm_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) : (Func.licm f).Wf := by
  dsimp only [Func.licm]
  have hf1 : f.licmPure.Wf := Func.licmPure_wf hf
  split
  · exact Func.licmPure_wf (roSweepFunc_wf hf1)
  · exact hf1

/-- `Func.licm` refines function contracts: any source contract holds on `Func.licm f`. -/
theorem Func.licm_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.licm f) xs m Q X := by
  dsimp only [Func.licm]
  have hf1 : f.licmPure.Wf := Func.licmPure_wf hf
  have hs1 : Func.spec Γ f.licmPure xs m Q X := Func.licmPure_spec hf h
  split
  · exact Func.licmPure_spec (roSweepFunc_wf hf1)
      (roSweepFunc_spec hf1 (fun c hp args => OpCode.isLicmPure_spec c hp args) hs1)
  · exact hs1

/-- `Func.licm` preserves `Func.supportsSource target` for any `LegalTarget` and well-formed `f`. -/
theorem Func.licm_supportsSource (target : LegalTarget) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) (hsupp : f.supportsSource target = true) :
    (Func.licm f).supportsSource target = true := by
  dsimp only [Func.licm]
  have hf1 : f.licmPure.Wf := Func.licmPure_wf hf
  have hs1 : f.licmPure.supportsSource target = true :=
    Func.licmPure_supportsSource target hf hsupp
  split
  · exact Func.licmPure_supportsSource target (roSweepFunc_wf hf1)
      (roSweepFunc_supportsSource target hf1 hs1)
  · exact hs1

/-- `Fn.licm` preserves relational well-formedness. -/
theorem Fn.licm_wf {fn : Fn} (hf : fn.Wf) : (Fn.licm fn).Wf :=
  Func.licm_wf hf

/-- `Fn.licm` refines function contracts. -/
theorem Fn.licm_spec {fn : Fn} (hf : fn.Wf) {Γ : Env}
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Func.spec Γ fn.body xs m Q X) : Func.spec Γ (Fn.licm fn).body xs m Q X :=
  Func.licm_spec hf h

end LeanQbe.T
