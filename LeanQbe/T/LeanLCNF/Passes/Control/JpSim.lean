module

public import LeanQbe.T.LeanLCNF.Passes.Control.FloatLet
public import LeanQbe.T.LeanLCNF.Passes.Control.JpAnyOk

/-!
# Join-Point `LExprSem` Simulation Relation, `UnusedJpElim`, and Renaming Foundation (`JpSim`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes.Control

open LeanQbe.T
open LeanQbe.T.Frontend.C0
  (LExpr LVar LArg LOp LFlatCtx TFlatFn VEnv JEnv evalArgs lBlockIds lBlockSig)
open LeanQbe.T.LeanLCNF

mutual
/-- Count free `.jmp j` occurrences in `LcCode` (respecting shadowing by inner `.jp j`). -/
@[expose] def countJmp (j : Nat) : LcCode → Nat
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ k | .dec _ _ _ k | .del _ k => countJmp j k
  | .jp j' _ b k => if j == j' then 0 else countJmp j b + countJmp j k
  | .jmp j' _ => if j == j' then 1 else 0
  | .cases _ alts => countJmpAlts j alts
  | .ret _ | .unreach => 0

@[expose] def countJmpAlts (j : Nat) : List (LcPat × LcCode) → Nat
  | [] => 0
  | (_, b) :: rest => countJmp j b + countJmpAlts j rest
end

/-- Max variable ID referenced in `a : LcArg`. -/
@[expose] def maxIdArg : LcArg → Nat
  | .erased => 0
  | .var x => x

/-- Max variable ID referenced in `as : List LcArg`. -/
@[expose] def maxIdArgs : List LcArg → Nat
  | [] => 0
  | a :: as => Nat.max (maxIdArg a) (maxIdArgs as)

/-- Max variable ID referenced in `v : LcVal`. -/
@[expose] def maxIdVal : LcVal → Nat
  | .lit _ | .erased => 0
  | .ap f as => Nat.max f (maxIdArgs as)
  | .ctor _ as | .fap _ as | .pap _ as => maxIdArgs as
  | .oproj _ z | .uproj _ z | .sproj _ _ z | .reset _ z
  | .box _ z | .unbox z | .isShared z => z
  | .reuse z _ _ as => Nat.max z (maxIdArgs as)

/-- Max parameter ID bound in `ps : List LcParam`. -/
@[expose] def maxIdParams : List LcParam → Nat
  | [] => 0
  | p :: ps => Nat.max p.id (maxIdParams ps)

mutual
/-- Max variable or join-point ID occurring anywhere (bound or free) in `LcCode`. -/
@[expose] def maxIdCode : LcCode → Nat
  | .let_ x _ v k => Nat.max x (Nat.max (maxIdVal v) (maxIdCode k))
  | .jp j ps b k => Nat.max j (Nat.max (maxIdParams ps) (Nat.max (maxIdCode b) (maxIdCode k)))
  | .jmp j as => Nat.max j (maxIdArgs as)
  | .cases x alts => Nat.max x (maxIdAlts alts)
  | .ret a => maxIdArg a
  | .unreach => 0
  | .oset x _ y k => Nat.max x (Nat.max (maxIdArg y) (maxIdCode k))
  | .uset x _ y k | .sset x _ _ y _ k => Nat.max x (Nat.max y (maxIdCode k))
  | .setTag x _ k | .inc x _ _ k | .dec x _ _ k | .del x k => Nat.max x (maxIdCode k)

@[expose] def maxIdAlts : List (LcPat × LcCode) → Nat
  | [] => 0
  | (_, b) :: rest => Nat.max (maxIdCode b) (maxIdAlts rest)
end

mutual
/-- Does `code` read `(c.var x).2` beyond `.width` (true only at `.cases x`, `.inc x`, `.dec x`)? -/
@[expose] def codeReadsExactTy (x : Nat) : LcCode → Bool
  | .let_ y _ _ k => if x == y then false else codeReadsExactTy x k
  | .jp _ ps b k =>
    (if paramsBindVar x ps then false else codeReadsExactTy x b) || codeReadsExactTy x k
  | .jmp _ _ | .ret _ | .unreach => false
  | .cases y alts => (x == y) || altsReadExactTy x alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .del _ k => codeReadsExactTy x k
  | .inc y _ _ k | .dec y _ _ k => (x == y) || codeReadsExactTy x k

@[expose] def altsReadExactTy (x : Nat) : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeReadsExactTy x b || altsReadExactTy x rest
end

mutual
/-- Does any `.let_` or `.jp` parameter binder inside `code` bind variable ID `x`? -/
@[expose] def codeBindsVar (x : Nat) : LcCode → Bool
  | .let_ y _ _ k => (x == y) || codeBindsVar x k
  | .jp _ ps b k => paramsBindVar x ps || codeBindsVar x b || codeBindsVar x k
  | .cases _ alts => altsBindVar x alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeBindsVar x k
  | .jmp _ _ | .ret _ | .unreach => false

@[expose] def altsBindVar (x : Nat) : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeBindsVar x b || altsBindVar x rest
end

/-- Are the parameter IDs in `ps` pairwise distinct? -/
@[expose] def paramsDistinct : List LcParam → Bool
  | [] => true
  | p :: ps => !paramsBindVar p.id ps && paramsDistinct ps

/-! ## 2. Alpha-Renaming, Variable Substitution, and `jpInline` Pass -/

/-- Apply variable renaming table `σ` (identity outside `σ`). -/
@[expose] def renVar (σ : List (Nat × Nat)) (x : Nat) : Nat :=
  (σ.lookup x).getD x

/-- Apply join-point renaming table `τ` (identity outside `τ`). -/
@[expose] def renJp (τ : List (Nat × Nat)) (j : Nat) : Nat :=
  (τ.lookup j).getD j

/-- Rename a variable operand under `σ`. -/
@[expose] def renArg (σ : List (Nat × Nat)) : LcArg → LcArg
  | .erased => .erased
  | .var x => .var (renVar σ x)

/-- Rename an operand list under `σ`. -/
@[expose] def renArgs (σ : List (Nat × Nat)) : List LcArg → List LcArg
  | [] => []
  | a :: as => renArg σ a :: renArgs σ as

/-- Rename all variable references in `LcVal` under `σ`. -/
@[expose] def renVal (σ : List (Nat × Nat)) : LcVal → LcVal
  | .lit l => .lit l
  | .erased => .erased
  | .ap f as => .ap (renVar σ f) (renArgs σ as)
  | .ctor ci as => .ctor ci (renArgs σ as)
  | .oproj i z => .oproj i (renVar σ z)
  | .uproj i z => .uproj i (renVar σ z)
  | .sproj n off z => .sproj n off (renVar σ z)
  | .fap f as => .fap f (renArgs σ as)
  | .pap f as => .pap f (renArgs σ as)
  | .reset n z => .reset n (renVar σ z)
  | .reuse z ci upd as => .reuse (renVar σ z) ci upd (renArgs σ as)
  | .box t z => .box t (renVar σ z)
  | .unbox z => .unbox (renVar σ z)
  | .isShared z => .isShared (renVar σ z)

/-- Assign fresh parameter IDs `next, next + 1, ...` to `ps`, returning `(ps', σ', next')`. -/
@[expose] def freshParams (σ : List (Nat × Nat)) (next : Nat) :
    List LcParam → List LcParam × List (Nat × Nat) × Nat
  | [] => ([], σ, next)
  | p :: ps =>
    let p' : LcParam := { p with id := next }
    let (ps', σ', next') := freshParams ((p.id, next) :: σ) (next + 1) ps
    (p' :: ps', σ', next')

mutual
/-- Alpha-rename every bound variable and inner join point of `code` to fresh IDs `≥ next`. -/
@[expose] def alphaRenameCode (σ τ : List (Nat × Nat)) (next : Nat) : LcCode → LcCode × Nat
  | .let_ x ty v k =>
    let v' := renVal σ v
    let (k', next') := alphaRenameCode ((x, next) :: σ) τ (next + 1) k
    (.let_ next ty v' k', next')
  | .jp j ps b k =>
    let j' := next
    let τ' := (j, j') :: τ
    let (ps', σb, next1) := freshParams σ (next + 1) ps
    let (b', next2) := alphaRenameCode σb τ' next1 b
    let (k', next3) := alphaRenameCode σ τ' next2 k
    (.jp j' ps' b' k', next3)
  | .jmp j as => (.jmp (renJp τ j) (renArgs σ as), next)
  | .cases x alts =>
    let (alts', next') := alphaRenameAlts σ τ next alts
    (.cases (renVar σ x) alts', next')
  | .ret a => (.ret (renArg σ a), next)
  | .unreach => (.unreach, next)
  | .oset x i y k =>
    let (k', next') := alphaRenameCode σ τ next k
    (.oset (renVar σ x) i (renArg σ y) k', next')
  | .uset x i y k =>
    let (k', next') := alphaRenameCode σ τ next k
    (.uset (renVar σ x) i (renVar σ y) k', next')
  | .sset x n o y t k =>
    let (k', next') := alphaRenameCode σ τ next k
    (.sset (renVar σ x) n o (renVar σ y) t k', next')
  | .setTag x c k =>
    let (k', next') := alphaRenameCode σ τ next k
    (.setTag (renVar σ x) c k', next')
  | .inc x n c k =>
    let (k', next') := alphaRenameCode σ τ next k
    (.inc (renVar σ x) n c k', next')
  | .dec x n c k =>
    let (k', next') := alphaRenameCode σ τ next k
    (.dec (renVar σ x) n c k', next')
  | .del x k =>
    let (k', next') := alphaRenameCode σ τ next k
    (.del (renVar σ x) k', next')

@[expose] def alphaRenameAlts (σ τ : List (Nat × Nat)) (next : Nat) :
    List (LcPat × LcCode) → List (LcPat × LcCode) × Nat
  | [] => ([], next)
  | (p, b) :: rest =>
    let (b', next1) := alphaRenameCode σ τ next b
    let (rest', next2) := alphaRenameAlts σ τ next1 rest
    ((p, b') :: rest', next2)
end

mutual
/-- Substitute free occurrences of variable `src` with `dst` across `LcCode`. -/
@[expose] def substVarCode (src dst : Nat) : LcCode → LcCode
  | .let_ x ty v k =>
    let v' := renVal [(src, dst)] v
    let k' := if src == x then k else substVarCode src dst k
    .let_ x ty v' k'
  | .jp j ps b k =>
    let b' := if paramsBindVar src ps then b else substVarCode src dst b
    .jp j ps b' (substVarCode src dst k)
  | .jmp j as => .jmp j (renArgs [(src, dst)] as)
  | .cases x alts => .cases (renVar [(src, dst)] x) (substVarAlts src dst alts)
  | .ret a => .ret (renArg [(src, dst)] a)
  | .unreach => .unreach
  | .oset x i y k =>
    .oset (renVar [(src, dst)] x) i (renArg [(src, dst)] y) (substVarCode src dst k)
  | .uset x i y k =>
    .uset (renVar [(src, dst)] x) i (renVar [(src, dst)] y) (substVarCode src dst k)
  | .sset x n o y t k =>
    .sset (renVar [(src, dst)] x) n o (renVar [(src, dst)] y) t (substVarCode src dst k)
  | .setTag x c k => .setTag (renVar [(src, dst)] x) c (substVarCode src dst k)
  | .inc x n c k => .inc (renVar [(src, dst)] x) n c (substVarCode src dst k)
  | .dec x n c k => .dec (renVar [(src, dst)] x) n c (substVarCode src dst k)
  | .del x k => .del (renVar [(src, dst)] x) (substVarCode src dst k)

@[expose] def substVarAlts (src dst : Nat) : List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest => (p, substVarCode src dst b) :: substVarAlts src dst rest
end

/-- Bind or substitute one fresh join-point parameter `p'` to argument `a` around `body`. -/
@[expose] def bindOneArg (p' : LcParam) (a : LcArg) (body : LcCode) : LcCode :=
  if !codeUsesVar p'.id body then body
  else
    match a with
    | .erased => .let_ p'.id p'.ty .erased body
    | .var y =>
      if !(p'.id == y) && !codeBindsVar p'.id body && !codeBindsVar y body &&
          !codeReadsExactTy p'.id body then
        substVarCode p'.id y body
      else
        .let_ p'.id p'.ty (.box .erased y) body

/-- Bind or substitute all fresh join-point parameters `ps'` to `as` around `body`. -/
@[expose] def bindParams : List LcParam → List LcArg → LcCode → LcCode
  | [], _, body | _, [], body => body
  | p' :: ps', a :: as, body => bindOneArg p' a (bindParams ps' as body)


/-! ## 3. `JpSim` Relation, `of_single` Reduction, Congruences, and `UnusedJpElim` Soundness -/

/-- `noPanic = false`, `dropLoop = false` `LExprSem` simulation relation on `LcCode`. -/
@[expose] def JpSim (env : LEnv) (code₁ code₂ : LcCode) : Prop :=
  ∀ {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx},
    LCtxSim false P n₁ n₂ c₁ c₂ →
    LMSim false P n₁ n₂ (lowerCode env c₁ code₁) (lowerCode env c₂ code₂)

theorem JpSim.of_codeSim {env : LEnv} {c₁ c₂ : LcCode} (h : CodeSim env c₁ c₂) :
    JpSim env c₁ c₂ :=
  fun hc => h.2 hc (fun hd => by cases hd)

theorem JpSim.refl (env : LEnv) (code : LcCode) : JpSim env code code :=
  JpSim.of_codeSim (CodeSim.refl env code)

theorem LCtxSim.toWf₁ {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (hc : LCtxSim false P n₁ n₂ c₁ c₂) : LCtxWf c₁ n₁ :=
  ⟨hc.rt_sim.1,
   fun x a₁ t h => by obtain ⟨_, _, ha⟩ := hc.vars_sim x a₁ t h; exact ha.1,
   fun j l₁ ts h => by obtain ⟨_, _, hl⟩ := hc.jps_sim j l₁ ts h; exact hl.1,
   fun l₁ h => by
    have hls := hc.loop_sim
    rw [h] at hls
    cases h2 : c₂.loop? with
    | none => rw [h2] at hls; cases hls
    | some _ => rw [h2] at hls; exact hls.1⟩

/-- Single-context `EqEnv` simulation lifts automatically to full two-context `JpSim`! -/
theorem JpSim.of_single {env : LEnv} {code₁ code₂ : LcCode}
    (hs : ∀ (c : LCtx) (n : Nat), LCtxWf c n →
      LMSim false EqEnv n n (lowerCode env c code₁) (lowerCode env c code₂)) :
    JpSim env code₁ code₂ := by
  intro P n₁ n₂ c₁ c₂ hc n₁' e₁ hrun₁
  have hwf₁ := hc.toWf₁
  obtain ⟨hle₁, e_m, n_m, hrun_m, _, hwp₁⟩ := hs c₁ n₁ hwf₁ hrun₁
  obtain ⟨_, e₂, n₂', hrun₂, hle₂, hwp₂⟩ :=
    (CodeSim.refl env code₂).2 hc (fun hd => by cases hd) hrun_m
  refine ⟨hle₁, e₂, n₂', hrun₂, hle₂, fun Γ _ Q X ρ₁ J₁ ρ₂ J₂ m _ hp h1 => ?_⟩
  exact hwp₂ Γ Q X ρ₁ J₁ ρ₂ J₂ m (fun h => by cases h) hp
    (hwp₁ Γ Q X ρ₁ J₁ ρ₁ J₁ m (fun h => by cases h) ⟨rfl, rfl⟩ h1)

theorem JpSim.trans {env : LEnv} {c₁ c₂ c₃ : LcCode}
    (h₁₂ : JpSim env c₁ c₂) (h₂₃ : JpSim env c₂ c₃) : JpSim env c₁ c₃ :=
  JpSim.of_single fun c n hwf n₁' e₁ hrun₁ => by
    obtain ⟨hle₁, e₂, _, hrun₂, _, hwp₁₂⟩ := h₁₂ hwf.toSim hrun₁
    obtain ⟨_, e₃, n₃', hrun₃, hle₃, hwp₂₃⟩ := h₂₃ hwf.toSim hrun₂
    refine ⟨hle₁, e₃, n₃', hrun₃, hle₃, fun Γ _ Q X ρ₁ J₁ ρ₂ J₂ m _ hp h1 => ?_⟩
    rcases hp with ⟨rfl, rfl⟩
    exact hwp₂₃ Γ Q X ρ₁ J₁ ρ₁ J₁ m (fun h => by cases h) ⟨rfl, rfl⟩
      (hwp₁₂ Γ Q X ρ₁ J₁ ρ₁ J₁ m (fun h => by cases h) ⟨rfl, rfl⟩ h1)

/-- Pointwise `JpSim` across paired `cases` alternatives. -/
@[expose] def JpAltsSim (env : LEnv) :
    List (LcPat × LcCode) → List (LcPat × LcCode) → Prop
  | [], [] => True
  | (p₁, b₁) :: r₁, (p₂, b₂) :: r₂ => p₁ = p₂ ∧ JpSim env b₁ b₂ ∧ JpAltsSim env r₁ r₂
  | _, _ => False

theorem JpAltsSim.refl (env : LEnv) : ∀ (alts : List (LcPat × LcCode)), JpAltsSim env alts alts
  | [] => trivial
  | (_, b) :: rest => ⟨rfl, JpSim.refl env b, JpAltsSim.refl env rest⟩

theorem JpSim.mkLetKeepTail_congr (env : LEnv) (x : Nat) (ty : LcTy) (v : LcVal)
    {k₁ k₂ : LcCode} (hret : isRetVar x k₁ = true → k₂ = k₁) (hk : JpSim env k₁ k₂) :
    JpSim env (.let_ x ty v k₁) (mkLetKeepTail x ty v k₁ k₂) :=
  fun hc => lowerCode_mkLetKeepTail_sim (noPanic := false) env x ty v k₁ k₂ hc hret
    (fun hd => by cases hd) (fun _ _ _ _ _ _ _ _ _ hc' => hk hc')

theorem JpSim.jp_congr (env : LEnv) (j : Nat) (ps : List LcParam) {b₁ b₂ k₁ k₂ : LcCode}
    (hb : JpSim env b₁ b₂) (hk : JpSim env k₁ k₂) :
    JpSim env (.jp j ps b₁ k₁) (.jp j ps b₂ k₂) :=
  fun hc => lowerCode_jp_sim env j ps b₁ b₂ k₁ k₂ hc
    (fun _ _ _ _ _ _ _ _ _ hc' => hb hc') (fun _ _ _ _ _ _ _ _ _ hc' => hk hc')

theorem altsSim_of_jpAltsSim (env : LEnv) :
    ∀ {alts₁ alts₂ : List (LcPat × LcCode)},
      JpAltsSim env alts₁ alts₂ →
      ∀ {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx},
        LCtxSim false P n₁ n₂ c₁ c₂ →
        AltsSim false P n₁ n₂ (lowerAlts env c₁ alts₁) (lowerAlts env c₂ alts₂)
  | [], [], _, _, _, _, _, _, _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨hp, hb, htl⟩, _, _, _, _, _, hc =>
    ⟨hp, fun _ _ _ _ _ hA hL => hb (hc.lift hA hL), altsSim_of_jpAltsSim env htl hc⟩
  | [], _ :: _, h, _, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _, _ => False.elim h

theorem JpSim.cases_congr (env : LEnv) (x : Nat) {alts₁ alts₂ : List (LcPat × LcCode)}
    (halts : JpAltsSim env alts₁ alts₂) : JpSim env (.cases x alts₁) (.cases x alts₂) :=
  fun {_ _ _ _ _} hc {_ _} h =>
    lowerCases_sim (noPanic := false) x hc (altsSim_of_jpAltsSim env halts hc) h

theorem JpSim.oset_congr (env : LEnv) (x i : Nat) (y : LcArg) {k₁ k₂ : LcCode}
    (hk : JpSim env k₁ k₂) : JpSim env (.oset x i y k₁) (.oset x i y k₂) :=
  fun hc => lowerCode_oset_sim env x i y k₁ k₂ hc fun _ _ _ _ _ hA hL => hk (hc.lift hA hL)

theorem JpSim.uset_congr (env : LEnv) (x i y : Nat) {k₁ k₂ : LcCode}
    (hk : JpSim env k₁ k₂) : JpSim env (.uset x i y k₁) (.uset x i y k₂) :=
  fun hc => lowerCode_uset_sim env x i y k₁ k₂ hc fun _ _ _ _ _ hA hL => hk (hc.lift hA hL)

theorem JpSim.sset_congr (env : LEnv) (x n o y : Nat) (t : LcTy) {k₁ k₂ : LcCode}
    (hk : JpSim env k₁ k₂) : JpSim env (.sset x n o y t k₁) (.sset x n o y t k₂) :=
  fun hc => lowerCode_sset_sim env x n o y t k₁ k₂ hc fun _ _ _ _ _ hA hL => hk (hc.lift hA hL)

theorem JpSim.setTag_congr (env : LEnv) (x cidx : Nat) {k₁ k₂ : LcCode}
    (hk : JpSim env k₁ k₂) : JpSim env (.setTag x cidx k₁) (.setTag x cidx k₂) :=
  fun hc => lowerCode_setTag_sim env x cidx k₁ k₂ hc fun _ _ _ _ _ hA hL => hk (hc.lift hA hL)

theorem JpSim.inc_congr (env : LEnv) (x n : Nat) (c : Bool) {k₁ k₂ : LcCode}
    (hk : JpSim env k₁ k₂) : JpSim env (.inc x n c k₁) (.inc x n c k₂) :=
  fun hc => lowerCode_inc_sim env x n c k₁ k₂ hc fun _ _ _ _ _ hA hL => hk (hc.lift hA hL)

theorem JpSim.dec_congr (env : LEnv) (x n : Nat) (c : Bool) {k₁ k₂ : LcCode}
    (hk : JpSim env k₁ k₂) : JpSim env (.dec x n c k₁) (.dec x n c k₂) :=
  fun hc => lowerCode_dec_sim env x n c k₁ k₂ hc fun _ _ _ _ _ hA hL => hk (hc.lift hA hL)

theorem JpSim.del_congr (env : LEnv) (x : Nat) {k₁ k₂ : LcCode}
    (hk : JpSim env k₁ k₂) : JpSim env (.del x k₁) (.del x k₂) :=
  fun hc => lowerCode_del_sim env x k₁ k₂ hc fun _ _ _ _ _ hA hL => hk (hc.lift hA hL)

/-- Two `LCtx`s with identical variable/function/loop state that agree on `onJp` join points. -/
@[expose] def LCtxJpEq (onJp : Nat → Bool) (c₁ c₂ : LCtx) : Prop :=
  c₁.fn = c₂.fn ∧ c₁.rt = c₂.rt ∧ c₁.retTy = c₂.retTy ∧
  c₁.params = c₂.params ∧ c₁.vars = c₂.vars ∧ c₁.loop? = c₂.loop? ∧
  ∀ j, onJp j = true → c₁.jps.lookup j = c₂.jps.lookup j

theorem cvar_jps_eq {onJp : Nat → Bool} {c₁ c₂ : LCtx} (h : LCtxJpEq onJp c₁ c₂)
    (x : Nat) : c₁.var x = c₂.var x := by
  dsimp only [LCtx.var]; rw [h.1, h.2.2.2.2.1]

theorem argAt_jps_eq {onJp : Nat → Bool} {c₁ c₂ : LCtx} (h : LCtxJpEq onJp c₁ c₂)
    (a : LcArg) (t : LcTy) : argAt c₁ a t = argAt c₂ a t := by
  cases a with
  | erased => rfl
  | var z => dsimp only [argAt]; rw [cvar_jps_eq h z, h.1]

theorem argOwn_jps_eq {onJp : Nat → Bool} {c₁ c₂ : LCtx} (h : LCtxJpEq onJp c₁ c₂)
    (a : LcArg) : argOwn c₁ a = argOwn c₂ a := by
  cases a with
  | erased => rfl
  | var z => dsimp only [argOwn]; rw [cvar_jps_eq h z]

private theorem lmBind_mp {α β : Type} {m : LM α} {f : α → LM β} {n : Nat} {r : β × Nat}
    (h : (m >>= f).run n = .ok r) : ∃ a n₁, m.run n = .ok (a, n₁) ∧ (f a).run n₁ = .ok r := by
  dsimp only [StateT.run, Bind.bind, StateT.bind, Except.bind] at h
  cases hm : m.run n with
  | error e => rw [show m n = .error e from hm] at h; cases h
  | ok p => rw [show m n = .ok p from hm] at h; exact ⟨p.1, p.2, rfl, h⟩

private theorem lmBind_mpr {α β : Type} {m : LM α} {f : α → LM β} {n : Nat} {r : β × Nat}
    {a : α} {n₁ : Nat} (hm : m.run n = .ok (a, n₁)) (hf : (f a).run n₁ = .ok r) :
    (m >>= f).run n = .ok r := by
  dsimp only [StateT.run, Bind.bind, StateT.bind, Except.bind]
  rw [show m n = .ok (a, n₁) from hm]; exact hf

private theorem lmPure_eq {α : Type} {a b : α} {n m : Nat}
    (h : (pure a : LM α).run n = .ok (b, m)) : a = b ∧ n = m :=
  Prod.mk.inj (Except.ok.inj h)

private theorem lmFresh_eq {a n m : Nat}
    (h : fresh.run n = .ok (a, m)) : n = a ∧ n + 1 = m :=
  Prod.mk.inj (Except.ok.inj h)

private theorem lowerReset_rt_eq {c₁ c₂ : LCtx} (hrt : c₁.rt = c₂.rt) (m : Nat)
    (za : LArg) (k : LArg → LM LExpr) : lowerReset c₁ m za k = lowerReset c₂ m za k := by
  dsimp only [lowerReset]; rw [hrt]; congr 1; funext j'
  have hdec : ∀ i, lowerReset.decFields c₁ m za j' i = lowerReset.decFields c₂ m za j' i := by
    intro i; induction i with
    | zero => rfl
    | succ i ih => dsimp only [lowerReset.decFields]; rw [hrt, ih]
  rw [hdec]

private theorem mapM_zip_argAt_jps_eq {onJp : Nat → Bool} {c₁ c₂ : LCtx}
    (h : LCtxJpEq onJp c₁ c₂) :
    ∀ (as : List LcArg) (ts : List LcTy),
      ((as.zip ts).mapM fun (a, t) => argAt c₁ a t) =
      ((as.zip ts).mapM fun (a, t) => argAt c₂ a t)
  | [], _ | _ :: _, [] => rfl
  | a :: as, t :: ts => by
    simp only [List.zip_cons_cons, List.mapM_cons]
    rw [argAt_jps_eq h, mapM_zip_argAt_jps_eq h as ts]

private theorem LCtxJpEq.bindAll {onJp : Nat → Bool} :
    ∀ (ps₀ : List LcParam) (as₀ : List LArg) {ca cb : LCtx},
      LCtxJpEq onJp ca cb → LCtxJpEq onJp (ca.bindAll ps₀ as₀) (cb.bindAll ps₀ as₀)
  | [], _, _, _, hh | _ :: _, [], _, _, hh => hh
  | p :: ps₀, a :: as₀, _, _, hh =>
    LCtxJpEq.bindAll ps₀ as₀ ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1,
      by dsimp only [LCtx.bind]; rw [hh.2.2.2.2.1], hh.2.2.2.2.2.1, hh.2.2.2.2.2.2⟩

theorem lowerVal_jps_eq {onJp : Nat → Bool} {c₁ c₂ : LCtx} (env : LEnv)
    (h : LCtxJpEq onJp c₁ c₂) (ty : LcTy) (v : LcVal) (k₁ k₂ : LArg → LM LExpr)
    (hk : ∀ r, k₁ r = k₂ r) :
    lowerVal env c₁ ty v k₁ = lowerVal env c₂ ty v k₂ := by
  have hk_eq : k₁ = k₂ := funext hk; subst hk_eq
  have hc_eq : c₂ = { c₁ with jps := c₂.jps } := by
    cases c₁; cases c₂
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, _⟩; rfl
  rw [hc_eq]; clear hc_eq h
  have hvar : LCtx.var { c₁ with jps := c₂.jps } = LCtx.var c₁ := funext fun _ => rfl
  have hargAt : argAt { c₁ with jps := c₂.jps } = argAt c₁ := funext fun a => funext fun _ => by
    cases a <;> rfl
  have hargOwn : argOwn { c₁ with jps := c₂.jps } = argOwn c₁ := funext fun a => by
    cases a <;> rfl
  cases v with
  | lit l => cases l <;> rfl
  | erased => rfl
  | ap _ _ => dsimp only [lowerVal]; rw [hvar, hargOwn]
  | ctor _ _ => dsimp only [lowerVal]; rw [hargAt]
  | oproj _ _ | uproj _ _ | sproj _ _ _ | box _ _ | unbox _ | isShared _ =>
    dsimp only [lowerVal]; rw [hvar]
  | fap _ _ => dsimp only [lowerVal, lowerFap]; rw [hargOwn, hargAt]
  | pap _ _ => dsimp only [lowerVal, lowerPap]; rw [hargOwn]
  | reset m z =>
    dsimp only [lowerVal]; rw [hvar]
    congr 1; funext p
    exact lowerReset_rt_eq (c₁ := c₁) (c₂ := { c₁ with jps := c₂.jps }) rfl m p.1 k₁
  | reuse z ci upd as =>
    dsimp only [lowerVal]; rw [hargAt, hvar]; rfl

mutual
theorem lowerCode_jps_congr (env : LEnv) :
    ∀ (code : LcCode) {onJp : Nat → Bool} {c₁ c₂ : LCtx},
      LCtxJpEq onJp c₁ c₂ →
      (∀ j, countJmp j code > 0 → onJp j = true) →
      lowerCode env c₁ code = lowerCode env c₂ code
  | .let_ x ty v k, onJp, c₁, c₂, h, hj => by
    dsimp only [lowerCode]
    have hst : selfTailJump? c₁ (.let_ x ty v k) = selfTailJump? c₂ (.let_ x ty v k) := by
      dsimp only [selfTailJump?]
      cases v with
      | fap f args =>
        rw [h.1, h.2.2.2.1, h.2.2.2.2.2.1]
        cases c₂.loop? with
        | none => rfl
        | some _ =>
          dsimp only
          by_cases his : isSelfTail c₂.fn c₂.params.length (.let_ x ty (.fap f args) k) = true
          · rw [ite_eq_left his, ite_eq_left his, mapM_zip_argAt_jps_eq h]
          · rw [ite_eq_right his, ite_eq_right his]
      | _ => rfl
    rw [hst]
    cases selfTailJump? c₂ (.let_ x ty v k) with
    | some _ => rfl
    | none =>
      exact lowerVal_jps_eq env h ty v _ _ fun r =>
        lowerCode_jps_congr env k
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by dsimp only [LCtx.bind]; rw [h.2.2.2.2.1],
           h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩ hj
  | .jp j ps b k, onJp, c₁, c₂, h, hj => by
    dsimp only [lowerCode]
    congr 1; funext lbl; congr 1; funext pvs
    have h' : LCtxJpEq (fun j₀ => (j₀ == j) || onJp j₀)
        { c₁ with jps := (j, lbl, ps.map (·.ty)) :: c₁.jps }
        { c₂ with jps := (j, lbl, ps.map (·.ty)) :: c₂.jps } := by
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun j₀ hj₀ => ?_⟩
      dsimp only [List.lookup]
      cases hjj : j₀ == j
      · dsimp only at hj₀; rw [hjj, Bool.false_or] at hj₀; exact h.2.2.2.2.2.2 j₀ hj₀
      · rfl
    have hb_eq := lowerCode_jps_congr env b (h'.bindAll ps (pvs.map vArg)) fun j₀ hj₀ => by
      cases hjj : j₀ == j with
      | true => rfl
      | false =>
        rw [Bool.false_or]
        apply hj j₀; dsimp only [countJmp]
        rw [hjj, ite_eq_right Bool.false_ne_true]
        exact Nat.lt_of_lt_of_le hj₀ (Nat.le_add_right _ _)
    have hk_eq := lowerCode_jps_congr env k h' fun j₀ hj₀ => by
      cases hjj : j₀ == j with
      | true => rfl
      | false =>
        rw [Bool.false_or]
        apply hj j₀; dsimp only [countJmp]
        rw [hjj, ite_eq_right Bool.false_ne_true]
        exact Nat.lt_of_lt_of_le hj₀ (Nat.le_add_left _ _)
    rw [hb_eq, hk_eq]
  | .jmp j as, onJp, c₁, c₂, h, hj => by
    dsimp only [lowerCode]
    have hon : onJp j = true := hj j (by
      dsimp only [countJmp]; rw [beq_self_eq_true, ite_eq_left rfl]; exact Nat.zero_lt_one)
    rw [h.2.2.2.2.2.2 j hon, h.1]
    cases c₂.jps.lookup j with
    | none => rfl
    | some p =>
      rcases p with ⟨lbl, ts⟩; dsimp only; rw [mapM_zip_argAt_jps_eq h]
  | .cases x alts, _, _, _, h, hj => by
    dsimp only [lowerCode]
    rw [lowerCases_eq, lowerCases_eq, cvar_jps_eq h x, lowerAlts_jps_congr env alts h hj]
  | .ret a, _, _, _, h, _ => by dsimp only [lowerCode]; rw [h.2.2.1, argAt_jps_eq h]
  | .unreach, _, _, _, h, _ => by dsimp only [lowerCode]; rw [h.2.1]
  | .oset x i y k, _, _, _, h, hj => by
    dsimp only [lowerCode]
    rw [cvar_jps_eq h x, argAt_jps_eq h y, lowerCode_jps_congr env k h hj]
  | .uset x i y k, _, _, _, h, hj => by
    dsimp only [lowerCode]
    rw [cvar_jps_eq h x, cvar_jps_eq h y, lowerCode_jps_congr env k h hj]
  | .sset x n o y t k, _, _, _, h, hj => by
    dsimp only [lowerCode]
    rw [cvar_jps_eq h x, argAt_jps_eq h (.var y) t, lowerCode_jps_congr env k h hj]
  | .setTag x c k, _, _, _, h, hj => by
    dsimp only [lowerCode]; rw [cvar_jps_eq h x, lowerCode_jps_congr env k h hj]
  | .inc x n c k, _, _, _, h, hj => by
    dsimp only [lowerCode]; rw [cvar_jps_eq h x, lowerCode_jps_congr env k h hj]
  | .dec x n c k, _, _, _, h, hj => by
    dsimp only [lowerCode]; rw [h.2.1, cvar_jps_eq h x, lowerCode_jps_congr env k h hj]
  | .del x k, _, _, _, h, hj => by
    dsimp only [lowerCode]; rw [h.2.1, cvar_jps_eq h x, lowerCode_jps_congr env k h hj]

theorem lowerAlts_jps_congr (env : LEnv) :
    ∀ (alts : List (LcPat × LcCode)) {onJp : Nat → Bool} {c₁ c₂ : LCtx},
      LCtxJpEq onJp c₁ c₂ →
      (∀ j, countJmpAlts j alts > 0 → onJp j = true) →
      lowerAlts env c₁ alts = lowerAlts env c₂ alts
  | [], _, _, _, _, _ => rfl
  | (p, b) :: rest, _, _, _, h, hj => by
    dsimp only [lowerAlts]
    rw [lowerCode_jps_congr env b h (fun j hj₀ =>
          hj j (Nat.lt_of_lt_of_le hj₀ (Nat.le_add_right _ _))),
        lowerAlts_jps_congr env rest h (fun j hj₀ =>
          hj j (Nat.lt_of_lt_of_le hj₀ (Nat.le_add_left _ _)))]
end

theorem lowerCode_jp_unused (env : LEnv) (c : LCtx) (j lbl : Nat) (ts : List LcTy)
    (code : LcCode) (h0 : countJmp j code = 0) :
    lowerCode env { c with jps := (j, lbl, ts) :: c.jps } code = lowerCode env c code := by
  refine lowerCode_jps_congr env code (onJp := fun j₀ => !(j₀ == j))
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun j₀ hne => ?_⟩ (fun j₀ hpos => ?_)
  · dsimp only [List.lookup]
    cases hb : j₀ == j
    · rfl
    · dsimp only at hne; rw [hb] at hne; cases hne
  · cases hjj : j₀ == j
    · rfl
    · rw [beq_iff_eq.mp hjj, h0] at hpos; exact False.elim (Nat.not_lt_zero _ hpos)

private theorem mapM_param_freshVar_eq :
    ∀ ps : List LcParam,
      (ps.mapM fun p => freshVar p.ty.toTTy) = (ps.map (·.ty.toTTy)).mapM freshVar
  | [] => rfl
  | _ :: ps => by simp only [List.map_cons, List.mapM_cons, mapM_param_freshVar_eq ps]

/-- **`UnusedJpElim` Soundness**: eliminating `.jp j ps b k` when `countJmp j k = 0` is sound. -/
theorem JpSim.unused_jp (env : LEnv) (j : Nat) (ps : List LcParam) (b k : LcCode)
    (h0 : countJmp j k = 0) : JpSim env (.jp j ps b k) k :=
  JpSim.of_single fun c n hwf n₁' e₁ hrun₁ => by
    let ts := ps.map (·.ty.toTTy)
    obtain ⟨lbl₁, _, hlbl₁, h1⟩ := lmBind_mp hrun₁
    obtain ⟨rfl, rfl⟩ := lmFresh_eq hlbl₁
    obtain ⟨pvs₁, _, hpvs₁, h2⟩ := lmBind_mp h1
    rw [mapM_param_freshVar_eq ps, mapM_freshVar_run] at hpvs₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hpvs₁)
    obtain ⟨eb₁, q₁, heb₁, h3⟩ := lmBind_mp h2
    obtain ⟨ek₁, r₁, hek₁, hpure⟩ := lmBind_mp h3
    obtain ⟨rfl, rfl⟩ := lmPure_eq hpure
    have hc_self := hwf.toSim
    let Pl := EqEnv.pushLbl n n ts
    let Pb := Pl.pushVars (n + 1) (n + 1) ts
    have hcBody := ((hc_self.pushJp j ps).lift (P' := Pb)
      (m₁ := n + 1 + ts.length) (m₂ := n + 1 + ts.length)
      (fun ha => ha.pushVars_old) (fun hl => hl.pushVars_old)).bindAll ps
      (ArgSim.pushVars_new Pl ts (n + 1) (n + 1))
    obtain ⟨hq₁, _, _, _, _, _⟩ := (CodeSim.refl env b).2 hcBody (fun hd => by cases hd) heb₁
    have hle_q₁ : n + 1 ≤ q₁ := Nat.le_trans (Nat.le_add_right _ _) hq₁
    rw [lowerCode_jp_unused env c j n (ps.map (·.ty)) k h0] at hek₁
    let Pk : EnvPred := EqEnv.pushLbl1 n ts
    have hcK : LCtxSim false Pk q₁ n c c :=
      hc_self.lift
        (fun ha => ha.pushLbl1_old.mono hle_q₁ (Nat.le_refl _) fun _ _ _ _ hp => hp)
        (fun hl => hl.pushLbl1_old.mono hle_q₁ (Nat.le_refl _) fun _ _ _ _ hp => hp)
    obtain ⟨hr₁, ek₂, r₂, hek₂, hr₂, hwpK⟩ :=
      (CodeSim.refl env k).2 hcK (fun hd => by cases hd) hek₁
    refine ⟨Nat.le_trans (Nat.le_trans (Nat.le_succ _) hle_q₁) hr₁,
      ek₂, r₂, hek₂, hr₂, fun Γ _ Q X ρ₁ J₁ ρ₂ J₂ m _ ⟨rfl, rfl⟩ hwpG => ?_⟩
    dsimp only [LExpr.wp, LExpr.closed, lBlockIds, lBlockSig, List.map, JEnv.bind] at hwpG
    rw [mkFreshVars_map_ty ts (n + 1)] at hwpG
    have hwk₁ := hwpG ((fun _ _ => True : Cont ts), ()) ⟨fun _ _ _ => trivial, trivial⟩
    exact hwpK Γ Q X ρ₁ (J₁.set n ts (fun _ _ => True)) ρ₁ J₁ m
      (fun h => by cases h) ⟨J₁, fun _ _ => True, ⟨rfl, rfl⟩, rfl⟩ hwk₁

/-! ## 4. Alpha-Equivalence of Fresh Parameter & Binder Renaming (`JpSim.alpha_jp`) -/

structure AlphaCtx (σ τ : List (Nat × Nat)) (bound next : Nat) (c₁ c₂ : LCtx) : Prop where
  hle : bound ≤ next
  fn_eq : c₁.fn = c₂.fn
  rt_eq : c₁.rt = c₂.rt
  ret_eq : c₁.retTy = c₂.retTy
  params_eq : c₁.params = c₂.params
  loop_eq : c₁.loop? = c₂.loop?
  σ_range : ∀ k v, σ.lookup k = some v → k < bound ∧ bound ≤ v ∧ v < next
  σ_inj : ∀ x y, x < bound → y < bound → renVar σ x = renVar σ y → x = y
  vars_eq : ∀ x, x < bound → c₁.vars.lookup x = c₂.vars.lookup (renVar σ x)
  τ_range : ∀ k v, τ.lookup k = some v → k < bound ∧ bound ≤ v ∧ v < next
  jps_eq : ∀ j, j < bound → c₁.jps.lookup j = c₂.jps.lookup (renJp τ j)

theorem renVar_lt_next {σ τ : List (Nat × Nat)} {bound next : Nat} {c₁ c₂ : LCtx}
    (ha : AlphaCtx σ τ bound next c₁ c₂) {x : Nat} (hx : x < bound) :
    renVar σ x < next := by
  dsimp only [renVar]
  cases hlu : σ.lookup x with
  | none => exact Nat.lt_of_lt_of_le hx ha.hle
  | some v => exact (ha.σ_range x v hlu).2.2

theorem renJp_lt_next {σ τ : List (Nat × Nat)} {bound next : Nat} {c₁ c₂ : LCtx}
    (ha : AlphaCtx σ τ bound next c₁ c₂) {j : Nat} (hj : j < bound) :
    renJp τ j < next := by
  dsimp only [renJp]
  cases hlu : τ.lookup j with
  | none => exact Nat.lt_of_lt_of_le hj ha.hle
  | some v => exact (ha.τ_range j v hlu).2.2

theorem AlphaCtx.mono_next {σ τ : List (Nat × Nat)} {bound next next' : Nat}
    {c₁ c₂ : LCtx} (hle' : next ≤ next') (ha : AlphaCtx σ τ bound next c₁ c₂) :
    AlphaCtx σ τ bound next' c₁ c₂ :=
  { ha with
    hle := Nat.le_trans ha.hle hle'
    σ_range := fun k v h =>
      have hr := ha.σ_range k v h
      ⟨hr.1, hr.2.1, Nat.lt_of_lt_of_le hr.2.2 hle'⟩
    τ_range := fun k v h =>
      have hr := ha.τ_range k v h
      ⟨hr.1, hr.2.1, Nat.lt_of_lt_of_le hr.2.2 hle'⟩ }

theorem AlphaCtx.pushVar {σ τ : List (Nat × Nat)} {bound next : Nat} {c₁ c₂ : LCtx}
    {x : Nat} (hx : x < bound) (r : LArg) (ty : LcTy)
    (ha : AlphaCtx σ τ bound next c₁ c₂) :
    AlphaCtx ((x, next) :: σ) τ bound (next + 1) (c₁.bind x r ty) (c₂.bind next r ty) := by
  refine
    { hle := Nat.le_trans ha.hle (Nat.le_succ _)
      fn_eq := ha.fn_eq, rt_eq := ha.rt_eq, ret_eq := ha.ret_eq
      params_eq := ha.params_eq, loop_eq := ha.loop_eq
      σ_range := fun k v h => by
        dsimp only [List.lookup] at h
        cases hk : k == x
        · simp only [hk] at h
          have hr := ha.σ_range k v h
          exact ⟨hr.1, hr.2.1, Nat.lt_succ_of_lt hr.2.2⟩
        · simp only [hk, Option.some.injEq] at h; subst h
          rw [beq_iff_eq.mp hk]
          exact ⟨hx, ha.hle, Nat.lt_succ_self _⟩
      σ_inj := fun x₁ x₂ hx₁ hx₂ heq => by
        dsimp only [renVar, List.lookup] at heq
        cases h1 : x₁ == x <;> cases h2 : x₂ == x
        · simp only [h1, h2] at heq
          exact ha.σ_inj x₁ x₂ hx₁ hx₂ heq
        · simp only [h1, h2, Option.getD_some] at heq
          exact absurd heq (Nat.ne_of_lt (renVar_lt_next ha hx₁))
        · simp only [h1, h2, Option.getD_some] at heq
          exact absurd heq.symm (Nat.ne_of_lt (renVar_lt_next ha hx₂))
        · exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
      vars_eq := fun z hz => by
        dsimp only [LCtx.bind, renVar, List.lookup]
        cases hzx : z == x
        · have hlt : renVar σ z < next := renVar_lt_next ha hz
          have hne : (renVar σ z == next) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlt)
          dsimp only [renVar] at hne; simp only [hne]
          exact ha.vars_eq z hz
        · simp only [Option.getD, beq_self_eq_true]
      τ_range := fun k v h =>
        have hr := ha.τ_range k v h
        ⟨hr.1, hr.2.1, Nat.lt_succ_of_lt hr.2.2⟩
      jps_eq := ha.jps_eq }

theorem AlphaCtx.pushJp {σ τ : List (Nat × Nat)} {bound next : Nat} {c₁ c₂ : LCtx}
    {j : Nat} (hj : j < bound) (lbl : Nat) (ts : List LcTy)
    (ha : AlphaCtx σ τ bound next c₁ c₂) :
    AlphaCtx σ ((j, next) :: τ) bound (next + 1)
      { c₁ with jps := (j, lbl, ts) :: c₁.jps }
      { c₂ with jps := (next, lbl, ts) :: c₂.jps } :=
  { hle := Nat.le_trans ha.hle (Nat.le_succ _)
    fn_eq := ha.fn_eq, rt_eq := ha.rt_eq, ret_eq := ha.ret_eq
    params_eq := ha.params_eq, loop_eq := ha.loop_eq
    σ_range := fun k v h =>
      have hr := ha.σ_range k v h
      ⟨hr.1, hr.2.1, Nat.lt_succ_of_lt hr.2.2⟩
    σ_inj := ha.σ_inj
    vars_eq := ha.vars_eq
    τ_range := fun k v h => by
      dsimp only [List.lookup] at h
      cases hk : k == j
      · simp only [hk] at h
        have hr := ha.τ_range k v h
        exact ⟨hr.1, hr.2.1, Nat.lt_succ_of_lt hr.2.2⟩
      · simp only [hk, Option.some.injEq] at h; subst h
        rw [beq_iff_eq.mp hk]
        exact ⟨hj, ha.hle, Nat.lt_succ_self _⟩
    jps_eq := fun j₀ hj₀ => by
      dsimp only [renJp, List.lookup]
      cases hjj : j₀ == j
      · have hlt : renJp τ j₀ < next := renJp_lt_next ha hj₀
        have hne : (renJp τ j₀ == next) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlt)
        dsimp only [renJp] at hne; simp only [hne]
        exact ha.jps_eq j₀ hj₀
      · simp only [Option.getD, beq_self_eq_true] }

theorem freshParams_spec :
    ∀ (ps : List LcParam) (σ τ : List (Nat × Nat)) (bound next : Nat)
      (c₁ c₂ : LCtx) (args : List LArg),
      args.length = ps.length →
      maxIdParams ps < bound →
      AlphaCtx σ τ bound next c₁ c₂ →
      let (ps', σ', next') := freshParams σ next ps
      ps'.length = ps.length ∧
      ps'.map (·.ty) = ps.map (·.ty) ∧
      next ≤ next' ∧
      AlphaCtx σ' τ bound next' (c₁.bindAll ps args) (c₂.bindAll ps' args)
  | [], _, _, _, _, _, _, [], _, _, ha => ⟨rfl, rfl, Nat.le_refl _, ha⟩
  | [], _, _, _, _, _, _, _ :: _, hlen, _, _ => by cases hlen
  | _ :: _, _, _, _, _, _, _, [], hlen, _, _ => by cases hlen
  | p :: ps, σ, τ, bound, next, c₁, c₂, a :: args, hlen, hmax, ha => by
    dsimp only [freshParams, maxIdParams] at hmax ⊢
    have hp : p.id < bound := Nat.lt_of_le_of_lt (Nat.le_max_left ..) hmax
    have hps : maxIdParams ps < bound := Nat.lt_of_le_of_lt (Nat.le_max_right ..) hmax
    have ha1 := ha.pushVar hp a p.ty
    have ih := freshParams_spec ps ((p.id, next) :: σ) τ bound (next + 1)
      (c₁.bind p.id a p.ty) (c₂.bind next a p.ty) args (Nat.succ.inj hlen) hps ha1
    rcases hfp : freshParams ((p.id, next) :: σ) (next + 1) ps with ⟨ps', σ', next'⟩
    rw [hfp] at ih
    dsimp only [LCtx.bindAll, List.zip_cons_cons, List.foldl_cons, List.length_cons, List.map_cons]
    exact ⟨congrArg (· + 1) ih.1, congrArg (p.ty :: ·) ih.2.1,
      Nat.le_trans (Nat.le_succ _) ih.2.2.1, ih.2.2.2⟩

private theorem freshParams_next_le :
    ∀ (ps : List LcParam) (s : List (Nat × Nat)) (n : Nat), n ≤ (freshParams s n ps).2.2
  | [], _, _ => Nat.le_refl _
  | p :: ps, s, n => by
    dsimp only [freshParams]
    exact Nat.le_trans (Nat.le_succ n) (freshParams_next_le ps ((p.id, n) :: s) (n + 1))

mutual
theorem alphaRenameCode_next_le :
    ∀ (code : LcCode) (σ τ : List (Nat × Nat)) (next : Nat),
      next ≤ (alphaRenameCode σ τ next code).2
  | .let_ x _ _ k, σ, τ, next =>
    Nat.le_trans (Nat.le_succ _) (alphaRenameCode_next_le k ((x, next) :: σ) τ (next + 1))
  | .jp j ps b k, σ, τ, next => by
    dsimp only [alphaRenameCode]
    have hfp := freshParams_next_le ps σ (next + 1)
    rcases h1 : freshParams σ (next + 1) ps with ⟨ps', σb, next1⟩
    rw [h1] at hfp
    have hb := alphaRenameCode_next_le b σb ((j, next) :: τ) next1
    rcases h2 : alphaRenameCode σb ((j, next) :: τ) next1 b with ⟨b', next2⟩
    rw [h2] at hb
    have hk := alphaRenameCode_next_le k σ ((j, next) :: τ) next2
    rcases h3 : alphaRenameCode σ ((j, next) :: τ) next2 k with ⟨k', next3⟩
    rw [h3] at hk
    exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) hfp) (Nat.le_trans hb hk)
  | .jmp _ _, _, _, _ | .ret _, _, _, _ | .unreach, _, _, _ => Nat.le_refl _
  | .cases _ alts, σ, τ, next => alphaRenameAlts_next_le alts σ τ next
  | .oset _ _ _ k, σ, τ, next | .uset _ _ _ k, σ, τ, next
  | .sset _ _ _ _ _ k, σ, τ, next | .setTag _ _ k, σ, τ, next
  | .inc _ _ _ k, σ, τ, next | .dec _ _ _ k, σ, τ, next
  | .del _ k, σ, τ, next => alphaRenameCode_next_le k σ τ next

theorem alphaRenameAlts_next_le :
    ∀ (alts : List (LcPat × LcCode)) (σ τ : List (Nat × Nat)) (next : Nat),
      next ≤ (alphaRenameAlts σ τ next alts).2
  | [], _, _, _ => Nat.le_refl _
  | (_, b) :: rest, σ, τ, next => by
    dsimp only [alphaRenameAlts]
    have hb := alphaRenameCode_next_le b σ τ next
    rcases h1 : alphaRenameCode σ τ next b with ⟨_, n1⟩
    rw [h1] at hb
    have hr := alphaRenameAlts_next_le rest σ τ n1
    rcases h2 : alphaRenameAlts σ τ n1 rest with ⟨_, n2⟩
    rw [h2] at hr
    exact Nat.le_trans hb hr
end

@[expose] def VarWidthEq (σ : List (Nat × Nat)) (on : Nat → Bool) (c₁ c₂ : LCtx) : Prop :=
  c₁.fn = c₂.fn ∧ c₁.rt = c₂.rt ∧
  ∀ z, on z = true → ∀ a t₁, c₁.vars.lookup z = some (a, t₁) →
    ∃ t₂, c₂.vars.lookup (renVar σ z) = some (a, t₂) ∧ t₂.width = t₁.width

theorem VarWidthEq.mono {σ : List (Nat × Nat)} {on₁ on₂ : Nat → Bool} {c₁ c₂ : LCtx}
    (himp : ∀ z, on₂ z = true → on₁ z = true) (h : VarWidthEq σ on₁ c₁ c₂) :
    VarWidthEq σ on₂ c₁ c₂ :=
  ⟨h.1, h.2.1, fun z hz => h.2.2 z (himp z hz)⟩

theorem lm_bind_ok_left {α β : Type} {m₁ m₂ : LM α} {f : α → LM β}
    (hm : ∀ n a s, m₁.run n = .ok (a, s) → m₂.run n = .ok (a, s)) :
    ∀ {n b n'}, (m₁ >>= f).run n = .ok (b, n') → (m₂ >>= f).run n = .ok (b, n') :=
  fun h =>
    let ⟨a, s, h1, h2⟩ := lmBind_mp h
    lmBind_mpr (hm _ a s h1) h2

private theorem ren_cvar_bind_ok {σ : List (Nat × Nat)} {on : Nat → Bool} {c₁ c₂ : LCtx}
    (hw : VarWidthEq σ on c₁ c₂) {z : Nat} (hz : on z = true) {α : Type}
    {f₁ f₂ : LArg × LcTy → LM α}
    (hf : ∀ a t₁ t₂, t₂.width = t₁.width →
      ∀ n r, (f₁ (a, t₁)).run n = .ok r → (f₂ (a, t₂)).run n = .ok r)
    {n : Nat} {r : α × Nat} (h : (c₁.var z >>= f₁).run n = .ok r) :
    (c₂.var (renVar σ z) >>= f₂).run n = .ok r := by
  obtain ⟨⟨za, zt⟩, s, hvar, hcont⟩ := lmBind_mp h
  dsimp only [LCtx.var] at hvar
  cases hlu : c₁.vars.lookup z with
  | none => rw [hlu] at hvar; cases hvar
  | some p =>
    rw [hlu] at hvar
    obtain ⟨hpeq, rfl⟩ := lmPure_eq hvar
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpeq
    obtain ⟨zt₂, hlu₂, hweq⟩ := hw.2.2 z hz p.1 p.2 hlu
    exact lmBind_mpr (a := (p.1, zt₂)) (by dsimp only [LCtx.var]; rw [hlu₂]; rfl)
      (hf p.1 p.2 zt₂ hweq n r hcont)

theorem ren_cvar_fst_ok {σ : List (Nat × Nat)} {on : Nat → Bool} {c₁ c₂ : LCtx}
    (hw : VarWidthEq σ on c₁ c₂) {z : Nat} (hz : on z = true) :
    ∀ n a s, (do pure (← c₁.var z).1).run n = .ok (a, s) →
      (do pure (← c₂.var (renVar σ z)).1).run n = .ok (a, s) :=
  fun _ _ _ h => ren_cvar_bind_ok hw hz (fun _ _ _ _ _ _ h => h) h

theorem ren_argAt_ok {σ : List (Nat × Nat)} {on : Nat → Bool} {c₁ c₂ : LCtx}
    (hw : VarWidthEq σ on c₁ c₂) {a : LcArg} (t : LcTy)
    (ha : ∀ z, argUsesVar z a = true → on z = true) :
    ∀ n r s, (argAt c₁ a t).run n = .ok (r, s) →
      (argAt c₂ (renArg σ a) t).run n = .ok (r, s) := by
  cases a with
  | erased => exact fun _ _ _ h => h
  | var z =>
    intro n r s h
    dsimp only [argAt, renArg] at h ⊢
    obtain ⟨⟨za, t₁⟩, s1, hvar, hcont⟩ := lmBind_mp h
    dsimp only [LCtx.var] at hvar
    cases hlu : c₁.vars.lookup z with
    | none => rw [hlu] at hvar; cases hvar
    | some p =>
      rw [hlu] at hvar
      obtain ⟨hpeq, rfl⟩ := lmPure_eq hvar
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpeq
      obtain ⟨t₂, hlu₂, hweq⟩ := hw.2.2 z (ha z (beq_self_eq_true z)) p.1 p.2 hlu
      refine lmBind_mpr (by dsimp only [LCtx.var]; rw [hlu₂]; rfl) ?_
      dsimp only at hcont ⊢; rw [hweq]
      by_cases htw : (p.2.width == t.width) = true
      · rw [ite_eq_left htw] at hcont ⊢; exact hcont
      · rw [ite_eq_right htw] at hcont; cases hcont

theorem ren_argOwn_ok {σ : List (Nat × Nat)} {on : Nat → Bool} {c₁ c₂ : LCtx}
    (hw : VarWidthEq σ on c₁ c₂) {a : LcArg}
    (ha : ∀ z, argUsesVar z a = true → on z = true) :
    ∀ n r s, (argOwn c₁ a).run n = .ok (r, s) →
      (argOwn c₂ (renArg σ a)).run n = .ok (r, s) := by
  cases a with
  | erased => exact fun _ _ _ h => h
  | var z => exact ren_cvar_fst_ok hw (ha z (beq_self_eq_true z))

private theorem ren_mapM_ok {α : Type} {σ : List (Nat × Nat)} {on : Nat → Bool}
    {f₁ f₂ : LcArg → LM α}
    (hf : ∀ a, (∀ z, argUsesVar z a = true → on z = true) →
      ∀ n r s, (f₁ a).run n = .ok (r, s) → (f₂ (renArg σ a)).run n = .ok (r, s)) :
    ∀ (as : List LcArg), (∀ z, argsUseVar z as = true → on z = true) →
      ∀ n rs s, (as.mapM f₁).run n = .ok (rs, s) →
        ((renArgs σ as).mapM f₂).run n = .ok (rs, s)
  | [], _, _, _, _, h => h
  | a :: as, has, n, rs, s, h => by
    dsimp only [renArgs]; simp only [List.mapM_cons] at h ⊢
    obtain ⟨r, u, hr, hrs⟩ := lmBind_mp h
    obtain ⟨tl, v, htl, hp⟩ := lmBind_mp hrs
    refine lmBind_mpr
      (hf a (fun z hz => has z (Bool.or_eq_true _ _ |>.mpr (Or.inl hz))) n r u hr) ?_
    exact lmBind_mpr
      (ren_mapM_ok hf as (fun z hz => has z (Bool.or_eq_true _ _ |>.mpr (Or.inr hz))) u tl v htl) hp

private theorem ren_mapM_zip_ok {β γ : Type} {σ : List (Nat × Nat)} {on : Nat → Bool}
    {f₁ f₂ : LcArg × β → LM γ}
    (hf : ∀ a b, (∀ z, argUsesVar z a = true → on z = true) →
      ∀ n r s, (f₁ (a, b)).run n = .ok (r, s) → (f₂ (renArg σ a, b)).run n = .ok (r, s)) :
    ∀ (as : List LcArg) (bs : List β), (∀ z, argsUseVar z as = true → on z = true) →
      ∀ n rs s, ((as.zip bs).mapM f₁).run n = .ok (rs, s) →
        (((renArgs σ as).zip bs).mapM f₂).run n = .ok (rs, s)
  | [], _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => h
  | a :: as, b :: bs, has, n, rs, s, h => by
    dsimp only [renArgs]; simp only [List.zip_cons_cons, List.mapM_cons] at h ⊢
    obtain ⟨r, u, hr, hrs⟩ := lmBind_mp h
    obtain ⟨tl, v, htl, hp⟩ := lmBind_mp hrs
    refine lmBind_mpr
      (hf a b (fun z hz => has z (Bool.or_eq_true _ _ |>.mpr (Or.inl hz))) n r u hr) ?_
    exact lmBind_mpr
      (ren_mapM_zip_ok hf as bs
        (fun z hz => has z (Bool.or_eq_true _ _ |>.mpr (Or.inr hz))) u tl v htl) hp

theorem ren_mapM_argOwn_ok {σ : List (Nat × Nat)} {on : Nat → Bool} {c₁ c₂ : LCtx}
    (hw : VarWidthEq σ on c₁ c₂) :
    ∀ (as : List LcArg), (∀ z, argsUseVar z as = true → on z = true) →
      ∀ n rs s, (as.mapM (argOwn c₁)).run n = .ok (rs, s) →
        ((renArgs σ as).mapM (argOwn c₂)).run n = .ok (rs, s) :=
  ren_mapM_ok fun _ ha => ren_argOwn_ok hw ha

theorem ren_mapM_argAt_tobj_ok {σ : List (Nat × Nat)} {on : Nat → Bool} {c₁ c₂ : LCtx}
    (hw : VarWidthEq σ on c₁ c₂) :
    ∀ (as : List LcArg), (∀ z, argsUseVar z as = true → on z = true) →
      ∀ n rs s, (as.mapM fun a => argAt c₁ a .tobject).run n = .ok (rs, s) →
        ((renArgs σ as).mapM fun a => argAt c₂ a .tobject).run n = .ok (rs, s) :=
  ren_mapM_ok fun _ ha => ren_argAt_ok hw .tobject ha

theorem ren_mapM_zip_tys_ok {σ : List (Nat × Nat)} {on : Nat → Bool} {c₁ c₂ : LCtx}
    (hw : VarWidthEq σ on c₁ c₂) :
    ∀ (as : List LcArg) (ts : List LcTy), (∀ z, argsUseVar z as = true → on z = true) →
      ∀ n rs s, ((as.zip ts).mapM fun (a, t) => argAt c₁ a t).run n = .ok (rs, s) →
        (((renArgs σ as).zip ts).mapM fun (a, t) => argAt c₂ a t).run n = .ok (rs, s) :=
  ren_mapM_zip_ok fun _ t ha => ren_argAt_ok hw t ha

theorem ren_mapM_zip_params_ok {σ : List (Nat × Nat)} {on : Nat → Bool} {c₁ c₂ : LCtx}
    (hw : VarWidthEq σ on c₁ c₂) :
    ∀ (as : List LcArg) (ps : List LcParam), (∀ z, argsUseVar z as = true → on z = true) →
      ∀ n rs s,
        ((as.zip ps).mapM fun (a, (p : LcParam)) =>
          do pure (← argAt c₁ a p.ty, p.ty.toTTy)).run n = .ok (rs, s) →
        (((renArgs σ as).zip ps).mapM fun (a, (p : LcParam)) =>
          do pure (← argAt c₂ a p.ty, p.ty.toTTy)).run n = .ok (rs, s) :=
  ren_mapM_zip_ok fun _ p ha _ _ _ h => lm_bind_ok_left (ren_argAt_ok hw p.ty ha) h

theorem renArgs_length (σ : List (Nat × Nat)) :
    ∀ (as : List LcArg), (renArgs σ as).length = as.length
  | [] => rfl
  | _ :: as => congrArg (· + 1) (renArgs_length σ as)

theorem lowerVal_renVal_ok (env : LEnv) {σ : List (Nat × Nat)} {on : Nat → Bool}
    {c₁ c₂ : LCtx} (hw : VarWidthEq σ on c₁ c₂) (ty : LcTy) (v : LcVal)
    (hv : ∀ z, valUsesVar z v = true → on z = true) (k : LArg → LM LExpr) :
    ∀ {n e n'}, (lowerVal env c₁ ty v k).run n = .ok (e, n') →
      (lowerVal env c₂ ty (renVal σ v) k).run n = .ok (e, n') := by
  intro n e n' h
  cases v with
  | lit l =>
    cases l with
    | nat m => dsimp only [renVal, lowerVal] at h ⊢; rw [← hw.1, ← hw.2.1]; exact h
    | scalar _ => exact h
    | str _ => dsimp only [renVal, lowerVal] at h ⊢; rw [← hw.1, ← hw.2.1]; exact h
  | erased => exact h
  | ap f as =>
    dsimp only [renVal, lowerVal] at h ⊢; rw [← hw.2.1, renArgs_length]
    exact ren_cvar_bind_ok hw (hv f (Bool.or_eq_true _ _ |>.mpr (Or.inl (beq_self_eq_true f))))
      (fun _ _ _ _ _ _ hf => lm_bind_ok_left
        (ren_mapM_argOwn_ok hw as fun z hz => hv z (Bool.or_eq_true _ _ |>.mpr (Or.inr hz))) hf) h
  | ctor ci as =>
    dsimp only [renVal, lowerVal] at h ⊢
    by_cases hsc : ci.isScalar = true
    · rw [ite_eq_left hsc] at h ⊢; exact h
    · rw [ite_eq_right hsc] at h ⊢; rw [← hw.2.1]
      exact lm_bind_ok_left (ren_mapM_argAt_tobj_ok hw as hv) h
  | oproj _ z | uproj _ z | sproj _ _ z | unbox z | isShared z =>
    dsimp only [renVal, lowerVal] at h ⊢
    exact ren_cvar_bind_ok hw (hv z (beq_self_eq_true z)) (fun _ _ _ _ _ _ h => h) h
  | box _ z =>
    dsimp only [renVal, lowerVal] at h ⊢; rw [← hw.2.1]
    exact ren_cvar_bind_ok hw (hv z (beq_self_eq_true z)) (fun _ _ _ _ _ _ h => h) h
  | fap f as =>
    dsimp only [renVal, lowerVal, lowerFap] at h ⊢
    rw [← hw.1, ← hw.2.1, renArgs_length]
    cases hd : env.decls.lookup f with
    | none =>
      rw [hd] at h
      exact lm_bind_ok_left (ren_mapM_argOwn_ok hw as hv) h
    | some d =>
      rw [hd] at h; dsimp only at h ⊢
      by_cases h0 : (d.params.isEmpty && !d.retTy.isScalar) = true
      · rw [ite_eq_left h0] at h ⊢; exact h
      · rw [ite_eq_right h0] at h ⊢
        by_cases har : (as.length != d.params.length) = true
        · rw [ite_eq_left har] at h ⊢; exact h
        · rw [ite_eq_right har] at h ⊢
          exact lm_bind_ok_left (ren_mapM_zip_params_ok hw as d.params hv) h
  | pap f as =>
    dsimp only [renVal, lowerVal, lowerPap] at h ⊢
    rw [← hw.2.1, renArgs_length]
    cases hfid : env.funIds.lookup f with
    | none => rw [hfid] at h; exact h
    | some _ =>
      rw [hfid] at h
      cases hd : env.decls.lookup f with
      | none => rw [hd] at h; exact h
      | some _ =>
        rw [hd] at h; dsimp only at h ⊢
        exact lm_bind_ok_left (ren_mapM_argOwn_ok hw as hv) h
  | reset m z =>
    dsimp only [renVal, lowerVal] at h ⊢
    exact ren_cvar_bind_ok hw (hv z (beq_self_eq_true z))
      (fun a _ _ _ _ _ hr => lowerReset_rt_eq hw.2.1 m a k ▸ hr) h
  | reuse z ci upd as =>
    dsimp only [renVal, lowerVal] at h ⊢
    obtain ⟨vs, s, hvs, h1⟩ := lmBind_mp h
    refine lmBind_mpr
      (ren_mapM_argAt_tobj_ok hw as
        (fun w hw' => hv w (Bool.or_eq_true _ _ |>.mpr (Or.inr hw'))) n vs s hvs) ?_
    exact ren_cvar_bind_ok hw (hv z (Bool.or_eq_true _ _ |>.mpr (Or.inl (beq_self_eq_true z))))
      (fun a _ _ _ _ _ hr => by
        have hrt : lowerReuse c₁ a ci upd vs k = lowerReuse c₂ a ci upd vs k := by
          dsimp only [lowerReuse]; rw [hw.2.1]
        exact hrt ▸ hr) h1


end LeanQbe.T.LeanLCNF.Passes.Control
