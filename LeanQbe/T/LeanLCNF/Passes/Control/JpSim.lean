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
    cases h2 : c₂.loop? <;> simp only [h2, LoopSim] at hls
    · cases hls
    · exact hls.1⟩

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
  fun {P n₁ n₂ c₁ c₂} hc => by
    have hl₁ : lowerCode env c₁ (.cases x alts₁) = lowerCases c₁ x (lowerAlts env c₁ alts₁) := by
      unfold lowerCode; rfl
    have hl₂ : lowerCode env c₂ (.cases x alts₂) = lowerCases c₂ x (lowerAlts env c₂ alts₂) := by
      unfold lowerCode; rfl
    have hsim : LMSim false P n₁ n₂
        (lowerCases c₁ x (lowerAlts env c₁ alts₁))
        (lowerCases c₂ x (lowerAlts env c₂ alts₂)) :=
      lowerCases_sim (noPanic := false) x hc (altsSim_of_jpAltsSim env halts hc)
    exact fun {_ _} h => (LMSim.congr hl₁ hl₂ hsim) h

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
  have hargAt : argAt { c₁ with jps := c₂.jps } = argAt c₁ := by
    funext a t; cases a <;> rfl
  have hargOwn : argOwn { c₁ with jps := c₂.jps } = argOwn c₁ := by
    funext a; cases a <;> rfl
  cases v with
  | lit l => cases l <;> rfl
  | erased => rfl
  | ap _ _ | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
  | fap _ _ | pap _ _ | box _ _ | unbox _ | isShared _ =>
    unfold lowerVal
    try simp only [lowerFap, lowerPap, hvar, hargAt, hargOwn]
  | reset m z =>
    have hres : ∀ (cc : LCtx), lowerVal env cc ty (.reset m z) k₁ =
        (cc.var z >>= fun p => lowerReset cc m p.1 k₁) := fun _ => rfl
    rw [hres, hres, hvar]
    congr 1; funext p; unfold lowerReset; dsimp only; congr 1; funext j'
    have hdec : ∀ i, lowerReset.decFields { c₁ with jps := c₂.jps } m p.1 j' i =
        lowerReset.decFields c₁ m p.1 j' i := by
      intro i; induction i with
      | zero => rfl
      | succ i ih => unfold lowerReset.decFields; rw [ih]
    rw [hdec]
  | reuse z ci upd as =>
    have hreu : ∀ (cc : LCtx), lowerVal env cc ty (.reuse z ci upd as) k₁ =
        ((as.mapM fun a => argAt cc a .tobject) >>= fun vs =>
          cc.var z >>= fun p => lowerReuse cc p.1 ci upd vs k₁) := fun _ => rfl
    rw [hreu, hreu, hargAt, hvar]; rfl

mutual
theorem lowerCode_jps_congr (env : LEnv) :
    ∀ (code : LcCode) {onJp : Nat → Bool} {c₁ c₂ : LCtx},
      LCtxJpEq onJp c₁ c₂ →
      (∀ j, countJmp j code > 0 → onJp j = true) →
      lowerCode env c₁ code = lowerCode env c₂ code
  | .let_ x ty v k, onJp, c₁, c₂, h, hj => by
    conv => lhs; unfold lowerCode
    conv => rhs; unfold lowerCode
    have hst : selfTailJump? c₁ (.let_ x ty v k) = selfTailJump? c₂ (.let_ x ty v k) := by
      unfold selfTailJump?
      cases v with
      | fap f args =>
        rw [h.1, h.2.2.2.1, h.2.2.2.2.2.1]
        cases c₂.loop? <;> try rfl
        by_cases his : isSelfTail c₂.fn c₂.params.length (.let_ x ty (.fap f args) k) = true
        · simp only [his, ↓reduceIte]
          have hmap : ∀ (as : List LcArg) (ts : List LcTy),
              ((as.zip ts).mapM fun (a, t) => argAt c₁ a t) =
              ((as.zip ts).mapM fun (a, t) => argAt c₂ a t) := by
            intro as ts; induction as generalizing ts with
            | nil => rfl
            | cons a as ih =>
              cases ts with
              | nil => rfl
              | cons t ts =>
                simp only [List.zip_cons_cons, List.mapM_cons]
                rw [argAt_jps_eq h, ih]
          rw [hmap]
        · simp [his]
      | _ => rfl
    rw [hst]
    cases selfTailJump? c₂ (.let_ x ty v k) with
    | some _ => rfl
    | none =>
      exact lowerVal_jps_eq env h ty v _ _ fun r =>
        lowerCode_jps_congr env k
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by dsimp [LCtx.bind]; rw [h.2.2.2.2.1],
           h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩ hj
  | .jp j ps b k, onJp, c₁, c₂, h, hj => by
    conv => lhs; unfold lowerCode
    conv => rhs; unfold lowerCode
    congr 1; funext lbl; congr 1; funext pvs; dsimp only
    have h' : LCtxJpEq (fun j₀ => (j₀ == j) || onJp j₀)
        { c₁ with jps := (j, lbl, ps.map (·.ty)) :: c₁.jps }
        { c₂ with jps := (j, lbl, ps.map (·.ty)) :: c₂.jps } := by
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun j₀ hj₀ => ?_⟩
      dsimp only [List.lookup]
      cases hjj : j₀ == j
      · simp only [hjj, Bool.false_or] at hj₀; exact h.2.2.2.2.2.2 j₀ hj₀
      · rfl
    have hbind : ∀ (ps₀ : List LcParam) (as₀ : List LArg) {ca cb : LCtx},
        LCtxJpEq (fun j₀ => (j₀ == j) || onJp j₀) ca cb →
        LCtxJpEq (fun j₀ => (j₀ == j) || onJp j₀) (ca.bindAll ps₀ as₀) (cb.bindAll ps₀ as₀) := by
      intro ps₀; induction ps₀ with
      | nil => intro _ _ _ hh; exact hh
      | cons p ps₀ ih =>
        intro as₀ ca cb hh; cases as₀ with
        | nil => exact hh
        | cons a as₀ =>
          dsimp only [LCtx.bindAll, List.zip_cons_cons, List.foldl_cons]
          exact ih as₀ ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1,
            by dsimp [LCtx.bind]; rw [hh.2.2.2.2.1], hh.2.2.2.2.2.1, hh.2.2.2.2.2.2⟩
    have hb_eq := lowerCode_jps_congr env b (hbind ps (pvs.map vArg) h') fun j₀ hj₀ => by
      cases hjj : j₀ == j
      · simp only [Bool.false_or]
        apply hj j₀; dsimp only [countJmp]; simp [hjj]; omega
      · simp
    have hk_eq := lowerCode_jps_congr env k h' fun j₀ hj₀ => by
      cases hjj : j₀ == j
      · simp only [Bool.false_or]
        apply hj j₀; dsimp only [countJmp]; simp [hjj]; omega
      · simp
    rw [hb_eq, hk_eq]
  | .jmp j as, onJp, c₁, c₂, h, hj => by
    unfold lowerCode
    have hon : onJp j = true := hj j (by simp [countJmp])
    rw [h.2.2.2.2.2.2 j hon, h.1]
    cases c₂.jps.lookup j with
    | none => rfl
    | some p =>
      rcases p with ⟨lbl, ts⟩; dsimp only
      split
      · rfl
      · have hmap : ∀ (as₀ : List LcArg) (ts₀ : List LcTy),
            ((as₀.zip ts₀).mapM fun (a, t) => argAt c₁ a t) =
            ((as₀.zip ts₀).mapM fun (a, t) => argAt c₂ a t) := by
          intro as₀ ts₀; induction as₀ generalizing ts₀ with
          | nil => rfl
          | cons a as₀ ih =>
            cases ts₀ with
            | nil => rfl
            | cons t ts₀ =>
              simp only [List.zip_cons_cons, List.mapM_cons]
              rw [argAt_jps_eq h, ih]
        rw [hmap]
  | .cases x alts, onJp, c₁, c₂, h, hj => by
    unfold lowerCode
    rw [lowerCases_eq, lowerCases_eq, cvar_jps_eq h x, lowerAlts_jps_congr env alts h hj]
  | .ret a, _, _, _, h, _ => by unfold lowerCode; rw [h.2.2.1, argAt_jps_eq h]
  | .unreach, _, _, _, h, _ => by unfold lowerCode; rw [h.2.1]
  | .oset x i y k, _, _, _, h, hj => by
    conv => lhs; unfold lowerCode
    conv => rhs; unfold lowerCode
    rw [cvar_jps_eq h x, argAt_jps_eq h y, lowerCode_jps_congr env k h hj]
  | .uset x i y k, _, _, _, h, hj => by
    conv => lhs; unfold lowerCode
    conv => rhs; unfold lowerCode
    rw [cvar_jps_eq h x, cvar_jps_eq h y, lowerCode_jps_congr env k h hj]
  | .sset x n o y t k, _, _, _, h, hj => by
    conv => lhs; unfold lowerCode
    conv => rhs; unfold lowerCode
    rw [cvar_jps_eq h x, argAt_jps_eq h (.var y) t, lowerCode_jps_congr env k h hj]
  | .setTag x c k, _, _, _, h, hj => by
    conv => lhs; unfold lowerCode
    conv => rhs; unfold lowerCode
    rw [cvar_jps_eq h x, lowerCode_jps_congr env k h hj]
  | .inc x n c k, _, _, _, h, hj => by
    conv => lhs; unfold lowerCode
    conv => rhs; unfold lowerCode
    rw [cvar_jps_eq h x, lowerCode_jps_congr env k h hj]
  | .dec x n c k, _, _, _, h, hj => by
    conv => lhs; unfold lowerCode
    conv => rhs; unfold lowerCode
    rw [h.2.1, cvar_jps_eq h x, lowerCode_jps_congr env k h hj]
  | .del x k, _, _, _, h, hj => by
    conv => lhs; unfold lowerCode
    conv => rhs; unfold lowerCode
    rw [h.2.1, cvar_jps_eq h x, lowerCode_jps_congr env k h hj]

theorem lowerAlts_jps_congr (env : LEnv) :
    ∀ (alts : List (LcPat × LcCode)) {onJp : Nat → Bool} {c₁ c₂ : LCtx},
      LCtxJpEq onJp c₁ c₂ →
      (∀ j, countJmpAlts j alts > 0 → onJp j = true) →
      lowerAlts env c₁ alts = lowerAlts env c₂ alts
  | [], _, _, _, _, _ => rfl
  | (p, b) :: rest, _, _, _, h, hj => by
    dsimp only [lowerAlts]
    rw [lowerCode_jps_congr env b h (fun j hj₀ => hj j (by dsimp [countJmpAlts]; omega)),
        lowerAlts_jps_congr env rest h (fun j hj₀ => hj j (by dsimp [countJmpAlts]; omega))]
end

theorem lowerCode_jp_unused (env : LEnv) (c : LCtx) (j lbl : Nat) (ts : List LcTy)
    (code : LcCode) (h0 : countJmp j code = 0) :
    lowerCode env { c with jps := (j, lbl, ts) :: c.jps } code = lowerCode env c code := by
  refine lowerCode_jps_congr env code (onJp := fun j₀ => !(j₀ == j))
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun j₀ hne => ?_⟩ (fun j₀ hpos => ?_)
  · dsimp only [List.lookup]
    simp only [Bool.not_eq_true'] at hne; simp [hne]
  · cases hjj : j₀ == j
    · rfl
    · rw [beq_iff_eq.mp hjj, h0] at hpos; omega

/-- **`UnusedJpElim` Soundness**: eliminating `.jp j ps b k` when `countJmp j k = 0` is sound. -/
theorem JpSim.unused_jp (env : LEnv) (j : Nat) (ps : List LcParam) (b k : LcCode)
    (h0 : countJmp j k = 0) : JpSim env (.jp j ps b k) k :=
  JpSim.of_single fun c n hwf n₁' e₁ hrun₁ => by
    conv at hrun₁ => lhs; unfold lowerCode
    let ts := ps.map (·.ty.toTTy)
    rw [lm_bind_run] at hrun₁; rcases hrun₁ with ⟨lbl₁, _, hlbl₁, h1⟩
    rw [fresh_run, Except.ok.injEq, Prod.mk.injEq] at hlbl₁; rcases hlbl₁ with ⟨rfl, rfl⟩
    rw [lm_bind_run] at h1; rcases h1 with ⟨pvs₁, _, hpvs₁, h2⟩
    have hpvs_eq : (ps.mapM fun p => freshVar p.ty.toTTy) = ts.mapM freshVar := by
      dsimp only [ts]; clear h2 hpvs₁
      induction ps with
      | nil => rfl
      | cons p ps ih => simp only [List.map_cons, List.mapM_cons, ih]
    rw [hpvs_eq, mapM_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hpvs₁
    rcases hpvs₁ with ⟨rfl, rfl⟩
    rw [lm_bind_run] at h2; rcases h2 with ⟨eb₁, q₁, heb₁, h3⟩
    rw [lm_bind_run] at h3; rcases h3 with ⟨ek₁, r₁, hek₁, hpure⟩
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
    -- Obtain `n + 1 + ts.length ≤ q₁` via `CodeSim.refl` on `b`:
    have hc_self := hwf.toSim
    let Pl := EqEnv.pushLbl n n ts
    let Pb := Pl.pushVars (n + 1) (n + 1) ts
    have hcBody := ((hc_self.pushJp j ps).lift (P' := Pb)
      (m₁ := n + 1 + ts.length) (m₂ := n + 1 + ts.length)
      (fun ha => ha.pushVars_old) (fun hl => hl.pushVars_old)).bindAll ps
      (ArgSim.pushVars_new Pl ts (n + 1) (n + 1))
    obtain ⟨hq₁, _, _, _, _, _⟩ := (CodeSim.refl env b).2 hcBody (fun hd => by cases hd) heb₁
    have hle_q₁ : n + 1 ≤ q₁ := by omega
    rw [lowerCode_jp_unused env c j n (ps.map (·.ty)) k h0] at hek₁
    let Pk : EnvPred := EqEnv.pushLbl1 n ts
    have hcK : LCtxSim false Pk q₁ n c c :=
      hc_self.lift
        (fun ha => ha.pushLbl1_old.mono hle_q₁ (Nat.le_refl _) fun _ _ _ _ hp => hp)
        (fun hl => hl.pushLbl1_old.mono hle_q₁ (Nat.le_refl _) fun _ _ _ _ hp => hp)
    obtain ⟨hr₁, ek₂, r₂, hek₂, hr₂, hwpK⟩ :=
      (CodeSim.refl env k).2 hcK (fun hd => by cases hd) hek₁
    refine ⟨by omega, ek₂, r₂, hek₂, hr₂, fun Γ _ Q X ρ₁ J₁ ρ₂ J₂ m _ ⟨rfl, rfl⟩ hwpG => ?_⟩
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

mutual
theorem alphaRenameCode_next_le :
    ∀ (code : LcCode) (σ τ : List (Nat × Nat)) (next : Nat),
      next ≤ (alphaRenameCode σ τ next code).2
  | .let_ x _ _ k, σ, τ, next => by
    dsimp only [alphaRenameCode]
    exact Nat.le_trans (Nat.le_succ _) (alphaRenameCode_next_le k ((x, next) :: σ) τ (next + 1))
  | .jp j ps b k, σ, τ, next => by
    dsimp only [alphaRenameCode]
    have hfp : next + 1 ≤ (freshParams σ (next + 1) ps).2.2 := by
      clear b k; revert σ
      generalize next + 1 = n
      induction ps generalizing n with
      | nil => intro _; exact Nat.le_refl _
      | cons p ps ih =>
        intro s; dsimp only [freshParams]
        rcases h : freshParams ((p.id, n) :: s) (n + 1) ps with ⟨_, _, n'⟩
        have ihn := ih (n + 1) ((p.id, n) :: s); rw [h] at ihn
        dsimp only at ihn ⊢; omega
    rcases h1 : freshParams σ (next + 1) ps with ⟨ps', σb, next1⟩
    rw [h1] at hfp; dsimp only at hfp
    rcases h2 : alphaRenameCode σb ((j, next) :: τ) next1 b with ⟨b', next2⟩
    have hb := alphaRenameCode_next_le b σb ((j, next) :: τ) next1; rw [h2] at hb
    rcases h3 : alphaRenameCode σ ((j, next) :: τ) next2 k with ⟨k', next3⟩
    have hk := alphaRenameCode_next_le k σ ((j, next) :: τ) next2; rw [h3] at hk
    dsimp only at hb hk ⊢; omega
  | .jmp _ _, _, _, _ | .ret _, _, _, _ | .unreach, _, _, _ => Nat.le_refl _
  | .cases _ alts, σ, τ, next => by
    dsimp only [alphaRenameCode]; exact alphaRenameAlts_next_le alts σ τ next
  | .oset _ _ _ k, σ, τ, next | .uset _ _ _ k, σ, τ, next
  | .sset _ _ _ _ _ k, σ, τ, next | .setTag _ _ k, σ, τ, next
  | .inc _ _ _ k, σ, τ, next | .dec _ _ _ k, σ, τ, next
  | .del _ k, σ, τ, next => by
    dsimp only [alphaRenameCode]
    rcases h : alphaRenameCode σ τ next k with ⟨_, n'⟩
    have hk := alphaRenameCode_next_le k σ τ next; rw [h] at hk; exact hk

theorem alphaRenameAlts_next_le :
    ∀ (alts : List (LcPat × LcCode)) (σ τ : List (Nat × Nat)) (next : Nat),
      next ≤ (alphaRenameAlts σ τ next alts).2
  | [], _, _, _ => Nat.le_refl _
  | (_, b) :: rest, σ, τ, next => by
    dsimp only [alphaRenameAlts]
    rcases h1 : alphaRenameCode σ τ next b with ⟨_, n1⟩
    have hb := alphaRenameCode_next_le b σ τ next; rw [h1] at hb
    rcases h2 : alphaRenameAlts σ τ n1 rest with ⟨_, n2⟩
    have hr := alphaRenameAlts_next_le rest σ τ n1; rw [h2] at hr
    dsimp only; omega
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
    ∀ {n b n'}, (m₁ >>= f).run n = .ok (b, n') → (m₂ >>= f).run n = .ok (b, n') := by
  intro n b n' h; rw [lm_bind_run] at h ⊢
  rcases h with ⟨a, s, h1, h2⟩; exact ⟨a, s, hm n a s h1, h2⟩

theorem ren_cvar_fst_ok {σ : List (Nat × Nat)} {on : Nat → Bool} {c₁ c₂ : LCtx}
    (hw : VarWidthEq σ on c₁ c₂) {z : Nat} (hz : on z = true) :
    ∀ n a s, (do pure (← c₁.var z).1).run n = .ok (a, s) →
      (do pure (← c₂.var (renVar σ z)).1).run n = .ok (a, s) := by
  intro n a s h; dsimp only [LCtx.var] at h ⊢
  cases hlu : c₁.vars.lookup z with
  | none => rw [hlu] at h; cases h
  | some p =>
    rcases p with ⟨za, t₁⟩; rw [hlu] at h
    obtain ⟨t₂, hlu₂, _⟩ := hw.2.2 z hz za t₁ hlu
    rw [hlu₂]; exact h

theorem ren_argAt_ok {σ : List (Nat × Nat)} {on : Nat → Bool} {c₁ c₂ : LCtx}
    (hw : VarWidthEq σ on c₁ c₂) {a : LcArg} (t : LcTy)
    (ha : ∀ z, argUsesVar z a = true → on z = true) :
    ∀ n r s, (argAt c₁ a t).run n = .ok (r, s) →
      (argAt c₂ (renArg σ a) t).run n = .ok (r, s) := by
  cases a with
  | erased => intro _ _ _ h; exact h
  | var z =>
    intro n r s h; dsimp only [argAt, renArg, LCtx.var] at h ⊢
    cases hlu : c₁.vars.lookup z with
    | none => rw [hlu] at h; cases h
    | some p =>
      rcases p with ⟨za, t₁⟩; rw [hlu] at h
      obtain ⟨t₂, hlu₂, hweq⟩ := hw.2.2 z (ha z (by simp [argUsesVar])) za t₁ hlu
      rw [hlu₂]; simp only [pure_bind] at h ⊢; rw [hweq]
      by_cases htw : (t₁.width == t.width) = true
      · simp only [htw, ↓reduceIte] at h ⊢; exact h
      · simp only [htw, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem ren_argOwn_ok {σ : List (Nat × Nat)} {on : Nat → Bool} {c₁ c₂ : LCtx}
    (hw : VarWidthEq σ on c₁ c₂) {a : LcArg}
    (ha : ∀ z, argUsesVar z a = true → on z = true) :
    ∀ n r s, (argOwn c₁ a).run n = .ok (r, s) →
      (argOwn c₂ (renArg σ a)).run n = .ok (r, s) := by
  cases a with
  | erased => intro _ _ _ h; exact h
  | var z => exact ren_cvar_fst_ok hw (ha z (by simp [argUsesVar]))

theorem ren_mapM_argOwn_ok {σ : List (Nat × Nat)} {on : Nat → Bool} {c₁ c₂ : LCtx}
    (hw : VarWidthEq σ on c₁ c₂) :
    ∀ (as : List LcArg), (∀ z, argsUseVar z as = true → on z = true) →
      ∀ n rs s, (as.mapM (argOwn c₁)).run n = .ok (rs, s) →
        ((renArgs σ as).mapM (argOwn c₂)).run n = .ok (rs, s)
  | [], _, _, _, _, h => h
  | a :: as, has, n, rs, s, h => by
    dsimp only [renArgs]; simp only [List.mapM_cons] at h ⊢
    rw [lm_bind_run] at h; rcases h with ⟨r, u, hr, hrs⟩
    rw [lm_bind_run] at hrs; rcases hrs with ⟨tl, v, htl, hp⟩
    rw [lm_bind_run]
    refine ⟨r, u, ren_argOwn_ok hw (fun z hz => has z (by simp [argsUseVar, hz])) n r u hr, ?_⟩
    rw [lm_bind_run]
    exact ⟨tl, v,
      ren_mapM_argOwn_ok hw as (fun z hz => has z (by simp [argsUseVar, hz])) u tl v htl, hp⟩

theorem ren_mapM_argAt_tobj_ok {σ : List (Nat × Nat)} {on : Nat → Bool} {c₁ c₂ : LCtx}
    (hw : VarWidthEq σ on c₁ c₂) :
    ∀ (as : List LcArg), (∀ z, argsUseVar z as = true → on z = true) →
      ∀ n rs s, (as.mapM fun a => argAt c₁ a .tobject).run n = .ok (rs, s) →
        ((renArgs σ as).mapM fun a => argAt c₂ a .tobject).run n = .ok (rs, s)
  | [], _, _, _, _, h => h
  | a :: as, has, n, rs, s, h => by
    dsimp only [renArgs]; simp only [List.mapM_cons] at h ⊢
    rw [lm_bind_run] at h; rcases h with ⟨r, u, hr, hrs⟩
    rw [lm_bind_run] at hrs; rcases hrs with ⟨tl, v, htl, hp⟩
    rw [lm_bind_run]
    refine ⟨r, u,
      ren_argAt_ok hw .tobject (fun z hz => has z (by simp [argsUseVar, hz])) n r u hr, ?_⟩
    rw [lm_bind_run]
    exact ⟨tl, v,
      ren_mapM_argAt_tobj_ok hw as (fun z hz => has z (by simp [argsUseVar, hz])) u tl v htl, hp⟩

theorem ren_mapM_zip_tys_ok {σ : List (Nat × Nat)} {on : Nat → Bool} {c₁ c₂ : LCtx}
    (hw : VarWidthEq σ on c₁ c₂) :
    ∀ (as : List LcArg) (ts : List LcTy), (∀ z, argsUseVar z as = true → on z = true) →
      ∀ n rs s, ((as.zip ts).mapM fun (a, t) => argAt c₁ a t).run n = .ok (rs, s) →
        (((renArgs σ as).zip ts).mapM fun (a, t) => argAt c₂ a t).run n = .ok (rs, s)
  | [], _, _, _, _, _, h => h
  | _ :: _, [], _, _, _, _, h => h
  | a :: as, t :: ts, has, n, rs, s, h => by
    dsimp only [renArgs]; simp only [List.zip_cons_cons, List.mapM_cons] at h ⊢
    rw [lm_bind_run] at h; rcases h with ⟨r, u, hr, hrs⟩
    rw [lm_bind_run] at hrs; rcases hrs with ⟨tl, v, htl, hp⟩
    rw [lm_bind_run]
    refine ⟨r, u, ren_argAt_ok hw t (fun z hz => has z (by simp [argsUseVar, hz])) n r u hr, ?_⟩
    rw [lm_bind_run]
    exact ⟨tl, v,
      ren_mapM_zip_tys_ok hw as ts (fun z hz => has z (by simp [argsUseVar, hz])) u tl v htl, hp⟩

theorem ren_mapM_zip_params_ok {σ : List (Nat × Nat)} {on : Nat → Bool} {c₁ c₂ : LCtx}
    (hw : VarWidthEq σ on c₁ c₂) :
    ∀ (as : List LcArg) (ps : List LcParam), (∀ z, argsUseVar z as = true → on z = true) →
      ∀ n rs s,
        ((as.zip ps).mapM fun (a, (p : LcParam)) =>
          do pure (← argAt c₁ a p.ty, p.ty.toTTy)).run n = .ok (rs, s) →
        (((renArgs σ as).zip ps).mapM fun (a, (p : LcParam)) =>
          do pure (← argAt c₂ a p.ty, p.ty.toTTy)).run n = .ok (rs, s)
  | [], _, _, _, _, _, h => h
  | _ :: _, [], _, _, _, _, h => h
  | a :: as, p :: ps, has, n, rs, s, h => by
    dsimp only [renArgs]; simp only [List.zip_cons_cons, List.mapM_cons] at h ⊢
    rw [lm_bind_run] at h; rcases h with ⟨r, u, hr, hrs⟩
    rw [lm_bind_run] at hr; rcases hr with ⟨v, u', hv, hp1⟩
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp1; rcases hp1 with ⟨rfl, rfl⟩
    rw [lm_bind_run] at hrs; rcases hrs with ⟨tl, w, htl, hp⟩
    rw [lm_bind_run]; refine ⟨(v, p.ty.toTTy), u', ?_, ?_⟩
    · rw [lm_bind_run]
      exact ⟨v, u',
        ren_argAt_ok hw p.ty (fun z hz => has z (by simp [argsUseVar, hz])) n v u' hv, rfl⟩
    · rw [lm_bind_run]
      exact ⟨tl, w,
        ren_mapM_zip_params_ok hw as ps
          (fun z hz => has z (by simp [argsUseVar, hz])) u' tl w htl, hp⟩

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
    | nat m =>
      have hnat : ∀ (cc : LCtx), lowerVal env cc ty (.lit (.nat m)) k =
          if m < 2 ^ 63 then k (imm64 (2 * m + 1))
          else match env.bigNatLits.lookup m with
            | some slot => readBigNatLit cc.rt slot m k
            | none => lfail s!"LeanLCNF ({cc.fn}): big Nat literal {m} has no global slot" :=
        fun _ => rfl
      dsimp only [renVal]; rw [hnat] at h ⊢; rw [← hw.1, ← hw.2.1]; exact h
    | scalar _ => exact h
    | str _ =>
      dsimp only [renVal, lowerVal] at h ⊢; rw [← hw.1, ← hw.2.1]; exact h
  | erased => exact h
  | ap f as =>
    dsimp only [renVal, lowerVal] at h ⊢; rw [← hw.2.1]
    rw [lm_bind_run] at h; rcases h with ⟨⟨fa, ft⟩, s, hf, h1⟩
    dsimp only [LCtx.var] at hf
    cases hlu : c₁.vars.lookup f with
    | none => rw [hlu] at hf; cases hf
    | some pf =>
      rcases pf with ⟨fa', ft'⟩; rw [hlu, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hf
      rcases hf with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨ft₂, hlu₂, _⟩ := hw.2.2 f (hv f (by simp [valUsesVar])) fa ft hlu
      rw [lm_bind_run]; refine ⟨(fa, ft₂), n, by dsimp [LCtx.var]; rw [hlu₂]; rfl, ?_⟩
      dsimp only at h1 ⊢; rw [renArgs_length]
      exact lm_bind_ok_left
        (ren_mapM_argOwn_ok hw as fun z hz => hv z (by simp [valUsesVar, hz])) h1
  | ctor ci as =>
    unfold lowerVal at h; dsimp only [renVal]; unfold lowerVal
    by_cases hsc : ci.isScalar = true
    · simp only [hsc, ↓reduceIte] at h ⊢; exact h
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h ⊢; rw [← hw.2.1]
      exact lm_bind_ok_left
        (ren_mapM_argAt_tobj_ok hw as fun z hz => hv z (by simp [valUsesVar, hz])) h
  | oproj i z | uproj i z =>
    dsimp only [renVal, lowerVal] at h ⊢
    rw [lm_bind_run] at h; rcases h with ⟨⟨za, zt⟩, s, hz, h1⟩
    dsimp only [LCtx.var] at hz
    cases hlu : c₁.vars.lookup z with
    | none => rw [hlu] at hz; cases hz
    | some pz =>
      rcases pz with ⟨za', zt'⟩; rw [hlu, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hz
      rcases hz with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨zt₂, hlu₂, _⟩ := hw.2.2 z (hv z (by simp [valUsesVar])) za zt hlu
      rw [lm_bind_run]; exact ⟨(za, zt₂), n, by dsimp [LCtx.var]; rw [hlu₂]; rfl, h1⟩
  | sproj m off z =>
    dsimp only [renVal, lowerVal] at h ⊢
    rw [lm_bind_run] at h; rcases h with ⟨⟨za, zt⟩, s, hz, h1⟩
    dsimp only [LCtx.var] at hz
    cases hlu : c₁.vars.lookup z with
    | none => rw [hlu] at hz; cases hz
    | some pz =>
      rcases pz with ⟨za', zt'⟩; rw [hlu, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hz
      rcases hz with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨zt₂, hlu₂, _⟩ := hw.2.2 z (hv z (by simp [valUsesVar])) za zt hlu
      rw [lm_bind_run]; exact ⟨(za, zt₂), n, by dsimp [LCtx.var]; rw [hlu₂]; rfl, h1⟩
  | fap f as =>
    dsimp only [renVal, lowerVal, lowerFap] at h ⊢
    rw [← hw.1, ← hw.2.1, renArgs_length]
    cases hd : env.decls.lookup f <;> rw [hd] at h
    · exact lm_bind_ok_left
        (ren_mapM_argOwn_ok hw as fun z hz => hv z (by simp [valUsesVar, hz])) h
    · rename_i d; dsimp only at h ⊢
      by_cases h0 : (d.params.isEmpty && !d.retTy.isScalar) = true
      · simp only [h0, ↓reduceIte] at h ⊢; exact h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases har : (as.length != d.params.length) = true
        · simp only [har, ↓reduceIte] at h ⊢; exact h
        · simp only [har, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact lm_bind_ok_left
            (ren_mapM_zip_params_ok hw as d.params fun z hz => hv z (by simp [valUsesVar, hz])) h
  | pap f as =>
    have hpap : ∀ (cc : LCtx) va, lowerVal env cc ty (.pap f va) k = lowerPap env cc f va k :=
      fun _ _ => rfl
    dsimp only [renVal]; rw [hpap] at h; rw [hpap]; unfold lowerPap at h ⊢
    rw [← hw.2.1, renArgs_length]
    cases hfid : env.funIds.lookup f <;> rw [hfid] at h
    · exact h
    · cases hd : env.decls.lookup f <;> rw [hd] at h
      · exact h
      · dsimp only at h ⊢
        exact lm_bind_ok_left
          (ren_mapM_argOwn_ok hw as fun z hz => hv z (by simp [valUsesVar, hz])) h
  | reset m z =>
    have hres : ∀ (cc : LCtx) zz, lowerVal env cc ty (.reset m zz) k =
        (cc.var zz >>= fun p => lowerReset cc m p.1 k) := fun _ _ => rfl
    dsimp only [renVal]; rw [hres] at h; rw [hres]
    rw [lm_bind_run] at h; rcases h with ⟨⟨za, zt⟩, s, hz, h1⟩
    dsimp only [LCtx.var] at hz
    cases hlu : c₁.vars.lookup z with
    | none => rw [hlu] at hz; cases hz
    | some pz =>
      rcases pz with ⟨za', zt'⟩; rw [hlu, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hz
      rcases hz with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨zt₂, hlu₂, _⟩ := hw.2.2 z (hv z (by simp [valUsesVar])) za zt hlu
      have hl : lowerReset c₂ m za k = lowerReset c₁ m za k := by
        unfold lowerReset; rw [hw.2.1]; congr 1; funext j'
        have hdec : ∀ i, lowerReset.decFields c₂ m za j' i = lowerReset.decFields c₁ m za j' i := by
          intro i; induction i with
          | zero => rfl
          | succ i ih => unfold lowerReset.decFields; rw [hw.2.1, ih]
        rw [hdec]
      rw [lm_bind_run]; refine ⟨(za, zt₂), n, by dsimp [LCtx.var]; rw [hlu₂]; rfl, ?_⟩
      dsimp only at h1 ⊢; rw [hl]; exact h1
  | reuse z ci upd as =>
    have hreu : ∀ (cc : LCtx) zz va, lowerVal env cc ty (.reuse zz ci upd va) k =
        ((va.mapM fun a => argAt cc a .tobject) >>= fun vs =>
          cc.var zz >>= fun p => lowerReuse cc p.1 ci upd vs k) := fun _ _ _ => rfl
    dsimp only [renVal]; rw [hreu] at h; rw [hreu]
    rw [lm_bind_run] at h; rcases h with ⟨vs, s, hvs, h1⟩
    rw [lm_bind_run] at h1; rcases h1 with ⟨⟨za, zt⟩, u, hz, h2⟩
    dsimp only [LCtx.var] at hz
    cases hlu : c₁.vars.lookup z with
    | none => rw [hlu] at hz; cases hz
    | some pz =>
      rcases pz with ⟨za', zt'⟩; rw [hlu, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hz
      rcases hz with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨zt₂, hlu₂, _⟩ := hw.2.2 z (hv z (by simp [valUsesVar])) za zt hlu
      rw [lm_bind_run]; refine ⟨vs, s,
        ren_mapM_argAt_tobj_ok hw as (fun w hw' => hv w (by simp [valUsesVar, hw'])) n vs s hvs, ?_⟩
      have hl : lowerReuse c₂ za ci upd vs k = lowerReuse c₁ za ci upd vs k := by
        unfold lowerReuse; rw [hw.2.1]
      rw [lm_bind_run]; refine ⟨(za, zt₂), s, by dsimp [LCtx.var]; rw [hlu₂]; rfl, ?_⟩
      dsimp only at h2 ⊢; rw [hl]; exact h2
  | box t z =>
    dsimp only [renVal, lowerVal] at h ⊢; rw [← hw.2.1]
    rw [lm_bind_run] at h; rcases h with ⟨⟨za, zt⟩, s, hz, h1⟩
    dsimp only [LCtx.var] at hz
    cases hlu : c₁.vars.lookup z with
    | none => rw [hlu] at hz; cases hz
    | some pz =>
      rcases pz with ⟨za', zt'⟩; rw [hlu, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hz
      rcases hz with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨zt₂, hlu₂, _⟩ := hw.2.2 z (hv z (by simp [valUsesVar])) za zt hlu
      rw [lm_bind_run]; exact ⟨(za, zt₂), n, by dsimp [LCtx.var]; rw [hlu₂]; rfl, h1⟩
  | unbox z =>
    dsimp only [renVal, lowerVal] at h ⊢
    rw [lm_bind_run] at h; rcases h with ⟨⟨za, zt⟩, s, hz, h1⟩
    dsimp only [LCtx.var] at hz
    cases hlu : c₁.vars.lookup z with
    | none => rw [hlu] at hz; cases hz
    | some pz =>
      rcases pz with ⟨za', zt'⟩; rw [hlu, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hz
      rcases hz with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨zt₂, hlu₂, _⟩ := hw.2.2 z (hv z (by simp [valUsesVar])) za zt hlu
      rw [lm_bind_run]; exact ⟨(za, zt₂), n, by dsimp [LCtx.var]; rw [hlu₂]; rfl, h1⟩
  | isShared z =>
    dsimp only [renVal, lowerVal] at h ⊢
    rw [lm_bind_run] at h; rcases h with ⟨⟨za, zt⟩, s, hz, h1⟩
    dsimp only [LCtx.var] at hz
    cases hlu : c₁.vars.lookup z with
    | none => rw [hlu] at hz; cases hz
    | some pz =>
      rcases pz with ⟨za', zt'⟩; rw [hlu, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hz
      rcases hz with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨zt₂, hlu₂, _⟩ := hw.2.2 z (hv z (by simp [valUsesVar])) za zt hlu
      rw [lm_bind_run]; exact ⟨(za, zt₂), n, by dsimp [LCtx.var]; rw [hlu₂]; rfl, h1⟩


end LeanQbe.T.LeanLCNF.Passes.Control
