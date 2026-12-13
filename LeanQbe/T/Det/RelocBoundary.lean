/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Det.TargetLift
import LeanQbe.T.Det.DetTactics

/-!
# Entry-Wrapper & Boundary-Chaining Relocation Soundness (`RelocBoundary`)

Proves placement-invariance for `.hdr`-only entry/wrapper functions (`Fn.relocCheckEntry`)
across ANY two valid placements (`ValidPair` — ZERO `GoodPair` required!):
- **`CalleeBoundaryReloc`:** Per-callee boundary summary threaded with `Env.ofModule M Γ`.
- **`calleeBoundary_of_fn` / `calleeBoundary_of_phase`:** Lifts any checked phase function
  (`FnRelocLockstep` + header-move lemma) into a `CalleeBoundaryReloc` entry via
  `Fn.detOutcome_reloc_any_valid`.
- **`Fn.relocCheckEntry_sound_valid` / `Fn.relocCheckEntry_sound` / `Fn.relocCheckEntry_cal`:**
  Structural induction over `TFlat` + `Closed` continuations mirroring `wp_terminates_flat`,
  advancing `wp` on run 1 and `interpFlat` on both runs with NO `GoodPair` assumption.
- **`detFunc_of_reloc`:** Generic `Classical.choice` packaging turning pairwise placement
  invariance into an explicit pure function `F : In → Out`.
-/

set_option autoImplicit false

namespace LeanQbe.T

/-! ## 1. `CalleeBoundaryReloc` & Combinators -/

/-- Callee relocation summary for boundary calls inside an entry wrapper, threaded with
`Env.ofModule M Γ` so every callee's unary precondition and module signature are available. -/
@[expose] public def CalleeBoundaryReloc (cfg : RelocCfg) (ρ₁ ρ₂ : Placement)
    (Γ : Env) (M : Module) (sigs : SigLookup) : Prop :=
  ∀ (g : Sym) (as bs : List Ty) (sig : RelocSig),
    sigs g = some sig →
    ∀ (xs₁ xs₂ : Tup Val as) (m₁ m₂ : Mem 64) (Q₁ : Post bs),
      Env.ofModule M Γ g as bs xs₁ m₁ Q₁ (fun _ _ _ _ => False) →
      TupValRel cfg ρ₁ ρ₂ sig.argKinds as xs₁ xs₂ →
      MemRel cfg ρ₁ ρ₂ m₁ m₂ →
      ∃ body : Func as bs, lookupFn M g as bs = some body ∧
        ∀ fuel₁ r₁ m₁',
          interpFunc M fuel₁ body xs₁ m₁ = .ok r₁ m₁' →
          ∃ fuel₂ r₂ m₂',
            interpFunc M fuel₂ body xs₂ m₂ = .ok r₂ m₂' ∧
            TupValRel cfg ρ₁ ρ₂ sig.retKinds bs r₁ r₂ ∧
            MemRel cfg ρ₁ ρ₂ m₁' m₂'

public theorem CalleeBoundaryReloc.empty {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {Γ : Env} {M : Module} :
    CalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M (fun _ => none) :=
  fun _ _ _ _ h => by cases h

public theorem CalleeBoundaryReloc.union {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {Γ : Env} {M : Module}
    {sigs₁ sigs₂ : SigLookup}
    (h1 : CalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M sigs₁)
    (h2 : CalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M sigs₂) :
    CalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M (fun g => (sigs₁ g).or (sigs₂ g)) := by
  intro g as bs sig hsig xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm
  dsimp only at hsig
  cases hs1 : sigs₁ g with
  | some s1 =>
    rw [hs1, Option.some_or, Option.some.injEq] at hsig; subst hsig
    exact h1 g as bs s1 hs1 xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm
  | none =>
    rw [hs1, Option.none_or] at hsig
    exact h2 g as bs sig hsig xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm

public theorem CalleeBoundaryReloc.of_mono {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {Γ : Env} {M : Module}
    {sigs₁ sigs₂ : SigLookup}
    (hsub : ∀ g sig, sigs₁ g = some sig → sigs₂ g = some sig)
    (h : CalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M sigs₂) :
    CalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M sigs₁ :=
  fun g as bs sig hsig => h g as bs sig (hsub g sig hsig)

/-- Lift a single concrete function `fn ∈ M.fns` with a pointwise relocation summary into a
singleton `CalleeBoundaryReloc` entry. -/
public theorem calleeBoundary_of_fn {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {Γ : Env} {M : Module}
    (hnd : M.namesNodup) {fn : Fn} (hfn : fn ∈ M.fns) {sig : RelocSig}
    (hrel : ∀ (xs₁ xs₂ : Tup Val fn.as) (m₁ m₂ : Mem 64) (Q₁ : Post fn.rs),
      Γ fn.name fn.as fn.rs xs₁ m₁ Q₁ (fun _ _ _ _ => False) →
      TupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as xs₁ xs₂ →
      MemRel cfg ρ₁ ρ₂ m₁ m₂ →
      ∀ fuel₁ r₁ m₁',
        interpFn M fuel₁ fn xs₁ m₁ = .ok r₁ m₁' →
        ∃ fuel₂ r₂ m₂',
          interpFn M fuel₂ fn xs₂ m₂ = .ok r₂ m₂' ∧
          TupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧
          MemRel cfg ρ₁ ρ₂ m₁' m₂') :
    CalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M (fun g => if g == fn.name then some sig else none) := by
  intro g as bs sig' hsig xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm
  dsimp only at hsig
  by_cases hgn : g = fn.name
  · simp only [hgn, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hsig
    subst hgn; subst hsig
    by_cases hty : (as, bs) = (fn.as, fn.rs)
    · rcases Prod.mk.inj hty with ⟨rfl, rfl⟩
      exact ⟨fn.body, lookupFn_of_mem hnd hfn, hrel xs₁ xs₂ m₁ m₂ Q₁ hΓ.2 hargs hm⟩
    · exact False.elim (Env.ofModule_empty_off_sig hnd Γ hfn hty xs₁ m₁ Q₁ _ hΓ)
  · simp only [beq_iff_eq, hgn, ↓reduceIte] at hsig; cases hsig

/-- One-line constructor for any checked phase function via `Fn.detOutcome_reloc_any_valid`:
given `FnRelocLockstep` + a header-move lemma `hmove` showing `Γ fn.name` transfers across
`MemRel` to ANY valid placement `ρ`, immediately produces a `CalleeBoundaryReloc` entry. -/
public theorem calleeBoundary_of_phase {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {Γ : Env} {M : Module}
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    (hV₁ : ValidPlacement cfg ρ₁) (hV₂ : ValidPlacement cfg ρ₂)
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit cfg ρ₁) (hfrs : cfg.fieldRangesScalar = true)
    {fn : Fn} (hfn : fn ∈ M.fns) {sig : RelocSig}
    (hlock : FnRelocLockstep cfg M fn sig)
    (htr_arg : sig.argKinds.all RKind.isTransitive = true)
    (htr_ret : sig.retKinds.all RKind.isTransitive = true)
    (hmove : ∀ xs₁ m₁ Q₁,
      Γ fn.name fn.as fn.rs xs₁ m₁ Q₁ (fun _ _ _ _ => False) →
      ∀ ρ xs m, ValidPlacement cfg ρ → (∀ r < cfg.numRegions, ρ₁.size r = ρ.size r) →
        TupValRel cfg ρ₁ ρ sig.argKinds fn.as xs₁ xs → MemRel cfg ρ₁ ρ m₁ m →
        ∃ Q, Γ fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    CalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M (fun g => if g == fn.name then some sig else none) := by
  refine calleeBoundary_of_fn hM.nodup hfn fun xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm fuel₁ r₁ m₁' h1 => ?_
  obtain ⟨r₂, m₂', h2, _, _, hret, hm'⟩ :=
    Fn.detOutcome_reloc_any_valid hlock hV₁ hV₂ hsz hfit hfrs htr_arg htr_ret hargs hm h1
      (fun ρ xs m hV hsz' ha' hm' => by
        obtain ⟨Q, hQ⟩ := hmove xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' ha' hm'
        exact hM.interpFn_not_ub hext hfn hQ fuel₁)
  exact ⟨fuel₁, r₂, m₂', h2, hret, hm'⟩

/-! ## 2. Run-2 Operation Progress (`evalOp_some_of_checkOp`) -/

private theorem evalOp_some_of_checkOp {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {rs : List Ty} (op : Op K rs) {vis : List VarInfo}
    (hchk : checkOp cfg nv env op = some vis)
    {r₁ : Tup Val rs} (he₁ : evalOp vs₁ op = some r₁) :
    ∃ r₂, evalOp vs₂ op = some r₂ := by
  dsimp only [checkOp] at hchk
  cases hdet : NvKit.opCodeIsDet op.code
  · rw [hdet] at hchk; simp only [Bool.not_false, ↓reduceIte] at hchk; cases hchk
  · rw [hdet] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    rcases op with ⟨code, args⟩
    dsimp only at hchk he₁ ⊢
    have hfall : checkAllScalArgs nv env args = true → ∃ r₂, evalOp vs₂ ⟨code, args⟩ = some r₂ := by
      intro hsc
      dsimp only [evalOp] at he₁ ⊢
      cases ha1 : evalArgs vs₁ args with
      | none => rw [ha1] at he₁; cases he₁
      | some va1 =>
        rw [ha1] at he₁; simp only [Option.bind_eq_bind, Option.bind_some] at he₁
        obtain ⟨va2, ha2⟩ := evalArgs_some_of_checkAllScalArgs henv hsc ha1
        have heq := checkAllScalArgs_sound henv hsc ha1 ha2
        subst heq
        exact ⟨r₁, by rw [ha2]; exact he₁⟩
    have hfallChk : (if checkAllScalArgs nv env args then
        some (rs.map fun _ => .ofKind (.scal .any)) else none) = some vis →
        ∃ r₂, evalOp vs₂ ⟨code, args⟩ = some r₂ := by
      intro hc
      cases hsc : checkAllScalArgs nv env args <;> rw [hsc] at hc
      · cases hc
      · exact hfall hsc
    have hbin : ∀ {n : Nat} {a b : Arg K (.bits n)} {r₁' : Tup Val [.bits n]}
        (f : OpCode [.bits n, .bits n] [.bits n]),
        (∀ x y : BitVec n, ∃ z, f.eval? (x, y, ()) = some z) →
        (∃ va, argInfo nv env (.bits n) a = some va) →
        (∃ vb, argInfo nv env (.bits n) b = some vb) →
        evalOp vs₁ ⟨f, (a, b, ())⟩ = some r₁' →
        ∃ r₂, evalOp vs₂ ⟨f, (a, b, ())⟩ = some r₂ := by
      intro n a b r₁' f htot ⟨va, hai⟩ ⟨vb, hbi⟩ he
      dsimp only [evalOp, evalArgs] at he ⊢
      cases ha1 : evalArg vs₁ a with
      | none => rw [ha1] at he; cases he
      | some a₁ =>
        cases hb1 : evalArg vs₁ b with
        | none => rw [ha1, hb1] at he; cases he
        | some b₁ =>
          obtain ⟨a₂, ha2⟩ := evalArg_some_of_argInfo henv hai ha1
          obtain ⟨b₂, hb2⟩ := evalArg_some_of_argInfo henv hbi hb1
          obtain ⟨z, hz⟩ := htot a₂ b₂
          exact ⟨z, by rw [ha2, hb2]; exact hz⟩
    cases code with
    | copy t | declassify t =>
      rcases args with ⟨a, ⟨⟩⟩
      dsimp only [checkOpCode] at hchk
      peel1 hchk => _vi hai
      dsimp only [evalOp, evalArgs] at he₁ ⊢
      peel1 he₁ => _a₁ ha1
      obtain ⟨a₂, ha2⟩ := evalArg_some_of_argInfo henv hai ha1
      exact ⟨(a₂, ()), by rw [ha2]; rfl⟩
    | not t =>
      cases t with
      | bool =>
        rcases args with ⟨a, ⟨⟩⟩
        dsimp only [checkOpCode] at hchk
        peel1 hchk => _vi hai
        dsimp only [evalOp, evalArgs] at he₁ ⊢
        peel1 he₁ => _a₁ ha1
        obtain ⟨a₂, ha2⟩ := evalArg_some_of_argInfo henv hai ha1
        exact ⟨(!a₂, ()), by rw [ha2]; rfl⟩
      | bits n =>
        rcases args with ⟨a, ⟨⟩⟩
        dsimp only [checkOpCode] at hchk
        peel1 hchk => _vi hai
        dsimp only [evalOp, evalArgs] at he₁ ⊢
        peel1 he₁ => _a₁ ha1
        obtain ⟨a₂, ha2⟩ := evalArg_some_of_argInfo henv hai ha1
        exact ⟨(~~~a₂, ()), by rw [ha2]; dsimp only [OpCode.eval?, lift1]⟩
      | float _ | pair _ _ =>
        dsimp only [checkOpCode] at hchk; exact hfallChk hchk
    | select t =>
      rcases args with ⟨c, a, b, ⟨⟩⟩
      dsimp only [checkOpCode] at hchk
      peel1 hchk => _vc hci
      peel1 hchk => _va hai
      peel1 hchk => _vb hbi
      dsimp only [evalOp, evalArgs] at he₁ ⊢
      peel1 he₁ => _c₁ hc1
      peel1 he₁ => _a₁ ha1
      peel1 he₁ => _b₁ hb1
      obtain ⟨c₂, hc2⟩ := evalArg_some_of_argInfo henv hci hc1
      obtain ⟨a₂, ha2⟩ := evalArg_some_of_argInfo henv hai ha1
      obtain ⟨b₂, hb2⟩ := evalArg_some_of_argInfo henv hbi hb1
      exact ⟨(if c₂ then a₂ else b₂, ()), by rw [hc2, ha2, hb2]; rfl⟩
    | zext m n =>
      rcases args with ⟨a, ⟨⟩⟩
      dsimp only [checkOpCode] at hchk
      by_cases hle : m ≤ n
      · simp only [hle, ↓reduceIte] at hchk
        peel1 hchk => _vi hai
        dsimp only [evalOp, evalArgs] at he₁ ⊢
        peel1 he₁ => _a₁ ha1
        obtain ⟨a₂, ha2⟩ := evalArg_some_of_argInfo henv hai ha1
        exact ⟨(a₂.setWidth n, ()), by rw [ha2]; dsimp only [OpCode.eval?]⟩
      · simp only [hle, ↓reduceIte] at hchk; cases hchk
    | trunc m n =>
      rcases args with ⟨a, ⟨⟩⟩
      dsimp only [checkOpCode] at hchk
      by_cases hle : n ≤ m
      · simp only [hle, ↓reduceIte] at hchk
        peel1 hchk => _vi hai
        dsimp only [evalOp, evalArgs] at he₁ ⊢
        peel1 he₁ => _a₁ ha1
        obtain ⟨a₂, ha2⟩ := evalArg_some_of_argInfo henv hai ha1
        exact ⟨(a₂.setWidth n, ()), by rw [ha2]; dsimp only [OpCode.eval?]⟩
      · simp only [hle, ↓reduceIte] at hchk; cases hchk
    | ofBool n =>
      rcases args with ⟨a, ⟨⟩⟩
      dsimp only [checkOpCode] at hchk
      peel1 hchk => _vi hai
      dsimp only [evalOp, evalArgs] at he₁ ⊢
      peel1 he₁ => _a₁ ha1
      obtain ⟨a₂, ha2⟩ := evalArg_some_of_argInfo henv hai ha1
      exact ⟨(BitVec.ofNat n a₂.toNat, ()), by rw [ha2]; rfl⟩
    | shl t | lshr t | mul t | and t | add t | sub t =>
      all_goals
        cases t with
        | bits n =>
          rcases args with ⟨a, b, ⟨⟩⟩
          dsimp only [checkOpCode] at hchk
          cases hai : argInfo nv env (.bits n) a with
          | none => rw [hai] at hchk; cases hchk
          | some va =>
            cases hbi : argInfo nv env (.bits n) b with
            | none =>
              rw [hai, hbi] at hchk
              rcases va with ⟨ka, _, _, _⟩
              cases ka with
              | scal sa => cases sa <;> cases hchk
              | ptr _ bnd => cases bnd <;> cases hchk
              | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _
              | codePtr _ _ _ _ | optCodePtr _ _ _ _ => cases hchk
            | some vb =>
              exact hbin _ (fun x y => by
                  dsimp only [OpCode.eval?, Ty.hasFloat, lift2]; exact ⟨_, rfl⟩)
                ⟨va, hai⟩ ⟨vb, hbi⟩ he₁
        | bool | float _ | pair _ _ =>
          dsimp only [checkOpCode] at hchk; exact hfallChk hchk
    | cmp o t _ hm =>
      subst hm
      cases t with
      | bits n =>
        rcases args with ⟨a, b, ⟨⟩⟩
        dsimp only [checkOpCode] at hchk
        peel1 hchk => va hai
        peel1 hchk => vb hbi
        dsimp only [evalOp, evalArgs] at he₁ ⊢
        peel1 he₁ => _a₁ ha1
        peel1 he₁ => _b₁ hb1
        obtain ⟨a₂, ha2⟩ := evalArg_some_of_argInfo henv hai ha1
        obtain ⟨b₂, hb2⟩ := evalArg_some_of_argInfo henv hbi hb1
        exact ⟨(o.evalBits a₂ b₂, ()), by
          rw [ha2, hb2]; dsimp only [OpCode.eval?, liftCmp]; rfl⟩
      | bool =>
        rcases args with ⟨a, b, ⟨⟩⟩
        dsimp only [checkOpCode] at hchk
        peel1 hchk => va hai
        peel1 hchk => vb hbi
        dsimp only [evalOp, evalArgs] at he₁ ⊢
        peel1 he₁ => _a₁ ha1
        peel1 he₁ => _b₁ hb1
        obtain ⟨a₂, ha2⟩ := evalArg_some_of_argInfo henv hai ha1
        obtain ⟨b₂, hb2⟩ := evalArg_some_of_argInfo henv hbi hb1
        exact ⟨(o.evalBool a₂ b₂, ()), by
          rw [ha2, hb2]; dsimp only [OpCode.eval?, liftCmp]; rfl⟩
      | float _ | pair _ _ =>
        dsimp only [checkOpCode] at hchk; exact hfallChk hchk
    | sext m n =>
      rcases args with ⟨a, ⟨⟩⟩
      dsimp only [checkOpCode] at hchk
      by_cases hle : m ≤ n
      · simp only [hle, ↓reduceIte] at hchk
        peel1 hchk => _vi hai
        dsimp only [evalOp, evalArgs] at he₁ ⊢
        peel1 he₁ => _a₁ ha1
        obtain ⟨a₂, ha2⟩ := evalArg_some_of_argInfo henv hai ha1
        exact ⟨(a₂.signExtend n, ()), by rw [ha2]; dsimp only [OpCode.eval?]⟩
      · simp only [hle, ↓reduceIte] at hchk; cases hchk
    | prefetch _ =>
      rcases args with ⟨a, ⟨⟩⟩
      dsimp only [checkOpCode] at hchk
      cases hai : argInfo nv env i64 a with
      | none => rw [hai] at hchk; cases hchk
      | some _ =>
        dsimp only [evalOp, evalArgs] at he₁ ⊢
        cases ha1 : evalArg vs₁ a with
        | none => rw [ha1] at he₁; cases he₁
        | some _ =>
          obtain ⟨a₂, ha2⟩ := evalArg_some_of_argInfo henv hai ha1
          exact ⟨(), by rw [ha2]; rfl⟩
    | neg _ | or _ | xor _ | ternlog _ _ | ashr _ | rotl _ | rotr _ | fshl _ | fshr _
    | bswap _ | clz _ | cls _ | rbit _ | ctz _ | popcnt _ | blend _ _ _
    | addc _ | subb _ | umulw _ | smulw _ | udiv _ | sdiv _ | urem _ | srem _
    | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _ | mkpair _ _ | unpair _ _ | bitcast _ _ _
    | shufd _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256rnds2 | sha256msg1 | sha256msg2
    | pcmpMask _ _ | vmovemask _ | splat _ _ | insertLane _ _ _
    | extractLane _ _ _ | perm128 _ _ | permd _ _
    | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _ | fneg _ | fabs _ | fcmp _ _ _ _
    | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _ | vfcvt _ _ =>
      dsimp only [checkOpCode] at hchk; exact hfallChk hchk

/-! ## 3. Structural `TFlat` Entry-Wrapper Soundness (ZERO `GoodPair`) -/

private def EntryRelocOk (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) (M : Module) {rs : List Ty}
    (retKinds : List RKind) (Q₁ : Post rs)
    (ls₁ ls₂ : List (GroupFrame rs)) (vs₁ vs₂ : List ((t : Ty) × Val t))
    (tf : TFlat rs) (m₁ m₂ : Mem 64) : Prop :=
  ∃ fuel₁ fuel₂ r₁ m₁' r₂ m₂',
    interpFlat M fuel₁ ls₁ vs₁ tf m₁ = .ok r₁ m₁' ∧
    interpFlat M fuel₂ ls₂ vs₂ tf m₂ = .ok r₂ m₂' ∧
    Q₁ r₁ m₁' ∧
    TupValRel cfg ρ₁ ρ₂ retKinds rs r₁ r₂ ∧
    MemRel cfg ρ₁ ρ₂ m₁' m₂'

private def entryCont (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) (M : Module) {rs : List Ty}
    (retKinds : List RKind) (Q₁ : Post rs)
    (ls₁ ls₂ : List (GroupFrame rs)) (vs₁ vs₂ : List ((t : Ty) × Val t))
    {ts : List Ty} (ks : List RKind) (b : TFlat rs) : Cont ts :=
  fun xs₁ m₁ =>
    ∀ (xs₂ : Tup Val ts) (m₂ : Mem 64),
      TupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂ →
      MemRel cfg ρ₁ ρ₂ m₁ m₂ →
      EntryRelocOk cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ (pushTup xs₁ vs₁) (pushTup xs₂ vs₂) b m₁ m₂

private def entryJs (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) (M : Module) {rs : List Ty}
    (retKinds : List RKind) (Q₁ : Post rs)
    (ls₁ ls₂ : List (GroupFrame rs)) (vs₁ vs₂ : List ((t : Ty) × Val t))
    (hints : BlockHints) (hid : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → Tup Cont sig
  | [], .nil => ()
  | ts :: _, .cons b bs =>
      let ks := match hints.find? hid with
        | some ks => ks
        | none => ts.map fun _ => .scal .any
      (entryCont cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ ks b,
       entryJs cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ hints (hid + 1) bs)

private inductive EntryEntriesRel (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) (M : Module)
    {rs : List Ty} (retKinds : List RKind) (Q₁ : Post rs)
    (ls₁ ls₂ : List (GroupFrame rs)) (vs₁ vs₂ : List ((t : Ty) × Val t)) :
    List ((_ts : List Ty) × TFlat rs) → List ((ts : List Ty) × Cont ts) →
      List LabelSpec → Prop
  | nil : EntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ [] [] []
  | cons {ts : List Ty} (b : TFlat rs) (j : Cont ts) (ks : List RKind)
      {es : List ((_ts : List Ty) × TFlat rs)}
      {ds : List ((ts : List Ty) × Cont ts)} {ss : List LabelSpec} :
      (∀ xs₁ xs₂ m₁ m₂, j xs₁ m₁ →
        TupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂ → MemRel cfg ρ₁ ρ₂ m₁ m₂ →
        EntryRelocOk cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ (pushTup xs₁ vs₁) (pushTup xs₂ vs₂) b m₁ m₂) →
      EntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ es ds ss →
      EntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂
        (⟨ts, b⟩ :: es) (⟨ts, j⟩ :: ds) ((ts, ks) :: ss)

private inductive EntryFramesRel (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) (M : Module)
    {rs : List Ty} (retKinds : List RKind) (Q₁ : Post rs) :
    List (GroupFrame rs) → List (GroupFrame rs) →
      List ((ts : List Ty) × Cont ts) → List (List LabelSpec) → Prop
  | nil : EntryFramesRel cfg ρ₁ ρ₂ M retKinds Q₁ [] [] [] []
  | cons (entries : List ((_ts : List Ty) × TFlat rs))
      (vs₁ vs₂ : List ((t : Ty) × Val t))
      (rest₁ rest₂ : List (GroupFrame rs))
      (ds_head ds_tail : List ((ts : List Ty) × Cont ts))
      (specs : List LabelSpec) (rest_chk : List (List LabelSpec)) :
      EntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁
        (⟨entries, vs₁⟩ :: rest₁) (⟨entries, vs₂⟩ :: rest₂) vs₁ vs₂ entries ds_head specs →
      EntryFramesRel cfg ρ₁ ρ₂ M retKinds Q₁ rest₁ rest₂ ds_tail rest_chk →
      EntryFramesRel cfg ρ₁ ρ₂ M retKinds Q₁
        (⟨entries, vs₁⟩ :: rest₁) (⟨entries, vs₂⟩ :: rest₂)
        (ds_head ++ ds_tail) (specs :: rest_chk)

private theorem EntryEntriesRel.lengths {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {M : Module}
    {rs : List Ty} {retKinds : List RKind} {Q₁ : Post rs}
    {ls₁ ls₂ : List (GroupFrame rs)} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {es : List ((_ts : List Ty) × TFlat rs)} {ds : List ((ts : List Ty) × Cont ts)}
    {ss : List LabelSpec}
    (h : EntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ es ds ss) :
    es.length = ss.length ∧ ds.length = ss.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ ih => exact ⟨Nat.succ_inj.mpr ih.1, Nat.succ_inj.mpr ih.2⟩

private theorem EntryEntriesRel.append {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {M : Module}
    {rs : List Ty} {retKinds : List RKind} {Q₁ : Post rs}
    {ls₁ ls₂ : List (GroupFrame rs)} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {e1 e2 : List ((_ts : List Ty) × TFlat rs)} {d1 d2 : List ((ts : List Ty) × Cont ts)}
    {s1 s2 : List LabelSpec}
    (h1 : EntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ e1 d1 s1)
    (h2 : EntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ e2 d2 s2) :
    EntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ (e1 ++ e2) (d1 ++ d2) (s1 ++ s2) := by
  induction h1 with
  | nil => exact h2
  | cons b j ks hstep _ ih => exact .cons b j ks hstep ih

private theorem EntryEntriesRel.listGet? {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {M : Module}
    {rs : List Ty} {retKinds : List RKind} {Q₁ : Post rs}
    {ls₁ ls₂ : List (GroupFrame rs)} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {es : List ((_ts : List Ty) × TFlat rs)} {ds : List ((ts : List Ty) × Cont ts)}
    {ss : List LabelSpec}
    (h : EntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ es ds ss) :
    ∀ {idx : Nat} {ts : List Ty} {ks : List RKind} {j' : Cont ts},
      listGet? ss idx = some (ts, ks) →
      lookupL ds ts idx = some j' →
      ∃ b : TFlat rs, listGet? es idx = some ⟨ts, b⟩ ∧
        ∀ xs₁ xs₂ m₁ m₂, j' xs₁ m₁ →
          TupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂ → MemRel cfg ρ₁ ρ₂ m₁ m₂ →
          EntryRelocOk cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂
            (pushTup xs₁ vs₁) (pushTup xs₂ vs₂) b m₁ m₂ := by
  induction h with
  | nil => intro idx _ _ _ hg _; cases idx <;> cases hg
  | cons b j ks hstep _ ih =>
    intro idx ts' ks' j' hg hlk
    cases idx with
    | zero =>
      dsimp only [LeanQbe.T.listGet?, Option.some.injEq, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl⟩
      dsimp only [lookupL, LeanQbe.T.listGet?, castListTy] at hlk
      cases hdec : listTyDecEq _ _ with
      | isFalse hne => exact absurd rfl hne
      | isTrue heq =>
        rw [hdec] at hlk; cases heq; cases hlk
        exact ⟨b, rfl, hstep⟩
    | succ k => exact ih hg hlk

private theorem lookupL_append_left :
    ∀ (ds₁ ds₂ : List ((ts : List Ty) × Cont ts)) (ts : List Ty) (idx : Nat),
      idx < ds₁.length → lookupL (ds₁ ++ ds₂) ts idx = lookupL ds₁ ts idx
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, _, 0, _ => rfl
  | _ :: ds₁, ds₂, ts, idx + 1, h =>
      lookupL_append_left ds₁ ds₂ ts idx (Nat.lt_of_succ_lt_succ h)

private theorem lookupL_append_right :
    ∀ (ds₁ ds₂ : List ((ts : List Ty) × Cont ts)) (ts : List Ty) (idx : Nat),
      ds₁.length ≤ idx → lookupL (ds₁ ++ ds₂) ts idx = lookupL ds₂ ts (idx - ds₁.length)
  | [], _, _, _, _ => rfl
  | _ :: ds₁, ds₂, ts, idx + 1, h => by
      dsimp only [List.cons_append, lookupL, List.length_cons]
      have : idx + 1 - (ds₁.length + 1) = idx - ds₁.length := by omega
      rw [this]
      exact lookupL_append_right ds₁ ds₂ ts idx (Nat.le_of_succ_le_succ h)

private theorem EntryFramesRel.lookup {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {M : Module}
    {rs : List Ty} {retKinds : List RKind} {Q₁ : Post rs}
    {ls₁ ls₂ : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    {ls_chk : List (List LabelSpec)}
    (hfr : EntryFramesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ ls_d ls_chk) :
    ∀ {idx : Nat} {ts : List Ty} {ks : List RKind} {j' : Cont ts},
      lookupLabelSpec ls_chk idx = some (ts, ks) →
      lookupL ls_d ts idx = some j' →
      ∃ (b : TFlat rs) (vs_t₁ vs_t₂ : List ((t : Ty) × Val t))
        (ls_t₁ ls_t₂ : List (GroupFrame rs)),
        lookupLabel ls₁ idx = some ⟨ts, b, vs_t₁, ls_t₁⟩ ∧
        lookupLabel ls₂ idx = some ⟨ts, b, vs_t₂, ls_t₂⟩ ∧
        ∀ xs₁ xs₂ m₁ m₂, j' xs₁ m₁ →
          TupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂ → MemRel cfg ρ₁ ρ₂ m₁ m₂ →
          EntryRelocOk cfg ρ₁ ρ₂ M retKinds Q₁ ls_t₁ ls_t₂
            (pushTup xs₁ vs_t₁) (pushTup xs₂ vs_t₂) b m₁ m₂ := by
  induction hfr with
  | nil => intro _ _ _ _ hlk _; cases hlk
  | cons entries vs₁ vs₂ rest₁ rest₂ ds_head ds_tail specs rest_chk hent _ ih =>
    intro idx ts ks j' hlk hld
    obtain ⟨helen, hdlen⟩ := hent.lengths
    dsimp only [lookupLabelSpec] at hlk
    dsimp only [lookupLabel]
    rw [helen]
    by_cases hlt : idx < specs.length
    · simp only [hlt, ↓reduceIte] at hlk ⊢
      rw [lookupL_append_left ds_head ds_tail ts idx (by omega)] at hld
      obtain ⟨b, hget, hstep⟩ := hent.listGet? hlk hld
      rw [hget]
      exact ⟨b, vs₁, vs₂, ⟨entries, vs₁⟩ :: rest₁, ⟨entries, vs₂⟩ :: rest₂, rfl, rfl, hstep⟩
    · simp only [hlt, ↓reduceIte] at hlk ⊢
      rw [lookupL_append_right ds_head ds_tail ts idx (by omega), hdlen] at hld
      exact ih hlk hld

private theorem entryEntriesRel_ofTBlocks {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {M : Module}
    {rs : List Ty} {retKinds : List RKind} {Q₁ : Post rs}
    (ls₁ ls₂ : List (GroupFrame rs)) (vs₁ vs₂ : List ((t : Ty) × Val t)) (hints : BlockHints) :
    ∀ {sig : List (List Ty)} (bodies : TBlocks rs sig) {hid : Nat} {frame : List LabelSpec},
      pushLabelSpecs hints sig hid [] = some frame →
      EntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂
        (pushTBlocks bodies [])
        (pushTup (entryJs cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ hints hid bodies) [])
        frame
  | [], .nil, _, _, hps => by dsimp only [pushLabelSpecs] at hps; cases hps; exact .nil
  | ts :: rest, .cons b bs, hid, frame, hps => by
      dsimp only [pushLabelSpecs] at hps
      have hstep : ∀ (ks : List RKind),
          (if (ks.length == ts.length) = true then
            pushLabelSpecs hints rest (hid + 1) [(ts, ks)] else none) = some frame →
          EntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂
            (pushTBlocks (TBlocks.cons (ts := ts) b bs) [])
            (pushTup (as := ts :: rest) (entryCont cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ ks b,
              entryJs cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ hints (hid + 1) bs) [])
            frame := by
        intro ks hps'
        peel1 hps'
        rw [pushLabelSpecs_acc hints rest (hid + 1) [(ts, ks)]] at hps'
        peel1 hps' => frame0 hps0; rcases hps' with ⟨rfl⟩
        have hih := entryEntriesRel_ofTBlocks (cfg := cfg) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (M := M)
          (retKinds := retKinds) (Q₁ := Q₁) ls₁ ls₂ vs₁ vs₂ hints bs hps0
        change EntryEntriesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂
          (pushTBlocks bs [⟨ts, b⟩])
          (pushTup (entryJs cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ hints (hid + 1) bs)
            [⟨ts, entryCont cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ ks b⟩])
          (frame0 ++ [(ts, ks)])
        rw [pushTBlocks_append bs [⟨ts, b⟩],
          pushTup_append (entryJs cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ hints (hid + 1) bs)
            [⟨ts, entryCont cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ ks b⟩]]
        exact hih.append (.cons b _ ks (fun xs₁ xs₂ m₁ m₂ hj ha hm => hj xs₂ m₂ ha hm) .nil)
      rw [entryJs]
      cases hfd : hints.find? hid <;> rw [hfd] at hps <;> exact hstep _ hps

private theorem env_ofModule_zero_exit {M : Module} {Γ : Env} {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {P : Post bs} {E : XPost}
    (hG : Env.ofModule M Γ f as bs xs m P E)
    (hE : ∀ s ts xs' m', E s ts xs' m' → False) :
    Env.ofModule M Γ f as bs xs m P (fun _ _ _ _ => False) := by
  have heq : E = fun _ _ _ _ => False := by
    funext s ts xs' m'
    exact propext ⟨hE s ts xs' m', False.elim⟩
  exact heq ▸ hG

mutual
private theorem entryReloc_flat {cfg : RelocCfg} {sigs : SigLookup} {hints : BlockHints}
    {Γ : Env} {M : Module} (hEnv : EnvTerminates M (Env.ofModule M Γ))
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair cfg ρ₁ ρ₂)
    (hcal : CalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M sigs)
    {rs : List Ty} (retKinds : List RKind) (Q₁ : Post rs) :
    (tf : TFlat rs) →
    ∀ {ls_chk : List (List LabelSpec)} {ls₁ ls₂ : List (GroupFrame rs)}
      {ls_d : List ((ts : List Ty) × Cont ts)}
      {nv : Nat} {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
      {hid hid' : Nat} {m₁ m₂ : Mem 64},
      EntryFramesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ ls_d ls_chk →
      RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      MemRel cfg ρ₁ ρ₂ m₁ m₂ →
      relocCheckFlatAux cfg sigs hints retKinds ls_chk nv env hid tf true = some hid' →
      wp (Env.ofModule M Γ) Q₁ (fun _ _ _ _ => False) (denote Val Cont tf vs₁ ls_d) m₁ →
      EntryRelocOk cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ tf m₁ m₂
  | .let_ op k, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      hfr, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp
      peel1 hwp => dargs hargs
      rcases OpCode.eval?_of_wp op.code (vals dargs) hwp with ⟨r₁, hev1, hwp_k⟩
      have hop1 : evalOp vs₁ op = some r₁ := by
        dsimp only [evalOp]; rw [evalArgs_of_denoteArgs hargs]; exact hev1
      dsimp only [relocCheckFlatAux] at hchk
      peel1 hchk => vis hcop
      split at hchk
      · obtain ⟨r₂, hop2⟩ := evalOp_some_of_checkOp henv op hcop hop1
        obtain ⟨_, henv'⟩ := checkOp_sound_valid hvp henv op hcop hop1 hop2
        obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
          entryReloc_flat hEnv hvp hcal retKinds Q₁ k hfr henv' hm hchk hwp_k
        refine ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2', ?_, ?_, hq1, hrv, hm'⟩
        · dsimp only [interpFlat]; rw [hop1]; exact hr1
        · dsimp only [interpFlat]; rw [hop2]; exact hr2
      · cases hchk
  | .load t a k, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      hfr, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp
      peel1 hwp => da ha
      rcases hwp with ⟨v₁, hl1, hwp_k⟩
      have ha1 : evalArg vs₁ a = some da.val := evalArg_of_denoteArg ha
      dsimp only [relocCheckFlatAux] at hchk
      peel1 hchk => ai hai
      simp only [↓reduceIte] at hchk
      peel1 hchk => resK hld
      rw [show applyAddrRef env (argLevel? nv a) none = env by
        cases argLevel? nv a <;> rfl] at hchk
      obtain ⟨a₂, ha2⟩ := evalArg_some_of_argInfo henv hai ha1
      have ha_rel := (argInfo_sound henv hai ha1 ha2).1
      obtain ⟨v₂, hl2⟩ := loadVal_hdr_isSome hvp hm hld ha_rel hl1
      have hv_rel := load_reloc_hdr_sound hvp hm hld ha_rel hl1 hl2
      have henv' := henv.push_ofKind hv_rel
      obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
        entryReloc_flat hEnv hvp hcal retKinds Q₁ k hfr henv' hm hchk hwp_k
      refine ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2', ?_, ?_, hq1, hrv, hm'⟩
      · dsimp only [interpFlat]; rw [ha1]; dsimp only; rw [hl1]; exact hr1
      · dsimp only [interpFlat]; rw [ha2]; dsimp only; rw [hl2]; exact hr2
  | .store (t := t) v a k, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      hfr, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp
      peel1 hwp => dv hv
      peel1 hwp => da ha
      rcases hwp with ⟨⟨i₁, hs1⟩, hwp_k⟩
      have hv1 := evalArg_of_denoteArg hv
      have ha1 := evalArg_of_denoteArg ha
      dsimp only [relocCheckFlatAux] at hchk
      peel1 hchk => vi hvi
      peel1 hchk => ai hai
      simp only [↓reduceIte] at hchk
      peel_det hchk
      rw [show applyAddrRef env (argLevel? nv a) none = env by
        cases argLevel? nv a <;> rfl] at hchk
      obtain ⟨v₂, hv2⟩ := evalArg_some_of_argInfo henv hvi hv1
      obtain ⟨a₂, ha2⟩ := evalArg_some_of_argInfo henv hai ha1
      have hv_rel := (argInfo_sound henv hvi hv1 hv2).1
      have ha_rel := (argInfo_sound henv hai ha1 ha2).1
      obtain ⟨i₂, hs2⟩ := loadInt_hdr_isSome hvp hm (by assumption) ha_rel hs1
      have hm_st := store_reloc_hdr_sound hvp hm (by assumption) hv_rel ha_rel hs1 hs2
      obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
        entryReloc_flat hEnv hvp hcal retKinds Q₁ k hfr henv hm_st hchk hwp_k
      refine ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2', ?_, ?_, hq1, hrv, hm'⟩
      · dsimp only [interpFlat]; rw [hv1, ha1]; dsimp only; rw [hs1]; exact hr1
      · dsimp only [interpFlat]; rw [hv2, ha2]; dsimp only; rw [hs2]; exact hr2
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _ => by
      cases hchk
  | .fnAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _ => by
      cases hchk
  | .callTable tbl bs idx args k, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      hfr, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp
      peel1 hwp => didx hdidx
      peel1 hwp => dargs hdargs
      rcases hwp with ⟨f, hf, P, E, hΓ, hP, hE⟩
      have hi1 := evalArg_of_denoteArg hdidx
      have ha1 := evalArgs_of_denoteArgs hdargs
      have hΓ0 := env_ofModule_zero_exit hΓ (fun s ts xs' m' h => hE s ts xs' m' h)
      dsimp only [relocCheckFlatAux] at hchk
      peel1 hchk => ii hii
      split at hchk
      · next hsc =>
        obtain ⟨vidx₂, hi2⟩ := evalArg_some_of_argInfo henv hii hi1
        have hidx_eq : didx.val = vidx₂ :=
          valRel_eq_of_isScal hsc (argInfo_sound henv hii hi1 hi2).1
        peel1 hchk => retKs hret
        split at hchk
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
          have htgt := hcond.2 f (List.mem_of_getElem? hf)
          dsimp only [checkCallTableTarget] at htgt
          cases hsig : sigs f with
          | none => rw [hsig] at htgt; cases htgt
          | some sig =>
            rw [hsig] at htgt
            simp only [Bool.and_eq_true, beq_iff_eq] at htgt
            rcases htgt with ⟨⟨⟨_, _⟩, hsub⟩, hrle⟩
            obtain ⟨vargs₂, ha2⟩ := evalArgs_some_of_checkArgSubtypes henv hsub ha1
            have hargs_rel := checkArgSubtypes_sound henv hsub ha1 ha2
            obtain ⟨calleeBody, hlook_e, fc1, res_c1, hrun_c1, hne_c1, hok_c1⟩ :=
              hEnv f _ bs (vals dargs) m₁ P (fun _ _ _ _ => False) hΓ0
            cases res_c1 with
            | outOfFuel => exact False.elim (hne_c1 rfl)
            | ub => exact False.elim hok_c1
            | exit _ _ _ => exact False.elim hok_c1
            | ok rets₁ m_mid₁ =>
              obtain ⟨body2, hlook2, hstep2⟩ :=
                hcal f _ bs sig hsig (vals dargs) vargs₂ m₁ m₂ P hΓ0 hargs_rel hm
              rw [hlook_e, Option.some.injEq] at hlook2; subst hlook2
              obtain ⟨fc2, rets₂, m_mid₂, hrun_c2, hrets_rel, hm_mid⟩ :=
                hstep2 fc1 rets₁ m_mid₁ hrun_c1
              have henv' := RelocEnvRel.pushRKinds henv (TupValRel.le_sound hrle hrets_rel)
              obtain ⟨fk1, fk2, rv1, m1', rv2, m2', hrk1, hrk2, hq1, hrv, hm'⟩ :=
                entryReloc_flat hEnv hvp hcal retKinds Q₁ k hfr henv' hm_mid hchk
                  (hP rets₁ m_mid₁ hok_c1)
              let F1 := Nat.max fc1 fk1
              let F2 := Nat.max fc2 fk2
              have hc1' : interpFlat M F1 [] (pushTup (vals dargs) [])
                  (reifyFunc calleeBody) m₁ = .ok rets₁ m_mid₁ := by
                rw [← hrun_c1]
                exact interpFlat_mono (Nat.le_max_left fc1 fk1) (by rw [hrun_c1]; intro h; cases h)
              have hk1' : interpFlat M F1 ls₁ (pushTup rets₁ vs₁) k m_mid₁ = .ok rv1 m1' := by
                rw [← hrk1]
                exact interpFlat_mono (Nat.le_max_right fc1 fk1) (by rw [hrk1]; intro h; cases h)
              have hc2' : interpFlat M F2 [] (pushTup vargs₂ [])
                  (reifyFunc calleeBody) m₂ = .ok rets₂ m_mid₂ := by
                dsimp only [interpFunc] at hrun_c2
                rw [← hrun_c2]
                exact interpFlat_mono (Nat.le_max_left fc2 fk2) (by rw [hrun_c2]; intro h; cases h)
              have hk2' : interpFlat M F2 ls₂ (pushTup rets₂ vs₂) k m_mid₂ = .ok rv2 m2' := by
                rw [← hrk2]
                exact interpFlat_mono (Nat.le_max_right fc2 fk2) (by rw [hrk2]; intro h; cases h)
              refine ⟨F1 + 1, F2 + 1, rv1, m1', rv2, m2', ?_, ?_, hq1, hrv, hm'⟩
              · dsimp only [interpFlat]; rw [hi1, ha1]; dsimp only; rw [hf]; dsimp only
                rw [hlook_e]; dsimp only; rw [hc1']; exact hk1'
              · dsimp only [interpFlat]; rw [hi2, ha2]; dsimp only; rw [← hidx_eq, hf]; dsimp only
                rw [hlook_e]; dsimp only; rw [hc2']; exact hk2'
        · cases hchk
      · cases hchk
  | .callInd _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwp => by
      dsimp only [denote] at hwp
      peel1 hwp => _dfn _hfn
      peel1 hwp => _dargs _hargs
  | .stackalloc _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _ => by cases hchk
  | .call f bs args k _, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      hfr, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp
      peel1 hwp => dargs hargs
      rcases hwp with ⟨P, E, hΓ, hP, hE⟩
      have ha1 := evalArgs_of_denoteArgs hargs
      have hΓ0 := env_ofModule_zero_exit hΓ (fun s ts xs' m' h => hE s ts xs' m' h)
      dsimp only [relocCheckFlatAux] at hchk
      peel1 hchk => sig hsig
      split at hchk
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨vargs₂, ha2⟩ := evalArgs_some_of_checkArgSubtypes henv hcond.2 ha1
        have hargs_rel := checkArgSubtypes_sound henv hcond.2 ha1 ha2
        obtain ⟨calleeBody, hlook_e, fc1, res_c1, hrun_c1, hne_c1, hok_c1⟩ :=
          hEnv f _ bs (vals dargs) m₁ P (fun _ _ _ _ => False) hΓ0
        cases res_c1 with
        | outOfFuel => exact False.elim (hne_c1 rfl)
        | ub => exact False.elim hok_c1
        | exit _ _ _ => exact False.elim hok_c1
        | ok rets₁ m_mid₁ =>
          obtain ⟨body2, hlook2, hstep2⟩ :=
            hcal f _ bs sig hsig (vals dargs) vargs₂ m₁ m₂ P hΓ0 hargs_rel hm
          rw [hlook_e, Option.some.injEq] at hlook2; subst hlook2
          obtain ⟨fc2, rets₂, m_mid₂, hrun_c2, hrets_rel, hm_mid⟩ :=
            hstep2 fc1 rets₁ m_mid₁ hrun_c1
          have henv' := RelocEnvRel.pushRKinds henv hrets_rel
          obtain ⟨fk1, fk2, rv1, m1', rv2, m2', hrk1, hrk2, hq1, hrv, hm'⟩ :=
            entryReloc_flat hEnv hvp hcal retKinds Q₁ k hfr henv' hm_mid hchk
              (hP rets₁ m_mid₁ hok_c1)
          let F1 := Nat.max fc1 fk1
          let F2 := Nat.max fc2 fk2
          have hc1' : interpFlat M F1 [] (pushTup (vals dargs) [])
              (reifyFunc calleeBody) m₁ = .ok rets₁ m_mid₁ := by
            rw [← hrun_c1]
            exact interpFlat_mono (Nat.le_max_left fc1 fk1) (by rw [hrun_c1]; intro h; cases h)
          have hk1' : interpFlat M F1 ls₁ (pushTup rets₁ vs₁) k m_mid₁ = .ok rv1 m1' := by
            rw [← hrk1]
            exact interpFlat_mono (Nat.le_max_right fc1 fk1) (by rw [hrk1]; intro h; cases h)
          have hc2' : interpFlat M F2 [] (pushTup vargs₂ [])
              (reifyFunc calleeBody) m₂ = .ok rets₂ m_mid₂ := by
            dsimp only [interpFunc] at hrun_c2
            rw [← hrun_c2]
            exact interpFlat_mono (Nat.le_max_left fc2 fk2) (by rw [hrun_c2]; intro h; cases h)
          have hk2' : interpFlat M F2 ls₂ (pushTup rets₂ vs₂) k m_mid₂ = .ok rv2 m2' := by
            rw [← hrk2]
            exact interpFlat_mono (Nat.le_max_right fc2 fk2) (by rw [hrk2]; intro h; cases h)
          refine ⟨F1 + 1, F2 + 1, rv1, m1', rv2, m2', ?_, ?_, hq1, hrv, hm'⟩
          · dsimp only [interpFlat]; rw [ha1, hlook_e]; dsimp only; rw [hc1']; exact hk1'
          · dsimp only [interpFlat]; rw [ha2, hlook_e]; dsimp only; rw [hc2']; exact hk2'
      · cases hchk
  | .jnz c t e, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      hfr, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp; peel1 hwp => dc hc
      dsimp only [wp] at hwp
      have hc1 := evalArg_of_denoteArg hc
      dsimp only [relocCheckFlatAux] at hchk
      peel1 hchk => ci hci; peel1 hchk => _ hsc
      obtain ⟨b₂, hc2⟩ := evalArg_some_of_argInfo henv hci hc1
      obtain ⟨hcv, _, hcb⟩ := argInfo_sound henv hci hc1 hc2
      have hb_eq : dc.val = b₂ := by
        cases hk : ci.kind <;> rw [hk] at hsc hcv
        · exact hcv.1
        all_goals dsimp only [RKind.isScal] at hsc; cases hsc
      subst hb_eq
      obtain ⟨ht_refs, hf_refs, hkb⟩ := hcb rfl
      simp only [cast_eq] at ht_refs hf_refs hkb
      cases hkn : ci.knownBool with
      | some b =>
        rw [hkn] at hchk
        have hb_val : dc.val = b := hkb b hkn
        cases hb_b : dc.val <;> (
          rw [hb_b] at hb_val; subst hb_val; dsimp only at hchk; peel1 hchk
          first
          | (obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
               entryReloc_flat hEnv hvp hcal retKinds Q₁ t hfr
                 (henv.refineBranchRefs (ht_refs hb_b)) hm hchk (hwp.1 hb_b)
             exact ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2',
               by dsimp only [interpFlat]; rw [hc1, hb_b]; exact hr1,
               by dsimp only [interpFlat]; rw [hc2, hb_b]; exact hr2, hq1, hrv, hm'⟩)
          | (obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
               entryReloc_flat hEnv hvp hcal retKinds Q₁ e hfr
                 (henv.refineBranchRefs (hf_refs hb_b)) hm hchk (hwp.2 hb_b)
             exact ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2',
               by dsimp only [interpFlat]; rw [hc1, hb_b]; exact hr1,
               by dsimp only [interpFlat]; rw [hc2, hb_b]; exact hr2, hq1, hrv, hm'⟩))
      | none =>
        rw [hkn] at hchk; dsimp only at hchk; peel1 hchk => hid1 ht
        cases hb_b : dc.val
        · obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
            entryReloc_flat hEnv hvp hcal retKinds Q₁ e hfr
              (henv.refineBranchRefs (hf_refs hb_b)) hm hchk (hwp.2 hb_b)
          exact ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2',
            by dsimp only [interpFlat]; rw [hc1, hb_b]; exact hr1,
            by dsimp only [interpFlat]; rw [hc2, hb_b]; exact hr2, hq1, hrv, hm'⟩
        · obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
            entryReloc_flat hEnv hvp hcal retKinds Q₁ t hfr
              (henv.refineBranchRefs (ht_refs hb_b)) hm ht (hwp.1 hb_b)
          exact ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2',
            by dsimp only [interpFlat]; rw [hc1, hb_b]; exact hr1,
            by dsimp only [interpFlat]; rw [hc2, hb_b]; exact hr2, hq1, hrv, hm'⟩
  | .jump j args, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      hfr, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp; peel1 hwp => j' hj; peel1 hwp => dargs hargs
      dsimp only [wp] at hwp
      have ha1 := evalArgs_of_denoteArgs hargs
      dsimp only [relocCheckFlatAux] at hchk
      peel1 hchk => spec hlk; rcases spec with ⟨ts', ks⟩
      peel1 hchk => _ hcond
      simp only [Bool.and_eq_true, Ty.listBeq_iff_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨rfl, _⟩, hsub⟩
      obtain ⟨vargs₂, ha2⟩ := evalArgs_some_of_checkArgSubtypes henv hsub ha1
      have hargs_rel := checkArgSubtypes_sound henv hsub ha1 ha2
      obtain ⟨b, vs_t₁, vs_t₂, ls_t₁, ls_t₂, hll1, hll2, hstep⟩ := hfr.lookup hlk hj
      obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
        hstep (vals dargs) vargs₂ m₁ m₂ hwp hargs_rel hm
      refine ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2', ?_, ?_, hq1, hrv, hm'⟩
      · dsimp only [interpFlat]; rw [ha1, hll1]; dsimp only
        cases listTyDecEq ts' ts' with
        | isFalse hne => exact absurd rfl hne
        | isTrue heq => cases heq; exact hr1
      · dsimp only [interpFlat]; rw [ha2, hll2]; dsimp only
        cases listTyDecEq ts' ts' with
        | isFalse hne => exact absurd rfl hne
        | isTrue heq => cases heq; exact hr2
  | .ret vs', ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      _, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp; peel1 hwp => dargs hvs'
      dsimp only [wp] at hwp
      have ha1 := evalArgs_of_denoteArgs hvs'
      dsimp only [relocCheckFlatAux] at hchk; peel1 hchk => _ hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨rets₂, ha2⟩ := evalArgs_some_of_checkArgSubtypes henv hcond.2 ha1
      exact ⟨1, 1, vals dargs, m₁, rets₂, m₂, by dsimp only [interpFlat]; rw [ha1],
        by dsimp only [interpFlat]; rw [ha2], hwp, checkArgSubtypes_sound henv hcond.2 ha1 ha2, hm⟩
  | .exit _ args, _, _, _, _, _, _, vs₁, _, _, _, _, _, _, _, _, _, hwp => by
      dsimp only [denote] at hwp; cases hargs : denoteArgs vs₁ args <;> rw [hargs] at hwp <;>
        exact hwp.elim
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwp => False.elim hwp
  | .group bodies k, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hid, hid', m₁, m₂,
      hfr, henv, hm, hchk, hwp => by
      dsimp only [denote, wp] at hwp
      dsimp only [relocCheckFlatAux] at hchk
      peel1 hchk => frame hps; peel1 hchk => hid2 hb
      let f₁ := GroupFrame.ofTBlocks bodies vs₁
      let f₂ := GroupFrame.ofTBlocks bodies vs₂
      let Js := entryJs cfg ρ₁ ρ₂ M retKinds Q₁ (f₁ :: ls₁) (f₂ :: ls₂) vs₁ vs₂ hints hid bodies
      have hent := entryEntriesRel_ofTBlocks (cfg := cfg) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (M := M)
        (retKinds := retKinds) (Q₁ := Q₁) (f₁ :: ls₁) (f₂ :: ls₂) vs₁ vs₂ hints bodies hps
      have hfr' : EntryFramesRel cfg ρ₁ ρ₂ M retKinds Q₁ (f₁ :: ls₁) (f₂ :: ls₂)
          (pushTup Js ls_d) (frame :: ls_chk) := by
        rw [pushTup_append Js ls_d]
        exact .cons (pushTBlocks bodies []) vs₁ vs₂ ls₁ ls₂ (pushTup Js []) ls_d frame ls_chk
          hent hfr
      have hclosed := entryReloc_closed hEnv hvp hcal retKinds Q₁ (frame :: ls_chk)
        (f₁ :: ls₁) (f₂ :: ls₂) (pushTup Js ls_d) nv env vs₁ vs₂ hfr' henv bodies hb
      obtain ⟨f1, f2, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩ :=
        entryReloc_flat hEnv hvp hcal retKinds Q₁ k hfr' henv hm hchk (hwp Js hclosed)
      exact ⟨f1 + 1, f2 + 1, rv1, m1', rv2, m2', hr1, hr2, hq1, hrv, hm'⟩

private theorem entryReloc_closed {cfg : RelocCfg} {sigs : SigLookup} {hints : BlockHints}
    {Γ : Env} {M : Module} (hEnv : EnvTerminates M (Env.ofModule M Γ))
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair cfg ρ₁ ρ₂)
    (hcal : CalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M sigs)
    {rs : List Ty} (retKinds : List RKind) (Q₁ : Post rs)
    (ls_chk : List (List LabelSpec)) (ls₁ ls₂ : List (GroupFrame rs))
    (ls_d_new : List ((ts : List Ty) × Cont ts))
    (nv : Nat) (env : Trie VarInfo) (vs₁ vs₂ : List ((t : Ty) × Val t))
    (hfr : EntryFramesRel cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ ls_d_new ls_chk)
    (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    {hintId curHid hid' : Nat} →
    relocCheckBlocksAux cfg sigs hints retKinds ls_chk nv env
      hintId curHid bodies true = some hid' →
    Closed (Env.ofModule M Γ) Q₁ (fun _ _ _ _ => False)
      (denoteB Val Cont bodies vs₁ ls_d_new)
      (entryJs cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ hints hintId bodies)
  | [], .nil, _, _, _, _ => trivial
  | ts :: _, .cons b bs, hintId, curHid, hid', hb => by
      rw [relocCheckBlocksAux] at hb
      rw [entryJs]
      dsimp only [Closed, denoteB]
      have hbody : ∀ (ks : List RKind),
          (if (ks.length == ts.length) = true then
            match relocCheckFlatAux cfg sigs hints retKinds ls_chk (nv + ts.length)
                (insertRKinds env nv ks) curHid b true with
            | some nextHid =>
              relocCheckBlocksAux cfg sigs hints retKinds ls_chk nv env (hintId + 1) nextHid bs true
            | none => none
          else none) = some hid' →
          (∀ (xs₁ : Tup Val ts) m₁, wp (Env.ofModule M Γ) Q₁ (fun _ _ _ _ => False)
              (denote Val Cont b (pushTup xs₁ vs₁) ls_d_new) m₁ →
              entryCont cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ ks b xs₁ m₁) ∧
          Closed (Env.ofModule M Γ) Q₁ (fun _ _ _ _ => False)
            (denoteB Val Cont bs vs₁ ls_d_new)
            (entryJs cfg ρ₁ ρ₂ M retKinds Q₁ ls₁ ls₂ vs₁ vs₂ hints (hintId + 1) bs) := by
        intro ks hbk
        split at hbk
        · cases hb1 : relocCheckFlatAux cfg sigs hints retKinds ls_chk (nv + ts.length)
              (insertRKinds env nv ks) curHid b true with
          | none => rw [hb1] at hbk; cases hbk
          | some nextHid =>
            rw [hb1] at hbk; dsimp only at hbk
            refine ⟨fun xs₁ m₁ hwp_b xs₂ m₂ hargs hm => ?_,
              entryReloc_closed hEnv hvp hcal retKinds Q₁ ls_chk ls₁ ls₂ ls_d_new nv env vs₁ vs₂
                hfr henv bs hbk⟩
            exact entryReloc_flat hEnv hvp hcal retKinds Q₁ b hfr
              (RelocEnvRel.pushRKinds henv hargs) hm hb1 hwp_b
        · cases hbk
      exact hbody (match hints.find? hintId with
        | some ks => ks | none => ts.map fun _ => .scal .any) hb
end

/-! ## 4. Top-Level Entry-Wrapper Theorems (`Fn.relocCheckEntry_sound`, `detFunc_of_reloc`) -/

/-- Core entry-wrapper relocation soundness (ZERO `GoodPair`, arbitrary `ValidPair`). -/
public theorem Fn.relocCheckEntry_exec {cfg : RelocCfg} {sigs : SigLookup} {Γ : Env} {M : Module}
    [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair cfg ρ₁ ρ₂)
    (hcal : CalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M sigs)
    {fn : Fn} (hfn : fn ∈ M.fns) {hints : BlockHints} {sig : RelocSig}
    (hchk : fn.relocCheckEntry cfg sigs hints sig = true)
    {args₁ args₂ : Tup Val fn.as} {m₁ m₂ : Mem 64} {Q₁ : Post fn.rs}
    (hwp₁ : Γ fn.name fn.as fn.rs args₁ m₁ Q₁ (fun _ _ _ _ => False))
    (hargs : TupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂)
    (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂) :
    ∃ fuel₁ fuel₂ r₁ m₁' r₂ m₂',
      interpFn M fuel₁ fn args₁ m₁ = .ok r₁ m₁' ∧
      interpFn M fuel₂ fn args₂ m₂ = .ok r₂ m₂' ∧
      Q₁ r₁ m₁' ∧
      TupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧
      MemRel cfg ρ₁ ρ₂ m₁' m₂' := by
  dsimp only [Fn.relocCheckEntry, Func.relocCheckEntry, relocCheckEntryFlat] at hchk
  split at hchk
  · obtain ⟨hid', haux⟩ := Option.isSome_iff_exists.mp hchk
    have hwp_mod : Func.wp (Env.ofModule M Γ) fn.body args₁ m₁ Q₁ (fun _ _ _ _ => False) :=
      hM.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hwp₁⟩
    have hrenorm := Func.renorm_spec (hM.wf_mem hfn) hwp_mod
    dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
    exact entryReloc_flat (envTerminates_of_moduleOk hM hext) hvp hcal sig.retKinds Q₁
      (reifyFunc fn.body) .nil (RelocEnvRel.init hargs) hm haux hrenorm
  · cases hchk

/-- Lift a checked entry wrapper itself into `CalleeBoundaryReloc` for multi-layer entry chaining
(e.g. `kissat_init_state_impl` → `kissat_init_state` → `kissat_init_workspace` →
`kissat_solve_bytes_seeded` → `kissat_solve_bytes`). -/
public theorem Fn.relocCheckEntry_cal {cfg : RelocCfg} {sigs : SigLookup} {Γ : Env} {M : Module}
    [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair cfg ρ₁ ρ₂)
    (hcal : CalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M sigs)
    {fn : Fn} (hfn : fn ∈ M.fns) {hints : BlockHints} {sig : RelocSig}
    (hchk : fn.relocCheckEntry cfg sigs hints sig = true) :
    CalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M (fun g => if g == fn.name then some sig else none) := by
  refine calleeBoundary_of_fn hM.nodup hfn fun xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm fuel₁ r₁ m₁' h1 => ?_
  obtain ⟨f1', f2', r1', m1'', r2', m2'', hrun1', hrun2', _, hret, hm'⟩ :=
    Fn.relocCheckEntry_exec hM hext hvp hcal hfn hchk hΓ hargs hm
  have heq1 : (r₁, m₁') = (r1', m1'') := by
    rw [← detOutcome_eq_of_interpFn h1, detOutcome_eq_of_interpFn hrun1']
  rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
  exact ⟨f2', r2', m2'', hrun2', hret, hm'⟩

/-- Core entry-wrapper `detOutcome` relocation soundness (ZERO `GoodPair`). -/
public theorem Fn.relocCheckEntry_sound_valid {cfg : RelocCfg} {sigs : SigLookup} {Γ : Env}
    {M : Module}
    [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {ρ₁ ρ₂ : Placement} (hV₁ : ValidPlacement cfg ρ₁) (hV₂ : ValidPlacement cfg ρ₂)
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hcal : CalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M sigs)
    {fn : Fn} (hfn : fn ∈ M.fns) {hints : BlockHints} {sig : RelocSig}
    (hchk : fn.relocCheckEntry cfg sigs hints sig = true)
    {args₁ args₂ : Tup Val fn.as} {m₁ m₂ : Mem 64} {Q₁ : Post fn.rs}
    (hwp₁ : Γ fn.name fn.as fn.rs args₁ m₁ Q₁ (fun _ _ _ _ => False))
    (hargs : TupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂)
    (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂) :
    TupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs
      (detOutcome M fn args₁ m₁).1 (detOutcome M fn args₂ m₂).1 ∧
    MemRel cfg ρ₁ ρ₂ (detOutcome M fn args₁ m₁).2 (detOutcome M fn args₂ m₂).2 := by
  obtain ⟨_, _, r₁, m₁', r₂, m₂', h1, h2, _, hret, hm'⟩ :=
    Fn.relocCheckEntry_exec hM hext ⟨hV₁, hV₂, hsz⟩ hcal hfn hchk hwp₁ hargs hm
  rw [detOutcome_eq_of_interpFn h1, detOutcome_eq_of_interpFn h2]
  exact ⟨hret, hm'⟩

/-- Blueprint §2.2 entry-wrapper relocation soundness (NO `GoodPair`, `TotalFit` parameters). -/
public theorem Fn.relocCheckEntry_sound {cfg : RelocCfg} {sigs : SigLookup} {Γ : Env} {M : Module}
    [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {ρ₁ ρ₂ : Placement} (hV₁ : ValidPlacement cfg ρ₁) (hV₂ : ValidPlacement cfg ρ₂)
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    (_htot₁ : TotalFit cfg ρ₁) (_htot₂ : TotalFit cfg ρ₂)
    (hcal : CalleeBoundaryReloc cfg ρ₁ ρ₂ Γ M sigs)
    {fn : Fn} (hfn : fn ∈ M.fns) {hints : BlockHints} {sig : RelocSig}
    (hchk : fn.relocCheckEntry cfg sigs hints sig = true)
    {args₁ args₂ : Tup Val fn.as} {m₁ m₂ : Mem 64} {Q₁ : Post fn.rs}
    (hwp₁ : Γ fn.name fn.as fn.rs args₁ m₁ Q₁ (fun _ _ _ _ => False))
    (hargs : TupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂)
    (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂) :
    TupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs
      (detOutcome M fn args₁ m₁).1 (detOutcome M fn args₂ m₂).1 ∧
    MemRel cfg ρ₁ ρ₂ (detOutcome M fn args₁ m₁).2 (detOutcome M fn args₂ m₂).2 :=
  Fn.relocCheckEntry_sound_valid hM hext hV₁ hV₂ hsz hcal hfn hchk hwp₁ hargs hm

/-- Generic `Classical.choice` packaging turning pairwise placement invariance (plus existence of
one canonical valid placement per input) into an explicit pure function `F : In → Out`
independent of buffer base addresses. -/
public theorem detFunc_of_reloc {In Plac Out : Type}
    (Valid : In → Plac → Prop) (Obs : In → Plac → Out)
    (hcanon : ∀ x : In, ∃ p : Plac, Valid x p)
    (hinv : ∀ x p₁ p₂, Valid x p₁ → Valid x p₂ → Obs x p₁ = Obs x p₂) :
    ∃ F : In → Out, ∀ x p, Valid x p → Obs x p = F x :=
  ⟨fun x => Obs x (Classical.choose (hcanon x)),
   fun x p hp => hinv x p _ hp (Classical.choose_spec (hcanon x))⟩

end LeanQbe.T
