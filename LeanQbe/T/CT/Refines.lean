module

public import LeanQbe.T.CT.Semantics
import LeanQbe.T.WPGenLemmas

/-!
# Compiler Leakage-Refinement Algebra (`CT/Refines`)

Formalizes compiler constant-time leakage refinement (`PassLeakRefines`, arXiv:2504.15550 §3–§4):
* `SpecG.mapLeak` and `WpEnvG.mapLeak`: contravariant trace-delta transformer lifting on `SpecG`
  and `WpEnvG`.
* `splitAtMatchingRet` and `mapCallBrackets`: constructive balanced `.call`/`.retFn` Dyck trace
  mapper for strictly trace-preserving compiler passes (`mapCallBrackets_append_of_isBalanced`).
* `PassLeakRefines`, `PassLeakRefines.refl`, `PassLeakRefines.renorm`, and `PassLeakRefines.comp`:
  reflexive and transitive compiler-pass leakage-refinement contract.
* `LeakRel.toTransformer`, `LeakRel.toTransformer_spec`, and `PassLeakRefines.ofRel`:
  single-valued relational-to-functional trace transformer combinator (`<= std3`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

open LeanQbe.T.CT

/-- Contravariant leakage-transformer lift on a trace-delta `SpecG`.
Target satisfies `(Q, X)` from `tr₀` whenever source satisfies `(Q, X)` at `tr₀ ++ σ Δ_src`
starting from the empty delta trace `[]`. -/
def SpecG.mapLeak {as rs : List Ty} (σ : LeakTrace → LeakTrace)
    (sp : SpecG LeakTrace as rs) : SpecG LeakTrace as rs :=
  fun args m tr₀ Q X =>
    sp args m []
      (fun r m' Δ_src => Q r m' (tr₀ ++ σ Δ_src))
      (fun g cs ys m' Δ_src => X g cs ys m' (tr₀ ++ σ Δ_src))

/-- Pointwise callee environment lift along a per-symbol transformer table `σCal`. -/
def WpEnvG.mapLeak (σCal : Sym → LeakTrace → LeakTrace) (Γ : WpEnvG LeakTrace) :
    WpEnvG LeakTrace where
  call f as bs := SpecG.mapLeak (σCal f) (Γ.call f as bs)

end LeanQbe.T

namespace LeanQbe.T.CT

/-- Scan `tr` at call-nesting depth `d` for the matching `.retFn` at depth `0` closing an open
`.call`. Returns `some (calleeDelta, afterCall)` where `calleeDelta` includes that closing
`.retFn`, or `none` if the callee exited abnormally without returning. -/
def splitAtMatchingRet : Nat → LeakTrace → Option (LeakTrace × LeakTrace)
  | _, [] => none
  | 0, .retFn :: rest => some ([.retFn], rest)
  | d + 1, .retFn :: rest =>
      match splitAtMatchingRet d rest with
      | some (pre, post) => some (.retFn :: pre, post)
      | none => none
  | d, .call f :: rest =>
      match splitAtMatchingRet (d + 1) rest with
      | some (pre, post) => some (.call f :: pre, post)
      | none => none
  | d, .callInd p :: rest =>
      match splitAtMatchingRet (d + 1) rest with
      | some (pre, post) => some (.callInd p :: pre, post)
      | none => none
  | d, e :: rest =>
      match splitAtMatchingRet d rest with
      | some (pre, post) => some (e :: pre, post)
      | none => none

end LeanQbe.T.CT
end

public section

namespace LeanQbe.T.CT

theorem splitAtMatchingRet_eq :
    ∀ {d : Nat} {tr pre post : LeakTrace},
      splitAtMatchingRet d tr = some (pre, post) → tr = pre ++ post ∧ pre ≠ []
  | _, [], _, _, hs => nomatch hs
  | 0, .retFn :: _, _, _, hs => by
    cases hs
    exact ⟨rfl, fun h => nomatch h⟩
  | d + 1, .retFn :: rest, _, _, hs => by
    dsimp only [splitAtMatchingRet] at hs
    cases hsub : splitAtMatchingRet d rest with
    | none => rw [hsub] at hs; nomatch hs
    | some p =>
      rw [hsub] at hs
      cases hs
      obtain ⟨heq, _⟩ := splitAtMatchingRet_eq hsub
      exact ⟨congrArg (.retFn :: ·) heq, fun h => nomatch h⟩
  | d, .call f :: rest, _, _, hs => by
    dsimp only [splitAtMatchingRet] at hs
    cases hsub : splitAtMatchingRet (d + 1) rest with
    | none => rw [hsub] at hs; nomatch hs
    | some p =>
      rw [hsub] at hs
      cases hs
      obtain ⟨heq, _⟩ := splitAtMatchingRet_eq hsub
      exact ⟨congrArg (.call f :: ·) heq, fun h => nomatch h⟩
  | d, .callInd ptr :: rest, _, _, hs => by
    dsimp only [splitAtMatchingRet] at hs
    cases hsub : splitAtMatchingRet (d + 1) rest with
    | none => rw [hsub] at hs; nomatch hs
    | some p =>
      rw [hsub] at hs
      cases hs
      obtain ⟨heq, _⟩ := splitAtMatchingRet_eq hsub
      exact ⟨congrArg (.callInd ptr :: ·) heq, fun h => nomatch h⟩
  | d, .load _ _ :: rest, _, _, hs
  | d, .store _ _ :: rest, _, _, hs
  | d, .prefetch _ :: rest, _, _, hs
  | d, .branch _ :: rest, _, _, hs
  | d, .callTable _ _ :: rest, _, _, hs
  | d, .exitFn _ :: rest, _, _, hs
  | d, .publicVal _ _ :: rest, _, _, hs
  | d, .varOp _ _ :: rest, _, _, hs => by
    dsimp only [splitAtMatchingRet] at hs
    cases hsub : splitAtMatchingRet d rest with
    | none => rw [hsub] at hs; nomatch hs
    | some p =>
      rw [hsub] at hs
      cases hs
      obtain ⟨heq, _⟩ := splitAtMatchingRet_eq hsub
      exact ⟨by rw [heq]; rfl, fun h => nomatch h⟩

theorem splitAtMatchingRet_length_lt {d : Nat} {tr pre post : LeakTrace}
    (hs : splitAtMatchingRet d tr = some (pre, post)) :
    post.length < tr.length + 1 := by
  obtain ⟨heq, _⟩ := splitAtMatchingRet_eq hs
  rw [heq, List.length_append]
  omega

end LeanQbe.T.CT
end

@[expose] public section

namespace LeanQbe.T.CT

/-- Bounded-suffix wrapper around `splitAtMatchingRet 0` supplying the decreasing-length witness
without introducing a dependent `match` motive inside `mapCallBrackets`. -/
def splitCallBody (rest : LeakTrace) :
    Option (LeakTrace × { after : LeakTrace // after.length < rest.length + 1 }) :=
  match hs : splitAtMatchingRet 0 rest with
  | some (pre, post) => some (pre, ⟨post, splitAtMatchingRet_length_lt hs⟩)
  | none => none

/-- Constructive Dyck call-bracket leakage mapper: applies `σCal f` to each top-level callee
sub-trace delimited by `.call f` and its matching `.retFn` (or to the remaining suffix if `f`
exited abnormally without returning), preserving all caller-level events identically. -/
def mapCallBrackets (σCal : Sym → LeakTrace → LeakTrace) : LeakTrace → LeakTrace
  | [] => []
  | .call f :: rest =>
      match splitCallBody rest with
      | some (Δ_cal, ⟨after, _hlt⟩) => .call f :: (σCal f Δ_cal ++ mapCallBrackets σCal after)
      | none => .call f :: σCal f rest
  | .callInd p :: rest =>
      match splitCallBody rest with
      | some (Δ_cal, ⟨after, _hlt⟩) => .callInd p :: (Δ_cal ++ mapCallBrackets σCal after)
      | none => .callInd p :: rest
  | e :: rest => e :: mapCallBrackets σCal rest
termination_by tr => tr.length
decreasing_by
  · exact _hlt
  · exact _hlt
  · exact Nat.lt_succ_self _

/-- Core compiler leakage-refinement contract (`PassLeakRefines`, arXiv:2504.15550):
For every well-formed `f` and callee transformer map `σCal`, there exists a compile-time
deterministic leakage transformer `σ : LeakTrace → LeakTrace` (depending only on `f` and `σCal`,
never on runtime values, memory, or secrets) such that `P f` refines
`SpecG.mapLeak σ (f.wpCt prof Γ)` across all `CtWf` environments `Γ`. -/
def PassLeakRefines (prof : DoitProfile)
    (P : ∀ {as rs}, Func as rs → Func as rs) : Prop :=
  ∀ {as rs : List Ty} (f : Func as rs), f.Wf →
  ∀ (σCal : Sym → LeakTrace → LeakTrace),
    ∃ (σ : LeakTrace → LeakTrace),
      ∀ (Γ : WpEnvG LeakTrace), Γ.CtWf →
      ∀ (xs : Tup Val as) (m : Mem 64) (tr₀ : LeakTrace)
        (Q : PostG LeakTrace rs) (X : XPostG LeakTrace),
        SpecG.mapLeak σ (f.wpCt prof Γ) xs m tr₀ Q X →
        (P f).wpCt prof (Γ.mapLeak σCal) xs m tr₀ Q X

/-- Convert any deterministic (single-valued) source-to-target trace relation `R` into a total
trace transformer `LeakTrace → LeakTrace` using only `Classical.choice ∈ std3`. -/
noncomputable def LeakRel.toTransformer (R : LeakTrace → LeakTrace → Prop)
    (_hdet : ∀ s t₁ t₂, R s t₁ → R s t₂ → t₁ = t₂) : LeakTrace → LeakTrace :=
  fun s => open Classical in if h : ∃ t, R s t then Classical.choose h else []

end LeanQbe.T.CT
end

public section

namespace LeanQbe.T

open LeanQbe.T.CT

theorem SpecG.mapLeak_shiftInv {as rs : List Ty} (σ : LeakTrace → LeakTrace)
    (sp : SpecG LeakTrace as rs) : (SpecG.mapLeak σ sp).ShiftInv := by
  intro args m tr₀ tr Q X
  simp only [SpecG.mapLeak, List.append_assoc]

theorem WpEnvG.mapLeak_shiftInv (σCal : Sym → LeakTrace → LeakTrace) (Γ : WpEnvG LeakTrace) :
    (Γ.mapLeak σCal).ShiftInv :=
  fun f as bs => SpecG.mapLeak_shiftInv (σCal f) (Γ.call f as bs)

theorem SpecG.mapLeak_comp {as rs : List Ty} (σ₂ σ₁ : LeakTrace → LeakTrace)
    (sp : SpecG LeakTrace as rs) :
    SpecG.mapLeak σ₂ (SpecG.mapLeak σ₁ sp) = SpecG.mapLeak (σ₂ ∘ σ₁) sp :=
  rfl

theorem WpEnvG.mapLeak_comp (σCal₂ σCal₁ : Sym → LeakTrace → LeakTrace)
    (Γ : WpEnvG LeakTrace) :
    (Γ.mapLeak σCal₁).mapLeak σCal₂ = Γ.mapLeak (fun f => σCal₂ f ∘ σCal₁ f) :=
  rfl

theorem WpEnvG.mapLeak_id_refines {Γ : WpEnvG LeakTrace} (hΓ : Γ.ShiftInv) :
    (Γ.mapLeak (fun _ => id)).Refines Γ := by
  intro f as bs args m tr₀ Q X h
  dsimp only [WpEnvG.mapLeak, SpecG.mapLeak, id] at h
  simpa only [List.append_nil] using (hΓ f as bs args m tr₀ [] Q X).mpr h

end LeanQbe.T

namespace LeanQbe.T.CT

/-! ## Dyck bracket lemmas for `splitAtMatchingRet` and `mapCallBrackets` -/

theorem splitAtMatchingRet_append_of_some :
    ∀ {d : Nat} {tr pre post : LeakTrace},
      splitAtMatchingRet d tr = some (pre, post) →
      ∀ (t₂ : LeakTrace), splitAtMatchingRet d (tr ++ t₂) = some (pre, post ++ t₂)
  | _, [], _, _, hs, _ => nomatch hs
  | 0, .retFn :: _, _, _, hs, _ => by
    cases hs
    rfl
  | d + 1, .retFn :: rest, _, _, hs, t₂ => by
    dsimp only [splitAtMatchingRet, List.cons_append] at hs ⊢
    cases hsub : splitAtMatchingRet d rest with
    | none => rw [hsub] at hs; nomatch hs
    | some p =>
      rw [hsub] at hs
      cases hs
      rw [splitAtMatchingRet_append_of_some hsub t₂]
  | d, .call f :: rest, _, _, hs, t₂ => by
    dsimp only [splitAtMatchingRet, List.cons_append] at hs ⊢
    cases hsub : splitAtMatchingRet (d + 1) rest with
    | none => rw [hsub] at hs; nomatch hs
    | some p =>
      rw [hsub] at hs
      cases hs
      rw [splitAtMatchingRet_append_of_some hsub t₂]
  | d, .callInd ptr :: rest, _, _, hs, t₂ => by
    dsimp only [splitAtMatchingRet, List.cons_append] at hs ⊢
    cases hsub : splitAtMatchingRet (d + 1) rest with
    | none => rw [hsub] at hs; nomatch hs
    | some p =>
      rw [hsub] at hs
      cases hs
      rw [splitAtMatchingRet_append_of_some hsub t₂]
  | d, .load _ _ :: rest, _, _, hs, t₂
  | d, .store _ _ :: rest, _, _, hs, t₂
  | d, .prefetch _ :: rest, _, _, hs, t₂
  | d, .branch _ :: rest, _, _, hs, t₂
  | d, .callTable _ _ :: rest, _, _, hs, t₂
  | d, .exitFn _ :: rest, _, _, hs, t₂
  | d, .publicVal _ _ :: rest, _, _, hs, t₂
  | d, .varOp _ _ :: rest, _, _, hs, t₂ => by
    dsimp only [splitAtMatchingRet, List.cons_append] at hs ⊢
    cases hsub : splitAtMatchingRet d rest with
    | none => rw [hsub] at hs; nomatch hs
    | some p =>
      rw [hsub] at hs
      cases hs
      rw [splitAtMatchingRet_append_of_some hsub t₂]

theorem splitAtMatchingRet_some_of_callDepthFrom :
    ∀ (tr : LeakTrace) (d : Nat), callDepthFrom (d + 1) tr = some 0 →
      ∃ pre post, splitAtMatchingRet d tr = some (pre, post) ∧ IsBalanced post
  | [], _, h => by cases h
  | e :: rest, d, h => by
    cases e with
    | retFn =>
      cases d with
      | zero => exact ⟨[.retFn], rest, rfl, h⟩
      | succ d =>
        obtain ⟨pre, post, hs, hpost⟩ := splitAtMatchingRet_some_of_callDepthFrom rest d h
        refine ⟨.retFn :: pre, post, ?_, hpost⟩
        dsimp only [splitAtMatchingRet]
        rw [hs]
    | call f =>
      obtain ⟨pre, post, hs, hpost⟩ := splitAtMatchingRet_some_of_callDepthFrom rest (d + 1) h
      refine ⟨.call f :: pre, post, ?_, hpost⟩
      dsimp only [splitAtMatchingRet]
      rw [hs]
    | callInd p =>
      obtain ⟨pre, post, hs, hpost⟩ := splitAtMatchingRet_some_of_callDepthFrom rest (d + 1) h
      refine ⟨.callInd p :: pre, post, ?_, hpost⟩
      dsimp only [splitAtMatchingRet]
      rw [hs]
    | load t a =>
      obtain ⟨pre, post, hs, hpost⟩ := splitAtMatchingRet_some_of_callDepthFrom rest d h
      exact ⟨.load t a :: pre, post, by dsimp only [splitAtMatchingRet]; rw [hs], hpost⟩
    | store t a =>
      obtain ⟨pre, post, hs, hpost⟩ := splitAtMatchingRet_some_of_callDepthFrom rest d h
      exact ⟨.store t a :: pre, post, by dsimp only [splitAtMatchingRet]; rw [hs], hpost⟩
    | prefetch a =>
      obtain ⟨pre, post, hs, hpost⟩ := splitAtMatchingRet_some_of_callDepthFrom rest d h
      exact ⟨.prefetch a :: pre, post, by dsimp only [splitAtMatchingRet]; rw [hs], hpost⟩
    | branch b =>
      obtain ⟨pre, post, hs, hpost⟩ := splitAtMatchingRet_some_of_callDepthFrom rest d h
      exact ⟨.branch b :: pre, post, by dsimp only [splitAtMatchingRet]; rw [hs], hpost⟩
    | callTable tbl idx =>
      obtain ⟨pre, post, hs, hpost⟩ := splitAtMatchingRet_some_of_callDepthFrom rest d h
      exact ⟨.callTable tbl idx :: pre, post, by dsimp only [splitAtMatchingRet]; rw [hs], hpost⟩
    | exitFn f =>
      obtain ⟨pre, post, hs, hpost⟩ := splitAtMatchingRet_some_of_callDepthFrom rest d h
      exact ⟨.exitFn f :: pre, post, by dsimp only [splitAtMatchingRet]; rw [hs], hpost⟩
    | publicVal t b =>
      obtain ⟨pre, post, hs, hpost⟩ := splitAtMatchingRet_some_of_callDepthFrom rest d h
      exact ⟨.publicVal t b :: pre, post, by dsimp only [splitAtMatchingRet]; rw [hs], hpost⟩
    | varOp k vs =>
      obtain ⟨pre, post, hs, hpost⟩ := splitAtMatchingRet_some_of_callDepthFrom rest d h
      exact ⟨.varOp k vs :: pre, post, by dsimp only [splitAtMatchingRet]; rw [hs], hpost⟩

theorem splitAtMatchingRet_of_callDepthFrom :
    ∀ (body : LeakTrace) (rest : LeakTrace) {k k' : Nat} (d : Nat),
      callDepthFrom k body = some k' →
        splitAtMatchingRet (d + k) (body ++ rest) =
          match splitAtMatchingRet (d + k') rest with
          | some (pre, post) => some (body ++ pre, post)
          | none => none
  | [], rest, _, _, d, h => by
    cases h
    rw [List.nil_append]
    cases hsub : splitAtMatchingRet (d + _) rest with
    | none => rfl
    | some p => rcases p with ⟨pre, post⟩; rfl
  | .call f :: tl, rest, k, k', d, h => by
    dsimp only [callDepthFrom] at h
    have heq : d + k + 1 = d + (k + 1) := by omega
    dsimp only [List.cons_append, splitAtMatchingRet]
    rw [heq, splitAtMatchingRet_of_callDepthFrom tl rest d h]
    cases splitAtMatchingRet (d + k') rest <;> rfl
  | .callInd p :: tl, rest, k, k', d, h => by
    dsimp only [callDepthFrom] at h
    have heq : d + k + 1 = d + (k + 1) := by omega
    dsimp only [List.cons_append, splitAtMatchingRet]
    rw [heq, splitAtMatchingRet_of_callDepthFrom tl rest d h]
    cases splitAtMatchingRet (d + k') rest <;> rfl
  | .retFn :: _, _, 0, _, _, h => by cases h
  | .retFn :: tl, rest, k + 1, k', d, h => by
    dsimp only [callDepthFrom] at h
    have heq : d + (k + 1) = (d + k) + 1 := by omega
    rw [heq]
    dsimp only [List.cons_append, splitAtMatchingRet]
    rw [splitAtMatchingRet_of_callDepthFrom tl rest d h]
    cases splitAtMatchingRet (d + k') rest <;> rfl
  | .load _ _ :: tl, rest, _, k', d, h
  | .store _ _ :: tl, rest, _, k', d, h
  | .prefetch _ :: tl, rest, _, k', d, h
  | .branch _ :: tl, rest, _, k', d, h
  | .callTable _ _ :: tl, rest, _, k', d, h
  | .exitFn _ :: tl, rest, _, k', d, h
  | .publicVal _ _ :: tl, rest, _, k', d, h
  | .varOp _ _ :: tl, rest, _, k', d, h => by
    dsimp only [callDepthFrom] at h
    dsimp only [List.cons_append, splitAtMatchingRet]
    rw [splitAtMatchingRet_of_callDepthFrom tl rest d h]
    cases splitAtMatchingRet (d + k') rest <;> rfl

theorem splitAtMatchingRet_retTrace {Δ : LeakTrace} (hret : IsRetTrace Δ) (after : LeakTrace) :
    splitAtMatchingRet 0 (Δ ++ after) = some (Δ, after) := by
  rcases hret with ⟨body, rfl, hbal⟩
  rw [List.append_assoc, List.singleton_append]
  have h := splitAtMatchingRet_of_callDepthFrom body (.retFn :: after) (k := 0) (k' := 0) 0 hbal
  have h0 : splitAtMatchingRet 0 (.retFn :: after) = some ([.retFn], after) := rfl
  rw [Nat.add_zero] at h
  rw [h, h0]

theorem splitAtMatchingRet_exitTrace {Δ : LeakTrace} (hex : IsExitTrace Δ) :
    splitAtMatchingRet 0 Δ = none := by
  rcases hex with ⟨k', hk⟩
  have h := splitAtMatchingRet_of_callDepthFrom Δ [] (k := 0) (k' := k') 0 hk
  have h0 : splitAtMatchingRet k' [] = none := rfl
  rw [List.append_nil, Nat.add_zero, Nat.zero_add] at h
  rw [h, h0]

theorem splitCallBody_of_some {rest pre post : LeakTrace}
    (hs : splitAtMatchingRet 0 rest = some (pre, post)) :
    splitCallBody rest = some (pre, ⟨post, splitAtMatchingRet_length_lt hs⟩) := by
  dsimp only [splitCallBody]
  split
  · rename_i pre' post' h'
    rw [hs] at h'
    cases h'
    rfl
  · rename_i h'
    rw [hs] at h'
    nomatch h'

theorem splitCallBody_of_none {rest : LeakTrace}
    (hs : splitAtMatchingRet 0 rest = none) :
    splitCallBody rest = none := by
  dsimp only [splitCallBody]
  split
  · rename_i _ _ h'
    rw [hs] at h'
    nomatch h'
  · rfl

/-- `mapCallBrackets σCal` is a monoid homomorphism across balanced trace prefixes. -/
theorem mapCallBrackets_append_of_isBalanced (σCal : Sym → LeakTrace → LeakTrace) :
    ∀ (t₁ : LeakTrace), IsBalanced t₁ → ∀ (t₂ : LeakTrace),
      mapCallBrackets σCal (t₁ ++ t₂) = mapCallBrackets σCal t₁ ++ mapCallBrackets σCal t₂
  | [], _, _ => by simp [mapCallBrackets]
  | .retFn :: _, hbal, _ => by cases hbal
  | .call f :: rest, hbal, t₂ => by
    obtain ⟨pre, post, hs, hpost⟩ := splitAtMatchingRet_some_of_callDepthFrom rest 0 hbal
    have hs₂ := splitAtMatchingRet_append_of_some hs t₂
    have _ : post.length < (LeakEvent.call f :: rest).length := splitAtMatchingRet_length_lt hs
    have ih := mapCallBrackets_append_of_isBalanced σCal post hpost t₂
    rw [List.cons_append]
    simp [mapCallBrackets, splitCallBody_of_some hs, splitCallBody_of_some hs₂, ih,
      List.append_assoc]
  | .callInd p :: rest, hbal, t₂ => by
    obtain ⟨pre, post, hs, hpost⟩ := splitAtMatchingRet_some_of_callDepthFrom rest 0 hbal
    have hs₂ := splitAtMatchingRet_append_of_some hs t₂
    have _ : post.length < (LeakEvent.callInd p :: rest).length := splitAtMatchingRet_length_lt hs
    have ih := mapCallBrackets_append_of_isBalanced σCal post hpost t₂
    rw [List.cons_append]
    simp [mapCallBrackets, splitCallBody_of_some hs, splitCallBody_of_some hs₂, ih,
      List.append_assoc]
  | .load _ _ :: rest, hbal, t₂
  | .store _ _ :: rest, hbal, t₂
  | .prefetch _ :: rest, hbal, t₂
  | .branch _ :: rest, hbal, t₂
  | .callTable _ _ :: rest, hbal, t₂
  | .exitFn _ :: rest, hbal, t₂
  | .publicVal _ _ :: rest, hbal, t₂
  | .varOp _ _ :: rest, hbal, t₂ => by
    have ih := mapCallBrackets_append_of_isBalanced σCal rest hbal t₂
    simp [mapCallBrackets, ih]
termination_by t₁ => t₁.length

private theorem splitAtMatchingRet_none_of_no_ret {evs : LeakTrace}
    (hno : ∀ e ∈ evs, e ≠ .retFn) : ∀ d, splitAtMatchingRet d evs = none := by
  induction evs with
  | nil => intro _; rfl
  | cons e rest ih =>
    intro d
    have he := hno e List.mem_cons_self
    have hrest : ∀ e' ∈ rest, e' ≠ .retFn := fun e' hm => hno e' (List.mem_cons_of_mem _ hm)
    cases e with
    | retFn => exact absurd rfl he
    | call _ | callInd _ => dsimp only [splitAtMatchingRet]; rw [ih hrest (d + 1)]
    | _ => dsimp only [splitAtMatchingRet]; rw [ih hrest d]

theorem mapCallBrackets_of_no_call_ret (σCal : Sym → LeakTrace → LeakTrace) {evs : LeakTrace}
    (hno : ∀ e ∈ evs, (∀ f, e ≠ .call f) ∧ e ≠ .retFn) :
    mapCallBrackets σCal evs = evs := by
  induction evs with
  | nil => simp [mapCallBrackets]
  | cons e rest ih =>
    have he := hno e List.mem_cons_self
    have hrest : ∀ e' ∈ rest, (∀ f, e' ≠ .call f) ∧ e' ≠ .retFn :=
      fun e' hm => hno e' (List.mem_cons_of_mem _ hm)
    cases e with
    | call f => exact absurd rfl (he.1 f)
    | callInd p =>
      have hs := splitAtMatchingRet_none_of_no_ret (fun e' hm => (hrest e' hm).2) 0
      simp [mapCallBrackets, splitCallBody_of_none hs]
    | retFn => exact absurd rfl he.2
    | _ => simp [mapCallBrackets, ih hrest]

theorem mapCallBrackets_call_ret (σCal : Sym → LeakTrace → LeakTrace) (f : Sym)
    {Δ : LeakTrace} (hret : IsRetTrace Δ) :
    mapCallBrackets σCal (.call f :: Δ) = .call f :: σCal f Δ := by
  have hs : splitAtMatchingRet 0 Δ = some (Δ, []) := by
    simpa using splitAtMatchingRet_retTrace hret []
  simp [mapCallBrackets, splitCallBody_of_some hs]

theorem mapCallBrackets_call_exit (σCal : Sym → LeakTrace → LeakTrace) (f : Sym)
    {Δ : LeakTrace} (hex : IsExitTrace Δ) :
    mapCallBrackets σCal (.call f :: Δ) = .call f :: σCal f Δ := by
  have hs := splitAtMatchingRet_exitTrace hex
  simp [mapCallBrackets, splitCallBody_of_none hs]

theorem mapCallBrackets_id : ∀ (tr : LeakTrace), mapCallBrackets (fun _ => id) tr = tr
  | [] => by simp [mapCallBrackets]
  | .call f :: rest => by
    cases hs : splitAtMatchingRet 0 rest with
    | none => simp [mapCallBrackets, splitCallBody_of_none hs, id]
    | some p =>
      rcases p with ⟨pre, post⟩
      have _ : post.length < (LeakEvent.call f :: rest).length := splitAtMatchingRet_length_lt hs
      have ⟨heq, _⟩ := splitAtMatchingRet_eq hs
      simp [mapCallBrackets, splitCallBody_of_some hs, id, mapCallBrackets_id post, ← heq]
  | .callInd ptr :: rest => by
    cases hs : splitAtMatchingRet 0 rest with
    | none => simp [mapCallBrackets, splitCallBody_of_none hs]
    | some p =>
      rcases p with ⟨pre, post⟩
      have _ : post.length < (LeakEvent.callInd ptr :: rest).length :=
        splitAtMatchingRet_length_lt hs
      have ⟨heq, _⟩ := splitAtMatchingRet_eq hs
      simp [mapCallBrackets, splitCallBody_of_some hs, mapCallBrackets_id post, ← heq]
  | .load _ _ :: rest
  | .store _ _ :: rest
  | .prefetch _ :: rest
  | .branch _ :: rest
  | .callTable _ _ :: rest
  | .retFn :: rest
  | .exitFn _ :: rest
  | .publicVal _ _ :: rest
  | .varOp _ _ :: rest => by
    simp [mapCallBrackets, mapCallBrackets_id rest]
termination_by tr => tr.length

/-! ## `PassLeakRefines.refl`, `PassLeakRefines.renorm`, and `PassLeakRefines.comp` -/

private def BracketD (σCal : Sym → LeakTrace → LeakTrace) (tr₀ : LeakTrace)
    (D : Ctx (ContG LeakTrace) (ContG LeakTrace)) : Prop :=
  ∀ p ∈ D, ∀ xs m tr_src, IsBalanced tr_src →
    p.2.1 xs m tr_src → p.2.2 xs m (tr₀ ++ mapCallBrackets σCal tr_src)

private theorem BracketD.nil (σCal : Sym → LeakTrace → LeakTrace) (tr₀ : LeakTrace) :
    BracketD σCal tr₀ [] :=
  fun _ h => nomatch h

private theorem BracketD.append {σCal : Sym → LeakTrace → LeakTrace} {tr₀ : LeakTrace}
    {D H : Ctx (ContG LeakTrace) (ContG LeakTrace)}
    (hH : BracketD σCal tr₀ H) (hD : BracketD σCal tr₀ D) : BracketD σCal tr₀ (H ++ D) := by
  intro p hp
  cases List.mem_append.mp hp with
  | inl h => exact hH p h
  | inr h => exact hD p h

private def tupBracket (σCal : Sym → LeakTrace → LeakTrace) (tr₀ : LeakTrace) :
    {sig : List (List Ty)} → Tup (ContG LeakTrace) sig → Tup (ContG LeakTrace) sig
  | [], () => ()
  | _ :: _, (j, js) =>
    ((fun xs m tr_src => IsBalanced tr_src → j xs m (tr₀ ++ mapCallBrackets σCal tr_src)),
      tupBracket σCal tr₀ js)

private theorem tupBracket_get (σCal : Sym → LeakTrace → LeakTrace) (tr₀ : LeakTrace) :
    {sig : List (List Ty)} → (Js : Tup (ContG LeakTrace) sig) →
    {ts : List Ty} → (i : Member ts sig) →
      (tupBracket σCal tr₀ Js).get i =
        fun xs m tr_src => IsBalanced tr_src → (Js.get i) xs m (tr₀ ++ mapCallBrackets σCal tr_src)
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, js), _, .there i => tupBracket_get σCal tr₀ js i

private theorem bracketD_zip (σCal : Sym → LeakTrace → LeakTrace) (tr₀ : LeakTrace) :
    {sig : List (List Ty)} → (Js : Tup (ContG LeakTrace) sig) →
      BracketD σCal tr₀ (Tup.zip (tupBracket σCal tr₀ Js) Js)
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, js) => fun p hp => by
    cases hp with
    | head => exact fun _ _ _ hbal h => h hbal
    | tail _ hp => exact bracketD_zip σCal tr₀ js p hp

private theorem wpCt_mapCallBrackets_of_wf (prof : DoitProfile)
    (σCal : Sym → LeakTrace → LeakTrace) {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf)
    {rs : List Ty} (tr₀ : LeakTrace)
    {G : Ctx Val Val} {D : Ctx (ContG LeakTrace) (ContG LeakTrace)}
    {e₁ e₂ : Expr Val (ContG LeakTrace) rs} (hwf : Wf G D e₁ e₂) :
    ∀ {Q : PostG LeakTrace rs} {X : XPostG LeakTrace},
      DiagV G → BracketD σCal tr₀ D → ∀ m tr_src, IsBalanced tr_src →
      wpGen (ObsSem.ctDefault prof) Γ
        (fun r m' Δ => Q r m' (tr₀ ++ mapCallBrackets σCal Δ))
        (fun g cs ys m' Δ => X g cs ys m' (tr₀ ++ mapCallBrackets σCal Δ)) e₁ m tr_src →
      wpGen (ObsSem.ctDefault prof) (Γ.mapLeak σCal) Q X e₂ m
        (tr₀ ++ mapCallBrackets σCal tr_src) := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X hG hD m tr_src hbal hw
    cases hop with | @mk _ _ code _ args₂ hargs =>
    dsimp only [wpGen, Op.wp, ObsSem.ctDefault] at hw ⊢
    rw [← trel_vals hG hargs]
    refine OpCode.wp_mono code _ (fun vs hvs => ?_) hw
    have hmap : (tr₀ ++ mapCallBrackets σCal tr_src) ++ code.leakEvents prof (vals args₂) =
        tr₀ ++ mapCallBrackets σCal (tr_src ++ code.leakEvents prof (vals args₂)) := by
      rw [mapCallBrackets_append_of_isBalanced σCal tr_src hbal,
        mapCallBrackets_of_no_call_ret σCal (code.leakEvents_no_call_ret prof (vals args₂)),
        List.append_assoc]
    rw [← trel_vals hG hargs] at hmap
    rw [hmap]
    exact ih vs vs (hG.append vs) hD m _
      (hbal.append (IsBalanced.leakEvents prof code _)) hvs
  | roAddr _ _ _ | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ _ hw
    exact hw
  | load t ha _ ih =>
    intro Q X hG hD m tr_src hbal ⟨v, hv, hk⟩
    dsimp only [wpGen, ObsSem.ctDefault]
    rw [← argRel_val hG ha]
    refine ⟨v, hv, ?_⟩
    have hmap : ∀ a, (tr₀ ++ mapCallBrackets σCal tr_src) ++ [.load t a] =
        tr₀ ++ mapCallBrackets σCal (tr_src ++ [.load t a]) := fun a => by
      rw [mapCallBrackets_append_of_isBalanced σCal tr_src hbal, List.append_assoc]
      simp [mapCallBrackets]
    rw [hmap]
    exact ih v v (hG.cons v) hD m _ (hbal.append rfl) hk
  | @store _ _ t _ _ a₁ _ _ _ hv ha _ ih =>
    intro Q X hG hD m tr_src hbal ⟨hok, hk⟩
    dsimp only [wpGen, ObsSem.ctDefault]
    rw [← argRel_val hG hv, ← argRel_val hG ha]
    refine ⟨hok, ?_⟩
    have hmap : (tr₀ ++ mapCallBrackets σCal tr_src) ++ [.store t a₁.val] =
        tr₀ ++ mapCallBrackets σCal (tr_src ++ [.store t a₁.val]) := by
      rw [mapCallBrackets_append_of_isBalanced σCal tr_src hbal, List.append_assoc]
      simp [mapCallBrackets]
    rw [hmap]
    exact ih hG hD _ _ (hbal.append rfl) hk
  | @call _ _ f as bs _ args₁ _ _ k₂ hargs _ ih =>
    intro Q X hG hD m tr_src hbal ⟨P, E, hsp, hk, hex⟩
    dsimp only [wpGen, ObsSem.ctDefault, WpEnvG.mapLeak, SpecG.mapLeak]
    rw [← trel_vals hG hargs]
    let tr_c := tr_src ++ [.call f]
    have hsp₀ : Γ.call f as bs (vals args₁) m []
        (fun r m' Δ => P r m' (tr_c ++ Δ))
        (fun g cs ys m' Δ => E g cs ys m' (tr_c ++ Δ)) :=
      (hΓ.shiftInv f as bs (vals args₁) m tr_c [] P E).mp (by simpa [tr_c] using hsp)
    have hspB := hΓ.balanced f as bs (vals args₁) m _ _ hsp₀
    let tr_tgt_c := (tr₀ ++ mapCallBrackets σCal tr_src) ++ [.call f]
    refine ⟨fun r m' w'' =>
        wpGen (ObsSem.ctDefault prof) (Γ.mapLeak σCal) Q X (k₂ r) m' w'',
      X, ?_, fun _ _ _ h => h, fun _ _ _ _ _ h => h⟩
    refine hΓ.mono f as bs (vals args₁) m [] _ _ _ _ ?_ ?_ hspB
    · rintro r m' Δ ⟨hret, hp⟩
      have hbal' : IsBalanced (tr_c ++ Δ) := by
        simpa [tr_c, List.append_assoc] using hbal.append (IsBalanced.call_ret f hret)
      have hmap : tr_tgt_c ++ σCal f Δ = tr₀ ++ mapCallBrackets σCal (tr_c ++ Δ) := by
        dsimp only [tr_tgt_c, tr_c]
        rw [List.append_assoc tr_src [.call f] Δ,
          mapCallBrackets_append_of_isBalanced σCal tr_src hbal, List.singleton_append,
          mapCallBrackets_call_ret σCal f hret]
        simp only [List.append_assoc, List.singleton_append]
      rw [hmap]
      exact ih r r (hG.append r) hD m' _ hbal' (hk r m' _ hp)
    · rintro g cs ys m' Δ ⟨hexit, he⟩
      have hmap : tr_tgt_c ++ σCal f Δ = tr₀ ++ mapCallBrackets σCal (tr_c ++ Δ) := by
        dsimp only [tr_tgt_c, tr_c]
        rw [List.append_assoc tr_src [.call f] Δ,
          mapCallBrackets_append_of_isBalanced σCal tr_src hbal, List.singleton_append,
          mapCallBrackets_call_exit σCal f hexit]
        simp only [List.append_assoc, List.singleton_append]
      rw [hmap]
      exact hex g cs ys m' _ he
  | @callTable _ _ tbl as bs idx₁ _ args₁ _ _ k₂ hidx hargs _ ih =>
    intro Q X hG hD m tr_src hbal ⟨f, hf, P, E, hsp, hk, hex⟩
    dsimp only [wpGen, ObsSem.ctDefault, WpEnvG.mapLeak, SpecG.mapLeak]
    rw [← argRel_val hG hidx, ← trel_vals hG hargs]
    let tr_c := tr_src ++ [.callTable tbl.name idx₁.val, .call f]
    have hsp₀ : Γ.call f as bs (vals args₁) m []
        (fun r m' Δ => P r m' (tr_c ++ Δ))
        (fun g cs ys m' Δ => E g cs ys m' (tr_c ++ Δ)) :=
      (hΓ.shiftInv f as bs (vals args₁) m tr_c [] P E).mp (by simpa [tr_c] using hsp)
    have hspB := hΓ.balanced f as bs (vals args₁) m _ _ hsp₀
    let tr_tgt_c := (tr₀ ++ mapCallBrackets σCal tr_src) ++ [.callTable tbl.name idx₁.val, .call f]
    refine ⟨f, hf, fun r m' w'' =>
        wpGen (ObsSem.ctDefault prof) (Γ.mapLeak σCal) Q X (k₂ r) m' w'',
      X, ?_, fun _ _ _ h => h, fun _ _ _ _ _ h => h⟩
    refine hΓ.mono f as bs (vals args₁) m [] _ _ _ _ ?_ ?_ hspB
    · rintro r m' Δ ⟨hret, hp⟩
      have hbal' : IsBalanced (tr_c ++ Δ) := by
        simpa [tr_c, List.append_assoc] using
          (hbal.append (rfl : IsBalanced [.callTable tbl.name idx₁.val])).append
            (IsBalanced.call_ret f hret)
      have hmap : tr_tgt_c ++ σCal f Δ = tr₀ ++ mapCallBrackets σCal (tr_c ++ Δ) := by
        dsimp only [tr_tgt_c, tr_c]
        rw [List.append_assoc tr_src [.callTable tbl.name idx₁.val, .call f] Δ,
          mapCallBrackets_append_of_isBalanced σCal tr_src hbal]
        simp only [List.cons_append, List.nil_append]
        have hstep : mapCallBrackets σCal (.callTable tbl.name idx₁.val :: .call f :: Δ) =
            .callTable tbl.name idx₁.val :: mapCallBrackets σCal (.call f :: Δ) := by
          simp [mapCallBrackets]
        rw [hstep, mapCallBrackets_call_ret σCal f hret]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hmap]
      exact ih r r (hG.append r) hD m' _ hbal' (hk r m' _ hp)
    · rintro g cs ys m' Δ ⟨hexit, he⟩
      have hmap : tr_tgt_c ++ σCal f Δ = tr₀ ++ mapCallBrackets σCal (tr_c ++ Δ) := by
        dsimp only [tr_tgt_c, tr_c]
        rw [List.append_assoc tr_src [.callTable tbl.name idx₁.val, .call f] Δ,
          mapCallBrackets_append_of_isBalanced σCal tr_src hbal]
        simp only [List.cons_append, List.nil_append]
        have hstep : mapCallBrackets σCal (.callTable tbl.name idx₁.val :: .call f :: Δ) =
            .callTable tbl.name idx₁.val :: mapCallBrackets σCal (.call f :: Δ) := by
          simp [mapCallBrackets]
        rw [hstep, mapCallBrackets_call_exit σCal f hexit]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hmap]
      exact hex g cs ys m' _ he
  | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ _ hw
    exact hw
  | stackalloc size align _ _ ihb ihk =>
    intro Q X hG hD m tr_src hbal ⟨hok, h₁⟩
    dsimp only [wpGen, ObsSem.ctDefault]
    refine ⟨hok, fun p bs hal hlen m_all hm done₂ hdone₂ => ?_⟩
    let done₁ : ContG LeakTrace _ := fun res m_out tr' =>
      IsBalanced tr' → done₂ res m_out (tr₀ ++ mapCallBrackets σCal tr')
    have hD_sa : BracketD σCal tr₀ [⟨_, done₁, done₂⟩] := fun q hq => by
      cases hq with
      | head => exact fun _ _ _ hb h => h hb
      | tail _ h => nomatch h
    exact ihb p p done₁ done₂ (hG.cons (t := i64) p) hD_sa m_all tr_src hbal
      (h₁ p bs hal hlen m_all hm done₁ fun res m_out tr' ⟨m', hm', hwk⟩ hbal' =>
        hdone₂ res m_out (tr₀ ++ mapCallBrackets σCal tr')
          ⟨m', hm', ihk res res (hG.append res) hD m' tr' hbal' hwk⟩)
  | @jnz _ _ c₁ _ _ _ _ _ hc _ _ iht ihe =>
    intro Q X hG hD m tr_src hbal hw
    dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
    rw [← argRel_val hG hc]
    have hmap : (tr₀ ++ mapCallBrackets σCal tr_src) ++ [.branch c₁.val] =
        tr₀ ++ mapCallBrackets σCal (tr_src ++ [.branch c₁.val]) := by
      rw [mapCallBrackets_append_of_isBalanced σCal tr_src hbal, List.append_assoc]
      simp [mapCallBrackets]
    rw [hmap]
    exact ⟨fun h1 => iht hG hD m _ (hbal.append rfl) (hw.1 h1),
      fun h0 => ihe hG hD m _ (hbal.append rfl) (hw.2 h0)⟩
  | jump hj hargs =>
    intro Q X hG hD m tr_src hbal hw
    dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
    rw [← trel_vals hG hargs]
    exact hD _ hj _ m tr_src hbal hw
  | ret hvs =>
    intro Q X hG _ m tr_src hbal hw
    dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
    rw [← trel_vals hG hvs]
    have hmap : (tr₀ ++ mapCallBrackets σCal tr_src) ++ [.retFn] =
        tr₀ ++ mapCallBrackets σCal (tr_src ++ [.retFn]) := by
      rw [mapCallBrackets_append_of_isBalanced σCal tr_src hbal, List.append_assoc]
      simp [mapCallBrackets]
    rwa [hmap]
  | exit f hargs =>
    intro Q X hG _ m tr_src hbal hw
    dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
    rw [← trel_vals hG hargs]
    have hmap : (tr₀ ++ mapCallBrackets σCal tr_src) ++ [.exitFn f] =
        tr₀ ++ mapCallBrackets σCal (tr_src ++ [.exitFn f]) := by
      rw [mapCallBrackets_append_of_isBalanced σCal tr_src hbal, List.append_assoc]
      simp [mapCallBrackets]
    rwa [hmap]
  | hlt =>
    intro _ _ _ _ _ _ _ hw
    exact hw
  | group _ _ ihb ihk =>
    intro Q X hG hD m tr_src hbal hw Js₂ hcl₂
    dsimp only [wpGen] at hw
    have hD' : BracketD σCal tr₀ (Tup.zip (tupBracket σCal tr₀ Js₂) Js₂ ++ _) :=
      (bracketD_zip σCal tr₀ Js₂).append hD
    refine ihk (tupBracket σCal tr₀ Js₂) Js₂ hG hD' m tr_src hbal
      (hw (tupBracket σCal tr₀ Js₂) ?_)
    rw [closedG_iff]
    rw [closedG_iff] at hcl₂
    intro ts i xs m' tr_src' hw₁
    rw [tupBracket_get]
    intro hbal'
    exact hcl₂ ts i xs m' (tr₀ ++ mapCallBrackets σCal tr_src')
      (ihb (tupBracket σCal tr₀ Js₂) Js₂ i xs xs (hG.append xs) hD' m' tr_src' hbal' hw₁)

/-- Constructive interprocedural trace lifting of `f.wpCt` along `mapCallBrackets σCal`. -/
theorem _root_.LeanQbe.T.Func.wpCt_mapCallBrackets (prof : DoitProfile)
    (σCal : Sym → LeakTrace → LeakTrace) {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf)
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {xs : Tup Val as} {m : Mem 64} {tr₀ : LeakTrace}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (hsrc : SpecG.mapLeak (mapCallBrackets σCal) (f.wpCt prof Γ) xs m tr₀ Q X) :
    f.wpCt prof (Γ.mapLeak σCal) xs m tr₀ Q X := by
  have h := wpCt_mapCallBrackets_of_wf prof σCal hΓ tr₀
    (hf Val Val (ContG LeakTrace) (ContG LeakTrace) xs xs) (diag_zip xs)
    (BracketD.nil σCal tr₀) m [] IsBalanced.nil hsrc
  dsimp only [Func.wpCt, Func.wpGen]
  simpa [mapCallBrackets] using h

/-- Reflexivity of `PassLeakRefines`, witnessed constructively by `mapCallBrackets σCal`. -/
theorem PassLeakRefines.refl (prof : DoitProfile) :
    PassLeakRefines prof (fun f => f) :=
  fun _ hf σCal =>
    ⟨mapCallBrackets σCal, fun _ hΓ _ _ _ _ _ => Func.wpCt_mapCallBrackets prof σCal hΓ hf⟩

/-- `Func.renorm` satisfies `PassLeakRefines` constructively via `mapCallBrackets σCal`. -/
theorem PassLeakRefines.renorm (prof : DoitProfile) :
    PassLeakRefines prof (fun f => Func.renorm f) := by
  intro as rs f hf σCal
  obtain ⟨σ, href⟩ := PassLeakRefines.refl prof f hf σCal
  refine ⟨σ, fun Γ hΓ xs m tr₀ Q X hsrc => ?_⟩
  exact (Func.renorm_wpCt_iff prof hf).mpr (href Γ hΓ xs m tr₀ Q X hsrc)

/-- Transitivity of `PassLeakRefines` across sequential compiler passes (`σ := σ₂ ∘ σ₁`). -/
theorem PassLeakRefines.comp {prof : DoitProfile}
    {P₁ P₂ : ∀ {as rs}, Func as rs → Func as rs}
    (hwf₁ : ∀ {as rs} (f : Func as rs), f.Wf → (P₁ f).Wf)
    (h₁ : PassLeakRefines prof P₁) (h₂ : PassLeakRefines prof P₂) :
    PassLeakRefines prof (fun f => P₂ (P₁ f)) := by
  intro as rs f hf σCal
  obtain ⟨σ₂, hP₂⟩ := h₂ (P₁ f) (hwf₁ f hf) σCal
  obtain ⟨σ₁, hP₁⟩ := h₁ f hf (fun _ => id)
  refine ⟨σ₂ ∘ σ₁, fun Γ hΓ xs m tr₀ Q X hsrc => ?_⟩
  let Q' : PostG LeakTrace rs := fun r m' Δ₁ => Q r m' (tr₀ ++ σ₂ Δ₁)
  let X' : XPostG LeakTrace := fun g cs ys m' Δ₁ => X g cs ys m' (tr₀ ++ σ₂ Δ₁)
  have hsrc₁ : SpecG.mapLeak σ₁ (f.wpCt prof Γ) xs m [] Q' X' := by
    dsimp only [SpecG.mapLeak, Q', X'] at hsrc ⊢
    simpa only [List.nil_append, Function.comp_apply] using hsrc
  have hmid₀ := hP₁ Γ hΓ xs m [] Q' X' hsrc₁
  have hmid : SpecG.mapLeak σ₂ ((P₁ f).wpCt prof Γ) xs m tr₀ Q X :=
    Func.wpGen_env_mono (ObsSem.ctDefault_mono prof)
      (WpEnvG.mapLeak_id_refines hΓ.shiftInv) (hwf₁ f hf) hmid₀
  exact hP₂ Γ hΓ xs m tr₀ Q X hmid

/-! ## Relational-to-functional trace transformer (`LeakRel.toTransformer`) -/

/-- Any witness `R s t` of a single-valued trace relation equals
`LeakRel.toTransformer R hdet s`. -/
theorem LeakRel.toTransformer_spec {R : LeakTrace → LeakTrace → Prop}
    (hdet : ∀ s t₁ t₂, R s t₁ → R s t₂ → t₁ = t₂) {s t : LeakTrace} (hr : R s t) :
    t = LeakRel.toTransformer R hdet s := by
  dsimp only [LeakRel.toTransformer]
  have hex : ∃ t', R s t' := ⟨t, hr⟩
  simp only [hex, ↓reduceDIte]
  exact hdet s t (Classical.choose hex) hr (Classical.choose_spec hex)

/-- Relational constructor for `PassLeakRefines`: prove a pass simulation yielding a
single-valued trace relation `R : LeakTrace → LeakTrace → Prop` and extract `σ` via
`LeakRel.toTransformer` (`<= std3`). -/
theorem PassLeakRefines.ofRel {prof : DoitProfile}
    {P : ∀ {as rs}, Func as rs → Func as rs}
    (hsim : ∀ {as rs : List Ty} (f : Func as rs), f.Wf →
      ∀ (σCal : Sym → LeakTrace → LeakTrace),
        ∃ (R : LeakTrace → LeakTrace → Prop),
          (∀ s t₁ t₂, R s t₁ → R s t₂ → t₁ = t₂) ∧
          (∀ (Γ : WpEnvG LeakTrace), Γ.CtWf →
            ∀ (xs : Tup Val as) (m : Mem 64) (tr₀ : LeakTrace)
              (Q : PostG LeakTrace rs) (X : XPostG LeakTrace),
              f.wpCt prof Γ xs m []
                (fun r m' Δ_src => ∀ Δ_tgt, R Δ_src Δ_tgt → Q r m' (tr₀ ++ Δ_tgt))
                (fun g cs ys m' Δ_src => ∀ Δ_tgt, R Δ_src Δ_tgt → X g cs ys m' (tr₀ ++ Δ_tgt)) →
              (P f).wpCt prof (Γ.mapLeak σCal) xs m tr₀ Q X)) :
    PassLeakRefines prof P := by
  intro as rs f hf σCal
  obtain ⟨R, hdet, hstep⟩ := hsim f hf σCal
  refine ⟨LeakRel.toTransformer R hdet, fun Γ hΓ xs m tr₀ Q X hsrc => ?_⟩
  refine hstep Γ hΓ xs m tr₀ Q X ?_
  exact Func.wpGen_conseq (ObsSem.ctDefault_mono prof)
    (fun _ _ _ _ _ _ _ _ h => h) hf
    (fun _ _ Δ_src hq Δ_tgt hr => LeakRel.toTransformer_spec hdet hr ▸ hq)
    (fun _ _ _ _ Δ_src hx Δ_tgt hr => LeakRel.toTransformer_spec hdet hr ▸ hx)
    hsrc

end LeanQbe.T.CT
end
