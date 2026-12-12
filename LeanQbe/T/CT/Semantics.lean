module

public import LeanQbe.T.CT.Profile
public import LeanQbe.T.WPGen
public import LeanQbe.T.Wf
public import LeanQbe.T.Flat
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas

/-!
# Primary CT-by-Default Omnisemantics (`CT/Semantics`)

Defines the total leakage-accumulating weakest-precondition semantics (`ObsSem.ctDefault` and
`Func.wpCt`) over untouched 10-constructor `Expr` (arXiv:2504.15550):
* `ObsSem.ctDefault` and `Func.wpCt`: threads `LeakTrace` through every execution without turning
  non-DOIT operations into UB (`False`).
* `ObsSem.ctDefault_mono`, `ObsSem.ctDefault_frameInv_true`, and `Func.wpCt_ignore_trace_iff`:
  trace-erasing `Func.wpCt` is logically equivalent to standard `Func.wp` (`WP.lean`).
* `SpecG.ShiftInv`, `WpEnvG.ShiftInv`, and `Func.wpCt_shift_trace`: trace-prefix shift invariance.
* Dyck `.call`/`.retFn` balancedness (`callDepthFrom`, `IsBalanced`, `IsRetTrace`, `IsExitTrace`,
  `SpecG.Balanced`, `WpEnvG.Balanced`, `WpEnvG.CtWf`, `Func.wpCt_balanced`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.CT

/-- Track `.call`/`.retFn` stack depth starting from `d`.
Returns `none` iff an unmatched `.retFn` occurs at depth `0`. -/
def callDepthFrom : Nat → LeakTrace → Option Nat
  | d, [] => some d
  | d, .call _ :: rest => callDepthFrom (d + 1) rest
  | d, .callInd _ :: rest => callDepthFrom (d + 1) rest
  | 0, .retFn :: _ => none
  | d + 1, .retFn :: rest => callDepthFrom d rest
  | d, _ :: rest => callDepthFrom d rest

/-- Trace prefix with no unmatched `.retFn` (valid abnormal-exit callee delta trace). -/
def IsExitTrace (tr : LeakTrace) : Prop :=
  ∃ d, callDepthFrom 0 tr = some d

/-- Perfectly balanced `.call`/`.retFn` trace (depth never drops below `0` and ends at `0`). -/
def IsBalanced (tr : LeakTrace) : Prop :=
  callDepthFrom 0 tr = some 0

/-- Normal-return callee delta trace: balanced execution body closed by a final `.retFn`. -/
def IsRetTrace (Δ : LeakTrace) : Prop :=
  ∃ body, Δ = body ++ [.retFn] ∧ IsBalanced body

end LeanQbe.T.CT

namespace LeanQbe.T

open LeanQbe.T.CT

/-- Primary CT-by-default observation semantics under `prof`.
Every hook is total (`onHlt` is `False`), recording memory/prefetch addresses, branch outcomes,
balanced `.call`/`.retFn` frames, `.exitFn`, `.publicVal` (`declassify`), and `.varOp`. -/
def ObsSem.ctDefault (prof : DoitProfile := .portable) : ObsSem LeakTrace where
  onLet c args tr k := k (tr ++ c.leakEvents prof args)
  onLoad t a tr k := k (tr ++ [.load t a])
  onStore {t} a _ tr k := k (tr ++ [.store t a])
  onJnz b tr k := k (tr ++ [.branch b])
  onJump tr k := k tr
  onCall f tr k := k (tr ++ [.call f])
  onCallTable tbl idx f tr k := k (tr ++ [.callTable tbl.name idx, .call f])
  onFnAddr _ _ tr k := k tr
  onCallInd target tr k := k (tr ++ [.callInd target])
  onRet tr k := k (tr ++ [.retFn])
  onExit f tr k := k (tr ++ [.exitFn f])
  onHlt _ := False

/-- Primary CT-by-default weakest precondition of a closed PHOAS `Func`. -/
abbrev Func.wpCt (prof : DoitProfile := .portable) {as rs : List Ty}
    (Γ : WpEnvG LeakTrace) (f : Func as rs) : SpecG LeakTrace as rs :=
  f.wpGen (ObsSem.ctDefault prof) Γ

/-- Unified SLRO + indirect-call CT-by-default weakest precondition of a closed `Func`. -/
abbrev Func.wpCtRo (prof : DoitProfile := .portable) (ro : RoState) {as rs : List Ty}
    (Γ : WpEnvG LeakTrace) (Ψ : CodeSpecEnvG LeakTrace) (f : Func as rs) :
    SpecG LeakTrace as rs :=
  f.wpGenRo ro (ObsSem.ctDefault prof) Γ Ψ

/-- Lift a trace-agnostic `WP.Env` into `WpEnvG LeakTrace` with trivial frame `True`. -/
def WpEnvG.ignoreTrace (Γ : Env) : WpEnvG LeakTrace :=
  WpEnvG.liftFrame (fun _ => True) Γ

/-- Empty `WpEnvG` rejecting all external calls (`False`). -/
def WpEnvG.empty {W : Type} : WpEnvG W where
  call _ _ _ _ _ _ _ _ := False

/-- Trace-prefix shift invariance of a `SpecG LeakTrace` procedure specification. -/
def SpecG.ShiftInv {as bs : List Ty} (sp : SpecG LeakTrace as bs) : Prop :=
  ∀ args m tr₀ tr Q X,
    sp args m (tr₀ ++ tr) Q X ↔
      sp args m tr (fun r m' tr' => Q r m' (tr₀ ++ tr'))
                   (fun g cs ys m' tr' => X g cs ys m' (tr₀ ++ tr'))

/-- Pointwise trace-prefix shift invariance of a `WpEnvG LeakTrace` procedure environment. -/
def WpEnvG.ShiftInv (Γ : WpEnvG LeakTrace) : Prop :=
  ∀ f as bs, (Γ.call f as bs).ShiftInv

/-- Dyck call-return balancedness of a `SpecG LeakTrace` specification from initial trace `[]`. -/
def SpecG.Balanced {as bs : List Ty} (sp : SpecG LeakTrace as bs) : Prop :=
  ∀ args m Q X,
    sp args m [] Q X →
      sp args m []
        (fun r m' Δ => IsRetTrace Δ ∧ Q r m' Δ)
        (fun g cs ys m' Δ => IsExitTrace Δ ∧ X g cs ys m' Δ)

/-- Pointwise Dyck call-return balancedness of a `WpEnvG LeakTrace` environment. -/
def WpEnvG.Balanced (Γ : WpEnvG LeakTrace) : Prop :=
  ∀ f as bs, (Γ.call f as bs).Balanced

/-- Postcondition monotonicity of a `SpecG W` procedure specification. -/
def SpecG.Mono {W : Type} {as bs : List Ty} (sp : SpecG W as bs) : Prop :=
  ∀ args m w (Q Q' : PostG W bs) (X X' : XPostG W),
    (∀ r m' w', Q r m' w' → Q' r m' w') →
    (∀ g cs ys m' w', X g cs ys m' w' → X' g cs ys m' w') →
    sp args m w Q X → sp args m w Q' X'

/-- Pointwise postcondition monotonicity of a `WpEnvG W` environment. -/
def WpEnvG.Mono {W : Type} (Γ : WpEnvG W) : Prop :=
  ∀ f as bs, (Γ.call f as bs).Mono

/-- Well-formed CT procedure environment: monotone, shift-invariant, and Dyck call-return
balanced. -/
structure WpEnvG.CtWf (Γ : WpEnvG LeakTrace) : Prop where
  mono : Γ.Mono
  shiftInv : Γ.ShiftInv
  balanced : Γ.Balanced

end LeanQbe.T
end

public section

namespace LeanQbe.T.CT

theorem callDepthFrom_append (t₁ t₂ : LeakTrace) :
    ∀ d, callDepthFrom d (t₁ ++ t₂) =
      match callDepthFrom d t₁ with
      | some d' => callDepthFrom d' t₂
      | none => none := by
  induction t₁ with
  | nil => intro d; rfl
  | cons e rest ih =>
    intro d
    cases e with
    | call _ | callInd _ => exact ih (d + 1)
    | retFn =>
      cases d with
      | zero => rfl
      | succ d => exact ih d
    | _ => exact ih d

theorem callDepthFrom_add (k : Nat) (tr : LeakTrace) :
    ∀ {d d'}, callDepthFrom d tr = some d' → callDepthFrom (d + k) tr = some (d' + k) := by
  induction tr with
  | nil =>
    intro d d' h
    cases h
    rfl
  | cons e rest ih =>
    intro d d' h
    cases e with
    | call _ | callInd _ =>
      dsimp only [callDepthFrom] at h ⊢
      have heq : d + k + 1 = (d + 1) + k := by omega
      rw [heq]
      exact ih h
    | retFn =>
      cases d with
      | zero => cases h
      | succ d =>
        have heq : d + 1 + k = (d + k) + 1 := by omega
        rw [heq]
        exact ih h
    | _ => exact ih h

theorem callDepthFrom_of_no_call_ret {evs : LeakTrace}
    (hno : ∀ e ∈ evs, (∀ f, e ≠ .call f) ∧ (∀ p, e ≠ .callInd p) ∧ e ≠ .retFn) (d : Nat) :
    callDepthFrom d evs = some d := by
  induction evs generalizing d with
  | nil => rfl
  | cons e rest ih =>
    have he := hno e List.mem_cons_self
    have hrest : ∀ e' ∈ rest, (∀ f, e' ≠ .call f) ∧ (∀ p, e' ≠ .callInd p) ∧ e' ≠ .retFn :=
      fun e' hm => hno e' (List.mem_cons_of_mem _ hm)
    cases e with
    | call f => exact absurd rfl (he.1 f)
    | callInd p => exact absurd rfl (he.2.1 p)
    | retFn => exact absurd rfl he.2.2
    | _ => exact ih hrest d

theorem IsBalanced.nil : IsBalanced [] := rfl

theorem IsBalanced.append {t₁ t₂ : LeakTrace} (h₁ : IsBalanced t₁) (h₂ : IsBalanced t₂) :
    IsBalanced (t₁ ++ t₂) := by
  dsimp only [IsBalanced] at h₁ h₂ ⊢
  rw [callDepthFrom_append, h₁]
  exact h₂

theorem IsBalanced.toExitTrace {tr : LeakTrace} (h : IsBalanced tr) : IsExitTrace tr :=
  ⟨0, h⟩

theorem IsBalanced.leakEvents (prof : DoitProfile) {sig rs : List Ty}
    (code : OpCode sig rs) (args : Tup Val sig) :
    IsBalanced (code.leakEvents prof args) :=
  callDepthFrom_of_no_call_ret (fun e he =>
    let h := code.leakEvents_no_call_ret prof args e he
    ⟨h.1, code.leakEvents_no_callInd prof args e he, h.2⟩) 0

theorem IsBalanced.call_ret (f : Sym) {Δ : LeakTrace} (hret : IsRetTrace Δ) :
    IsBalanced (.call f :: Δ) := by
  rcases hret with ⟨body, rfl, hbal⟩
  dsimp only [IsBalanced, callDepthFrom]
  have hb1 : callDepthFrom 1 body = some 1 := callDepthFrom_add 1 body hbal
  rw [callDepthFrom_append, hb1]
  rfl

theorem IsBalanced.callInd_ret (p : BitVec 64) {Δ : LeakTrace} (hret : IsRetTrace Δ) :
    IsBalanced (.callInd p :: Δ) := by
  rcases hret with ⟨body, rfl, hbal⟩
  dsimp only [IsBalanced, callDepthFrom]
  have hb1 : callDepthFrom 1 body = some 1 := callDepthFrom_add 1 body hbal
  rw [callDepthFrom_append, hb1]
  rfl

theorem IsExitTrace.append_of_balanced {t₁ t₂ : LeakTrace}
    (h₁ : IsBalanced t₁) (h₂ : IsExitTrace t₂) :
    IsExitTrace (t₁ ++ t₂) := by
  rcases h₂ with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  rw [callDepthFrom_append, h₁]
  exact hd

theorem IsExitTrace.call_exit (f : Sym) {Δ : LeakTrace} (hex : IsExitTrace Δ) :
    IsExitTrace (.call f :: Δ) := by
  rcases hex with ⟨d, hd⟩
  exact ⟨d + 1, callDepthFrom_add 1 Δ hd⟩

theorem IsExitTrace.callInd_exit (p : BitVec 64) {Δ : LeakTrace} (hex : IsExitTrace Δ) :
    IsExitTrace (.callInd p :: Δ) := by
  rcases hex with ⟨d, hd⟩
  exact ⟨d + 1, callDepthFrom_add 1 Δ hd⟩

end LeanQbe.T.CT

namespace LeanQbe.T

open LeanQbe.T.CT

/-! ## Monotonicity, frame invariance, and `renorm` equivalence -/

theorem ObsSem.ctDefault_mono (prof : DoitProfile) : (ObsSem.ctDefault prof).Mono where
  let_mono _ _ _ _ _ h hk := h _ hk
  load_mono _ _ _ _ _ h hk := h _ hk
  store_mono _ _ _ _ _ h hk := h _ hk
  jnz_mono _ _ _ _ h hk := h _ hk
  jump_mono _ _ _ h hk := h _ hk
  call_mono _ _ _ _ h hk := h _ hk
  callTable_mono _ _ _ _ _ _ h hk := h _ hk
  fnAddr_mono _ _ _ _ _ h hk := h _ hk
  callInd_mono _ _ _ _ h hk := h _ hk
  stackalloc_mono _ _ _ _ _ _ h hk := h _ hk
  ret_mono _ _ _ h hk := h _ hk
  exit_mono _ _ _ _ h hk := h _ hk

theorem ObsSem.ctDefault_frameInv_true (prof : DoitProfile) :
    (ObsSem.ctDefault prof).FrameInv (fun _ => True) where
  mono := ObsSem.ctDefault_mono prof
  let_frame _ _ _ _ := trivial
  load_frame _ _ _ _ := trivial
  store_frame _ _ _ _ := trivial
  jnz_frame _ _ _ := trivial
  jump_frame _ _ := trivial
  call_frame _ _ _ := trivial
  callTable_frame _ _ _ _ _ := trivial
  fnAddr_frame _ _ _ _ := trivial
  callInd_frame _ _ _ := trivial
  stackalloc_frame _ _ _ _ _ := trivial
  ret_frame _ _ := trivial
  exit_frame _ _ _ := trivial

theorem Func.renorm_wpCt_iff (prof : DoitProfile) {Γ : WpEnvG LeakTrace} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf) {xs : Tup Val as} {m : Mem 64} {tr : LeakTrace}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} :
    (Func.renorm f).wpCt prof Γ xs m tr Q X ↔ f.wpCt prof Γ xs m tr Q X :=
  Func.renorm_wpGen_iff (ObsSem.ctDefault_mono prof) hf

/-! ## Theorem 1.1: Zero-overhead trace erasure (`Func.wpCt_ignore_trace_iff`) -/

private def tupIgnoreTrace : {sig : List (List Ty)} → Tup Cont sig → Tup (ContG LeakTrace) sig
  | [], () => ()
  | _ :: _, (j, js) => (fun xs m _ => j xs m, tupIgnoreTrace js)

private theorem tupIgnoreTrace_get : {sig : List (List Ty)} → (Js : Tup Cont sig) →
    {ts : List Ty} → (i : Member ts sig) →
      (tupIgnoreTrace Js).get i = fun xs m _ => (Js.get i) xs m
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, js), _, .there i => tupIgnoreTrace_get js i

private def EraseD (D : Ctx Cont (ContG LeakTrace)) : Prop :=
  ∀ p ∈ D, ∀ xs m tr, p.2.2 xs m tr → p.2.1 xs m

private theorem EraseD.nil : EraseD [] := fun _ h => nomatch h

private theorem EraseD.append {D H : Ctx Cont (ContG LeakTrace)}
    (hH : EraseD H) (hD : EraseD D) : EraseD (H ++ D) := by
  intro p hp
  cases List.mem_append.mp hp with
  | inl h => exact hH p h
  | inr h => exact hD p h

private theorem eraseD_zip_ignore : {sig : List (List Ty)} → (Js : Tup Cont sig) →
    EraseD (Tup.zip Js (tupIgnoreTrace Js))
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, js) => fun p hp => by
    cases hp with
    | head => exact fun _ _ _ h => h
    | tail _ hp => exact eraseD_zip_ignore js p hp

private theorem wpCt_erase_trace_of_wf (prof : DoitProfile) {Γ : Env} {rs : List Ty}
    {G : Ctx Val Val} {D : Ctx Cont (ContG LeakTrace)}
    {e₁ : Expr Val Cont rs} {e₂ : Expr Val (ContG LeakTrace) rs} (hwf : Wf G D e₁ e₂) :
    ∀ {Q : Post rs} {X : XPost}, DiagV G → EraseD D → ∀ m tr,
      wpGen (ObsSem.ctDefault prof) (WpEnvG.ignoreTrace Γ)
        (fun vs m' _ => Q vs m') (fun g cs ys m' _ => X g cs ys m') e₂ m tr →
      wp Γ Q X e₁ m := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X hG hD m tr hw
    cases hop with | mk code hargs =>
    dsimp only [wp, wpGen, Op.wp, ObsSem.ctDefault] at hw ⊢
    rw [trel_vals hG hargs]
    exact OpCode.wp_mono code _ (fun vs hvs => ih vs vs (hG.append vs) hD m _ hvs) hw
  | roAddr _ _ _ | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ hw
    exact hw
  | load _ ha _ ih =>
    intro Q X hG hD m tr ⟨v, hv, hk⟩
    dsimp only [wp]
    rw [argRel_val hG ha]
    exact ⟨v, hv, ih v v (hG.cons v) hD m _ hk⟩
  | store hv ha _ ih =>
    intro Q X hG hD m tr ⟨hok, hk⟩
    dsimp only [wp]
    rw [argRel_val hG hv, argRel_val hG ha]
    exact ⟨hok, ih hG hD _ _ hk⟩
  | call f hargs _ ih =>
    intro Q X hG hD m tr hw
    dsimp only [wp, wpGen, ObsSem.ctDefault, WpEnvG.ignoreTrace, WpEnvG.liftFrame,
      Spec.liftFrame] at hw ⊢
    rw [trel_vals hG hargs]
    rcases hw with ⟨P, E, ⟨_, P₀, E₀, hcall, hP₀, hE₀⟩, hk, hex⟩
    refine ⟨P₀, E₀, hcall, fun r m' hp => ?_, fun g cs ys m' he => ?_⟩
    · exact ih r r (hG.append r) hD m' [] (hk r m' [] (hP₀ r m' [] trivial hp))
    · exact hex g cs ys m' [] (hE₀ g cs ys m' [] trivial he)
  | callTable tbl hidx hargs _ ih =>
    intro Q X hG hD m tr hw
    dsimp only [wp, wpGen, ObsSem.ctDefault, WpEnvG.ignoreTrace, WpEnvG.liftFrame,
      Spec.liftFrame] at hw ⊢
    rw [argRel_val hG hidx, trel_vals hG hargs]
    rcases hw with ⟨f, hf, P, E, ⟨_, P₀, E₀, hcall, hP₀, hE₀⟩, hk, hex⟩
    refine ⟨f, hf, P₀, E₀, hcall, fun r m' hp => ?_, fun g cs ys m' he => ?_⟩
    · exact ih r r (hG.append r) hD m' [] (hk r m' [] (hP₀ r m' [] trivial hp))
    · exact hex g cs ys m' [] (hE₀ g cs ys m' [] trivial he)
  | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ hw
    exact hw
  | stackalloc size align _ _ ihb ihk =>
    intro Q X hG hD m tr ⟨hok, hw⟩
    dsimp only [wp]
    refine ⟨hok, fun p bs hal hlen m_all hm done₁ hdone₁ => ?_⟩
    let done₂ : ContG LeakTrace _ := fun res m_out _ => done₁ res m_out
    have hD_sa : EraseD [⟨_, done₁, done₂⟩] := fun q hq => by
      cases hq with
      | head => exact fun _ _ _ h => h
      | tail _ h => nomatch h
    exact ihb p p done₁ done₂ (hG.cons (t := i64) p) hD_sa m_all tr
      (hw p bs hal hlen m_all hm done₂ fun res m_out tr' ⟨m', hm', hwk⟩ =>
        hdone₁ res m_out ⟨m', hm', ihk res res (hG.append res) hD m' tr' hwk⟩)
  | jnz hc _ _ iht ihe =>
    intro Q X hG hD m tr hw
    dsimp only [wp, wpGen, ObsSem.ctDefault] at hw ⊢
    rw [argRel_val hG hc]
    exact ⟨fun h1 => iht hG hD m _ (hw.1 h1), fun h0 => ihe hG hD m _ (hw.2 h0)⟩
  | jump hj hargs =>
    intro Q X hG hD m tr hw
    dsimp only [wp, wpGen, ObsSem.ctDefault] at hw ⊢
    rw [trel_vals hG hargs]
    exact hD _ hj _ m tr hw
  | ret hvs =>
    intro Q X hG _ m _ hw
    dsimp only [wp, wpGen, ObsSem.ctDefault] at hw ⊢
    rwa [trel_vals hG hvs]
  | exit f hargs =>
    intro Q X hG _ m _ hw
    dsimp only [wp, wpGen, ObsSem.ctDefault] at hw ⊢
    rwa [trel_vals hG hargs]
  | hlt =>
    intro _ _ _ _ _ _ hw
    exact hw
  | group _ _ ihb ihk =>
    intro Q X hG hD m tr hw Js₁ hcl₁
    dsimp only [wpGen] at hw
    have hD' : EraseD (Tup.zip Js₁ (tupIgnoreTrace Js₁) ++ _) :=
      (eraseD_zip_ignore Js₁).append hD
    refine ihk Js₁ (tupIgnoreTrace Js₁) hG hD' m tr (hw (tupIgnoreTrace Js₁) ?_)
    rw [closedG_iff]
    rw [closed_iff] at hcl₁
    intro ts i xs m' tr' hw₂
    rw [tupIgnoreTrace_get]
    exact hcl₁ i xs m' (ihb Js₁ (tupIgnoreTrace Js₁) i xs xs (hG.append xs) hD' m' tr' hw₂)

/-- Trace-ignoring `Func.wpCt` is logically equivalent to standard `Func.wp`, guaranteeing zero
verification overhead for non-CT functional proofs. -/
theorem Func.wpCt_ignore_trace_iff (prof : DoitProfile) {Γ : Env} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf) {xs : Tup Val as} {m : Mem 64} {tr₀ : LeakTrace}
    {Q : Post rs} {X : XPost} :
    f.wpCt prof (WpEnvG.ignoreTrace Γ) xs m tr₀
      (fun vs m' _ => Q vs m') (fun g cs ys m' _ => X g cs ys m')
    ↔ f.wp Γ xs m Q X := by
  constructor
  · exact wpCt_erase_trace_of_wf prof
      (hf Val Val Cont (ContG LeakTrace) xs xs) (diag_zip xs) EraseD.nil m tr₀
  · intro hwp
    have hlift := Func.wp_lift_frame (ObsSem.ctDefault_frameInv_true prof) hf (w := tr₀)
      trivial hwp
    exact Func.wpGen_conseq (ObsSem.ctDefault_mono prof)
      (fun _ _ _ _ _ _ _ _ h => h) hf
      (fun _ _ _ h => h.1) (fun _ _ _ _ _ h => h.1) hlift

/-! ## Theorem 1.2: Trace-prefix shift invariance (`Func.wpCt_shift_trace`) -/

private def ShiftD (tr₀ : LeakTrace) (D : Ctx (ContG LeakTrace) (ContG LeakTrace)) : Prop :=
  ∀ p ∈ D, ∀ xs m tr, p.2.1 xs m (tr₀ ++ tr) ↔ p.2.2 xs m tr

private theorem ShiftD.nil (tr₀ : LeakTrace) : ShiftD tr₀ [] := fun _ h => nomatch h

private theorem ShiftD.append {tr₀ : LeakTrace} {D H : Ctx (ContG LeakTrace) (ContG LeakTrace)}
    (hH : ShiftD tr₀ H) (hD : ShiftD tr₀ D) : ShiftD tr₀ (H ++ D) := by
  intro p hp
  cases List.mem_append.mp hp with
  | inl h => exact hH p h
  | inr h => exact hD p h

private def tupUnshift (tr₀ : LeakTrace) :
    {sig : List (List Ty)} → Tup (ContG LeakTrace) sig → Tup (ContG LeakTrace) sig
  | [], () => ()
  | _ :: _, (j, js) => ((fun xs m w => ∀ tr, w = tr₀ ++ tr → j xs m tr), tupUnshift tr₀ js)

private theorem tupUnshift_get (tr₀ : LeakTrace) :
    {sig : List (List Ty)} → (Js : Tup (ContG LeakTrace) sig) →
    {ts : List Ty} → (i : Member ts sig) →
      (tupUnshift tr₀ Js).get i = fun xs m w => ∀ tr, w = tr₀ ++ tr → (Js.get i) xs m tr
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, js), _, .there i => tupUnshift_get tr₀ js i

private def tupShift (tr₀ : LeakTrace) :
    {sig : List (List Ty)} → Tup (ContG LeakTrace) sig → Tup (ContG LeakTrace) sig
  | [], () => ()
  | _ :: _, (j, js) => ((fun xs m tr => j xs m (tr₀ ++ tr)), tupShift tr₀ js)

private theorem tupShift_get (tr₀ : LeakTrace) :
    {sig : List (List Ty)} → (Js : Tup (ContG LeakTrace) sig) →
    {ts : List Ty} → (i : Member ts sig) →
      (tupShift tr₀ Js).get i = fun xs m tr => (Js.get i) xs m (tr₀ ++ tr)
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, js), _, .there i => tupShift_get tr₀ js i

private theorem shiftD_zip_unshift (tr₀ : LeakTrace) :
    {sig : List (List Ty)} → (Js : Tup (ContG LeakTrace) sig) →
      ShiftD tr₀ (Tup.zip (tupUnshift tr₀ Js) Js)
  | [], () => fun _ h => nomatch h
  | _ :: _, (j, js) => fun p hp => by
    cases hp with
    | head =>
      intro xs m tr
      constructor
      · intro h; exact h tr rfl
      · intro h tr' heq
        cases List.append_cancel_left heq
        exact h
    | tail _ hp => exact shiftD_zip_unshift tr₀ js p hp

private theorem shiftD_zip_shift (tr₀ : LeakTrace) :
    {sig : List (List Ty)} → (Js : Tup (ContG LeakTrace) sig) →
      ShiftD tr₀ (Tup.zip Js (tupShift tr₀ Js))
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, js) => fun p hp => by
    cases hp with
    | head => exact fun _ _ _ => Iff.rfl
    | tail _ hp => exact shiftD_zip_shift tr₀ js p hp

private theorem wpCt_shift_trace_of_wf (prof : DoitProfile) {Γ : WpEnvG LeakTrace}
    (hΓ : Γ.ShiftInv) {rs : List Ty} (tr₀ : LeakTrace)
    {G : Ctx Val Val} {D : Ctx (ContG LeakTrace) (ContG LeakTrace)}
    {e₁ e₂ : Expr Val (ContG LeakTrace) rs} (hwf : Wf G D e₁ e₂) :
    ∀ {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}, DiagV G → ShiftD tr₀ D → ∀ m tr,
      wpGen (ObsSem.ctDefault prof) Γ Q X e₁ m (tr₀ ++ tr) ↔
        wpGen (ObsSem.ctDefault prof) Γ
          (fun r m' tr' => Q r m' (tr₀ ++ tr'))
          (fun g cs ys m' tr' => X g cs ys m' (tr₀ ++ tr')) e₂ m tr := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X hG hD m tr
    cases hop with | mk code hargs =>
    dsimp only [wpGen, Op.wp, ObsSem.ctDefault]
    rw [← trel_vals hG hargs, List.append_assoc]
    exact ⟨OpCode.wp_mono code _ fun vs h => (ih vs vs (hG.append vs) hD m _).mp h,
           OpCode.wp_mono code _ fun vs h => (ih vs vs (hG.append vs) hD m _).mpr h⟩
  | roAddr _ _ _ | fnAddr _ _ _ =>
    intro _ _ _ _ _ _
    exact Iff.rfl
  | load _ ha _ ih =>
    intro Q X hG hD m tr
    dsimp only [wpGen, ObsSem.ctDefault]
    rw [← argRel_val hG ha, List.append_assoc]
    constructor
    · rintro ⟨v, hv, hk⟩; exact ⟨v, hv, (ih v v (hG.cons v) hD m _).mp hk⟩
    · rintro ⟨v, hv, hk⟩; exact ⟨v, hv, (ih v v (hG.cons v) hD m _).mpr hk⟩
  | store hv ha _ ih =>
    intro Q X hG hD m tr
    dsimp only [wpGen, ObsSem.ctDefault]
    rw [← argRel_val hG hv, ← argRel_val hG ha, List.append_assoc]
    exact and_congr_right fun _ => ih hG hD _ _
  | call f hargs _ ih =>
    intro Q X hG hD m tr
    dsimp only [wpGen, ObsSem.ctDefault]
    rw [← trel_vals hG hargs, List.append_assoc]
    constructor
    · rintro ⟨P₁, E₁, hsp₁, hk₁, hex₁⟩
      refine ⟨fun r m' tr'' => P₁ r m' (tr₀ ++ tr''),
        fun g cs ys m' tr'' => E₁ g cs ys m' (tr₀ ++ tr''),
        (hΓ f _ _ _ m tr₀ (tr ++ [.call f]) P₁ E₁).mp hsp₁,
        fun r m' tr'' hp => (ih r r (hG.append r) hD m' tr'').mp (hk₁ r m' _ hp),
        fun g cs ys m' tr'' he => hex₁ g cs ys m' _ he⟩
    · rintro ⟨P₂, E₂, hsp₂, hk₂, hex₂⟩
      let P₁ : PostG LeakTrace _ := fun r m' w'' => ∃ tr'', w'' = tr₀ ++ tr'' ∧ P₂ r m' tr''
      let E₁ : XPostG LeakTrace :=
        fun g cs ys m' w'' => ∃ tr'', w'' = tr₀ ++ tr'' ∧ E₂ g cs ys m' tr''
      have hP_eq : (fun r m' tr'' => P₁ r m' (tr₀ ++ tr'')) = P₂ := by
        funext r m' tr''
        exact propext ⟨fun ⟨_, heq, hp⟩ => List.append_cancel_left heq ▸ hp,
          fun hp => ⟨tr'', rfl, hp⟩⟩
      have hE_eq : (fun g cs ys m' tr'' => E₁ g cs ys m' (tr₀ ++ tr'')) = E₂ := by
        funext g cs ys m' tr''
        exact propext ⟨fun ⟨_, heq, he⟩ => List.append_cancel_left heq ▸ he,
          fun he => ⟨tr'', rfl, he⟩⟩
      refine ⟨P₁, E₁,
        (hΓ f _ _ _ m tr₀ (tr ++ [.call f]) P₁ E₁).mpr (by rwa [hP_eq, hE_eq]),
        ?_, ?_⟩
      · rintro r m' _ ⟨tr'', rfl, hp⟩
        exact (ih r r (hG.append r) hD m' tr'').mpr (hk₂ r m' tr'' hp)
      · rintro g cs ys m' _ ⟨tr'', rfl, he⟩
        exact hex₂ g cs ys m' tr'' he
  | @callTable _ _ tbl _ _ idx₁ _ _ _ _ _ hidx hargs _ ih =>
    intro Q X hG hD m tr
    dsimp only [wpGen, ObsSem.ctDefault]
    rw [← argRel_val hG hidx, ← trel_vals hG hargs]
    refine exists_congr fun f => and_congr_right fun _ => ?_
    rw [List.append_assoc]
    constructor
    · rintro ⟨P₁, E₁, hsp₁, hk₁, hex₁⟩
      refine ⟨fun r m' tr'' => P₁ r m' (tr₀ ++ tr''),
        fun g cs ys m' tr'' => E₁ g cs ys m' (tr₀ ++ tr''),
        (hΓ f _ _ _ m tr₀ (tr ++ [.callTable tbl.name idx₁.val, .call f]) P₁ E₁).mp hsp₁,
        fun r m' tr'' hp => (ih r r (hG.append r) hD m' tr'').mp (hk₁ r m' _ hp),
        fun g cs ys m' tr'' he => hex₁ g cs ys m' _ he⟩
    · rintro ⟨P₂, E₂, hsp₂, hk₂, hex₂⟩
      let P₁ : PostG LeakTrace _ := fun r m' w'' => ∃ tr'', w'' = tr₀ ++ tr'' ∧ P₂ r m' tr''
      let E₁ : XPostG LeakTrace :=
        fun g cs ys m' w'' => ∃ tr'', w'' = tr₀ ++ tr'' ∧ E₂ g cs ys m' tr''
      have hP_eq : (fun r m' tr'' => P₁ r m' (tr₀ ++ tr'')) = P₂ := by
        funext r m' tr''
        exact propext ⟨fun ⟨_, heq, hp⟩ => List.append_cancel_left heq ▸ hp,
          fun hp => ⟨tr'', rfl, hp⟩⟩
      have hE_eq : (fun g cs ys m' tr'' => E₁ g cs ys m' (tr₀ ++ tr'')) = E₂ := by
        funext g cs ys m' tr''
        exact propext ⟨fun ⟨_, heq, he⟩ => List.append_cancel_left heq ▸ he,
          fun he => ⟨tr'', rfl, he⟩⟩
      refine ⟨P₁, E₁,
        (hΓ f _ _ _ m tr₀ (tr ++ [.callTable tbl.name idx₁.val, .call f]) P₁ E₁).mpr
          (by rwa [hP_eq, hE_eq]),
        ?_, ?_⟩
      · rintro r m' _ ⟨tr'', rfl, hp⟩
        exact (ih r r (hG.append r) hD m' tr'').mpr (hk₂ r m' tr'' hp)
      · rintro g cs ys m' _ ⟨tr'', rfl, he⟩
        exact hex₂ g cs ys m' tr'' he
  | callInd _ _ _ _ =>
    intro _ _ _ _ _ _
    exact Iff.rfl
  | stackalloc size align _ _ ihb ihk =>
    intro Q X hG hD m tr
    dsimp only [wpGen, ObsSem.ctDefault]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h₁ p bs hal hlen m_all hm done₂ hdone₂
      let done₁ : ContG LeakTrace _ :=
        fun res m_out w => ∀ tr', w = tr₀ ++ tr' → done₂ res m_out tr'
      have hD_sa : ShiftD tr₀ [⟨_, done₁, done₂⟩] := fun q hq => by
        cases hq with
        | head =>
          intro xs m' tr'
          exact ⟨fun h => h tr' rfl, fun h tr'' heq => List.append_cancel_left heq ▸ h⟩
        | tail _ h => nomatch h
      exact (ihb p p done₁ done₂ (hG.cons (t := i64) p) hD_sa m_all tr).mp
        (h₁ p bs hal hlen m_all hm done₁ fun res m_out w ⟨m', hm', hwk⟩ tr' heq => by
          subst heq
          exact hdone₂ res m_out tr' ⟨m', hm', (ihk res res (hG.append res) hD m' tr').mp hwk⟩)
    · intro h₂ p bs hal hlen m_all hm done₁ hdone₁
      let done₂ : ContG LeakTrace _ := fun res m_out tr' => done₁ res m_out (tr₀ ++ tr')
      have hD_sa : ShiftD tr₀ [⟨_, done₁, done₂⟩] := fun q hq => by
        cases hq with
        | head => exact fun _ _ _ => Iff.rfl
        | tail _ h => nomatch h
      exact (ihb p p done₁ done₂ (hG.cons (t := i64) p) hD_sa m_all tr).mpr
        (h₂ p bs hal hlen m_all hm done₂ fun res m_out tr' ⟨m', hm', hwk⟩ =>
          hdone₁ res m_out (tr₀ ++ tr')
            ⟨m', hm', (ihk res res (hG.append res) hD m' tr').mpr hwk⟩)
  | jnz hc _ _ iht ihe =>
    intro Q X hG hD m tr
    dsimp only [wpGen, ObsSem.ctDefault]
    rw [← argRel_val hG hc, List.append_assoc]
    exact and_congr (imp_congr_right fun _ => iht hG hD m _)
      (imp_congr_right fun _ => ihe hG hD m _)
  | jump hj hargs =>
    intro Q X hG hD m tr
    dsimp only [wpGen, ObsSem.ctDefault]
    rw [← trel_vals hG hargs]
    exact hD _ hj _ m tr
  | ret hvs =>
    intro Q X hG _ m tr
    dsimp only [wpGen, ObsSem.ctDefault]
    rw [← trel_vals hG hvs, List.append_assoc]
  | exit f hargs =>
    intro Q X hG _ m tr
    dsimp only [wpGen, ObsSem.ctDefault]
    rw [← trel_vals hG hargs, List.append_assoc]
  | hlt =>
    intro _ _ _ _ _ _
    exact Iff.rfl
  | group _ _ ihb ihk =>
    intro Q X hG hD m tr
    dsimp only [wpGen]
    constructor
    · intro h₁ Js₂ hcl₂
      have hD' : ShiftD tr₀ (Tup.zip (tupUnshift tr₀ Js₂) Js₂ ++ _) :=
        (shiftD_zip_unshift tr₀ Js₂).append hD
      refine (ihk (tupUnshift tr₀ Js₂) Js₂ hG hD' m tr).mp (h₁ (tupUnshift tr₀ Js₂) ?_)
      rw [closedG_iff]
      rw [closedG_iff] at hcl₂
      intro ts i xs m' w hw₁
      rw [tupUnshift_get]
      rintro tr' rfl
      exact hcl₂ ts i xs m' tr'
        ((ihb (tupUnshift tr₀ Js₂) Js₂ i xs xs (hG.append xs) hD' m' tr').mp hw₁)
    · intro h₂ Js₁ hcl₁
      have hD' : ShiftD tr₀ (Tup.zip Js₁ (tupShift tr₀ Js₁) ++ _) :=
        (shiftD_zip_shift tr₀ Js₁).append hD
      refine (ihk Js₁ (tupShift tr₀ Js₁) hG hD' m tr).mpr (h₂ (tupShift tr₀ Js₁) ?_)
      rw [closedG_iff]
      rw [closedG_iff] at hcl₁
      intro ts i xs m' tr' hw₂
      rw [tupShift_get]
      exact hcl₁ ts i xs m' (tr₀ ++ tr')
        ((ihb Js₁ (tupShift tr₀ Js₁) i xs xs (hG.append xs) hD' m' tr').mpr hw₂)

/-- `Func.wpCt` is shift-invariant with respect to any initial trace prefix `tr₀`. -/
theorem Func.wpCt_shift_trace (prof : DoitProfile) {Γ : WpEnvG LeakTrace} (hΓ : Γ.ShiftInv)
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {xs : Tup Val as} {m : Mem 64} {tr₀ tr : LeakTrace}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} :
    f.wpCt prof Γ xs m (tr₀ ++ tr) Q X ↔
      f.wpCt prof Γ xs m tr (fun r m' tr' => Q r m' (tr₀ ++ tr'))
                            (fun g cs ys m' tr' => X g cs ys m' (tr₀ ++ tr')) :=
  wpCt_shift_trace_of_wf prof hΓ tr₀ (hf Val Val (ContG LeakTrace) (ContG LeakTrace) xs xs)
    (diag_zip xs) (ShiftD.nil tr₀) m tr

theorem Func.wpCt_shiftInv (prof : DoitProfile) {Γ : WpEnvG LeakTrace} (hΓ : Γ.ShiftInv)
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (f.wpCt prof Γ).ShiftInv :=
  fun _ _ _ _ _ _ => Func.wpCt_shift_trace prof hΓ hf

theorem Func.wpCt_mono (prof : DoitProfile) (Γ : WpEnvG LeakTrace)
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (f.wpCt prof Γ).Mono :=
  fun _ _ _ _ _ _ _ hQ hX =>
    Func.wpGen_conseq (ObsSem.ctDefault_mono prof) (fun _ _ _ _ _ _ _ _ h => h) hf hQ hX

theorem WpEnvG.empty_mono {W : Type} : (WpEnvG.empty (W := W)).Mono :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h

theorem WpEnvG.empty_shiftInv : (WpEnvG.empty (W := LeakTrace)).ShiftInv :=
  fun _ _ _ _ _ _ _ _ _ => Iff.rfl

theorem WpEnvG.empty_balanced : (WpEnvG.empty (W := LeakTrace)).Balanced :=
  fun _ _ _ _ _ _ _ h => False.elim h

theorem WpEnvG.empty_ctWf : (WpEnvG.empty (W := LeakTrace)).CtWf :=
  ⟨WpEnvG.empty_mono, WpEnvG.empty_shiftInv, WpEnvG.empty_balanced⟩

/-! ## Dyck call-return balancedness of `Func.wpCt` (`Func.wpCt_balanced`) -/

private def BalD (D : Ctx (ContG LeakTrace) (ContG LeakTrace)) : Prop :=
  ∀ p ∈ D, ∀ xs m tr, IsBalanced tr → p.2.1 xs m tr → p.2.2 xs m tr

private theorem BalD.nil : BalD [] := fun _ h => nomatch h

private theorem BalD.append {D H : Ctx (ContG LeakTrace) (ContG LeakTrace)}
    (hH : BalD H) (hD : BalD D) : BalD (H ++ D) := by
  intro p hp
  cases List.mem_append.mp hp with
  | inl h => exact hH p h
  | inr h => exact hD p h

private def tupBal :
    {sig : List (List Ty)} → Tup (ContG LeakTrace) sig → Tup (ContG LeakTrace) sig
  | [], () => ()
  | _ :: _, (j, js) => ((fun xs m tr => IsBalanced tr → j xs m tr), tupBal js)

private theorem tupBal_get :
    {sig : List (List Ty)} → (Js : Tup (ContG LeakTrace) sig) →
    {ts : List Ty} → (i : Member ts sig) →
      (tupBal Js).get i = fun xs m tr => IsBalanced tr → (Js.get i) xs m tr
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, js), _, .there i => tupBal_get js i

private theorem balD_zip_tupBal :
    {sig : List (List Ty)} → (Js : Tup (ContG LeakTrace) sig) →
      BalD (Tup.zip (tupBal Js) Js)
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, js) => fun p hp => by
    cases hp with
    | head => exact fun _ _ _ hbal h => h hbal
    | tail _ hp => exact balD_zip_tupBal js p hp

private theorem wpCt_balanced_of_wf (prof : DoitProfile) {Γ : WpEnvG LeakTrace}
    (hΓ : Γ.CtWf) {rs : List Ty}
    {G : Ctx Val Val} {D : Ctx (ContG LeakTrace) (ContG LeakTrace)}
    {e₁ e₂ : Expr Val (ContG LeakTrace) rs} (hwf : Wf G D e₁ e₂) :
    ∀ {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}, DiagV G → BalD D → ∀ m tr, IsBalanced tr →
      wpGen (ObsSem.ctDefault prof) Γ Q X e₁ m tr →
        wpGen (ObsSem.ctDefault prof) Γ
          (fun r m' tr' => IsRetTrace tr' ∧ Q r m' tr')
          (fun g cs ys m' tr' => IsExitTrace tr' ∧ X g cs ys m' tr') e₂ m tr := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X hG hD m tr hbal hw
    cases hop with | mk code hargs =>
    dsimp only [wpGen, Op.wp, ObsSem.ctDefault] at hw ⊢
    rw [← trel_vals hG hargs]
    exact OpCode.wp_mono code _ (fun vs hvs =>
      ih vs vs (hG.append vs) hD m _ (hbal.append (IsBalanced.leakEvents prof code _)) hvs) hw
  | roAddr _ _ _ | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ _ hw
    exact hw
  | load _ ha _ ih =>
    intro Q X hG hD m tr hbal ⟨v, hv, hk⟩
    dsimp only [wpGen, ObsSem.ctDefault]
    rw [← argRel_val hG ha]
    exact ⟨v, hv, ih v v (hG.cons v) hD m _ (hbal.append rfl) hk⟩
  | store hv ha _ ih =>
    intro Q X hG hD m tr hbal ⟨hok, hk⟩
    dsimp only [wpGen, ObsSem.ctDefault]
    rw [← argRel_val hG hv, ← argRel_val hG ha]
    exact ⟨hok, ih hG hD _ _ (hbal.append rfl) hk⟩
  | @call _ _ f as bs _ args₁ _ _ _ hargs _ ih =>
    intro Q X hG hD m tr hbal ⟨P, E, hsp, hk, hex⟩
    dsimp only [wpGen, ObsSem.ctDefault]
    rw [← trel_vals hG hargs]
    let tr_c := tr ++ [.call f]
    have hsp₀ : Γ.call f as bs (vals args₁) m []
        (fun r m' Δ => P r m' (tr_c ++ Δ))
        (fun g cs ys m' Δ => E g cs ys m' (tr_c ++ Δ)) :=
      (hΓ.shiftInv f as bs (vals args₁) m tr_c [] P E).mp (by simpa [tr_c] using hsp)
    have hspB := hΓ.balanced f as bs (vals args₁) m _ _ hsp₀
    let P' : PostG LeakTrace bs :=
      fun r m' w'' => ∃ Δ, w'' = tr_c ++ Δ ∧ IsRetTrace Δ ∧ P r m' w''
    let E' : XPostG LeakTrace :=
      fun g cs ys m' w'' => ∃ Δ, w'' = tr_c ++ Δ ∧ IsExitTrace Δ ∧ E g cs ys m' w''
    have hP_eq : (fun r m' Δ => P' r m' (tr_c ++ Δ)) =
        (fun r m' Δ => IsRetTrace Δ ∧ P r m' (tr_c ++ Δ)) := by
      funext r m' Δ
      exact propext ⟨fun ⟨_, heq, hr, hp⟩ => ⟨List.append_cancel_left heq ▸ hr, hp⟩,
        fun ⟨hr, hp⟩ => ⟨Δ, rfl, hr, hp⟩⟩
    have hE_eq : (fun g cs ys m' Δ => E' g cs ys m' (tr_c ++ Δ)) =
        (fun g cs ys m' Δ => IsExitTrace Δ ∧ E g cs ys m' (tr_c ++ Δ)) := by
      funext g cs ys m' Δ
      exact propext ⟨fun ⟨_, heq, hr, he⟩ => ⟨List.append_cancel_left heq ▸ hr, he⟩,
        fun ⟨hr, he⟩ => ⟨Δ, rfl, hr, he⟩⟩
    have hsp' : Γ.call f as bs (vals args₁) m tr_c P' E' := by
      simpa [tr_c] using
        (hΓ.shiftInv f as bs (vals args₁) m tr_c [] P' E').mpr (by rwa [hP_eq, hE_eq])
    refine ⟨P', E', hsp', ?_, ?_⟩
    · rintro r m' _ ⟨Δ, rfl, hret, hp⟩
      have hbal' : IsBalanced (tr_c ++ Δ) := by
        simpa [tr_c, List.append_assoc] using hbal.append (IsBalanced.call_ret f hret)
      exact ih r r (hG.append r) hD m' _ hbal' (hk r m' _ hp)
    · rintro g cs ys m' _ ⟨Δ, rfl, hexit, he⟩
      have hex' : IsExitTrace (tr_c ++ Δ) := by
        simpa [tr_c, List.append_assoc] using
          IsExitTrace.append_of_balanced hbal (IsExitTrace.call_exit f hexit)
      exact ⟨hex', hex g cs ys m' _ he⟩
  | @callTable _ _ tbl as bs idx₁ _ args₁ _ _ _ hidx hargs _ ih =>
    intro Q X hG hD m tr hbal ⟨f, hf, P, E, hsp, hk, hex⟩
    dsimp only [wpGen, ObsSem.ctDefault]
    rw [← argRel_val hG hidx, ← trel_vals hG hargs]
    let tr_c := tr ++ [.callTable tbl.name idx₁.val, .call f]
    have hsp₀ : Γ.call f as bs (vals args₁) m []
        (fun r m' Δ => P r m' (tr_c ++ Δ))
        (fun g cs ys m' Δ => E g cs ys m' (tr_c ++ Δ)) :=
      (hΓ.shiftInv f as bs (vals args₁) m tr_c [] P E).mp (by simpa [tr_c] using hsp)
    have hspB := hΓ.balanced f as bs (vals args₁) m _ _ hsp₀
    let P' : PostG LeakTrace bs :=
      fun r m' w'' => ∃ Δ, w'' = tr_c ++ Δ ∧ IsRetTrace Δ ∧ P r m' w''
    let E' : XPostG LeakTrace :=
      fun g cs ys m' w'' => ∃ Δ, w'' = tr_c ++ Δ ∧ IsExitTrace Δ ∧ E g cs ys m' w''
    have hP_eq : (fun r m' Δ => P' r m' (tr_c ++ Δ)) =
        (fun r m' Δ => IsRetTrace Δ ∧ P r m' (tr_c ++ Δ)) := by
      funext r m' Δ
      exact propext ⟨fun ⟨_, heq, hr, hp⟩ => ⟨List.append_cancel_left heq ▸ hr, hp⟩,
        fun ⟨hr, hp⟩ => ⟨Δ, rfl, hr, hp⟩⟩
    have hE_eq : (fun g cs ys m' Δ => E' g cs ys m' (tr_c ++ Δ)) =
        (fun g cs ys m' Δ => IsExitTrace Δ ∧ E g cs ys m' (tr_c ++ Δ)) := by
      funext g cs ys m' Δ
      exact propext ⟨fun ⟨_, heq, hr, he⟩ => ⟨List.append_cancel_left heq ▸ hr, he⟩,
        fun ⟨hr, he⟩ => ⟨Δ, rfl, hr, he⟩⟩
    have hsp' : Γ.call f as bs (vals args₁) m tr_c P' E' := by
      simpa [tr_c] using
        (hΓ.shiftInv f as bs (vals args₁) m tr_c [] P' E').mpr (by rwa [hP_eq, hE_eq])
    refine ⟨f, hf, P', E', hsp', ?_, ?_⟩
    · rintro r m' _ ⟨Δ, rfl, hret, hp⟩
      have hbal' : IsBalanced (tr_c ++ Δ) := by
        simpa [tr_c, List.append_assoc] using
          (hbal.append (rfl : IsBalanced [.callTable tbl.name idx₁.val])).append
            (IsBalanced.call_ret f hret)
      exact ih r r (hG.append r) hD m' _ hbal' (hk r m' _ hp)
    · rintro g cs ys m' _ ⟨Δ, rfl, hexit, he⟩
      have hex' : IsExitTrace (tr_c ++ Δ) := by
        simpa [tr_c, List.append_assoc] using
          IsExitTrace.append_of_balanced
            (hbal.append (rfl : IsBalanced [.callTable tbl.name idx₁.val]))
            (IsExitTrace.call_exit f hexit)
      exact ⟨hex', hex g cs ys m' _ he⟩
  | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ _ hw
    exact hw
  | stackalloc size align _ _ ihb ihk =>
    intro Q X hG hD m tr hbal ⟨hok, h₁⟩
    dsimp only [wpGen, ObsSem.ctDefault]
    refine ⟨hok, fun p bs hal hlen m_all hm done₂ hdone₂ => ?_⟩
    let done₁ : ContG LeakTrace _ := fun res m_out tr' => IsBalanced tr' → done₂ res m_out tr'
    have hD_sa : BalD [⟨_, done₁, done₂⟩] := fun q hq => by
      cases hq with
      | head => exact fun _ _ _ hb h => h hb
      | tail _ h => nomatch h
    have hb := ihb p p done₁ done₂ (hG.cons (t := i64) p) hD_sa m_all tr hbal
      (h₁ p bs hal hlen m_all hm done₁ fun res m_out tr' ⟨m', hm', hwk⟩ hbal' =>
        hdone₂ res m_out tr' ⟨m', hm', ihk res res (hG.append res) hD m' tr' hbal' hwk⟩)
    exact wpGen_mono (ObsSem.ctDefault_mono prof) Γ
      (fun r _ tr' ⟨hret, m', hm', hq⟩ => ⟨m', hm', hret, hq⟩)
      (fun g cs xs _ tr' ⟨hex, hsep⟩ =>
        Std.ExtHashMap.sep_mono (fun _ hx => ⟨hex, hx⟩) (fun _ hr => hr) hsep)
      _ m_all tr hb
  | jnz hc _ _ iht ihe =>
    intro Q X hG hD m tr hbal hw
    dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
    rw [← argRel_val hG hc]
    exact ⟨fun h1 => iht hG hD m _ (hbal.append rfl) (hw.1 h1),
      fun h0 => ihe hG hD m _ (hbal.append rfl) (hw.2 h0)⟩
  | jump hj hargs =>
    intro Q X hG hD m tr hbal hw
    dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
    rw [← trel_vals hG hargs]
    exact hD _ hj _ m tr hbal hw
  | ret hvs =>
    intro Q X hG _ m tr hbal hw
    dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
    rw [← trel_vals hG hvs]
    exact ⟨⟨tr, rfl, hbal⟩, hw⟩
  | exit f hargs =>
    intro Q X hG _ m tr hbal hw
    dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
    rw [← trel_vals hG hargs]
    exact ⟨(hbal.append (rfl : IsBalanced [.exitFn f])).toExitTrace, hw⟩
  | hlt =>
    intro _ _ _ _ _ _ _ hw
    exact hw
  | group _ _ ihb ihk =>
    intro Q X hG hD m tr hbal hw Js₂ hcl₂
    dsimp only [wpGen] at hw
    have hD' : BalD (Tup.zip (tupBal Js₂) Js₂ ++ _) :=
      (balD_zip_tupBal Js₂).append hD
    refine ihk (tupBal Js₂) Js₂ hG hD' m tr hbal (hw (tupBal Js₂) ?_)
    rw [closedG_iff]
    rw [closedG_iff] at hcl₂
    intro ts i xs m' tr' hw₁
    rw [tupBal_get]
    intro hbal'
    exact hcl₂ ts i xs m' tr'
      (ihb (tupBal Js₂) Js₂ i xs xs (hG.append xs) hD' m' tr' hbal' hw₁)

/-- Every well-formed `Func` evaluated under `Func.wpCt` in a `CtWf` environment produces
Dyck-balanced return and exit traces (`SpecG.Balanced`). -/
theorem Func.wpCt_balanced (prof : DoitProfile) {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf)
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (f.wpCt prof Γ).Balanced :=
  fun args m _ _ => wpCt_balanced_of_wf prof hΓ
    (hf Val Val (ContG LeakTrace) (ContG LeakTrace) args args) (diag_zip args) BalD.nil m []
    IsBalanced.nil

end LeanQbe.T
end
