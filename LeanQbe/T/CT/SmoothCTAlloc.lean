/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.CT.Refines
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Stack-Allocation-Aware SmoothCT Contract (`CT/SmoothCTAlloc`)

Resolves the `Expr.stackalloc` + `Func.IsSmoothCT` universal base-pointer hazard (`BSSL-M4a` /
`BF-3` unblocker) by activating `WPGen.lean`'s existing `ObsSem.onStackAlloc` hook via a product
world `AllocWorld := LeakTrace × List (BitVec 64)`:
* `ObsSem.stackAllocBases`: records every `.stackalloc size align` base pointer `p : BitVec 64`
  in chronological execution order (`onStackAlloc _ _ p bs k := k (bs ++ [p])`).
* `ObsSem.ctAlloc prof`: `ObsSem.prod (ObsSem.ctDefault prof) ObsSem.stackAllocBases`, preserving
  100% compatibility with existing `CT.LeakEvent`, `ObsSem.ctDefault`, and `Claims/*`.
* `Func.IsSmoothCTAlloc`: single-copy contract proving functional correctness `funcPost pub sec`,
  fixed public allocation count `allocCount pub`, and deterministic public leakage
  `tr' = tr₀ ++ pubLeak pub Δbs` parameterized purely by `(pub, Δbs)` (the sequence of allocated
  stack bases `Δbs` emitted by `onStackAlloc`).
* Core properties (`<= std3`):
  - `Func.wpCtAlloc_ignore_world_iff` and `Func.IsSmoothCTAlloc.to_wp` (projection to `Func.wp`).
  - `Func.wpCtAlloc_shift_world` (prefix shift invariance in `(tr₀, bs₀)`).
  - `Func.IsSmoothCTAlloc.refine_env`, `Func.IsSmoothCTAlloc.renorm`.
  - `Func.smoothCTAlloc_noninterference` (two-run noninterference: identical stack bases imply
    identical `LeakTrace` across arbitrary secrets).
  - `Func.wpCtAlloc_erase_bases` and `Func.IsSmoothCTAlloc.to_wpCt_exists_bases`.
  - Compositional WP combinators (`wpCtAlloc_stackalloc`, `wpCtAlloc_loop1`, `wpCtAlloc_join`,
    `wpCtAlloc_call_of_spec`, `wpCtAlloc_call_alloc`) for functions with local stack scratch +
    RAII constant-time zeroization.
  - Negative anti-leakage proof (`secret_stack_index_not_isSmoothCTAlloc`): secret-indexed stack
    accesses (`load (p + sec)`) provably fail `Func.IsSmoothCTAlloc` for any
    `(allocCount, pubLeak)`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.CT

/-- World state pairing the standard CT `LeakTrace` with the chronological sequence of
`Expr.stackalloc` base pointers recorded by `ObsSem.onStackAlloc`. -/
abbrev AllocWorld : Type := LeakTrace × List (BitVec 64)

/-- Reference leaky function that allocates a 64-byte stack buffer `p` and loads at secret
byte offset `p + sec` (must be rejected by `Func.IsSmoothCTAlloc`). -/
def leakyStackIdxFn : Func [i64] [i64] :=
  fun _ _ (sec, ()) =>
    .stackalloc 64 8 (ts := [i64])
      (fun p done =>
        .let_ (op2 (.add i64) (.var p) (.var sec)) fun (addr, ()) =>
        .load i64 (.var addr) fun v =>
        .jump done (.var v, ()))
      (fun (r, ()) => .ret (.var r, ()))

end LeanQbe.T.CT

namespace LeanQbe.T

open LeanQbe.T.CT

/-- Observation semantics recording the chronological list of `Expr.stackalloc` base pointers
via `WPGen.lean`'s `ObsSem.onStackAlloc` hook. -/
def ObsSem.stackAllocBases : ObsSem (List (BitVec 64)) where
  onLet _ _ bs k := k bs
  onLoad _ _ bs k := k bs
  onStore _ _ bs k := k bs
  onJnz _ bs k := k bs
  onJump bs k := k bs
  onStackAlloc _ _ p bs k := k (bs ++ [p])

/-- Stack-allocation-aware CT observation semantics combining `ObsSem.ctDefault prof` with
`ObsSem.stackAllocBases` via `ObsSem.prod`. -/
def ObsSem.ctAlloc (prof : DoitProfile := .portable) : ObsSem AllocWorld :=
  ObsSem.prod (ObsSem.ctDefault prof) ObsSem.stackAllocBases

/-- Stack-allocation-aware CT weakest precondition of a closed PHOAS `Func`. -/
abbrev Func.wpCtAlloc (prof : DoitProfile := .portable) {as rs : List Ty}
    (Γ : WpEnvG AllocWorld) (f : Func as rs) : SpecG AllocWorld as rs :=
  f.wpGen (ObsSem.ctAlloc prof) Γ

/-- Lift a trace-agnostic `WP.Env` into `WpEnvG AllocWorld` with trivial frame `True`. -/
def WpEnvG.ignoreAllocWorld (Γ : Env) : WpEnvG AllocWorld :=
  WpEnvG.liftFrame (fun _ => True) Γ

/-- Lift a `SpecG LeakTrace` (for a zero-stackalloc callee) into `SpecG AllocWorld` preserving
the accumulated base-pointer list `w.2`. -/
def SpecG.liftCtZeroAlloc {as bs : List Ty} (sp : SpecG LeakTrace as bs) :
    SpecG AllocWorld as bs :=
  fun args m w Q X =>
    sp args m w.1
      (fun r m' tr' => Q r m' (tr', w.2))
      (fun g cs ys m' tr' => X g cs ys m' (tr', w.2))

/-- Lift a `WpEnvG LeakTrace` procedure environment into `WpEnvG AllocWorld` (zero allocs). -/
def WpEnvG.liftCtZeroAlloc (Γ : WpEnvG LeakTrace) : WpEnvG AllocWorld where
  call f as bs := (Γ.call f as bs).liftCtZeroAlloc

/-- Prefix shift invariance of a `SpecG AllocWorld` in both `tr₀` and `bs₀`. -/
def SpecG.AllocShiftInv {as bs : List Ty} (sp : SpecG AllocWorld as bs) : Prop :=
  ∀ args m tr₀ bs₀ tr bs Q X,
    sp args m (tr₀ ++ tr, bs₀ ++ bs) Q X ↔
      sp args m (tr, bs)
        (fun r m' w' => Q r m' (tr₀ ++ w'.1, bs₀ ++ w'.2))
        (fun g cs ys m' w' => X g cs ys m' (tr₀ ++ w'.1, bs₀ ++ w'.2))

/-- Pointwise `AllocShiftInv` on a `WpEnvG AllocWorld` environment. -/
def WpEnvG.AllocShiftInv (Γ : WpEnvG AllocWorld) : Prop :=
  ∀ f as bs, (Γ.call f as bs).AllocShiftInv

/-- Unified SmoothCT-with-stackalloc contract (`BSSL-M4a` / `BF-3` unblocker):
for all valid `(pub, sec)` and initial world `(tr₀, bs₀)`, executing `f` terminates normally in
`funcPost pub sec`, executes exactly `allocCount pub` stack allocations yielding base sequence
`Δbs`, and deterministically appends `pubLeak pub Δbs` to `tr₀` (independent of `sec` and of all
internal demonic nondeterminism). -/
def Func.IsSmoothCTAlloc {Pub Sec : Type} {as rs : List Ty} (prof : DoitProfile)
    (Γ : WpEnvG AllocWorld) (f : Func as rs)
    (mkArgs : Pub → Sec → Tup Val as) (mkMem : Pub → Sec → Mem 64)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → Tup Val rs → Mem 64 → Prop)
    (allocCount : Pub → Nat)
    (pubLeak : Pub → List (BitVec 64) → LeakTrace) : Prop :=
  ∀ (pub : Pub) (sec : Sec) (tr₀ : LeakTrace) (bs₀ : List (BitVec 64)), valid pub sec →
    f.wpCtAlloc prof Γ (mkArgs pub sec) (mkMem pub sec) (tr₀, bs₀)
      (fun rets m' w' =>
        funcPost pub sec rets m' ∧
        ∃ Δbs : List (BitVec 64),
          w'.2 = bs₀ ++ Δbs ∧
          Δbs.length = allocCount pub ∧
          w'.1 = tr₀ ++ pubLeak pub Δbs)
      (fun _ _ _ _ _ => False)

end LeanQbe.T
end

public section

namespace LeanQbe.T

open LeanQbe.T.CT

/-! ## 1. Monotonicity, Frame Invariance, and `renorm` Equivalence -/

theorem ObsSem.stackAllocBases_mono : ObsSem.stackAllocBases.Mono where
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

theorem ObsSem.ctAlloc_mono (prof : DoitProfile) : (ObsSem.ctAlloc prof).Mono :=
  ObsSem.prod_mono (ObsSem.ctDefault_mono prof) ObsSem.stackAllocBases_mono

theorem ObsSem.ctAlloc_frameInv_true (prof : DoitProfile) :
    (ObsSem.ctAlloc prof).FrameInv (fun _ => True) where
  mono := ObsSem.ctAlloc_mono prof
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

theorem Func.renorm_wpCtAlloc_iff (prof : DoitProfile) {Γ : WpEnvG AllocWorld} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf) {xs : Tup Val as} {m : Mem 64} {w : AllocWorld}
    {Q : PostG AllocWorld rs} {X : XPostG AllocWorld} :
    (Func.renorm f).wpCtAlloc prof Γ xs m w Q X ↔ f.wpCtAlloc prof Γ xs m w Q X :=
  Func.renorm_wpGen_iff (ObsSem.ctAlloc_mono prof) hf

theorem WpEnvG.empty_allocShiftInv : (WpEnvG.empty (W := AllocWorld)).AllocShiftInv :=
  fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl

theorem WpEnvG.liftCtZeroAlloc_shiftInv {Γ : WpEnvG LeakTrace} (hΓ : Γ.ShiftInv) :
    Γ.liftCtZeroAlloc.AllocShiftInv := by
  intro f as bs args m tr₀ bs₀ tr bs' Q X
  dsimp only [WpEnvG.liftCtZeroAlloc, SpecG.liftCtZeroAlloc]
  exact hΓ f as bs args m tr₀ tr
    (fun r m' tr' => Q r m' (tr', bs₀ ++ bs'))
    (fun g cs ys m' tr' => X g cs ys m' (tr', bs₀ ++ bs'))

/-! ## 2. Trace & Base Erasure to Standard `Func.wp` (`Func.wpCtAlloc_ignore_world_iff`) -/

private def tupIgnoreAlloc : {sig : List (List Ty)} → Tup Cont sig → Tup (ContG AllocWorld) sig
  | [], () => ()
  | _ :: _, (j, js) => (fun xs m _ => j xs m, tupIgnoreAlloc js)

private theorem tupIgnoreAlloc_get : {sig : List (List Ty)} → (Js : Tup Cont sig) →
    {ts : List Ty} → (i : Member ts sig) →
      (tupIgnoreAlloc Js).get i = fun xs m _ => (Js.get i) xs m
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, js), _, .there i => tupIgnoreAlloc_get js i

private def EraseAllocD (D : Ctx Cont (ContG AllocWorld)) : Prop :=
  ∀ p ∈ D, ∀ xs m w, p.2.2 xs m w → p.2.1 xs m

private theorem EraseAllocD.nil : EraseAllocD [] := fun _ h => nomatch h

private theorem EraseAllocD.append {D H : Ctx Cont (ContG AllocWorld)}
    (hH : EraseAllocD H) (hD : EraseAllocD D) : EraseAllocD (H ++ D) := by
  intro p hp
  cases List.mem_append.mp hp with
  | inl h => exact hH p h
  | inr h => exact hD p h

private theorem eraseAllocD_zip_ignore : {sig : List (List Ty)} → (Js : Tup Cont sig) →
    EraseAllocD (Tup.zip Js (tupIgnoreAlloc Js))
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, js) => fun p hp => by
    cases hp with
    | head => exact fun _ _ _ h => h
    | tail _ hp => exact eraseAllocD_zip_ignore js p hp

private theorem wpCtAlloc_erase_world_of_wf (prof : DoitProfile) {Γ : Env} {rs : List Ty}
    {G : Ctx Val Val} {D : Ctx Cont (ContG AllocWorld)}
    {e₁ : Expr Val Cont rs} {e₂ : Expr Val (ContG AllocWorld) rs} (hwf : Wf G D e₁ e₂) :
    ∀ {Q : Post rs} {X : XPost}, DiagV G → EraseAllocD D → ∀ m w,
      wpGen (ObsSem.ctAlloc prof) (WpEnvG.ignoreAllocWorld Γ)
        (fun vs m' _ => Q vs m') (fun g cs ys m' _ => X g cs ys m') e₂ m w →
      wp Γ Q X e₁ m := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X hG hD m w hw
    cases hop with | mk code hargs =>
    dsimp only [wp, wpGen, Op.wp, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
      ObsSem.stackAllocBases] at hw ⊢
    rw [trel_vals hG hargs]
    exact OpCode.wp_mono code _ (fun vs hvs => ih vs vs (hG.append vs) hD m _ hvs) hw
  | roAddr _ _ _ | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ hw
    exact hw.1
  | load _ ha _ ih =>
    intro Q X hG hD m w ⟨v, hv, hk⟩
    dsimp only [wp]
    rw [argRel_val hG ha]
    exact ⟨v, hv, ih v v (hG.cons v) hD m _ hk⟩
  | store hv ha _ ih =>
    intro Q X hG hD m w ⟨hok, hk⟩
    dsimp only [wp]
    rw [argRel_val hG hv, argRel_val hG ha]
    exact ⟨hok, ih hG hD _ _ hk⟩
  | call f hargs _ ih =>
    intro Q X hG hD m w hw
    dsimp only [wp, wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases,
      WpEnvG.ignoreAllocWorld, WpEnvG.liftFrame, Spec.liftFrame] at hw ⊢
    rw [trel_vals hG hargs]
    rcases hw with ⟨P, E, ⟨_, P₀, E₀, hcall, hP₀, hE₀⟩, hk, hex⟩
    refine ⟨P₀, E₀, hcall, fun r m' hp => ?_, fun g cs ys m' he => ?_⟩
    · exact ih r r (hG.append r) hD m' ([], []) (hk r m' ([], []) (hP₀ r m' ([], []) trivial hp))
    · exact hex g cs ys m' ([], []) (hE₀ g cs ys m' ([], []) trivial he)
  | callTable tbl hidx hargs _ ih =>
    intro Q X hG hD m w hw
    dsimp only [wp, wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases,
      WpEnvG.ignoreAllocWorld, WpEnvG.liftFrame, Spec.liftFrame] at hw ⊢
    rw [argRel_val hG hidx, trel_vals hG hargs]
    rcases hw with ⟨f, hf, P, E, ⟨_, P₀, E₀, hcall, hP₀, hE₀⟩, hk, hex⟩
    refine ⟨f, hf, P₀, E₀, hcall, fun r m' hp => ?_, fun g cs ys m' he => ?_⟩
    · exact ih r r (hG.append r) hD m' ([], []) (hk r m' ([], []) (hP₀ r m' ([], []) trivial hp))
    · exact hex g cs ys m' ([], []) (hE₀ g cs ys m' ([], []) trivial he)
  | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ hw
    exact hw.1
  | stackalloc size align _ _ ihb ihk =>
    intro Q X hG hD m w ⟨hok, hw⟩
    dsimp only [wp]
    refine ⟨hok, fun p bs hal hlen m_all hm done₁ hdone₁ => ?_⟩
    let done₂ : ContG AllocWorld _ := fun res m_out _ => done₁ res m_out
    have hD_sa : EraseAllocD [⟨_, done₁, done₂⟩] := fun q hq => by
      cases hq with
      | head => exact fun _ _ _ h => h
      | tail _ h => nomatch h
    exact ihb p p done₁ done₂ (hG.cons (t := i64) p) hD_sa m_all (w.1, w.2 ++ [p])
      (hw p bs hal hlen m_all hm done₂ fun res m_out w' ⟨m', hm', hwk⟩ =>
        hdone₁ res m_out ⟨m', hm', ihk res res (hG.append res) hD m' w' hwk⟩)
  | jnz hc _ _ iht ihe =>
    intro Q X hG hD m w hw
    dsimp only [wp, wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
      ObsSem.stackAllocBases] at hw ⊢
    rw [argRel_val hG hc]
    exact ⟨fun h1 => iht hG hD m _ (hw.1 h1), fun h0 => ihe hG hD m _ (hw.2 h0)⟩
  | jump hj hargs =>
    intro Q X hG hD m w hw
    dsimp only [wp, wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
      ObsSem.stackAllocBases] at hw ⊢
    rw [trel_vals hG hargs]
    exact hD _ hj _ m w hw
  | ret hvs =>
    intro Q X hG _ m _ hw
    dsimp only [wp, wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
      ObsSem.stackAllocBases] at hw ⊢
    rwa [trel_vals hG hvs]
  | exit f hargs =>
    intro Q X hG _ m _ hw
    dsimp only [wp, wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
      ObsSem.stackAllocBases] at hw ⊢
    rwa [trel_vals hG hargs]
  | hlt =>
    intro _ _ _ _ _ _ hw
    exact hw.1
  | group _ _ ihb ihk =>
    intro Q X hG hD m w hw Js₁ hcl₁
    dsimp only [wpGen] at hw
    have hD' : EraseAllocD (Tup.zip Js₁ (tupIgnoreAlloc Js₁) ++ _) :=
      (eraseAllocD_zip_ignore Js₁).append hD
    refine ihk Js₁ (tupIgnoreAlloc Js₁) hG hD' m w (hw (tupIgnoreAlloc Js₁) ?_)
    rw [closedG_iff]
    rw [closed_iff] at hcl₁
    intro ts i xs m' w' hw₂
    rw [tupIgnoreAlloc_get]
    exact hcl₁ i xs m' (ihb Js₁ (tupIgnoreAlloc Js₁) i xs xs (hG.append xs) hD' m' w' hw₂)

/-- World-erasing `Func.wpCtAlloc` is logically equivalent to standard `Func.wp`. -/
theorem Func.wpCtAlloc_ignore_world_iff (prof : DoitProfile) {Γ : Env} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf) {xs : Tup Val as} {m : Mem 64} {w₀ : AllocWorld}
    {Q : Post rs} {X : XPost} :
    f.wpCtAlloc prof (WpEnvG.ignoreAllocWorld Γ) xs m w₀
      (fun vs m' _ => Q vs m') (fun g cs ys m' _ => X g cs ys m')
    ↔ f.wp Γ xs m Q X := by
  constructor
  · exact wpCtAlloc_erase_world_of_wf prof
      (hf Val Val Cont (ContG AllocWorld) xs xs) (diag_zip xs) EraseAllocD.nil m w₀
  · intro hwp
    have hlift := Func.wp_lift_frame (ObsSem.ctAlloc_frameInv_true prof) hf (w := w₀)
      trivial hwp
    exact Func.wpGen_conseq (ObsSem.ctAlloc_mono prof)
      (fun _ _ _ _ _ _ _ _ h => h) hf
      (fun _ _ _ h => h.1) (fun _ _ _ _ _ h => h.1) hlift

/-! ## 3. Erasure of Stack-Base Component (`Func.wpCtAlloc` → `Func.wpCt`) -/

private def tupEraseBases :
    {sig : List (List Ty)} → Tup (ContG LeakTrace) sig → Tup (ContG AllocWorld) sig
  | [], () => ()
  | _ :: _, (j, js) => (fun xs m w => j xs m w.1, tupEraseBases js)

private theorem tupEraseBases_get : {sig : List (List Ty)} → (Js : Tup (ContG LeakTrace) sig) →
    {ts : List Ty} → (i : Member ts sig) →
      (tupEraseBases Js).get i = fun xs m w => (Js.get i) xs m w.1
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, js), _, .there i => tupEraseBases_get js i

private def EraseBasesD (D : Ctx (ContG LeakTrace) (ContG AllocWorld)) : Prop :=
  ∀ p ∈ D, ∀ xs m tr bs, p.2.2 xs m (tr, bs) → p.2.1 xs m tr

private theorem EraseBasesD.nil : EraseBasesD [] := fun _ h => nomatch h

private theorem EraseBasesD.append {D H : Ctx (ContG LeakTrace) (ContG AllocWorld)}
    (hH : EraseBasesD H) (hD : EraseBasesD D) : EraseBasesD (H ++ D) := by
  intro p hp
  cases List.mem_append.mp hp with
  | inl h => exact hH p h
  | inr h => exact hD p h

private theorem eraseBasesD_zip : {sig : List (List Ty)} → (Js : Tup (ContG LeakTrace) sig) →
    EraseBasesD (Tup.zip Js (tupEraseBases Js))
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, js) => fun p hp => by
    cases hp with
    | head => exact fun _ _ _ _ h => h
    | tail _ hp => exact eraseBasesD_zip js p hp

private theorem wpCtAlloc_erase_bases_of_wf (prof : DoitProfile) {Γ : WpEnvG LeakTrace}
    {rs : List Ty} {G : Ctx Val Val} {D : Ctx (ContG LeakTrace) (ContG AllocWorld)}
    {e₁ : Expr Val (ContG LeakTrace) rs} {e₂ : Expr Val (ContG AllocWorld) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}, DiagV G → EraseBasesD D → ∀ m tr bs,
      wpGen (ObsSem.ctAlloc prof) Γ.liftCtZeroAlloc
        (fun vs m' w' => Q vs m' w'.1) (fun g cs ys m' w' => X g cs ys m' w'.1) e₂ m (tr, bs) →
      wpGen (ObsSem.ctDefault prof) Γ Q X e₁ m tr := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X hG hD m tr bs hw
    cases hop with | mk code hargs =>
    dsimp only [wpGen, Op.wp, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
      ObsSem.stackAllocBases] at hw ⊢
    rw [trel_vals hG hargs]
    exact OpCode.wp_mono code _ (fun vs hvs => ih vs vs (hG.append vs) hD m _ bs hvs) hw
  | roAddr _ _ _ | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ _ hw
    exact hw.1
  | load _ ha _ ih =>
    intro Q X hG hD m tr bs ⟨v, hv, hk⟩
    dsimp only [wpGen, ObsSem.ctDefault]
    rw [argRel_val hG ha]
    exact ⟨v, hv, ih v v (hG.cons v) hD m _ bs hk⟩
  | store hv ha _ ih =>
    intro Q X hG hD m tr bs ⟨hok, hk⟩
    dsimp only [wpGen, ObsSem.ctDefault]
    rw [argRel_val hG hv, argRel_val hG ha]
    exact ⟨hok, ih hG hD _ _ bs hk⟩
  | call f hargs _ ih =>
    intro Q X hG hD m tr bs hw
    dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases,
      WpEnvG.liftCtZeroAlloc, SpecG.liftCtZeroAlloc] at hw ⊢
    rw [trel_vals hG hargs]
    rcases hw with ⟨P, E, hcall, hk, hex⟩
    refine ⟨fun r m' tr' => P r m' (tr', bs), fun g cs ys m' tr' => E g cs ys m' (tr', bs),
      hcall, fun r m' tr' hp => ih r r (hG.append r) hD m' tr' bs (hk r m' (tr', bs) hp),
      fun g cs ys m' tr' he => hex g cs ys m' (tr', bs) he⟩
  | callTable tbl hidx hargs _ ih =>
    intro Q X hG hD m tr bs hw
    dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases,
      WpEnvG.liftCtZeroAlloc, SpecG.liftCtZeroAlloc] at hw ⊢
    rw [argRel_val hG hidx, trel_vals hG hargs]
    rcases hw with ⟨f, hf, P, E, hcall, hk, hex⟩
    refine ⟨f, hf, fun r m' tr' => P r m' (tr', bs),
      fun g cs ys m' tr' => E g cs ys m' (tr', bs),
      hcall, fun r m' tr' hp => ih r r (hG.append r) hD m' tr' bs (hk r m' (tr', bs) hp),
      fun g cs ys m' tr' he => hex g cs ys m' (tr', bs) he⟩
  | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ _ hw
    exact hw.1
  | stackalloc size align _ _ ihb ihk =>
    intro Q X hG hD m tr bs ⟨hok, hw⟩
    dsimp only [wpGen, ObsSem.ctDefault]
    refine ⟨hok, fun p seg hal hlen m_all hm done₁ hdone₁ => ?_⟩
    let done₂ : ContG AllocWorld _ := fun res m_out w' => done₁ res m_out w'.1
    have hD_sa : EraseBasesD [⟨_, done₁, done₂⟩] := fun q hq => by
      cases hq with
      | head => exact fun _ _ _ _ h => h
      | tail _ h => nomatch h
    exact ihb p p done₁ done₂ (hG.cons (t := i64) p) hD_sa m_all tr (bs ++ [p])
      (hw p seg hal hlen m_all hm done₂ fun res m_out w' ⟨m', hm', hwk⟩ =>
        hdone₁ res m_out w'.1 ⟨m', hm', ihk res res (hG.append res) hD m' w'.1 w'.2 hwk⟩)
  | jnz hc _ _ iht ihe =>
    intro Q X hG hD m tr bs hw
    dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
      ObsSem.stackAllocBases] at hw ⊢
    rw [argRel_val hG hc]
    exact ⟨fun h1 => iht hG hD m _ bs (hw.1 h1), fun h0 => ihe hG hD m _ bs (hw.2 h0)⟩
  | jump hj hargs =>
    intro Q X hG hD m tr bs hw
    dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
      ObsSem.stackAllocBases] at hw ⊢
    rw [trel_vals hG hargs]
    exact hD _ hj _ m tr bs hw
  | ret hvs =>
    intro Q X hG _ m _ _ hw
    dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
      ObsSem.stackAllocBases] at hw ⊢
    rwa [trel_vals hG hvs]
  | exit f hargs =>
    intro Q X hG _ m _ _ hw
    dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
      ObsSem.stackAllocBases] at hw ⊢
    rwa [trel_vals hG hargs]
  | hlt =>
    intro _ _ _ _ _ _ _ hw
    exact hw.1
  | group _ _ ihb ihk =>
    intro Q X hG hD m tr bs hw Js₁ hcl₁
    dsimp only [wpGen] at hw
    have hD' : EraseBasesD (Tup.zip Js₁ (tupEraseBases Js₁) ++ _) :=
      (eraseBasesD_zip Js₁).append hD
    refine ihk Js₁ (tupEraseBases Js₁) hG hD' m tr bs (hw (tupEraseBases Js₁) ?_)
    rw [closedG_iff]
    rw [closedG_iff] at hcl₁
    intro ts i xs m' w' hw₂
    rw [tupEraseBases_get]
    exact hcl₁ ts i xs m' w'.1
      (ihb Js₁ (tupEraseBases Js₁) i xs xs (hG.append xs) hD' m' w'.1 w'.2 hw₂)

/-- Erase the stack-base list from `Func.wpCtAlloc`, projecting directly to `Func.wpCt`. -/
theorem Func.wpCtAlloc_erase_bases (prof : DoitProfile) {Γ : WpEnvG LeakTrace} {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf) {xs : Tup Val as} {m : Mem 64} {tr₀ : LeakTrace}
    {bs₀ : List (BitVec 64)} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (h : f.wpCtAlloc prof Γ.liftCtZeroAlloc xs m (tr₀, bs₀)
      (fun vs m' w' => Q vs m' w'.1) (fun g cs ys m' w' => X g cs ys m' w'.1)) :
    f.wpCt prof Γ xs m tr₀ Q X :=
  wpCtAlloc_erase_bases_of_wf prof
    (hf Val Val (ContG LeakTrace) (ContG AllocWorld) xs xs) (diag_zip xs) EraseBasesD.nil
    m tr₀ bs₀ h

/-! ## 4. Prefix Shift Invariance (`Func.wpCtAlloc_shift_world`) -/

private def ShiftAllocD (tr₀ : LeakTrace) (bs₀ : List (BitVec 64))
    (D : Ctx (ContG AllocWorld) (ContG AllocWorld)) : Prop :=
  ∀ p ∈ D, ∀ xs m tr bs, p.2.1 xs m (tr₀ ++ tr, bs₀ ++ bs) ↔ p.2.2 xs m (tr, bs)

private theorem ShiftAllocD.nil (tr₀ : LeakTrace) (bs₀ : List (BitVec 64)) :
    ShiftAllocD tr₀ bs₀ [] := fun _ h => nomatch h

private theorem ShiftAllocD.append {tr₀ : LeakTrace} {bs₀ : List (BitVec 64)}
    {D H : Ctx (ContG AllocWorld) (ContG AllocWorld)}
    (hH : ShiftAllocD tr₀ bs₀ H) (hD : ShiftAllocD tr₀ bs₀ D) :
    ShiftAllocD tr₀ bs₀ (H ++ D) := by
  intro p hp
  cases List.mem_append.mp hp with
  | inl h => exact hH p h
  | inr h => exact hD p h

private def tupUnshiftAlloc (tr₀ : LeakTrace) (bs₀ : List (BitVec 64)) :
    {sig : List (List Ty)} → Tup (ContG AllocWorld) sig → Tup (ContG AllocWorld) sig
  | [], () => ()
  | _ :: _, (j, js) =>
    ((fun xs m w => ∀ tr bs, w = (tr₀ ++ tr, bs₀ ++ bs) → j xs m (tr, bs)),
      tupUnshiftAlloc tr₀ bs₀ js)

private theorem tupUnshiftAlloc_get (tr₀ : LeakTrace) (bs₀ : List (BitVec 64)) :
    {sig : List (List Ty)} → (Js : Tup (ContG AllocWorld) sig) →
    {ts : List Ty} → (i : Member ts sig) →
      (tupUnshiftAlloc tr₀ bs₀ Js).get i =
        fun xs m w => ∀ tr bs, w = (tr₀ ++ tr, bs₀ ++ bs) → (Js.get i) xs m (tr, bs)
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, js), _, .there i => tupUnshiftAlloc_get tr₀ bs₀ js i

private def tupShiftAlloc (tr₀ : LeakTrace) (bs₀ : List (BitVec 64)) :
    {sig : List (List Ty)} → Tup (ContG AllocWorld) sig → Tup (ContG AllocWorld) sig
  | [], () => ()
  | _ :: _, (j, js) => ((fun xs m w => j xs m (tr₀ ++ w.1, bs₀ ++ w.2)), tupShiftAlloc tr₀ bs₀ js)

private theorem tupShiftAlloc_get (tr₀ : LeakTrace) (bs₀ : List (BitVec 64)) :
    {sig : List (List Ty)} → (Js : Tup (ContG AllocWorld) sig) →
    {ts : List Ty} → (i : Member ts sig) →
      (tupShiftAlloc tr₀ bs₀ Js).get i = fun xs m w => (Js.get i) xs m (tr₀ ++ w.1, bs₀ ++ w.2)
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, js), _, .there i => tupShiftAlloc_get tr₀ bs₀ js i

private theorem shiftAllocD_zip_unshift (tr₀ : LeakTrace) (bs₀ : List (BitVec 64)) :
    {sig : List (List Ty)} → (Js : Tup (ContG AllocWorld) sig) →
      ShiftAllocD tr₀ bs₀ (Tup.zip (tupUnshiftAlloc tr₀ bs₀ Js) Js)
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, js) => fun p hp => by
    cases hp with
    | head =>
      intro xs m tr bs
      constructor
      · intro h; exact h tr bs rfl
      · intro h tr' bs' heq
        have ⟨h1, h2⟩ := Prod.mk.inj heq
        cases List.append_cancel_left h1
        cases List.append_cancel_left h2
        exact h
    | tail _ hp => exact shiftAllocD_zip_unshift tr₀ bs₀ js p hp

private theorem shiftAllocD_zip_shift (tr₀ : LeakTrace) (bs₀ : List (BitVec 64)) :
    {sig : List (List Ty)} → (Js : Tup (ContG AllocWorld) sig) →
      ShiftAllocD tr₀ bs₀ (Tup.zip Js (tupShiftAlloc tr₀ bs₀ Js))
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, js) => fun p hp => by
    cases hp with
    | head => exact fun _ _ _ _ => Iff.rfl
    | tail _ hp => exact shiftAllocD_zip_shift tr₀ bs₀ js p hp

private theorem wpCtAlloc_shift_world_of_wf (prof : DoitProfile) {Γ : WpEnvG AllocWorld}
    (hΓ : Γ.AllocShiftInv) {rs : List Ty} (tr₀ : LeakTrace) (bs₀ : List (BitVec 64))
    {G : Ctx Val Val} {D : Ctx (ContG AllocWorld) (ContG AllocWorld)}
    {e₁ e₂ : Expr Val (ContG AllocWorld) rs} (hwf : Wf G D e₁ e₂) :
    ∀ {Q : PostG AllocWorld rs} {X : XPostG AllocWorld}, DiagV G → ShiftAllocD tr₀ bs₀ D →
      ∀ m tr bs,
        wpGen (ObsSem.ctAlloc prof) Γ Q X e₁ m (tr₀ ++ tr, bs₀ ++ bs) ↔
          wpGen (ObsSem.ctAlloc prof) Γ
            (fun r m' w' => Q r m' (tr₀ ++ w'.1, bs₀ ++ w'.2))
            (fun g cs ys m' w' => X g cs ys m' (tr₀ ++ w'.1, bs₀ ++ w'.2)) e₂ m (tr, bs) := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X hG hD m tr bs
    cases hop with | mk code hargs =>
    dsimp only [wpGen, Op.wp, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
      ObsSem.stackAllocBases]
    rw [← trel_vals hG hargs, List.append_assoc]
    exact ⟨OpCode.wp_mono code _ fun vs h => (ih vs vs (hG.append vs) hD m _ bs).mp h,
           OpCode.wp_mono code _ fun vs h => (ih vs vs (hG.append vs) hD m _ bs).mpr h⟩
  | roAddr _ _ _ | fnAddr _ _ _ => intro _ _ _ _ _ _ _; exact Iff.rfl
  | load _ ha _ ih =>
    intro Q X hG hD m tr bs
    dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
    rw [← argRel_val hG ha, List.append_assoc]
    exact exists_congr fun v => and_congr_right fun _ => ih v v (hG.cons v) hD m _ bs
  | store hv ha _ ih =>
    intro Q X hG hD m tr bs
    dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
    rw [← argRel_val hG hv, ← argRel_val hG ha, List.append_assoc]
    exact and_congr_right fun _ => ih hG hD _ _ bs
  | call f hargs _ ih =>
    intro Q X hG hD m tr bs
    dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
    rw [← trel_vals hG hargs, List.append_assoc]
    constructor
    · rintro ⟨P₁, E₁, hsp₁, hk₁, hex₁⟩
      refine ⟨fun r m' w'' => P₁ r m' (tr₀ ++ w''.1, bs₀ ++ w''.2),
        fun g cs ys m' w'' => E₁ g cs ys m' (tr₀ ++ w''.1, bs₀ ++ w''.2),
        (hΓ f _ _ _ m tr₀ bs₀ (tr ++ [.call f]) bs P₁ E₁).mp hsp₁,
        fun r m' w'' hp => (ih r r (hG.append r) hD m' w''.1 w''.2).mp (hk₁ r m' _ hp),
        fun g cs ys m' w'' he => hex₁ g cs ys m' _ he⟩
    · rintro ⟨P₂, E₂, hsp₂, hk₂, hex₂⟩
      let P₁ : PostG AllocWorld _ :=
        fun r m' w'' => ∃ tr'' bs'', w'' = (tr₀ ++ tr'', bs₀ ++ bs'') ∧ P₂ r m' (tr'', bs'')
      let E₁ : XPostG AllocWorld :=
        fun g cs ys m' w'' =>
          ∃ tr'' bs'', w'' = (tr₀ ++ tr'', bs₀ ++ bs'') ∧ E₂ g cs ys m' (tr'', bs'')
      have hP_eq : (fun r m' w'' => P₁ r m' (tr₀ ++ w''.1, bs₀ ++ w''.2)) = P₂ := by
        funext r m' ⟨tr'', bs''⟩
        refine propext ⟨?_, fun hp => ⟨tr'', bs'', rfl, hp⟩⟩
        rintro ⟨t', b', heq, hp⟩
        have ⟨h1, h2⟩ := Prod.mk.inj heq
        cases List.append_cancel_left h1; cases List.append_cancel_left h2; exact hp
      have hE_eq : (fun g cs ys m' w'' => E₁ g cs ys m' (tr₀ ++ w''.1, bs₀ ++ w''.2)) = E₂ := by
        funext g cs ys m' ⟨tr'', bs''⟩
        refine propext ⟨?_, fun he => ⟨tr'', bs'', rfl, he⟩⟩
        rintro ⟨t', b', heq, he⟩
        have ⟨h1, h2⟩ := Prod.mk.inj heq
        cases List.append_cancel_left h1; cases List.append_cancel_left h2; exact he
      refine ⟨P₁, E₁,
        (hΓ f _ _ _ m tr₀ bs₀ (tr ++ [.call f]) bs P₁ E₁).mpr (by rwa [hP_eq, hE_eq]),
        ?_, ?_⟩
      · rintro r m' _ ⟨tr'', bs'', rfl, hp⟩
        exact (ih r r (hG.append r) hD m' tr'' bs'').mpr (hk₂ r m' (tr'', bs'') hp)
      · rintro g cs ys m' _ ⟨tr'', bs'', rfl, he⟩
        exact hex₂ g cs ys m' (tr'', bs'') he
  | @callTable _ _ tbl _ _ idx₁ _ _ _ _ _ hidx hargs _ ih =>
    intro Q X hG hD m tr bs
    dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
    rw [← argRel_val hG hidx, ← trel_vals hG hargs]
    refine exists_congr fun f => and_congr_right fun _ => ?_
    rw [List.append_assoc]
    constructor
    · rintro ⟨P₁, E₁, hsp₁, hk₁, hex₁⟩
      refine ⟨fun r m' w'' => P₁ r m' (tr₀ ++ w''.1, bs₀ ++ w''.2),
        fun g cs ys m' w'' => E₁ g cs ys m' (tr₀ ++ w''.1, bs₀ ++ w''.2),
        (hΓ f _ _ _ m tr₀ bs₀ (tr ++ [.callTable tbl.name idx₁.val, .call f]) bs P₁ E₁).mp hsp₁,
        fun r m' w'' hp => (ih r r (hG.append r) hD m' w''.1 w''.2).mp (hk₁ r m' _ hp),
        fun g cs ys m' w'' he => hex₁ g cs ys m' _ he⟩
    · rintro ⟨P₂, E₂, hsp₂, hk₂, hex₂⟩
      let P₁ : PostG AllocWorld _ :=
        fun r m' w'' => ∃ tr'' bs'', w'' = (tr₀ ++ tr'', bs₀ ++ bs'') ∧ P₂ r m' (tr'', bs'')
      let E₁ : XPostG AllocWorld :=
        fun g cs ys m' w'' =>
          ∃ tr'' bs'', w'' = (tr₀ ++ tr'', bs₀ ++ bs'') ∧ E₂ g cs ys m' (tr'', bs'')
      have hP_eq : (fun r m' w'' => P₁ r m' (tr₀ ++ w''.1, bs₀ ++ w''.2)) = P₂ := by
        funext r m' ⟨tr'', bs''⟩
        refine propext ⟨?_, fun hp => ⟨tr'', bs'', rfl, hp⟩⟩
        rintro ⟨t', b', heq, hp⟩
        have ⟨h1, h2⟩ := Prod.mk.inj heq
        cases List.append_cancel_left h1; cases List.append_cancel_left h2; exact hp
      have hE_eq : (fun g cs ys m' w'' => E₁ g cs ys m' (tr₀ ++ w''.1, bs₀ ++ w''.2)) = E₂ := by
        funext g cs ys m' ⟨tr'', bs''⟩
        refine propext ⟨?_, fun he => ⟨tr'', bs'', rfl, he⟩⟩
        rintro ⟨t', b', heq, he⟩
        have ⟨h1, h2⟩ := Prod.mk.inj heq
        cases List.append_cancel_left h1; cases List.append_cancel_left h2; exact he
      refine ⟨P₁, E₁,
        (hΓ f _ _ _ m tr₀ bs₀ (tr ++ [.callTable tbl.name idx₁.val, .call f]) bs P₁ E₁).mpr
          (by rwa [hP_eq, hE_eq]),
        ?_, ?_⟩
      · rintro r m' _ ⟨tr'', bs'', rfl, hp⟩
        exact (ih r r (hG.append r) hD m' tr'' bs'').mpr (hk₂ r m' (tr'', bs'') hp)
      · rintro g cs ys m' _ ⟨tr'', bs'', rfl, he⟩
        exact hex₂ g cs ys m' (tr'', bs'') he
  | callInd _ _ _ _ => intro _ _ _ _ _ _ _; exact Iff.rfl
  | stackalloc size align _ _ ihb ihk =>
    intro Q X hG hD m tr bs
    dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h₁ p seg hal hlen m_all hm done₂ hdone₂
      let done₁ : ContG AllocWorld _ :=
        fun res m_out w => ∀ tr' bs', w = (tr₀ ++ tr', bs₀ ++ bs') → done₂ res m_out (tr', bs')
      have hD_sa : ShiftAllocD tr₀ bs₀ [⟨_, done₁, done₂⟩] := fun q hq => by
        cases hq with
        | head =>
          intro xs m' tr' bs'
          refine ⟨fun h => h tr' bs' rfl, fun h t' b' heq => ?_⟩
          have ⟨h1, h2⟩ := Prod.mk.inj heq
          cases List.append_cancel_left h1; cases List.append_cancel_left h2; exact h
        | tail _ h => nomatch h
      have hbody :=
        h₁ p seg hal hlen m_all hm done₁ fun res m_out w ⟨m', hm', hwk⟩ tr' bs' heq => by
          subst heq
          exact hdone₂ res m_out (tr', bs')
            ⟨m', hm', (ihk res res (hG.append res) hD m' tr' bs').mp hwk⟩
      rw [List.append_assoc] at hbody
      exact (ihb p p done₁ done₂ (hG.cons (t := i64) p) hD_sa m_all tr (bs ++ [p])).mp hbody
    · intro h₂ p seg hal hlen m_all hm done₁ hdone₁
      let done₂ : ContG AllocWorld _ :=
        fun res m_out w' => done₁ res m_out (tr₀ ++ w'.1, bs₀ ++ w'.2)
      have hD_sa : ShiftAllocD tr₀ bs₀ [⟨_, done₁, done₂⟩] := fun q hq => by
        cases hq with
        | head => exact fun _ _ _ _ => Iff.rfl
        | tail _ h => nomatch h
      rw [List.append_assoc]
      exact (ihb p p done₁ done₂ (hG.cons (t := i64) p) hD_sa m_all tr (bs ++ [p])).mpr
        (h₂ p seg hal hlen m_all hm done₂ fun res m_out ⟨tr', bs'⟩ ⟨m', hm', hwk⟩ =>
          hdone₁ res m_out (tr₀ ++ tr', bs₀ ++ bs')
            ⟨m', hm', (ihk res res (hG.append res) hD m' tr' bs').mpr hwk⟩)
  | jnz hc _ _ iht ihe =>
    intro Q X hG hD m tr bs
    dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
    rw [← argRel_val hG hc, List.append_assoc]
    exact and_congr (imp_congr_right fun _ => iht hG hD m _ bs)
      (imp_congr_right fun _ => ihe hG hD m _ bs)
  | jump hj hargs =>
    intro Q X hG hD m tr bs
    dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
    rw [← trel_vals hG hargs]
    exact hD _ hj _ m tr bs
  | ret hvs =>
    intro Q X hG _ m tr bs
    dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
    rw [← trel_vals hG hvs, List.append_assoc]
  | exit f hargs =>
    intro Q X hG _ m tr bs
    dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
    rw [← trel_vals hG hargs, List.append_assoc]
  | hlt => intro _ _ _ _ _ _ _; exact Iff.rfl
  | group _ _ ihb ihk =>
    intro Q X hG hD m tr bs
    dsimp only [wpGen]
    constructor
    · intro h₁ Js₂ hcl₂
      have hD' : ShiftAllocD tr₀ bs₀ (Tup.zip (tupUnshiftAlloc tr₀ bs₀ Js₂) Js₂ ++ _) :=
        (shiftAllocD_zip_unshift tr₀ bs₀ Js₂).append hD
      refine (ihk (tupUnshiftAlloc tr₀ bs₀ Js₂) Js₂ hG hD' m tr bs).mp
        (h₁ (tupUnshiftAlloc tr₀ bs₀ Js₂) ?_)
      rw [closedG_iff]
      rw [closedG_iff] at hcl₂
      intro ts i xs m' w hw₁
      rw [tupUnshiftAlloc_get]
      rintro tr' bs' rfl
      exact hcl₂ ts i xs m' (tr', bs')
        ((ihb (tupUnshiftAlloc tr₀ bs₀ Js₂) Js₂ i xs xs (hG.append xs) hD' m' tr' bs').mp hw₁)
    · intro h₂ Js₁ hcl₁
      have hD' : ShiftAllocD tr₀ bs₀ (Tup.zip Js₁ (tupShiftAlloc tr₀ bs₀ Js₁) ++ _) :=
        (shiftAllocD_zip_shift tr₀ bs₀ Js₁).append hD
      refine (ihk Js₁ (tupShiftAlloc tr₀ bs₀ Js₁) hG hD' m tr bs).mpr
        (h₂ (tupShiftAlloc tr₀ bs₀ Js₁) ?_)
      rw [closedG_iff]
      rw [closedG_iff] at hcl₁
      intro ts i xs m' ⟨tr', bs'⟩ hw₂
      rw [tupShiftAlloc_get]
      exact hcl₁ ts i xs m' (tr₀ ++ tr', bs₀ ++ bs')
        ((ihb Js₁ (tupShiftAlloc tr₀ bs₀ Js₁) i xs xs (hG.append xs) hD' m' tr' bs').mpr hw₂)

/-- `Func.wpCtAlloc` is shift-invariant in both the initial trace `tr₀` and base list `bs₀`. -/
theorem Func.wpCtAlloc_shift_world (prof : DoitProfile) {Γ : WpEnvG AllocWorld}
    (hΓ : Γ.AllocShiftInv) {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {xs : Tup Val as} {m : Mem 64} {tr₀ tr : LeakTrace} {bs₀ bs : List (BitVec 64)}
    {Q : PostG AllocWorld rs} {X : XPostG AllocWorld} :
    f.wpCtAlloc prof Γ xs m (tr₀ ++ tr, bs₀ ++ bs) Q X ↔
      f.wpCtAlloc prof Γ xs m (tr, bs)
        (fun r m' w' => Q r m' (tr₀ ++ w'.1, bs₀ ++ w'.2))
        (fun g cs ys m' w' => X g cs ys m' (tr₀ ++ w'.1, bs₀ ++ w'.2)) :=
  wpCtAlloc_shift_world_of_wf prof hΓ tr₀ bs₀
    (hf Val Val (ContG AllocWorld) (ContG AllocWorld) xs xs) (diag_zip xs)
    (ShiftAllocD.nil tr₀ bs₀) m tr bs

/-! ## 5. Core `Func.IsSmoothCTAlloc` Projections, Preservation, & Noninterference -/

/-- Project `Func.IsSmoothCTAlloc` over `WpEnvG.ignoreAllocWorld Γ₀` directly to `Func.wp`. -/
theorem Func.IsSmoothCTAlloc.to_wp {Pub Sec : Type} {as rs : List Ty} {prof : DoitProfile}
    {Γ₀ : Env} {f : Func as rs} (hf : f.Wf)
    {mkArgs : Pub → Sec → Tup Val as} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → Tup Val rs → Mem 64 → Prop}
    {allocCount : Pub → Nat} {pubLeak : Pub → List (BitVec 64) → LeakTrace}
    (hct : Func.IsSmoothCTAlloc prof (WpEnvG.ignoreAllocWorld Γ₀) f mkArgs mkMem valid funcPost
      allocCount pubLeak)
    {pub : Pub} {sec : Sec} (hv : valid pub sec) :
    f.wp Γ₀ (mkArgs pub sec) (mkMem pub sec) (funcPost pub sec) (fun _ _ _ _ => False) := by
  rw [← Func.wpCtAlloc_ignore_world_iff prof hf (w₀ := ([], []))]
  exact Func.wpGen_conseq (ObsSem.ctAlloc_mono prof)
    (fun _ _ _ _ _ _ _ _ h => h) hf
    (fun _ _ _ h => h.1) (fun _ _ _ _ _ h => h)
    (hct pub sec [] [] hv)

/-- Environment refinement (`Γ₁.Refines Γ₂`) preserves `Func.IsSmoothCTAlloc`. -/
theorem Func.IsSmoothCTAlloc.refine_env {Pub Sec : Type} {as rs : List Ty} {prof : DoitProfile}
    {Γ₁ Γ₂ : WpEnvG AllocWorld} (hRef : Γ₁.Refines Γ₂) {f : Func as rs} (hf : f.Wf)
    {mkArgs : Pub → Sec → Tup Val as} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → Tup Val rs → Mem 64 → Prop}
    {allocCount : Pub → Nat} {pubLeak : Pub → List (BitVec 64) → LeakTrace}
    (hct : Func.IsSmoothCTAlloc prof Γ₁ f mkArgs mkMem valid funcPost allocCount pubLeak) :
    Func.IsSmoothCTAlloc prof Γ₂ f mkArgs mkMem valid funcPost allocCount pubLeak :=
  fun pub sec tr₀ bs₀ hv =>
    Func.wpGen_env_mono (ObsSem.ctAlloc_mono prof) hRef hf (hct pub sec tr₀ bs₀ hv)

/-- `Func.renorm` preserves `Func.IsSmoothCTAlloc` with identical `(allocCount, pubLeak)`. -/
theorem Func.IsSmoothCTAlloc.renorm {Pub Sec : Type} {as rs : List Ty} {prof : DoitProfile}
    {Γ : WpEnvG AllocWorld} {f : Func as rs} (hf : f.Wf)
    {mkArgs : Pub → Sec → Tup Val as} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → Tup Val rs → Mem 64 → Prop}
    {allocCount : Pub → Nat} {pubLeak : Pub → List (BitVec 64) → LeakTrace}
    (hct : Func.IsSmoothCTAlloc prof Γ f mkArgs mkMem valid funcPost allocCount pubLeak) :
    Func.IsSmoothCTAlloc prof Γ (Func.renorm f) mkArgs mkMem valid funcPost allocCount pubLeak :=
  fun pub sec tr₀ bs₀ hv =>
    (Func.renorm_wpCtAlloc_iff prof hf).mpr (hct pub sec tr₀ bs₀ hv)

/-- Equivalent `List.drop` characterization of `Func.IsSmoothCTAlloc` (`BSSL-STUDY-1` §4.4):
`w'.1 = tr₀ ++ pubLeak pub (w'.2.drop bs₀.length)` and
`(w'.2.drop bs₀.length).length = allocCount pub`. -/
theorem Func.IsSmoothCTAlloc.to_drop_form {Pub Sec : Type} {as rs : List Ty} {prof : DoitProfile}
    {Γ : WpEnvG AllocWorld} {f : Func as rs} (hf : f.Wf)
    {mkArgs : Pub → Sec → Tup Val as} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → Tup Val rs → Mem 64 → Prop}
    {allocCount : Pub → Nat} {pubLeak : Pub → List (BitVec 64) → LeakTrace}
    (hct : Func.IsSmoothCTAlloc prof Γ f mkArgs mkMem valid funcPost allocCount pubLeak)
    {pub : Pub} {sec : Sec} (tr₀ : LeakTrace) (bs₀ : List (BitVec 64)) (hv : valid pub sec) :
    f.wpCtAlloc prof Γ (mkArgs pub sec) (mkMem pub sec) (tr₀, bs₀)
      (fun rets m' w' =>
        funcPost pub sec rets m' ∧
        bs₀.length ≤ w'.2.length ∧
        (w'.2.drop bs₀.length).length = allocCount pub ∧
        w'.1 = tr₀ ++ pubLeak pub (w'.2.drop bs₀.length))
      (fun _ _ _ _ _ => False) := by
  refine Func.wpGen_conseq (ObsSem.ctAlloc_mono prof) (fun _ _ _ _ _ _ _ _ h => h) hf ?_
    (fun _ _ _ _ _ h => h) (hct pub sec tr₀ bs₀ hv)
  rintro rets m' w' ⟨hfp, Δbs, hbases, hlen, htr⟩
  have hdrop : w'.2.drop bs₀.length = Δbs := by rw [hbases, List.drop_left]
  refine ⟨hfp, by rw [hbases, List.length_append]; omega, by rw [hdrop, hlen], by rw [hdrop, htr]⟩

/-- Two-run noninterference + functional correctness corollary of `Func.IsSmoothCTAlloc`:
any two valid secret inputs `sec₁, sec₂` under the same `pub` share the exact same allocation count
`allocCount pub` and deterministic leakage function `L := pubLeak pub`, so any deterministic stack
allocator yielding the same base sequence `Δbs` forces identical `LeakTrace`s `tr₀ ++ L Δbs`. -/
theorem Func.smoothCTAlloc_noninterference {Pub Sec : Type} {as rs : List Ty}
    {prof : DoitProfile} {Γ : WpEnvG AllocWorld} {f : Func as rs}
    {mkArgs : Pub → Sec → Tup Val as} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → Tup Val rs → Mem 64 → Prop}
    {allocCount : Pub → Nat} {pubLeak : Pub → List (BitVec 64) → LeakTrace}
    (hct : Func.IsSmoothCTAlloc prof Γ f mkArgs mkMem valid funcPost allocCount pubLeak)
    {pub : Pub} {sec₁ sec₂ : Sec} (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (tr₀ : LeakTrace := []) (bs₀ : List (BitVec 64) := []) :
    ∃ (k : Nat) (L : List (BitVec 64) → LeakTrace),
      f.wpCtAlloc prof Γ (mkArgs pub sec₁) (mkMem pub sec₁) (tr₀, bs₀)
        (fun rets m' w' => funcPost pub sec₁ rets m' ∧
          ∃ Δbs, w'.2 = bs₀ ++ Δbs ∧ Δbs.length = k ∧ w'.1 = tr₀ ++ L Δbs)
        (fun _ _ _ _ _ => False) ∧
      f.wpCtAlloc prof Γ (mkArgs pub sec₂) (mkMem pub sec₂) (tr₀, bs₀)
        (fun rets m' w' => funcPost pub sec₂ rets m' ∧
          ∃ Δbs, w'.2 = bs₀ ++ Δbs ∧ Δbs.length = k ∧ w'.1 = tr₀ ++ L Δbs)
        (fun _ _ _ _ _ => False) :=
  ⟨allocCount pub, pubLeak pub, hct pub sec₁ tr₀ bs₀ hv₁, hct pub sec₂ tr₀ bs₀ hv₂⟩

/-- Project `Func.IsSmoothCTAlloc` over `Γ.liftCtZeroAlloc` to `Func.wpCt` with existential
base-pointer sequence `Δbs` of fixed length `allocCount pub`. -/
theorem Func.IsSmoothCTAlloc.to_wpCt_exists_bases {Pub Sec : Type} {as rs : List Ty}
    {prof : DoitProfile} {Γ : WpEnvG LeakTrace} {f : Func as rs} (hf : f.Wf)
    {mkArgs : Pub → Sec → Tup Val as} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → Tup Val rs → Mem 64 → Prop}
    {allocCount : Pub → Nat} {pubLeak : Pub → List (BitVec 64) → LeakTrace}
    (hct : Func.IsSmoothCTAlloc prof Γ.liftCtZeroAlloc f mkArgs mkMem valid funcPost
      allocCount pubLeak)
    {pub : Pub} {sec : Sec} (tr₀ : LeakTrace) (hv : valid pub sec) :
    f.wpCt prof Γ (mkArgs pub sec) (mkMem pub sec) tr₀
      (fun rets m' tr' =>
        funcPost pub sec rets m' ∧
        ∃ Δbs : List (BitVec 64), Δbs.length = allocCount pub ∧ tr' = tr₀ ++ pubLeak pub Δbs)
      (fun _ _ _ _ _ => False) := by
  refine Func.wpCtAlloc_erase_bases prof hf (bs₀ := []) ?_
  refine Func.wpGen_conseq (ObsSem.ctAlloc_mono prof) (fun _ _ _ _ _ _ _ _ h => h) hf ?_
    (fun _ _ _ _ _ h => h) (hct pub sec tr₀ [] hv)
  rintro rets m' w' ⟨hfp, Δbs, _, hlen, htr⟩
  exact ⟨hfp, Δbs, hlen, htr⟩

/-! ## 6. Ergonomic `wpCtAlloc` Combinators (`BF-3` Unblocker) -/

/-- Step `wpGen (ObsSem.ctAlloc prof)` through `.stackalloc size align body k`, appending `p` to
the accumulated stack-base list `bs`. -/
theorem wpCtAlloc_stackalloc {prof : DoitProfile} {Γ : WpEnvG AllocWorld} {rs ts : List Ty}
    {Q : PostG AllocWorld rs} {X : XPostG AllocWorld} {size align : Nat}
    {body : Val i64 → ContG AllocWorld ts → Expr Val (ContG AllocWorld) rs}
    {k : Tup Val ts → Expr Val (ContG AllocWorld) rs}
    {m : Mem 64} {tr : LeakTrace} {bs : List (BitVec 64)}
    (hok : StackAllocOk size align)
    (hbody : ∀ (p : BitVec 64) (seg : List UInt8),
      aligned p align →
      seg.length = size →
      ∀ m_all, (Std.ExtHashMap.sep (Eq m) (bytes p seg)) m_all →
        ∀ (done : ContG AllocWorld ts),
          (∀ res m_out w'',
            (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
              wpGen (ObsSem.ctAlloc prof) Γ Q X (k res) m' w'') →
            done res m_out w'') →
          wpGen (ObsSem.ctAlloc prof) Γ
            (fun r m_out w'' =>
              ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m' w'')
            (fun g cs xs m_out w'' =>
              (Std.ExtHashMap.sep (fun m' => X g cs xs m' w'') (region p size)) m_out)
            (body p done) m_all (tr, bs ++ [p])) :
    wpGen (ObsSem.ctAlloc prof) Γ Q X (.stackalloc size align body k) m (tr, bs) :=
  ⟨hok, hbody⟩

/-- One-block loop rule for `wpGen (ObsSem.ctAlloc prof)` by strong induction on `Nat`. -/
theorem wpCtAlloc_loop1 {prof : DoitProfile} {Γ : WpEnvG AllocWorld} {rs ts : List Ty}
    {Q : PostG AllocWorld rs} {X : XPostG AllocWorld} {m : Mem 64} {w : AllocWorld}
    (body : ContG AllocWorld ts → Tup Val ts → Expr Val (ContG AllocWorld) rs)
    (entry : ContG AllocWorld ts → Expr Val (ContG AllocWorld) rs)
    (Inv : Nat → Tup Val ts → Mem 64 → AllocWorld → Prop)
    (hbody : ∀ (J : ContG AllocWorld ts) n xs m w,
      (∀ n' ys m' w', n' < n → Inv n' ys m' w' → J ys m' w') →
      Inv n xs m w → wpGen (ObsSem.ctAlloc prof) Γ Q X (body J xs) m w)
    (hentry : ∀ J : ContG AllocWorld ts,
      (∀ n xs m w, Inv n xs m w → J xs m w) → wpGen (ObsSem.ctAlloc prof) Γ Q X (entry J) m w) :
    wpGen (ObsSem.ctAlloc prof) Γ Q X (loop1 body entry) m w := by
  dsimp only [loop1, wpGen]
  intro ⟨J, ⟨⟩⟩ hc
  have hc : ∀ xs m w, wpGen (ObsSem.ctAlloc prof) Γ Q X (body J xs) m w → J xs m w := hc.1
  apply hentry
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    exact fun xs m w hinv =>
      hc xs m w (hbody J n xs m w (fun n' ys m' w' h => ih n' h ys m' w') hinv)

/-- Forward join rule for `wpGen (ObsSem.ctAlloc prof)`. -/
theorem wpCtAlloc_join {prof : DoitProfile} {Γ : WpEnvG AllocWorld} {rs ts : List Ty}
    {Q : PostG AllocWorld rs} {X : XPostG AllocWorld} {m : Mem 64} {w : AllocWorld}
    (body : Tup Val ts → Expr Val (ContG AllocWorld) rs)
    (entry : ContG AllocWorld ts → Expr Val (ContG AllocWorld) rs)
    (P : Tup Val ts → Mem 64 → AllocWorld → Prop)
    (hbody : ∀ xs m w, P xs m w → wpGen (ObsSem.ctAlloc prof) Γ Q X (body xs) m w)
    (hentry : ∀ J : ContG AllocWorld ts,
      (∀ xs m w, P xs m w → J xs m w) → wpGen (ObsSem.ctAlloc prof) Γ Q X (entry J) m w) :
    wpGen (ObsSem.ctAlloc prof) Γ Q X
      (.group (sig := [ts]) (fun _ => .cons body .nil) (fun Js => entry Js.1)) m w :=
  wpCtAlloc_loop1 (fun _ => body) entry (fun _ => P) (fun _ _ xs m w _ h => hbody xs m w h)
    fun J hJ => hentry J (hJ 0)

/-- Compositional `.call` discharge under `wpGen (ObsSem.ctAlloc prof)`: composes a callee
satisfying its own `IsSmoothCTAlloc`-style contract (`calCount`, `calLeak`) cleanly into caller's
`(tr, bs)` world. -/
theorem wpCtAlloc_call_alloc {prof : DoitProfile} {Γ : WpEnvG AllocWorld}
    {f : Sym} {as bs rs : List Ty} {hint : InlineHint} {Q : PostG AllocWorld rs}
    {X : XPostG AllocWorld} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val (ContG AllocWorld) rs}
    {m : Mem 64} {tr : LeakTrace} {bases : List (BitVec 64)}
    {calPost : Tup Val bs → Mem 64 → Prop} {calCount : Nat}
    {calLeak : List (BitVec 64) → LeakTrace}
    (hcall : Γ.call f as bs (vals args) m (tr ++ [.call f], bases)
      (fun rets m' w' => calPost rets m' ∧
        ∃ Δcal : List (BitVec 64),
          w'.2 = bases ++ Δcal ∧ Δcal.length = calCount ∧
          w'.1 = (tr ++ [.call f]) ++ calLeak Δcal)
      (fun _ _ _ _ _ => False))
    (hk : ∀ rets m' (Δcal : List (BitVec 64)),
      calPost rets m' → Δcal.length = calCount →
      wpGen (ObsSem.ctAlloc prof) Γ Q X (k rets) m'
        (tr ++ ([.call f] ++ calLeak Δcal), bases ++ Δcal)) :
    wpGen (ObsSem.ctAlloc prof) Γ Q X (.call f (hint := hint) args k) m (tr, bases) := by
  dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
  refine ⟨_, _, hcall, ?_, fun _ _ _ _ _ h => False.elim h⟩
  rintro rets m' ⟨tr', bs'⟩ ⟨hp, Δcal, hbe, hlen, hte⟩
  dsimp only at hbe hte
  subst hbe; subst hte
  rw [List.append_assoc]
  exact hk rets m' Δcal hp hlen

/-! ## 7. Negative Anti-Leakage Soundness (`secret_stack_index_not_isSmoothCTAlloc`) -/

namespace CT

/-- **Anti-Leakage Soundness for `Func.IsSmoothCTAlloc`:**
Allocating a stack buffer `p` and loading from a secret-dependent offset `p + sec`
(`leakyStackIdxFn`) CANNOT satisfy `Func.IsSmoothCTAlloc` for *any* `allocCount` and `pubLeak`,
because for fixed `p := 0x1000#64`, distinct secrets `sec₁ = 0#64` and `sec₂ = 8#64` emit
distinct load addresses `0x1000#64 ≠ 0x1008#64` that cannot both equal `pubLeak () [0x1000#64]`. -/
theorem secret_stack_index_not_isSmoothCTAlloc (prof : DoitProfile) (Γ : WpEnvG AllocWorld)
    (allocCount : Unit → Nat) (pubLeak : Unit → List (BitVec 64) → LeakTrace)
    {funcPost : Unit → BitVec 64 → Tup Val [i64] → Mem 64 → Prop} :
    ¬ Func.IsSmoothCTAlloc (Pub := Unit) (Sec := BitVec 64) prof Γ leakyStackIdxFn
        (fun _ sec => (sec, ())) (fun _ _ => ∅)
        (fun _ sec => sec = 0#64 ∨ sec = 8#64)
        funcPost allocCount pubLeak := by
  intro hct
  let p : BitVec 64 := 0x1000#64
  let seg : List UInt8 := List.replicate 64 0
  have hal : aligned p 8 := by dsimp [aligned]; decide
  have hlen : seg.length = 64 := List.length_replicate
  have hsep : (Std.ExtHashMap.sep (Eq (∅ : Mem 64)) (bytes p seg)) (seg.At p) := by
    rw [show Eq (∅ : Mem 64) = Std.ExtHashMap.emp from
      funext fun _ => propext (eq_comm.trans emp_iff.symm), Std.ExtHashMap.emp_sep]
    rfl
  have hrun0 := hct () 0#64 [] [] (Or.inl rfl)
  have hrun8 := hct () 8#64 [] [] (Or.inr rfl)
  dsimp only [Func.wpCtAlloc, Func.wpGen, leakyStackIdxFn, wpGen, ObsSem.ctAlloc, ObsSem.prod,
    ObsSem.ctDefault, ObsSem.stackAllocBases] at hrun0 hrun8
  have hb0 := hrun0.2 p seg hal hlen (seg.At p) hsep _ (fun _ _ _ h => h)
  have hb8 := hrun8.2 p seg hal hlen (seg.At p) hsep _ (fun _ _ _ h => h)
  dsimp only [wpGen, op2, Op.wp, OpCode.wp, vals, Arg.val, i64, lift2,
    ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases,
    OpCode.leakEvents, List.nil_append] at hb0 hb8
  rcases hb0 with ⟨v0, _, _, _, _, Δ0, hb0Eq, _, ht0Eq⟩
  rcases hb8 with ⟨v8, _, _, _, _, Δ8, hb8Eq, _, ht8Eq⟩
  have hΔ0 : Δ0 = [p] := hb0Eq.symm
  have hΔ8 : Δ8 = [p] := hb8Eq.symm
  subst hΔ0; subst hΔ8
  have heq : ([LeakEvent.load i64 (p + 0#64), .retFn] : LeakTrace) =
      [LeakEvent.load i64 (p + 8#64), .retFn] := ht0Eq.trans ht8Eq.symm
  have haddr : p + 0#64 = p + 8#64 := by
    injection heq with hhd _
    injection hhd
  exact absurd haddr (by decide)

end CT

end LeanQbe.T
end
