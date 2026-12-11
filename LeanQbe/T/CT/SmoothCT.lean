module

public import LeanQbe.T.CT.Refines
import LeanQbe.T.WPGenLemmas

/-!
# Unified SmoothCT Contract, Nondeterminism Paradox Immunity, and `secret_cannot_leak`

Implements the unified single-copy constant-time + functional correctness framework of
Conoly, Erbsen, Chlipala (PLDI 2025, arXiv:2504.15550) over `Func.wpCt`:
* `Func.IsSmoothCT`: single-copy contract proving functional postcondition `funcPost pub sec` and
  deterministic public leakage trace `pubLeak pub` simultaneously.
* `PassLeakRefines.preserves_isSmoothCT`, `Func.smoothCT_noninterference`, and
  `PassLeakRefines.smoothCT_noninterference`.
* Nondeterminism refinement-paradox immunity:
  - Universal demonic unspecified-value oracle (`unspecCallSpec`) vs secret-dependent deterministic
    refinement (`detChoiceCallSpec`): `unspec_secret_refinement_preserves_isSmoothCT`, paired with
    `unspec_declassify_not_isSmoothCT`.
  - IEEE-754 NaN payload nondeterminism (`floatResultWp`): `floatResultWp_nan_secret_refine` and
    `float_nan_declassify_not_isSmoothCT` across all four IEEE interchange formats (`.h/.s/.d/.q`).
* `secret_cannot_leak` (`secret_cannot_leak_eq` & `secret_select_to_branch_not_passLeakRefines`):
  impossibility of any `PassLeakRefines` compiler pass leaking un-declassified secrets.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

open LeanQbe.T.CT

/-- Unified SmoothCT contract (arXiv:2504.15550): for all valid `(pub, sec)`, executing `f` from
initial trace `tr₀` terminates normally in `funcPost pub sec` and deterministically appends
`pubLeak pub` (independent of `sec` and of all internal demonic nondeterminism). -/
def Func.IsSmoothCT {Pub Sec : Type} {as rs : List Ty} (prof : DoitProfile)
    (Γ : WpEnvG LeakTrace) (f : Func as rs)
    (mkArgs : Pub → Sec → Tup Val as) (mkMem : Pub → Sec → Mem 64)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → Tup Val rs → Mem 64 → Prop)
    (pubLeak : Pub → LeakTrace) : Prop :=
  ∀ (pub : Pub) (sec : Sec) (tr₀ : LeakTrace), valid pub sec →
    f.wpCt prof Γ (mkArgs pub sec) (mkMem pub sec) tr₀
      (fun rets m' tr' => funcPost pub sec rets m' ∧ tr' = tr₀ ++ pubLeak pub)
      (fun _ _ _ _ _ => False)

end LeanQbe.T

namespace LeanQbe.T.CT

/-- Override a single typed procedure entry `(sym, as, bs)` in `base : WpEnvG LeakTrace`. -/
def WpEnvG.withSpec (sym : Sym) (as bs : List Ty) (sp : SpecG LeakTrace as bs)
    (base : WpEnvG LeakTrace := WpEnvG.empty) : WpEnvG LeakTrace where
  call f as' bs' args m tr Q X :=
    if h : f = sym ∧ as' = as ∧ bs' = bs then
      by
        rcases h with ⟨_, rfl, rfl⟩
        exact sp args m tr Q X
    else
      base.call f as' bs' args m tr Q X

/-- Universally quantified demonic unspecified-value call contract: returns any `v : Val t`
satisfying `admissible v` while emitting only the balanced return frame `[.retFn]`. -/
def unspecCallSpec (as : List Ty) (t : Ty) (admissible : Val t → Prop) :
    SpecG LeakTrace as [t] :=
  fun _ m tr Q _ => ∀ v : Val t, admissible v → Q (v, ()) m (tr ++ [.retFn])

/-- Deterministic (potentially secret-dependent) choice refining `unspecCallSpec`. -/
def detChoiceCallSpec (as : List Ty) (t : Ty)
    (choose : Tup Val as → Mem 64 → Val t) : SpecG LeakTrace as [t] :=
  fun args m tr Q _ => Q (choose args m, ()) m (tr ++ [.retFn])

/-- Positive-sign quiet NaN bit-pattern (`0111...1111`) for format `fmt`. -/
def Fmt.qNaNPos (fmt : Fmt) : BitVec fmt.width :=
  (BitVec.allOnes fmt.width) >>> 1

/-- Negative-sign quiet NaN bit-pattern (`1111...1111`) for format `fmt`. -/
def Fmt.qNaNNeg (fmt : Fmt) : BitVec fmt.width :=
  BitVec.allOnes fmt.width

/-- Reference CT function selecting between `a` and `b` on `sec == 0` with no `declassify`. -/
def ctSelectEq0 : Func [i64, i64, i64] [i64] :=
  fun _ _ (sec, a, b, ()) =>
    .let_ (op2 (.eq i64) (.var sec) (.imm 0#64)) fun (isZero, ()) =>
    .let_ (op3 (.select i64) (.var isZero) (.var a) (.var b)) fun (res, ()) =>
    .ret (.var res, ())

/-- Leaky branch-converted counterpart of `ctSelectEq0` branching directly on `sec == 0`. -/
def branchSelectEq0 : Func [i64, i64, i64] [i64] :=
  fun _ _ (sec, a, b, ()) =>
    .let_ (op2 (.eq i64) (.var sec) (.imm 0#64)) fun (isZero, ()) =>
    .jnz (.var isZero) (.ret (.var a, ())) (.ret (.var b, ()))

/-- Program calling an unspecified-value oracle `sym` and immediately `declassify`ing its output. -/
def unspecDeclassifyFn (sym : Sym) (t : Ty) : Func [] [t] :=
  fun _ _ () =>
    .call sym (as := []) (bs := [t]) () fun (v, ()) =>
    .let_ (op1 (.declassify t) (.var v)) fun (pubV, ()) =>
    .ret (.var pubV, ())

/-- Program computing `fadd (.float fmt)` and immediately `declassify`ing the floating-point result
(including its unspecified NaN payload when the sum is NaN). -/
def floatDeclassifyAddFn (fmt : Fmt) : Func [.float fmt, .float fmt] [.float fmt] :=
  fun _ _ (x, y, ()) =>
    .let_ (op2 (.fadd (.float fmt)) (.var x) (.var y)) fun (z, ()) =>
    .let_ (op1 (.declassify (.float fmt)) (.var z)) fun (pubZ, ()) =>
    .ret (.var pubZ, ())

end LeanQbe.T.CT
end

public section

namespace LeanQbe.T

open LeanQbe.T.CT

/-! ## Core `IsSmoothCT` projection, environment refinement, and noninterference -/

/-- Project `Func.IsSmoothCT` over `WpEnvG.ignoreTrace Γ₀` directly to standard `Func.wp`. -/
theorem Func.IsSmoothCT.to_wp {Pub Sec : Type} {as rs : List Ty} {prof : DoitProfile}
    {Γ₀ : Env} {f : Func as rs} (hf : f.Wf)
    {mkArgs : Pub → Sec → Tup Val as} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → Tup Val rs → Mem 64 → Prop}
    {pubLeak : Pub → LeakTrace}
    (hct : Func.IsSmoothCT prof (WpEnvG.ignoreTrace Γ₀) f mkArgs mkMem valid funcPost pubLeak)
    {pub : Pub} {sec : Sec} (hv : valid pub sec) :
    f.wp Γ₀ (mkArgs pub sec) (mkMem pub sec) (funcPost pub sec) (fun _ _ _ _ => False) := by
  rw [← Func.wpCt_ignore_trace_iff prof hf (tr₀ := [])]
  exact Func.wpGen_conseq (ObsSem.ctDefault_mono prof)
    (fun _ _ _ _ _ _ _ _ h => h) hf
    (fun _ _ _ h => h.1) (fun _ _ _ _ _ h => h)
    (hct pub sec [] hv)

/-- Environment refinement (`Γ₁.Refines Γ₂`) preserves `Func.IsSmoothCT` with same `pubLeak`. -/
theorem Func.IsSmoothCT.refine_env {Pub Sec : Type} {as rs : List Ty} {prof : DoitProfile}
    {Γ₁ Γ₂ : WpEnvG LeakTrace} (hRef : Γ₁.Refines Γ₂) {f : Func as rs} (hf : f.Wf)
    {mkArgs : Pub → Sec → Tup Val as} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → Tup Val rs → Mem 64 → Prop}
    {pubLeak : Pub → LeakTrace}
    (hct : Func.IsSmoothCT prof Γ₁ f mkArgs mkMem valid funcPost pubLeak) :
    Func.IsSmoothCT prof Γ₂ f mkArgs mkMem valid funcPost pubLeak :=
  fun pub sec tr₀ hv =>
    Func.wpGen_env_mono (ObsSem.ctDefault_mono prof) hRef hf (hct pub sec tr₀ hv)

/-- Two-run noninterference + functional correctness corollary of `Func.IsSmoothCT`:
any two valid secret inputs `sec₁, sec₂` under the same `pub` share the exact same leakage delta
`L = pubLeak pub` while each satisfying its functional postcondition. -/
theorem Func.smoothCT_noninterference {Pub Sec : Type} {as rs : List Ty}
    {prof : DoitProfile} {Γ : WpEnvG LeakTrace} {f : Func as rs}
    {mkArgs : Pub → Sec → Tup Val as} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → Tup Val rs → Mem 64 → Prop}
    {pubLeak : Pub → LeakTrace}
    (hct : Func.IsSmoothCT prof Γ f mkArgs mkMem valid funcPost pubLeak)
    {pub : Pub} {sec₁ sec₂ : Sec} (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (tr₀ : LeakTrace := []) :
    ∃ L : LeakTrace,
      f.wpCt prof Γ (mkArgs pub sec₁) (mkMem pub sec₁) tr₀
        (fun rets m' tr' => funcPost pub sec₁ rets m' ∧ tr' = tr₀ ++ L)
        (fun _ _ _ _ _ => False) ∧
      f.wpCt prof Γ (mkArgs pub sec₂) (mkMem pub sec₂) tr₀
        (fun rets m' tr' => funcPost pub sec₂ rets m' ∧ tr' = tr₀ ++ L)
        (fun _ _ _ _ _ => False) :=
  ⟨pubLeak pub, hct pub sec₁ tr₀ hv₁, hct pub sec₂ tr₀ hv₂⟩

end LeanQbe.T

namespace LeanQbe.T.CT

/-! ## `PassLeakRefines` preservation of `Func.IsSmoothCT` -/

/-- Any compiler pass satisfying `PassLeakRefines` preserves `Func.IsSmoothCT` automatically,
transforming the public leakage function `pubLeak` into `σ ∘ pubLeak` (independent of secrets). -/
theorem PassLeakRefines.preserves_isSmoothCT {prof : DoitProfile}
    {P : ∀ {as rs}, Func as rs → Func as rs} (hP : PassLeakRefines prof P)
    {Pub Sec : Type} {as rs : List Ty} {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf)
    {f : Func as rs} (hf : f.Wf) (σCal : Sym → LeakTrace → LeakTrace)
    {mkArgs : Pub → Sec → Tup Val as} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → Tup Val rs → Mem 64 → Prop}
    {pubLeak : Pub → LeakTrace}
    (hct : Func.IsSmoothCT prof Γ f mkArgs mkMem valid funcPost pubLeak) :
    ∃ σ : LeakTrace → LeakTrace,
      Func.IsSmoothCT prof (Γ.mapLeak σCal) (P f) mkArgs mkMem valid funcPost
        (σ ∘ pubLeak) := by
  obtain ⟨σ, hRef⟩ := hP f hf σCal
  refine ⟨σ, fun pub sec tr₀ hv => hRef Γ hΓ _ _ tr₀ _ _ ?_⟩
  exact Func.wpGen_conseq (ObsSem.ctDefault_mono prof)
    (fun _ _ _ _ _ _ _ _ h => h) hf
    (fun _ _ Δ ⟨hfp, htr⟩ => ⟨hfp, by simpa [Function.comp_apply] using congrArg (tr₀ ++ σ ·) htr⟩)
    (fun _ _ _ _ _ h => h)
    (hct pub sec [] hv)

/-- Compiled two-run noninterference: after any `PassLeakRefines` pass `P`, `P f` emits an
identical trace across all valid secret pairs `sec₁, sec₂` under the same `pub`. -/
theorem PassLeakRefines.smoothCT_noninterference {prof : DoitProfile}
    {P : ∀ {as rs}, Func as rs → Func as rs} (hP : PassLeakRefines prof P)
    {Pub Sec : Type} {as rs : List Ty} {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf)
    {f : Func as rs} (hf : f.Wf) (σCal : Sym → LeakTrace → LeakTrace)
    {mkArgs : Pub → Sec → Tup Val as} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → Tup Val rs → Mem 64 → Prop}
    {pubLeak : Pub → LeakTrace}
    (hct : Func.IsSmoothCT prof Γ f mkArgs mkMem valid funcPost pubLeak)
    {pub : Pub} {sec₁ sec₂ : Sec} (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (tr₀ : LeakTrace := []) :
    ∃ L : LeakTrace,
      (P f).wpCt prof (Γ.mapLeak σCal) (mkArgs pub sec₁) (mkMem pub sec₁) tr₀
        (fun rets m' tr' => funcPost pub sec₁ rets m' ∧ tr' = tr₀ ++ L)
        (fun _ _ _ _ _ => False) ∧
      (P f).wpCt prof (Γ.mapLeak σCal) (mkArgs pub sec₂) (mkMem pub sec₂) tr₀
        (fun rets m' tr' => funcPost pub sec₂ rets m' ∧ tr' = tr₀ ++ L)
        (fun _ _ _ _ _ => False) := by
  obtain ⟨_, hct'⟩ := hP.preserves_isSmoothCT hΓ hf σCal hct
  exact Func.smoothCT_noninterference hct' hv₁ hv₂ tr₀

/-! ## Nondeterminism Refinement-Paradox Immunity (Unspecified Oracles & IEEE-754 NaNs) -/

theorem unspecCallSpec_mono (as : List Ty) (t : Ty) (admissible : Val t → Prop) :
    (unspecCallSpec as t admissible).Mono :=
  fun _ _ _ _ _ _ _ hQ _ h v hv => hQ _ _ _ (h v hv)

theorem unspecCallSpec_shiftInv (as : List Ty) (t : Ty) (admissible : Val t → Prop) :
    (unspecCallSpec as t admissible).ShiftInv := by
  intro args m tr₀ tr Q X
  simp only [unspecCallSpec, List.append_assoc]

theorem unspecCallSpec_balanced (as : List Ty) (t : Ty) (admissible : Val t → Prop) :
    (unspecCallSpec as t admissible).Balanced := by
  intro args m Q X h v hv
  exact ⟨⟨[], rfl, IsBalanced.nil⟩, h v hv⟩

theorem detChoiceCallSpec_mono (as : List Ty) (t : Ty)
    (choose : Tup Val as → Mem 64 → Val t) :
    (detChoiceCallSpec as t choose).Mono :=
  fun _ _ _ _ _ _ _ hQ _ h => hQ _ _ _ h

theorem detChoiceCallSpec_shiftInv (as : List Ty) (t : Ty)
    (choose : Tup Val as → Mem 64 → Val t) :
    (detChoiceCallSpec as t choose).ShiftInv := by
  intro args m tr₀ tr Q X
  simp only [detChoiceCallSpec, List.append_assoc]

theorem detChoiceCallSpec_balanced (as : List Ty) (t : Ty)
    (choose : Tup Val as → Mem 64 → Val t) :
    (detChoiceCallSpec as t choose).Balanced :=
  fun _ _ _ _ h => ⟨⟨[], rfl, IsBalanced.nil⟩, h⟩

theorem WpEnvG.withSpec_ctWf {sym : Sym} {as bs : List Ty} {sp : SpecG LeakTrace as bs}
    {base : WpEnvG LeakTrace} (hmono : sp.Mono) (hshift : sp.ShiftInv) (hbal : sp.Balanced)
    (hbase : base.CtWf) : (WpEnvG.withSpec sym as bs sp base).CtWf where
  mono f as' bs' args m w Q Q' X X' hQ hX h := by
    dsimp only [WpEnvG.withSpec] at h ⊢
    split at h <;> rename_i heq
    · rcases heq with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceDIte]
      exact hmono args m w Q Q' X X' hQ hX h
    · simp only [heq, ↓reduceDIte]
      exact hbase.mono f as' bs' args m w Q Q' X X' hQ hX h
  shiftInv f as' bs' args m tr₀ tr Q X := by
    dsimp only [WpEnvG.withSpec]
    by_cases heq : f = sym ∧ as' = as ∧ bs' = bs
    · rcases heq with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceDIte]
      exact hshift args m tr₀ tr Q X
    · simp only [heq, ↓reduceDIte]
      exact hbase.shiftInv f as' bs' args m tr₀ tr Q X
  balanced f as' bs' args m Q X h := by
    dsimp only [WpEnvG.withSpec] at h ⊢
    split at h <;> rename_i heq
    · rcases heq with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceDIte]
      exact hbal args m Q X h
    · simp only [heq, ↓reduceDIte]
      exact hbase.balanced f as' bs' args m Q X h

theorem unspecCallSpec_refines_detChoice {as : List Ty} {t : Ty}
    {admissible : Val t → Prop} {choose : Tup Val as → Mem 64 → Val t}
    (hchoose : ∀ args m, admissible (choose args m)) (sym : Sym)
    (base : WpEnvG LeakTrace := WpEnvG.empty) :
    (WpEnvG.withSpec sym as [t] (unspecCallSpec as t admissible) base).Refines
      (WpEnvG.withSpec sym as [t] (detChoiceCallSpec as t choose) base) := by
  intro f as' bs' args m w Q X h
  dsimp only [WpEnvG.withSpec] at h ⊢
  split at h <;> rename_i heq
  · rcases heq with ⟨rfl, rfl, rfl⟩
    simp only [and_self, ↓reduceDIte]
    exact h (choose args m) (hchoose args m)
  · simp only [heq, ↓reduceDIte]
    exact h

/-- **Nondeterminism Refinement-Paradox Immunity (Universal Unspecified Values):**
If `f` satisfies `Func.IsSmoothCT` against an unspecified-value oracle `unspecCallSpec`, then
replacing that oracle with *any* admissible deterministic implementation `choose` — **even if
`choose args m` depends directly on secret arguments or secret memory!** — preserves
`Func.IsSmoothCT` with the exact same `pubLeak`! -/
theorem unspec_secret_refinement_preserves_isSmoothCT {Pub Sec : Type}
    {as_fn rs_fn as_cal : List Ty} {t : Ty} {prof : DoitProfile}
    {admissible : Val t → Prop} {choose : Tup Val as_cal → Mem 64 → Val t}
    (hchoose : ∀ args m, admissible (choose args m))
    (sym : Sym) {base : WpEnvG LeakTrace}
    {f : Func as_fn rs_fn} (hf : f.Wf)
    {mkArgs : Pub → Sec → Tup Val as_fn} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → Tup Val rs_fn → Mem 64 → Prop}
    {pubLeak : Pub → LeakTrace}
    (hct : Func.IsSmoothCT prof
      (WpEnvG.withSpec sym as_cal [t] (unspecCallSpec as_cal t admissible) base)
      f mkArgs mkMem valid funcPost pubLeak) :
    Func.IsSmoothCT prof
      (WpEnvG.withSpec sym as_cal [t] (detChoiceCallSpec as_cal t choose) base)
      f mkArgs mkMem valid funcPost pubLeak :=
  hct.refine_env (unspecCallSpec_refines_detChoice hchoose sym base) hf

/-- **Paradox Prevention (Unspecified Values Cannot Leak):**
If an unspecified-value oracle admits two distinct values `v₁ ≠ v₂`, declassifying its output
makes `Func.IsSmoothCT` provably impossible for any `pubLeak`. -/
theorem unspec_declassify_not_isSmoothCT {Pub Sec : Type} {prof : DoitProfile}
    (sym : Sym) {t : Ty} {admissible : Val t → Prop} {v₁ v₂ : Val t}
    (hv₁ : admissible v₁) (hv₂ : admissible v₂) (hne : v₁ ≠ v₂)
    (base : WpEnvG LeakTrace)
    {mkMem : Pub → Sec → Mem 64} {valid : Pub → Sec → Prop}
    {funcPost : Pub → Sec → Tup Val [t] → Mem 64 → Prop}
    {pubLeak : Pub → LeakTrace}
    {pub : Pub} {sec : Sec} (hval : valid pub sec) :
    ¬ Func.IsSmoothCT prof
        (WpEnvG.withSpec sym [] [t] (unspecCallSpec [] t admissible) base)
        (unspecDeclassifyFn sym t) (fun _ _ => ()) mkMem valid funcPost pubLeak := by
  intro hct
  have hrun := hct pub sec [] hval
  dsimp only [Func.wpCt, Func.wpGen, unspecDeclassifyFn, wpGen, ObsSem.ctDefault] at hrun
  rcases hrun with ⟨P, _, hcall, hk, _⟩
  dsimp only [WpEnvG.withSpec, unspecCallSpec] at hcall
  simp only [and_self, ↓reduceDIte] at hcall
  have h1 := hk (v₁, ()) (mkMem pub sec) _ (hcall v₁ hv₁)
  have h2 := hk (v₂, ()) (mkMem pub sec) _ (hcall v₂ hv₂)
  dsimp only [wpGen, op1, Op.wp, OpCode.wp, vals, Arg.val, ObsSem.ctDefault,
    OpCode.leakEvents] at h1 h2
  have heq : ([.call sym, .retFn, .publicVal t (toBits t v₁), .retFn] : LeakTrace) =
      [.call sym, .retFn, .publicVal t (toBits t v₂), .retFn] := by
    simpa using h1.2.trans h2.2.symm
  have hpub : LeakEvent.publicVal t (toBits t v₁) = LeakEvent.publicVal t (toBits t v₂) := by
    injection heq with _ htl1
    injection htl1 with _ htl2
    injection htl2 with hhd _
  exact hne (LeakEvent.publicVal_toBits_inj.mp hpub)

/-! ### IEEE-754 NaN Payload Nondeterminism Instantiation -/

theorem Fmt.isFloatNaN_qNaNPos (fmt : Fmt) : isFloatNaN fmt (Fmt.qNaNPos fmt) = true := by
  cases fmt <;> decide

theorem Fmt.isFloatNaN_qNaNNeg (fmt : Fmt) : isFloatNaN fmt (Fmt.qNaNNeg fmt) = true := by
  cases fmt <;> decide

theorem Fmt.qNaNPos_ne_qNaNNeg (fmt : Fmt) : Fmt.qNaNPos fmt ≠ Fmt.qNaNNeg fmt := by
  cases fmt <;> decide

theorem Fmt.add_isNaN_of_left (fmt : Fmt) {x : BitVec fmt.width} (y : BitVec fmt.width)
    (hx : isFloatNaN fmt x = true) :
    (Float.Model.UnpackedFloat.add fmt.format
      (unpackFloat fmt x) (unpackFloat fmt y)).isNaN = true := by
  dsimp only [isFloatNaN] at hx
  cases hu : unpackFloat fmt x <;> rw [hu] at hx <;>
    dsimp only [Float.Model.UnpackedFloat.isNaN] at hx <;> try cases hx
  rfl

/-- **IEEE-754 NaN Payload Refinement Immunity:**
Any postcondition `k` established under `floatResultWp fmt res k` for a NaN result holds for *every*
secret-dependent hardware NaN payload selector `pickNaN : Sec → BitVec fmt.width`. -/
theorem floatResultWp_nan_secret_refine {Sec : Type} (fmt : Fmt)
    {res : Float.Model.UnpackedFloat} (hnan : res.isNaN = true)
    {pickNaN : Sec → BitVec fmt.width} (hpick : ∀ s, isFloatNaN fmt (pickNaN s) = true)
    {k : BitVec fmt.width → Prop} (hwp : floatResultWp fmt res k) (sec : Sec) :
    k (pickNaN sec) := by
  dsimp only [floatResultWp] at hwp
  rw [hnan] at hwp
  simp only [↓reduceIte] at hwp
  exact hwp (pickNaN sec) (hpick sec)

/-- **IEEE-754 NaN Payload Leak Prevention:**
Across all four formats `.h/.s/.d/.q`, declassifying a NaN result produced by `.fadd (.float fmt)`
cannot satisfy `Func.IsSmoothCT` for any `pubLeak`, because `floatResultWp` universally quantifies
over distinct NaN bit-patterns (`Fmt.qNaNPos fmt ≠ Fmt.qNaNNeg fmt`). -/
theorem float_nan_declassify_not_isSmoothCT {Pub Sec : Type} {prof : DoitProfile}
    (fmt : Fmt) (Γ : WpEnvG LeakTrace)
    {mkArgs : Pub → Sec → Tup Val [.float fmt, .float fmt]}
    {mkMem : Pub → Sec → Mem 64} {valid : Pub → Sec → Prop}
    {funcPost : Pub → Sec → Tup Val [.float fmt] → Mem 64 → Prop}
    {pubLeak : Pub → LeakTrace}
    {pub : Pub} {sec : Sec} (hval : valid pub sec)
    (hnan :
      (Float.Model.UnpackedFloat.add fmt.format
        (unpackFloat fmt (mkArgs pub sec).1)
        (unpackFloat fmt (mkArgs pub sec).2.1)).isNaN = true) :
    ¬ Func.IsSmoothCT prof Γ (floatDeclassifyAddFn fmt) mkArgs mkMem valid funcPost pubLeak := by
  intro hct
  have hrun := hct pub sec [] hval
  rcases hargs : mkArgs pub sec with ⟨x, y, ⟨⟩⟩
  rw [hargs] at hnan hrun
  dsimp only [Func.wpCt, Func.wpGen, floatDeclassifyAddFn, wpGen, op2, op1, Op.wp, OpCode.wp,
    vals, Arg.val, liftFloatRel2, floatResultWp,
    ObsSem.ctDefault, OpCode.leakEvents] at hrun
  simp only [hnan, ↓reduceIte] at hrun
  have h1 := (hrun (Fmt.qNaNPos fmt) (Fmt.isFloatNaN_qNaNPos fmt)).2
  have h2 := (hrun (Fmt.qNaNNeg fmt) (Fmt.isFloatNaN_qNaNNeg fmt)).2
  have heq := h1.trans h2.symm
  simp only [List.nil_append, List.singleton_append] at heq
  have hpub : LeakEvent.publicVal (.float fmt) (toBits (.float fmt) (Fmt.qNaNPos fmt)) =
      LeakEvent.publicVal (.float fmt) (toBits (.float fmt) (Fmt.qNaNNeg fmt)) := by
    injection heq with _ htl
    injection htl with hhd _
  exact Fmt.qNaNPos_ne_qNaNNeg fmt (LeakEvent.publicVal_toBits_inj.mp hpub)

/-! ## `secret_cannot_leak`: Impossibility of Leaking Un-Declassified Secrets -/

/-- **General `secret_cannot_leak` Impossibility Theorem (arXiv:2504.15550):**
If `f` satisfies `Func.IsSmoothCT` (so all valid secrets under `pub` share `pubLeak pub`), then NO
compiler pass `P` whose compiled output `P f` forces disjoint trace predicates `T₁, T₂` on two
valid secret inputs `sec₁, sec₂` can satisfy `PassLeakRefines`! -/
theorem secret_cannot_leak {prof : DoitProfile}
    {P : ∀ {as rs}, Func as rs → Func as rs}
    {Pub Sec : Type} {as rs : List Ty} {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf)
    {f : Func as rs} (hf : f.Wf) (σCal : Sym → LeakTrace → LeakTrace)
    {mkArgs : Pub → Sec → Tup Val as} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → Tup Val rs → Mem 64 → Prop}
    {pubLeak : Pub → LeakTrace}
    (hct : Func.IsSmoothCT prof Γ f mkArgs mkMem valid funcPost pubLeak)
    {pub : Pub} {sec₁ sec₂ : Sec} (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    {T₁ T₂ : LeakTrace → Prop} (hdisj : ∀ L, T₁ L → T₂ L → False)
    (htgt₁ : ∀ L,
      (P f).wpCt prof (Γ.mapLeak σCal) (mkArgs pub sec₁) (mkMem pub sec₁) []
        (fun rets m' tr' => funcPost pub sec₁ rets m' ∧ tr' = L)
        (fun _ _ _ _ _ => False) → T₁ L)
    (htgt₂ : ∀ L,
      (P f).wpCt prof (Γ.mapLeak σCal) (mkArgs pub sec₂) (mkMem pub sec₂) []
        (fun rets m' tr' => funcPost pub sec₂ rets m' ∧ tr' = L)
        (fun _ _ _ _ _ => False) → T₂ L) :
    ¬ PassLeakRefines prof P := by
  intro hP
  obtain ⟨L, h₁, h₂⟩ := hP.smoothCT_noninterference hΓ hf σCal hct hv₁ hv₂ []
  simp only [List.nil_append] at h₁ h₂
  exact hdisj L (htgt₁ L h₁) (htgt₂ L h₂)

/-- Specialization of `secret_cannot_leak` to distinct deterministic target traces `L₁ ≠ L₂`. -/
theorem secret_cannot_leak_eq {prof : DoitProfile}
    {P : ∀ {as rs}, Func as rs → Func as rs}
    {Pub Sec : Type} {as rs : List Ty} {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf)
    {f : Func as rs} (hf : f.Wf) (σCal : Sym → LeakTrace → LeakTrace)
    {mkArgs : Pub → Sec → Tup Val as} {mkMem : Pub → Sec → Mem 64}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → Tup Val rs → Mem 64 → Prop}
    {pubLeak : Pub → LeakTrace}
    (hct : Func.IsSmoothCT prof Γ f mkArgs mkMem valid funcPost pubLeak)
    {pub : Pub} {sec₁ sec₂ : Sec} (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    {L₁ L₂ : LeakTrace} (hne : L₁ ≠ L₂)
    (htgt₁ : ∀ L,
      (P f).wpCt prof (Γ.mapLeak σCal) (mkArgs pub sec₁) (mkMem pub sec₁) []
        (fun rets m' tr' => funcPost pub sec₁ rets m' ∧ tr' = L)
        (fun _ _ _ _ _ => False) → L = L₁)
    (htgt₂ : ∀ L,
      (P f).wpCt prof (Γ.mapLeak σCal) (mkArgs pub sec₂) (mkMem pub sec₂) []
        (fun rets m' tr' => funcPost pub sec₂ rets m' ∧ tr' = L)
        (fun _ _ _ _ _ => False) → L = L₂) :
    ¬ PassLeakRefines prof P :=
  secret_cannot_leak hΓ hf σCal hct hv₁ hv₂
    (T₁ := (· = L₁)) (T₂ := (· = L₂)) (fun _ h1 h2 => hne (h1 ▸ h2)) htgt₁ htgt₂

theorem ctSelectEq0_wf : ctSelectEq0.Wf := by
  intro V₁ V₂ L₁ L₂ (s₁, a₁, b₁, ()) (s₂, a₂, b₂, ())
  dsimp only [ctSelectEq0, op2, op3, Tup.zip]
  refine .let_ (.mk (.eq i64) (.cons (.var List.mem_cons_self) (.cons (.imm _) .nil)))
    fun (z₁, ()) (z₂, ()) => ?_
  refine .let_ (.mk (.select i64)
      (.cons (.var List.mem_cons_self)
        (.cons (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (.cons (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self)))) .nil))))
    fun (r₁, ()) (r₂, ()) => ?_
  exact .ret (.cons (.var List.mem_cons_self) .nil)

theorem ctSelectEq0_isSmoothCT (prof : DoitProfile) (Γ : WpEnvG LeakTrace) (m₀ : Mem 64) :
    Func.IsSmoothCT (Pub := BitVec 64 × BitVec 64) (Sec := BitVec 64) prof Γ ctSelectEq0
      (fun (a, b) sec => (sec, a, b, ()))
      (fun _ _ => m₀)
      (fun _ _ => True)
      (fun (a, b) sec (r, ()) m' => r = (if sec == 0#64 then a else b) ∧ m' = m₀)
      (fun _ => [.retFn]) := by
  rintro ⟨a, b⟩ sec tr₀ _
  dsimp only [Func.wpCt, Func.wpGen, ctSelectEq0, wpGen, op2, op3, OpCode.eq, Op.wp, OpCode.wp,
    vals, Arg.val, i64, Ty.hasFloat, liftCmp, CmpOp.evalBits, ObsSem.ctDefault, OpCode.leakEvents]
  simp

/-- Concrete IR impossibility corollary: any candidate pass `P` turning un-declassified
`ctSelectEq0` (`select (sec == 0) a b`) into `branchSelectEq0` (`jnz (sec == 0)`) cannot satisfy
`PassLeakRefines`. -/
theorem secret_select_to_branch_not_passLeakRefines (prof : DoitProfile)
    (P : ∀ {as rs}, Func as rs → Func as rs)
    (hbad : P ctSelectEq0 = branchSelectEq0) :
    ¬ PassLeakRefines prof P := by
  have hct := ctSelectEq0_isSmoothCT prof WpEnvG.empty (∅ : Mem 64)
  refine secret_cannot_leak_eq WpEnvG.empty_ctWf ctSelectEq0_wf (fun _ => id) hct
    (pub := (10#64, 20#64)) (sec₁ := 0#64) (sec₂ := 1#64) trivial trivial
    (L₁ := [.branch true, .retFn]) (L₂ := [.branch false, .retFn])
    (by decide) ?_ ?_
  · intro L h
    rw [hbad] at h
    dsimp only [Func.wpCt, Func.wpGen, branchSelectEq0, wpGen, op2, OpCode.eq, Op.wp, OpCode.wp,
      vals, Arg.val, i64, Ty.hasFloat, liftCmp, CmpOp.evalBits, ObsSem.ctDefault,
      OpCode.leakEvents] at h
    simp only [List.nil_append, List.singleton_append] at h
    exact (h.1 (by decide)).2.symm
  · intro L h
    rw [hbad] at h
    dsimp only [Func.wpCt, Func.wpGen, branchSelectEq0, wpGen, op2, OpCode.eq, Op.wp, OpCode.wp,
      vals, Arg.val, i64, Ty.hasFloat, liftCmp, CmpOp.evalBits, ObsSem.ctDefault,
      OpCode.leakEvents] at h
    simp only [List.nil_append, List.singleton_append] at h
    exact (h.2 (by decide)).2.symm

end LeanQbe.T.CT
end
