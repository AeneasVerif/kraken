/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Xcap.Bridge
public import LeanQbe.T.Mix.RoLink
import LeanQbe.T.TargetLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Generic SLRO `Target.FnSpecRo` ↔ `Xcap.cptr` Bridge (`LeanQbe.T.Xcap.BridgeRo`)

100% target-generic bidirectional SLRO seam (`0` `Amd64`/`Arm64`/`Kraken.{X64,AArch64}` imports,
`<= std3`) connecting `Target.FnSpecRo` (with immutable `Eq ro.mem` in the caller frame) and
impredicative XCAP `cptr` code-pointer specifications:

* `targetCallPreRo`, `targetIfaceEntryRo`, monotonicity, no-exit builder, and compatibility lifts
  (`targetCallPreRo_of_targetCallPre`, `targetCallPreRo_empty_iff`).
* **Seam 1 (`Target.FnSpecRo` → `Xcap.cptr`):** `fnSpecRo_to_cptr`, `fnSpecRo_to_targetSafe_cptr`.
* **Seam 2 (`Xcap.cptr` → `Target.FnSpecRo`):** `cptr_to_fnSpecRo`,
  `cptr_of_targetClosed_to_fnSpecRo`, `fnSpecRo_iff_forall_targetSafe_cptr`,
  `fnSpecRo_iff_forall_targetClosed_cptr`.
* **`CompiledRo` & `LinkedCertTablesRo` Adapters:** `cptrRo_table_to_extCallees`,
  `compiledRo_fnSpecRo_of_cptr_ext`, `compiledRo_to_cptr`,
  `linkedCertTablesRo_fnSpecRo_of_cptr_ext`, `linkedCertTablesRo_to_cptr`,
  `linkedCertTablesRo_moduleOkRo_to_cptr`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Xcap

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Mix

/-! ## 1. SLRO `targetCallPreRo` & Basic Properties -/

/-- SLRO XCAP call precondition matching `Target.FnSpecRo`: threads immutable `Eq ro.mem`
alongside arbitrary caller frame `R` across entry, return, and abnormal exits. -/
@[expose] def targetCallPreRo (T : Target) (C : AddrCodec T) (host : T.mach.Host)
    (ro : RoState) {as bs : List Ty} (spec : Spec as bs) (n nX : Nat) :
    CodeSpec T.mach.MData → T.mach.MData → Prop :=
  fun Ψ s =>
    ∃ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost)
      (ra : T.mach.Addr) (R : Mem 64 → Prop),
      spec args m Q X ∧
      T.ArgsIn args s ∧ T.frameSpec.raReg s ra ∧
      T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) ∧
      (T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra n ⋆ (Eq ro.mem ⋆ R)) ∧
      cptr Ψ (C.toBits ra) (fun s' =>
        ∃ rets m', Q rets m' ∧ T.RetsIn rets s' ∧ T.Restored s s' ∧
          (T.mach.mem s' =⋆
            Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp) n ⋆ (Eq ro.mem ⋆ R))) ∧
      (∀ sym' cs xs m', X sym' cs xs m' →
        cptr Ψ (C.toBits (T.mach.labelAddr host sym')) (fun s' =>
          T.Defined host sym' ∧ T.ArgsIn xs s' ∧
          T.frameSpec.spEntry (T.mach.getGpr s' T.frame.sp) ∧
          ∃ ra' n' F, nX ≤ n' ∧ n' + T.frame.raBytes ≤ 2 ^ 64 ∧
            T.frameSpec.raReg s' ra' ∧
            (T.mach.mem s' =⋆ Eq m' ⋆ T.Entry (T.mach.getGpr s' T.frame.sp) ra' n' ⋆
              F ⋆ (Eq ro.mem ⋆ R))))

/-- Single SLRO `Xcap.Iface` entry corresponding to target symbol `sym`. -/
@[expose] def targetIfaceEntryRo (T : Target) (C : AddrCodec T) (host : T.mach.Host)
    (ro : RoState) (sym : Sym) {as bs : List Ty} (spec : Spec as bs) (n nX : Nat) :
    BitVec 64 × (CodeSpec T.mach.MData → T.mach.MData → Prop) :=
  (C.toBits (T.mach.labelAddr host sym), targetCallPreRo T C host ro spec n nX)

theorem targetCallPreRo_mono_Ψ {T : Target} {C : AddrCodec T} {host : T.mach.Host}
    {ro : RoState} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    {Ψ₁ Ψ₂ : CodeSpec T.mach.MData} (hΨ : ∀ pc s, Ψ₁ pc s → Ψ₂ pc s) {s : T.mach.MData}
    (h : targetCallPreRo T C host ro spec n nX Ψ₁ s) :
    targetCallPreRo T C host ro spec n nX Ψ₂ s := by
  rcases h with ⟨args, m, Q, X, ra, R, hspec, hargs, hra, hspE, hmem, hret, hexit⟩
  exact ⟨args, m, Q, X, ra, R, hspec, hargs, hra, hspE, hmem,
    fun s' hs' => hΨ _ s' (hret s' hs'),
    fun sym' cs xs m' hX s' hs' => hΨ _ s' (hexit sym' cs xs m' hX s' hs')⟩

theorem targetCallPreRo_mono_spec {T : Target} {C : AddrCodec T} {host : T.mach.Host}
    {ro : RoState} {as bs : List Ty} {spec₁ spec₂ : Spec as bs} {n nX : Nat}
    (him : ∀ args m Q X, spec₁ args m Q X → spec₂ args m Q X)
    {Ψ : CodeSpec T.mach.MData} {s : T.mach.MData}
    (h : targetCallPreRo T C host ro spec₁ n nX Ψ s) :
    targetCallPreRo T C host ro spec₂ n nX Ψ s := by
  rcases h with ⟨args, m, Q, X, ra, R, hspec, hargs, hra, hspE, hmem, hret, hexit⟩
  exact ⟨args, m, Q, X, ra, R, him args m Q X hspec, hargs, hra, hspE, hmem, hret, hexit⟩

theorem targetCallPreRo_of_noExit {T : Target} {C : AddrCodec T} {host : T.mach.Host}
    {ro : RoState} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    {Ψ : CodeSpec T.mach.MData} {s : T.mach.MData}
    (args : Tup Val as) (m : Mem 64) (Q : Post bs)
    (ra : T.mach.Addr) (R : Mem 64 → Prop)
    (hspec : spec args m Q (fun _ _ _ _ => False))
    (hargs : T.ArgsIn args s) (hra : T.frameSpec.raReg s ra)
    (hspE : T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp))
    (hmem : T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra n ⋆ (Eq ro.mem ⋆ R))
    (hret : cptr Ψ (C.toBits ra) (fun s' =>
      ∃ rets m', Q rets m' ∧ T.RetsIn rets s' ∧ T.Restored s s' ∧
        (T.mach.mem s' =⋆
          Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp) n ⋆ (Eq ro.mem ⋆ R)))) :
    targetCallPreRo T C host ro spec n nX Ψ s :=
  ⟨args, m, Q, (fun _ _ _ _ => False), ra, R, hspec, hargs, hra, hspE, hmem, hret,
    fun _ _ _ _ hX => hX.elim⟩

/-- Any SLRO call precondition instantiates plain `targetCallPre` by folding `Eq ro.mem` into
`R`. -/
theorem targetCallPre_of_targetCallPreRo {T : Target} {C : AddrCodec T} {host : T.mach.Host}
    {ro : RoState} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    {Ψ : CodeSpec T.mach.MData} {s : T.mach.MData}
    (h : targetCallPreRo T C host ro spec n nX Ψ s) :
    targetCallPre T C host spec n nX Ψ s := by
  rcases h with ⟨args, m, Q, X, ra, R, hspec, hargs, hra, hspE, hmem, hret, hexit⟩
  exact ⟨args, m, Q, X, ra, Eq ro.mem ⋆ R, hspec, hargs, hra, hspE, hmem, hret, hexit⟩

/-- At `ro = RoState.empty`, `targetCallPreRo` is equivalent to plain `targetCallPre`. -/
theorem targetCallPreRo_empty_iff {T : Target} {C : AddrCodec T} {host : T.mach.Host}
    {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    {Ψ : CodeSpec T.mach.MData} {s : T.mach.MData} :
    targetCallPreRo T C host RoState.empty spec n nX Ψ s ↔
      targetCallPre T C host spec n nX Ψ s := by
  have hemp : ∀ (R : Mem 64 → Prop), (Eq (∅ : Mem 64) ⋆ R) = R := fun R => by
    rw [eq_empty_eq_emp]; exact Std.ExtHashMap.emp_sep R
  constructor
  · exact targetCallPre_of_targetCallPreRo
  · rintro ⟨args, m, Q, X, ra, R, hspec, hargs, hra, hspE, hmem, hret, hexit⟩
    refine ⟨args, m, Q, X, ra, R, hspec, hargs, hra, hspE, ?_, ?_, ?_⟩
    · simpa [RoState.empty, hemp] using hmem
    · simpa [RoState.empty, hemp] using hret
    · simpa [RoState.empty, hemp] using hexit

/-! ## 2. Bidirectional SLRO Seam (`fnSpecRo_to_cptr` ↔ `cptr_to_fnSpecRo`) -/

/-- **Seam 1 (SLRO `Target.FnSpecRo` → `Xcap.cptr`):** ANY certified `Target.FnSpecRo` becomes an
XCAP `cptr` entry for every `TargetClosed` machine spec `Ψ` (in particular `TargetSafe`). -/
theorem fnSpecRo_to_cptr {T : Target} (C : AddrCodec T) {host : T.mach.Host} {ro : RoState}
    {sym : Sym} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    (hfn : T.FnSpecRo host ro sym spec n nX)
    {Ψ : CodeSpec T.mach.MData} {H : T.mach.State → Prop}
    (hcl : TargetClosed T C host Ψ H) :
    cptr Ψ (C.toBits (T.mach.labelAddr host sym)) (targetCallPreRo T C host ro spec n nX Ψ) := by
  rintro s ⟨args, m, Q, X, ra, R, hspec, hargs, hra, hspE, hmem, hret, hexit⟩
  apply hcl (C.toBits (T.mach.labelAddr host sym)) s
  rw [C.of_to]
  refine eventually_weaken _ _ _ _ ?_ (hfn args m Q X hspec s ra R hargs hra hspE hmem)
  rintro st (⟨hpc, rets, m', hQ, hrets, hrest, hm'⟩ |
    ⟨sym', cs, xs, m', hX, hdef, hpc, hxs, hsp', ra', n', F, hnX, hbd, hra', hm'⟩)
  · left
    rw [hpc]
    exact hret (T.mach.data st) ⟨rets, m', hQ, hrets, hrest, hm'⟩
  · left
    rw [hpc]
    exact hexit sym' cs xs m' hX (T.mach.data st)
      ⟨hdef, hxs, hsp', ra', n', F, hnX, hbd, hra', hm'⟩

/-- Convenience specialization of `fnSpecRo_to_cptr` to `TargetSafe T C host H`. -/
theorem fnSpecRo_to_targetSafe_cptr {T : Target} (C : AddrCodec T) {host : T.mach.Host}
    {ro : RoState} {sym : Sym} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    (hfn : T.FnSpecRo host ro sym spec n nX) (H : T.mach.State → Prop) :
    cptr (TargetSafe T C host H) (C.toBits (T.mach.labelAddr host sym))
      (targetCallPreRo T C host ro spec n nX (TargetSafe T C host H)) :=
  fnSpecRo_to_cptr C hfn (TargetSafe.closed T C host H)

/-- **Seam 2 (SLRO `Xcap.cptr` → `Target.FnSpecRo`):** ANY opaque XCAP `cptr` entry (e.g. from
hand-verified assembly or JIT blocks) yields a `Target.FnSpecRo` usable as an external `Γ` callee
in `CompiledRo` or `LinkedCertTablesRo` callers. -/
theorem cptr_to_fnSpecRo {T : Target} (C : AddrCodec T) {host : T.mach.Host} {ro : RoState}
    {sym : Sym} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    (hcptr : ∀ (H : T.mach.State → Prop),
      cptr (TargetSafe T C host H) (C.toBits (T.mach.labelAddr host sym))
        (targetCallPreRo T C host ro spec n nX (TargetSafe T C host H))) :
    T.FnSpecRo host ro sym spec n nX := by
  intro args m Q X hspec s ra R hargs hra hspE hmem
  let H : T.mach.State → Prop := fun st =>
    (T.mach.pc st = ra ∧
      ∃ (rets : Tup Val bs) (m' : Mem 64),
        Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧ T.Restored s (T.mach.data st) ∧
        (T.mach.mem (T.mach.data st) =⋆
          Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp) n ⋆ (Eq ro.mem ⋆ R))) ∨
    (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
      X sym' cs xs m' ∧ T.Defined host sym' ∧ T.mach.pc st = T.mach.labelAddr host sym' ∧
      T.ArgsIn xs (T.mach.data st) ∧
      T.frameSpec.spEntry (T.mach.getGpr (T.mach.data st) T.frame.sp) ∧
      ∃ (ra' : T.mach.Addr) (n' : Nat) (F : Mem 64 → Prop),
        nX ≤ n' ∧ n' + T.frame.raBytes ≤ 2 ^ 64 ∧ T.frameSpec.raReg (T.mach.data st) ra' ∧
        (T.mach.mem (T.mach.data st) =⋆
          Eq m' ⋆ T.Entry (T.mach.getGpr (T.mach.data st) T.frame.sp) ra' n' ⋆
            F ⋆ (Eq ro.mem ⋆ R)))
  have hsafe := hcptr H s ⟨args, m, Q, X, ra, R, hspec, hargs, hra, hspE, hmem, ?_, ?_⟩
  · dsimp only [TargetSafe] at hsafe
    rwa [C.of_to] at hsafe
  · intro s' hs'
    dsimp only [TargetSafe]
    rw [C.of_to]
    refine .done _ (Or.inl ⟨T.mach.pc_mk s' ra, ?_⟩)
    simpa only [T.mach.data_mk] using hs'
  · intro sym' cs xs m' hX s' hs'
    dsimp only [TargetSafe]
    rw [C.of_to]
    rcases hs' with ⟨hdef, hxs, hsp', ra', n', F, hnX, hbd, hra', hm'⟩
    refine .done _ (Or.inr ⟨sym', cs, xs, m', hX, hdef, T.mach.pc_mk s' _, ?_⟩)
    simpa only [T.mach.data_mk] using ⟨hxs, hsp', ra', n', F, hnX, hbd, hra', hm'⟩

/-- Seam 2 variant taking a `TargetClosed`-polymorphic `cptr` proof directly. -/
theorem cptr_of_targetClosed_to_fnSpecRo {T : Target} (C : AddrCodec T) {host : T.mach.Host}
    {ro : RoState} {sym : Sym} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    (hcptr : ∀ (Ψ : CodeSpec T.mach.MData) (H : T.mach.State → Prop),
      TargetClosed T C host Ψ H →
      cptr Ψ (C.toBits (T.mach.labelAddr host sym)) (targetCallPreRo T C host ro spec n nX Ψ)) :
    T.FnSpecRo host ro sym spec n nX :=
  cptr_to_fnSpecRo C (fun H => hcptr _ H (TargetSafe.closed T C host H))

/-- Exact bidirectional characterization of `Target.FnSpecRo` via `TargetSafe` XCAP `cptr`. -/
theorem fnSpecRo_iff_forall_targetSafe_cptr {T : Target} (C : AddrCodec T) {host : T.mach.Host}
    {ro : RoState} {sym : Sym} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat} :
    T.FnSpecRo host ro sym spec n nX ↔
      ∀ (H : T.mach.State → Prop),
        cptr (TargetSafe T C host H) (C.toBits (T.mach.labelAddr host sym))
          (targetCallPreRo T C host ro spec n nX (TargetSafe T C host H)) :=
  ⟨fnSpecRo_to_targetSafe_cptr C, cptr_to_fnSpecRo C⟩

/-- Exact bidirectional characterization of `Target.FnSpecRo` via `TargetClosed` XCAP `cptr`. -/
theorem fnSpecRo_iff_forall_targetClosed_cptr {T : Target} (C : AddrCodec T) {host : T.mach.Host}
    {ro : RoState} {sym : Sym} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat} :
    T.FnSpecRo host ro sym spec n nX ↔
      ∀ (Ψ : CodeSpec T.mach.MData) (H : T.mach.State → Prop),
        TargetClosed T C host Ψ H →
        cptr Ψ (C.toBits (T.mach.labelAddr host sym))
          (targetCallPreRo T C host ro spec n nX Ψ) :=
  ⟨fun hfn _ _ hcl => fnSpecRo_to_cptr C hfn hcl, cptr_of_targetClosed_to_fnSpecRo C⟩

/-- Address-generic SLRO machine specification at an arbitrary 64-bit code pointer `pc`
(supporting indirect calls `call *%reg` / `blr xN`, BoringSSL method-struct function pointers,
and dynamically sealed JIT segments without requiring a host symbol name). -/
@[expose] def FnSpecRoAt (T : Target) (C : AddrCodec T) (host : T.mach.Host) (ro : RoState)
    (pc : BitVec 64) {as bs : List Ty} (spec : Spec as bs) (n nX : Nat) : Prop :=
  ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
  ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
    T.ArgsIn args s → T.frameSpec.raReg s ra → T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
    (T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra n ⋆ (Eq ro.mem ⋆ R)) →
    Eventually (T.mach.step host)
      (fun st =>
        (T.mach.pc st = ra ∧
          ∃ (rets : Tup Val bs) (m' : Mem 64),
            Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧ T.Restored s (T.mach.data st) ∧
            (T.mach.mem (T.mach.data st) =⋆
              Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp) n ⋆ (Eq ro.mem ⋆ R))) ∨
        (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
          X sym' cs xs m' ∧ T.Defined host sym' ∧ T.mach.pc st = T.mach.labelAddr host sym' ∧
          T.ArgsIn xs (T.mach.data st) ∧
          T.frameSpec.spEntry (T.mach.getGpr (T.mach.data st) T.frame.sp) ∧
          ∃ (ra' : T.mach.Addr) (n' : Nat) (F : Mem 64 → Prop),
            nX ≤ n' ∧ n' + T.frame.raBytes ≤ 2 ^ 64 ∧ T.frameSpec.raReg (T.mach.data st) ra' ∧
            (T.mach.mem (T.mach.data st) =⋆
              Eq m' ⋆ T.Entry (T.mach.getGpr (T.mach.data st) T.frame.sp) ra' n' ⋆
                F ⋆ (Eq ro.mem ⋆ R))))
      (T.mach.mkState s (C.ofBits pc))

theorem fnSpecRoAt_to_cptr {T : Target} (C : AddrCodec T) {host : T.mach.Host} {ro : RoState}
    {pc : BitVec 64} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    (hfn : FnSpecRoAt T C host ro pc spec n nX)
    {Ψ : CodeSpec T.mach.MData} {H : T.mach.State → Prop}
    (hcl : TargetClosed T C host Ψ H) :
    cptr Ψ pc (targetCallPreRo T C host ro spec n nX Ψ) := by
  rintro s ⟨args, m, Q, X, ra, R, hspec, hargs, hra, hspE, hmem, hret, hexit⟩
  apply hcl pc s
  refine eventually_weaken _ _ _ _ ?_ (hfn args m Q X hspec s ra R hargs hra hspE hmem)
  rintro st (⟨hpc, rets, m', hQ, hrets, hrest, hm'⟩ |
    ⟨sym', cs, xs, m', hX, hdef, hpc, hxs, hsp', ra', n', F, hnX, hbd, hra', hm'⟩)
  · left; rw [hpc]; exact hret (T.mach.data st) ⟨rets, m', hQ, hrets, hrest, hm'⟩
  · left; rw [hpc]; exact hexit sym' cs xs m' hX (T.mach.data st)
      ⟨hdef, hxs, hsp', ra', n', F, hnX, hbd, hra', hm'⟩

theorem cptr_to_fnSpecRoAt {T : Target} (C : AddrCodec T) {host : T.mach.Host} {ro : RoState}
    {pc : BitVec 64} {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    (hcptr : ∀ (H : T.mach.State → Prop),
      cptr (TargetSafe T C host H) pc
        (targetCallPreRo T C host ro spec n nX (TargetSafe T C host H))) :
    FnSpecRoAt T C host ro pc spec n nX := by
  intro args m Q X hspec s ra R hargs hra hspE hmem
  let H : T.mach.State → Prop := fun st =>
    (T.mach.pc st = ra ∧
      ∃ (rets : Tup Val bs) (m' : Mem 64),
        Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧ T.Restored s (T.mach.data st) ∧
        (T.mach.mem (T.mach.data st) =⋆
          Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp) n ⋆ (Eq ro.mem ⋆ R))) ∨
    (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
      X sym' cs xs m' ∧ T.Defined host sym' ∧ T.mach.pc st = T.mach.labelAddr host sym' ∧
      T.ArgsIn xs (T.mach.data st) ∧
      T.frameSpec.spEntry (T.mach.getGpr (T.mach.data st) T.frame.sp) ∧
      ∃ (ra' : T.mach.Addr) (n' : Nat) (F : Mem 64 → Prop),
        nX ≤ n' ∧ n' + T.frame.raBytes ≤ 2 ^ 64 ∧ T.frameSpec.raReg (T.mach.data st) ra' ∧
        (T.mach.mem (T.mach.data st) =⋆
          Eq m' ⋆ T.Entry (T.mach.getGpr (T.mach.data st) T.frame.sp) ra' n' ⋆
            F ⋆ (Eq ro.mem ⋆ R)))
  have hsafe := hcptr H s ⟨args, m, Q, X, ra, R, hspec, hargs, hra, hspE, hmem, ?_, ?_⟩
  · exact hsafe
  · intro s' hs'
    dsimp only [TargetSafe]; rw [C.of_to]
    refine .done _ (Or.inl ⟨T.mach.pc_mk s' ra, ?_⟩)
    simpa only [T.mach.data_mk] using hs'
  · intro sym' cs xs m' hX s' hs'
    dsimp only [TargetSafe]; rw [C.of_to]
    rcases hs' with ⟨hdef, hxs, hsp', ra', n', F, hnX, hbd, hra', hm'⟩
    refine .done _ (Or.inr ⟨sym', cs, xs, m', hX, hdef, T.mach.pc_mk s' _, ?_⟩)
    simpa only [T.mach.data_mk] using ⟨hxs, hsp', ra', n', F, hnX, hbd, hra', hm'⟩

/-! ## 3. `CompiledRo` & `LinkedCertTablesRo` Open External-Callee Bridges -/

/-- Lift a table of SLRO XCAP `cptr` proofs over `extCallees` directly into the `hext`
external-callee hypothesis expected by `CompiledRo.fnSpecRo` / `LinkedCertTablesRo.fnSpecRo`. -/
theorem cptrRo_table_to_extCallees {T : Target} (C : AddrCodec T)
    {host : T.mach.Host} {ro : RoState} {Γ : Env} {nX : Nat}
    {extCallees : List (SigEntry × Nat)}
    (hcptrs : ∀ p ∈ extCallees, ∀ (H : T.mach.State → Prop),
      cptr (TargetSafe T C host H) (C.toBits (T.mach.labelAddr host p.1.1))
        (targetCallPreRo T C host ro (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 nX
          (TargetSafe T C host H))) :
    ∀ p ∈ extCallees,
      T.FnSpecRo host ro p.1.1 (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 nX :=
  fun p hp => cptr_to_fnSpecRo C (hcptrs p hp)

/-- Link SLRO XCAP external `cptr` callees into `CompiledRo.fnSpecRo`. -/
theorem compiledRo_fnSpecRo_of_cptr_ext {T : Target} [PostPairOkTablesRo T] (C : AddrCodec T)
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {tables : List CallTable} {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    (M : CompiledRo T extCallees exits nX tables fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (h : T.mach.Host) (ro : RoState) (Γ : Env) (k₀ : Nat)
    (hc : M.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hnd : (mod.fns.map Fn.name).Nodup)
    (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wpRo ro Γ f.body xs m Q X)
    (hcptrs : ∀ p ∈ extCallees, ∀ (H : T.mach.State → Prop),
      cptr (TargetSafe T C h H) (C.toBits (T.mach.labelAddr h p.1.1))
        (targetCallPreRo T C h ro (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 nX (TargetSafe T C h H)))
    (hext_uniq : (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ extCallees, p.1.1 ∉ mod.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined h g)
    (htables : T.TablesOk h tables) (hro : T.RoAddrOk h ro)
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined h f.name ∧ T.FnSpecRo h ro f.name (Γ f.name f.as f.rs) (M.bound f.name) nX :=
  M.fnSpecRo mod hfs h ro Γ k₀ hc hu hnd hwf hwp (cptrRo_table_to_extCallees C hcptrs)
    hext_uniq hexits htables hro hf

/-- Bidirectional `CompiledRo` bridge: consume SLRO XCAP external `cptr` callees and export any
compiled function `f ∈ mod.fns` back as an SLRO XCAP `cptr` for every `TargetClosed` `Ψ`. -/
theorem compiledRo_to_cptr {T : Target} [PostPairOkTablesRo T] (C : AddrCodec T)
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {tables : List CallTable} {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    (M : CompiledRo T extCallees exits nX tables fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (h : T.mach.Host) (ro : RoState) (Γ : Env) (k₀ : Nat)
    (hc : M.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hnd : (mod.fns.map Fn.name).Nodup)
    (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wpRo ro Γ f.body xs m Q X)
    (hcptrs : ∀ p ∈ extCallees, ∀ (H : T.mach.State → Prop),
      cptr (TargetSafe T C h H) (C.toBits (T.mach.labelAddr h p.1.1))
        (targetCallPreRo T C h ro (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 nX (TargetSafe T C h H)))
    (hext_uniq : (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ extCallees, p.1.1 ∉ mod.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined h g)
    (htables : T.TablesOk h tables) (hro : T.RoAddrOk h ro)
    {f : Fn} (hf : f ∈ mod.fns)
    {Ψ : CodeSpec T.mach.MData} {H : T.mach.State → Prop} (hcl : TargetClosed T C h Ψ H) :
    T.Defined h f.name ∧
      cptr Ψ (C.toBits (T.mach.labelAddr h f.name))
        (targetCallPreRo T C h ro (Γ f.name f.as f.rs) (M.bound f.name) nX Ψ) :=
  let ⟨hdef, hfn⟩ := compiledRo_fnSpecRo_of_cptr_ext C M mod hfs h ro Γ k₀ hc hu hnd hwf hwp
    hcptrs hext_uniq hexits htables hro hf
  ⟨hdef, fnSpecRo_to_cptr C hfn hcl⟩

/-- Link SLRO XCAP external `cptr` callees into `LinkedCertTablesRo.fnSpecRo`. -/
theorem linkedCertTablesRo_fnSpecRo_of_cptr_ext {T : Target} [PostPairOkTablesRo T]
    (C : AddrCodec T) {mod : Module} {tables : List CallTable}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCertTablesRo T mod tables ext₀ exits nX maxBound)
    (h : T.mach.Host) (ro : RoState) (Γ : Env) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hnd : (mod.fns.map Fn.name).Nodup)
    (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wpRo ro Γ f.body xs m Q X)
    (hcptrs : ∀ p ∈ ext₀, ∀ (H : T.mach.State → Prop),
      cptr (TargetSafe T C h H) (C.toBits (T.mach.labelAddr h p.1.1))
        (targetCallPreRo T C h ro (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 nX (TargetSafe T C h H)))
    (hext_uniq : (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined h g)
    (htables : T.TablesOk h tables) (hro : T.RoAddrOk h ro)
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined h f.name ∧ T.FnSpecRo h ro f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX :=
  cert.fnSpecRo h ro Γ k₀ hc hu hnd hwf hwp (cptrRo_table_to_extCallees C hcptrs)
    hext_uniq hexits htables hro hf

/-- Bidirectional `LinkedCertTablesRo` bridge: consume SLRO XCAP external `cptr` callees and
export any compiled function `f ∈ mod.fns` back as an SLRO XCAP `cptr`. -/
theorem linkedCertTablesRo_to_cptr {T : Target} [PostPairOkTablesRo T] (C : AddrCodec T)
    {mod : Module} {tables : List CallTable} {ext₀ : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCertTablesRo T mod tables ext₀ exits nX maxBound)
    (h : T.mach.Host) (ro : RoState) (Γ : Env) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hnd : (mod.fns.map Fn.name).Nodup)
    (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wpRo ro Γ f.body xs m Q X)
    (hcptrs : ∀ p ∈ ext₀, ∀ (H : T.mach.State → Prop),
      cptr (TargetSafe T C h H) (C.toBits (T.mach.labelAddr h p.1.1))
        (targetCallPreRo T C h ro (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 nX (TargetSafe T C h H)))
    (hext_uniq : (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined h g)
    (htables : T.TablesOk h tables) (hro : T.RoAddrOk h ro)
    {f : Fn} (hf : f ∈ mod.fns)
    {Ψ : CodeSpec T.mach.MData} {H : T.mach.State → Prop} (hcl : TargetClosed T C h Ψ H) :
    T.Defined h f.name ∧
      cptr Ψ (C.toBits (T.mach.labelAddr h f.name))
        (targetCallPreRo T C h ro (Γ f.name f.as f.rs) (cert.bound f.name) nX Ψ) :=
  let ⟨hdef, hfn⟩ := linkedCertTablesRo_fnSpecRo_of_cptr_ext C cert h ro Γ k₀ hc hu hnd hwf hwp
    hcptrs hext_uniq hexits htables hro hf
  ⟨hdef, fnSpecRo_to_cptr C hfn hcl⟩

/-- `ModuleOkRo` convenience wrapper for `linkedCertTablesRo_to_cptr`. -/
theorem linkedCertTablesRo_moduleOkRo_to_cptr {T : Target} [PostPairOkTablesRo T] (C : AddrCodec T)
    {mod : Module} {tables : List CallTable} {ext₀ : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCertTablesRo T mod tables ext₀ exits nX maxBound)
    (h : T.mach.Host) (ro : RoState) (Γ : RoState → Env)
    (hMod : ModuleOkRo Γ mod) (hconf : RoState.Conforms mod ro) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hcptrs : ∀ p ∈ ext₀, ∀ (H : T.mach.State → Prop),
      cptr (TargetSafe T C h H) (C.toBits (T.mach.labelAddr h p.1.1))
        (targetCallPreRo T C h ro (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 nX (TargetSafe T C h H)))
    (hext_uniq : (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined h g)
    (htables : T.TablesOk h tables) (hro : T.RoAddrOk h ro)
    {f : Fn} (hf : f ∈ mod.fns)
    {Ψ : CodeSpec T.mach.MData} {H : T.mach.State → Prop} (hcl : TargetClosed T C h Ψ H) :
    T.Defined h f.name ∧
      cptr Ψ (C.toBits (T.mach.labelAddr h f.name))
        (targetCallPreRo T C h ro (Γ ro f.name f.as f.rs) (cert.bound f.name) nX Ψ) :=
  let ⟨hdef, hfn⟩ := cert.fnSpecRo_of_moduleOkRo h ro Γ hMod hconf k₀ hc hu
    (cptrRo_table_to_extCallees C hcptrs) hext_uniq hexits htables hro hf
  ⟨hdef, fnSpecRo_to_cptr C hfn hcl⟩

end LeanQbe.T.Xcap

end
