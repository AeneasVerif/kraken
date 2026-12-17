/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Spec.VEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.Typing
public import LeanQbe.T.Examples.LeanKernel.Spec.TrExpr
public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TcLowerDeepInv` `Infer` Core Contracts & Direct Proofs (`UnivTcInferCoreWpDefs`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) core definitions, separation-logic CPS combinators, and
direct unframed/framed proofs (`inst1_app_sound_of_lower`, `inst1_let_sound_of_lower`,
`infer_const_realizes_of_lower`) supporting `SingleFile/UnivTcInferCoreWp{Binders,}.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcInferCoreWpDefs leaked arch imports: {arch.toList}"

public section

theorem ext_mem_by_anyI (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

theorem cCall_extSub {Γext Γc : Env} (hext : ExtSub Γext Γc)
    {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall Γc nm as bs xs cont m :=
  cCall_intro (hext (Extern.mk nm as bs) (ext_mem_by_anyI _ hex) xs m cont _ h)

end

local macro "ecallI" hsub:ident h:term : tactic =>
  `(tactic| (refine cCall_extSub $hsub ($h) (by decide)))

public section

/-! ## 1. `UnivHeapDen` `LevelEquivDen`, `u64VecMem`, & CIC Inversion / Projection Metatheory -/

/-- Concrete `LkTcDen` backed by `SingleFile.UnivHeapDen.LkConcreteHeapDen` closed under
`LkExprLevelEquiv lpsDecl` and `LkLevelEquivIn lpsDecl`. -/
@[expose] def toLevelEquivTcDen {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (lpsDecl : List LkName) (Reach : LkHeapMap → Prop) : LkTcDen where
  expr  := fun p e  => ∃ H e0, Reach H ∧ D.denExpr H p e0 ∧ LkExprLevelEquiv lpsDecl e0 e
  level := fun p u  => ∃ H u0, Reach H ∧ D.denLevel H p u0 ∧ LkLevelEquivIn lpsDecl u0 u
  lit   := fun p l  => ∃ H, Reach H ∧ D.denLit H p l
  lps   := fun p xs => ∃ H, Reach H ∧ D.denLps H p xs
  name  := fun p nm => ∃ H, Reach H ∧ D.denName H p nm
  nat   := fun p n  => ∃ H, Reach H ∧ D.denNat H p n

theorem toLevelEquivTcDen_of_union {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (lpsDecl : List LkName) (Reach : LkHeapMap → Prop) :
    TcDenLe (D.toTcDenUnion Reach) (toLevelEquivTcDen D lpsDecl Reach) where
  expr_le  := fun _ e ⟨H, hR, hE⟩ => ⟨H, e, hR, hE, lkExprLevelEquiv_refl lpsDecl e⟩
  level_le := fun _ u ⟨H, hR, hU⟩ => ⟨H, u, hR, hU, lkLevelEquivIn_refl lpsDecl u⟩
  lit_le   := fun _ _ h => h
  lps_le   := fun _ _ h => h
  name_le  := fun _ _ h => h
  nat_le   := fun _ _ h => h

theorem toLevelEquivTcDen_expr_closed {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {lpsDecl : List LkName} {Reach : LkHeapMap → Prop} {p : BitVec 64} {e1 e2 : LkExpr}
    (h1 : (toLevelEquivTcDen D lpsDecl Reach).expr p e1) (heq : LkExprLevelEquiv lpsDecl e1 e2) :
    (toLevelEquivTcDen D lpsDecl Reach).expr p e2 :=
  let ⟨H, e0, hR, hE, h01⟩ := h1; ⟨H, e0, hR, hE, lkExprLevelEquiv_trans h01 heq⟩

theorem toLevelEquivTcDen_sort_closed {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {lpsDecl : List LkName} {Reach : LkHeapMap → Prop} {p : BitVec 64} {u1 u2 : LkLevel}
    {u2' : VLevel} (h1 : (toLevelEquivTcDen D lpsDecl Reach).expr p (.sort u1))
    (heval : ∀ ρ, u1.eval ρ = u2.eval ρ) (hlu2 : lkLevelToVLevel lpsDecl u2 = some u2') :
    (toLevelEquivTcDen D lpsDecl Reach).expr p (.sort u2) :=
  toLevelEquivTcDen_expr_closed D h1 (.sort (Or.inr ⟨heval, u2', hlu2⟩))

theorem toLevelEquivTcDen_mdata_le {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {lpsDecl : List LkName} {Reach : LkHeapMap → Prop} {M : Nat}
    (hM : ∀ H p e, Reach H → D.denExpr H p e → lkMDataDepth e ≤ M)
    {p : BitVec 64} {e : LkExpr} (h : (toLevelEquivTcDen D lpsDecl Reach).expr p e) :
    lkMDataDepth e ≤ M := by
  rcases h with ⟨H, e0, hR, hE, heq⟩; rw [← lkExprLevelEquiv_mdataDepth heq]; exact hM H p e0 hR hE

/-- Exact spatial footprint of a `ScopedObjVec` / `ScopedU64Vec` buffer `(data, sz, cap)` holding
`ptrs` in its initialized prefix and `cap - sz` uninitialized 8-byte slots in its slack tail. -/
@[expose] def u64VecMem (data sz cap : BitVec 64) (ptrs : List (BitVec 64)) : Mem 64 → Prop :=
  if cap = 0#64 then
    fun m => data = 0#64 ∧ sz = 0#64 ∧ ptrs = [] ∧ emp m
  else
    fun m =>
      data ≠ 0#64 ∧ ptrs.length = sz.toNat ∧ sz.toNat ≤ cap.toNat ∧ cap.toNat * 8 < 2 ^ 64 ∧
      (array64 data ptrs ⋆ region (data + sz * 8#64) ((cap.toNat - sz.toNat) * 8)) m

theorem u64VecMem_empty_intro {P : Mem 64 → Prop} {m : Mem 64} (h : P m) :
    (P ⋆ u64VecMem 0#64 0#64 0#64 []) m := by
  have he : (P ⋆ emp) m := by rwa [sep_emp]
  exact sep_mono_r (fun _ h0 => by simp [u64VecMem, h0]) he

theorem u64VecMem_getElem_cell {data sz cap : BitVec 64} {ptrs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} (h : (u64VecMem data sz cap ptrs ⋆ F) m)
    {i : BitVec 64} (hlt : i.toNat < ptrs.length) :
    ∃ R, (cell64 (data + i * 8#64) ptrs[i.toNat] ⋆ R) m := by
  have hne : cap ≠ 0#64 := by
    intro hc; rcases sep_iff.mp h with ⟨_, _, _, _, hv, _⟩
    simp only [u64VecMem, hc, ↓reduceIte] at hv; rw [hv.2.2.1] at hlt; cases hlt
  obtain ⟨m1, m2, hu, hd, hv, hF⟩ := sep_iff.mp h
  simp only [u64VecMem, hne, ↓reduceIte] at hv
  rcases hv with ⟨_, hlen, hle, hcap8, harr⟩
  have h1 : (array64 data ptrs ⋆ (region (data + sz * 8#64) ((cap.toNat - sz.toNat) * 8) ⋆ F)) m :=
    by rw [← sep_assoc]; exact sep_iff.mpr ⟨m1, m2, hu, hd, harr, hF⟩
  have haux : ∀ (xs : List (BitVec 64)) (base : BitVec 64) (R : Mem 64 → Prop) (mx : Mem 64),
      (array64 base xs ⋆ R) mx → ∀ (k : Nat) (hk : k < xs.length),
        ∃ R', (cell64 (base + BitVec.ofNat 64 (k * 8)) xs[k] ⋆ R') mx := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _ hk; exact absurd hk (Nat.not_lt_zero _)
    | cons x rest ih =>
      intro base R mx hmx k hk
      rw [array64_cons, sep_assoc] at hmx
      cases k with
      | zero => exact ⟨_, by simpa using hmx⟩
      | succ j =>
        rw [sep_comm (cell64 base x), sep_assoc] at hmx
        obtain ⟨R', hR'⟩ :=
          ih (base + 8#64) (R ⋆ cell64 base x) mx hmx j (Nat.lt_of_succ_lt_succ hk)
        have ha : base + 8#64 + BitVec.ofNat 64 (j * 8) =
            base + BitVec.ofNat 64 ((j + 1) * 8) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
        rw [ha] at hR'; exact ⟨R', hR'⟩
  obtain ⟨R', hR'⟩ := haux ptrs data _ m h1 i.toNat hlt
  have hmul : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (8 : Nat) % 2 ^ 64 = 8 by decide, Nat.mod_eq_of_lt (by omega)]
  rw [hmul]; exact ⟨R', hR'⟩

private theorem array64_snoc (base : BitVec 64) (xs : List (BitVec 64)) (x : BitVec 64)
    (hfit : xs.length * 8 < 2 ^ 64) :
    (array64 base xs ⋆ cell64 (base + BitVec.ofNat 64 (xs.length * 8)) x) =
      array64 base (xs ++ [x]) := by
  induction xs generalizing base with
  | nil => simp [array64_cons, array64_nil, emp_sep, sep_emp]
  | cons a rest ih =>
    simp only [List.cons_append, array64_cons, List.length_cons] at hfit ⊢
    rw [sep_assoc]
    have ha : base + BitVec.ofNat 64 ((rest.length + 1) * 8) =
        base + 8 + BitVec.ofNat 64 (rest.length * 8) := by
      rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [ha, ih (base + 8) (by omega)]

theorem u64VecMem_push_write {data sz cap o : BitVec 64} {ptrs : List (BitVec 64)}
    {P : Mem 64 → Prop} {m : Mem 64} (hne : sz ≠ cap) (h : (P ⋆ u64VecMem data sz cap ptrs) m) :
    ∃ (old : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (data + sz * 8#64) old ⋆ R) m ∧
      ∀ m', (cell64 (data + sz * 8#64) o ⋆ R) m' →
        (P ⋆ u64VecMem data (sz + 1#64) cap (ptrs ++ [o])) m' := by
  have hc0 : cap ≠ 0#64 := by
    intro hc; rcases sep_iff.mp h with ⟨_, _, _, _, _, hv⟩
    simp only [u64VecMem, hc, ↓reduceIte] at hv; exact hne (hv.2.1.trans hc.symm)
  obtain ⟨mP, mV, hu, hd, hP, hv⟩ := sep_iff.mp h
  simp only [u64VecMem, hc0, ↓reduceIte] at hv
  rcases hv with ⟨hd0, hlen, hle, hcap8, harr⟩
  have hlt : sz.toNat < cap.toNat := by
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · exact absurd (BitVec.eq_of_toNat_eq heq) hne
    · exact hlt
  have hsum : 8 + (cap.toNat - (sz.toNat + 1)) * 8 = (cap.toNat - sz.toNat) * 8 := by omega
  have hsplit : region (data + sz * 8#64) ((cap.toNat - sz.toNat) * 8) =
      (region (data + sz * 8#64) 8 ⋆
       region (data + sz * 8#64 + 8#64) ((cap.toNat - (sz.toNat + 1)) * 8)) :=
    (region_merge_eq hsum (by omega)).symm
  rw [hsplit] at harr
  let A := array64 data ptrs
  let R1 := region (data + sz * 8#64) 8
  let R2 := region (data + sz * 8#64 + 8#64) ((cap.toNat - (sz.toNat + 1)) * 8)
  have hcomb : (R1 ⋆ (Eq mP ⋆ (A ⋆ R2))) m := by
    have t : (Eq mP ⋆ (A ⋆ (R1 ⋆ R2))) m := sep_iff.mpr ⟨mP, mV, hu, hd, rfl, harr⟩
    rw [sep_comm R1 R2, ← sep_assoc A R2 R1, sep_comm (A ⋆ R2) R1,
      ← sep_assoc (Eq mP) R1, sep_comm (Eq mP) R1, sep_assoc R1 (Eq mP)] at t; exact t
  obtain ⟨old, hcell⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) hcomb)
  refine ⟨old, _, hcell, fun m' hm' => ?_⟩
  have hsz1 : (sz + 1#64).toNat = sz.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hmul : sz * 8#64 = BitVec.ofNat 64 (ptrs.length * 8) := by
    rw [hlen]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (8 : Nat) % 2 ^ 64 = 8 by decide, Nat.mod_eq_of_lt (by omega)]
  have hmul1 : (sz + 1#64) * 8#64 = sz * 8#64 + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hsz1, BitVec.toNat_add, BitVec.toNat_mul,
      show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hm2 : (Eq mP ⋆ ((A ⋆ cell64 (data + sz * 8#64) o) ⋆ R2)) m' := by
    rw [← sep_assoc (cell64 _ o), sep_comm (cell64 _ o) (Eq mP), sep_assoc (Eq mP),
      ← sep_assoc (cell64 _ o) A, sep_comm (cell64 _ o) A] at hm'; exact hm'
  dsimp only [A, R2] at hm2
  rw [BitVec.add_assoc data (sz * 8#64) 8#64, ← hmul1, hmul, array64_snoc data ptrs o (by omega),
    ← hsz1] at hm2
  obtain ⟨mA, mB, hu', hd', rfl, hV'⟩ := sep_iff.mp hm2
  refine sep_iff.mpr ⟨mP, mB, hu', hd', hP, ?_⟩
  simp only [u64VecMem, hc0, ↓reduceIte]
  exact ⟨hd0, by simp [hlen, hsz1], by omega, hcap8, hV'⟩

/-- Declarative CIC typing inversion & metatheory bundle extending `EngineWpFullCic.TcEnvMeta`. -/
structure TcInferCicMeta (env : SpecVEnv) (lkenv : LkEnv)
    (denE : BitVec 64 → LkExpr → Prop) : Prop extends TcEnvMeta env lkenv denE where
  hasType_isType : ∀ {U Γ e T}, env.CtxWF U Γ →
    env.HasType U Γ e T → ∃ u, env.HasType U Γ T (.sort u)
  lam_inv : ∀ {U Γ A b T}, env.CtxWF U Γ → env.HasType U Γ (.lam A b) T →
    ∃ u B, env.HasType U Γ A (.sort u) ∧ env.HasType U (A :: Γ) b B
  forallE_inv : ∀ {U Γ A B T}, env.CtxWF U Γ → env.HasType U Γ (.forallE A B) T →
    ∃ u v, env.HasType U Γ A (.sort u) ∧ env.HasType U (A :: Γ) B (.sort v)
  app_inv : ∀ {U Γ f a T}, env.CtxWF U Γ → env.HasType U Γ (.app f a) T →
    ∃ A B, env.HasType U Γ f (.forallE A B) ∧ env.HasType U Γ a A
  pi_inj : ∀ {U Γ A1 A2 B1 B2 u}, env.CtxWF U Γ →
    env.IsDefEq U Γ (.forallE A1 B1) (.forallE A2 B2) (.sort u) →
    (∃ uA, env.IsDefEq U Γ A1 A2 (.sort uA)) ∧ (∃ uB, env.IsDefEq U (A1 :: Γ) B1 B2 (.sort uB))
  type_uniq : ∀ {U Γ e T1 T2}, env.CtxWF U Γ →
    env.HasType U Γ e T1 → env.HasType U Γ e T2 → ∃ u, env.IsDefEq U Γ T1 T2 (.sort u)

/-- Forward field-prefix witness tracking `curIdx` projection field steps from `rFields` to `r`. -/
inductive TrProjFieldPrefix (env : SpecVEnv) (U : Nat) (Γ : List VExpr)
    (I : VName) (ls : List VLevel) (params : List VExpr) (e' : VExpr)
    (isRec : Bool) (nfields : Nat) (isPropType : Prop) :
    VExpr → Nat → VExpr → Prop where
  | zero {r : VExpr} : TrProjFieldPrefix env U Γ I ls params e' isRec nfields isPropType r 0 r
  | stepNonDep {r0 r dom body : VExpr} {k : Nat} {u : VLevel} :
      TrProjFieldPrefix env U Γ I ls params e' isRec nfields isPropType r0 k r →
      env.IsDefEq U Γ r (.forallE dom body) (.sort u) → body.hasBVar 0 = false →
      TrProjFieldPrefix env U Γ I ls params e' isRec nfields isPropType r0 (k + 1)
        (body.inst (.sort .zero) 0)
  | stepDep {r0 r dom body projCur : VExpr} {k : Nat} {u s : VLevel} :
      TrProjFieldPrefix env U Γ I ls params e' isRec nfields isPropType r0 k r →
      env.IsDefEq U Γ r (.forallE dom body) (.sort u) → body.hasBVar 0 = true →
      env.HasType U Γ dom (.sort s) → (isPropType → env.HasType U Γ dom (.sort .zero)) →
      IsRecProjApp env U Γ I ls params [] e' isRec nfields k s projCur dom →
      TrProjFieldPrefix env U Γ I ls params e' isRec nfields isPropType r0 (k + 1)
        (body.inst projCur 0)

theorem trProjFieldPrefix_to_fields {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {I : VName} {ls : List VLevel} {params : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields : Nat} {isPropType : Prop} {r0 r : VExpr} {k : Nat}
    {projE projTy : VExpr}
    (hp : TrProjFieldPrefix env U Γ I ls params e' isRec nfields isPropType r0 k r) :
    ∀ {rem : Nat},
      TrProjFields env U Γ I ls params [] e' isRec nfields isPropType r k rem projE projTy →
      TrProjFields env U Γ I ls params [] e' isRec nfields isPropType r0 0 (k + rem)
        projE projTy := by
  induction hp with
  | zero => intro _ hf; simpa using hf
  | stepNonDep _ hdeq hnb ih =>
    intro rem hf; simpa [Nat.add_assoc, Nat.add_comm 1] using
      ih (rem := rem + 1) (TrProjFields.stepNonDep hdeq hnb hf)
  | stepDep _ hdeq hb hdom hguard hrec ih =>
    intro rem hf; simpa [Nat.add_assoc, Nat.add_comm 1] using
      ih (rem := rem + 1) (TrProjFields.stepDep hdeq hb hdom hguard hrec hf)

/-- Forward parameter-peeling prefix matching `leanTcInferProjParamsLoop`. -/
inductive TrProjPeelPrefix (env : SpecVEnv) (U : Nat) (Γ : List VExpr) :
    VExpr → List VExpr → VExpr → Prop where
  | nil {r : VExpr} : TrProjPeelPrefix env U Γ r [] r
  | snoc {r0 r dom body p : VExpr} {ps : List VExpr} {u : VLevel} :
      TrProjPeelPrefix env U Γ r0 ps r → env.IsDefEq U Γ r (.forallE dom body) (.sort u) →
      env.HasType U Γ p dom → TrProjPeelPrefix env U Γ r0 (ps ++ [p]) (body.inst p 0)

private theorem trProjPeelPrefix_to_peel_aux {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {r0 r : VExpr} {ps : List VExpr} (h : TrProjPeelPrefix env U Γ r0 ps r) :
    ∀ {ps2 rOut2}, TrProjPeelParams env U Γ r ps2 rOut2 →
      TrProjPeelParams env U Γ r0 (ps ++ ps2) rOut2 := by
  induction h with
  | nil => intro _ _ h2; exact h2
  | snoc _ hdeq hp ih =>
    intro _ _ h2; rw [List.append_assoc, List.singleton_append]; exact ih (.cons hdeq hp h2)

theorem trProjPeelPrefix_to_peelParams {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {r0 r : VExpr} {ps : List VExpr} (h : TrProjPeelPrefix env U Γ r0 ps r) :
    TrProjPeelParams env U Γ r0 ps r := by
  simpa using trProjPeelPrefix_to_peel_aux h .nil

/-- Environment & `hasProjections` invariant matching `TrEnv' lkenv env` plus Lean `4.38.0`
`Env/Inductive.lean:1880-1889` `init_projs_eta` validation invariants. -/
structure TcEnvProjMeta (env : SpecVEnv) (lkenv : LkEnv) : Prop where
  trEnv : TrEnv' lkenv env
  const_proj_instL : ∀ {ps lps : List LkName} {us : List LkLevel} {us' : List VLevel},
    us.length = ps.length → lkLevelsToVLevels lps us = some us' →
    TrProjInstLSafe env lkenv ps.length lps.length us'
  hasProj_wf : ∀ {sn iv},
    lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
    ∃ (cNm : LkName) (cv : LkConstructorVal) (cci : VConstant),
      iv.ctors = [cNm] ∧ iv.numIndices = 0 ∧ lkenv.find? cNm = some (.ctorInfo cv) ∧
      cv.induct = sn ∧ cv.numParams = iv.numParams ∧
      env.constants (lkNameToVName cNm) = some cci ∧ TrConstVal env lkenv cv.toConstantVal cci
  hasProj_param_wellTyped : ∀ {U Γ sn iv ls params uTy},
    env.CtxWF U Γ → lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
    params.length = iv.numParams →
    env.HasType U Γ (VExpr.apps (.const (lkNameToVName sn) ls) params) (.sort uTy) →
    ∀ {cNm cv cci}, iv.ctors = [cNm] → lkenv.find? cNm = some (.ctorInfo cv) →
      env.constants (lkNameToVName cNm) = some cci → ls.length = cci.uvars → (∀ l ∈ ls, l.WF U) →
      ∀ (i : Nat) (_hi : i < params.length) (r dom body : VExpr) (u : VLevel),
        TrProjPeelParams env U Γ (cci.type.instL ls) (params.take i) r →
        env.IsDefEq U Γ r (.forallE dom body) (.sort u) → env.HasType U Γ params[i] dom
  hasProj_field_rec : ∀ {U Γ sn iv cNm cv cci ls params e' eTy uTy rFields curIdx r dom body u},
    env.CtxWF U Γ → lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
    iv.ctors = [cNm] → lkenv.find? cNm = some (.ctorInfo cv) →
    env.constants (lkNameToVName cNm) = some cci → ls.length = cci.uvars → (∀ l ∈ ls, l.WF U) →
    params.length = iv.numParams → env.HasType U Γ e' eTy →
    env.IsDefEq U Γ eTy (VExpr.apps (.const (lkNameToVName sn) ls) params) (.sort uTy) →
    TrProjPeelParams env U Γ (cci.type.instL ls) params rFields →
    TrProjFieldPrefix env U Γ (lkNameToVName sn) ls params e' iv.isRec cv.numFields
      uTy.IsZero rFields curIdx r →
    env.IsDefEq U Γ r (.forallE dom body) (.sort u) →
    curIdx < cv.numFields ∧
    ∃ s projE, env.HasType U Γ dom (.sort s) ∧ (uTy.IsZero → env.HasType U Γ dom (.sort .zero)) ∧
      IsRecProjApp env U Γ (lkNameToVName sn) ls params [] e' iv.isRec cv.numFields
        curIdx s projE dom

/-! ## 2. Exact Verbatim `TcLowerDeepInferPart` & Framed `TcLowerDeepInferFramed` -/

/-- Unframed cyclic `lean__tc_infer_type_core` hypothesis over variable `Δ'`. -/
abbrev TcInferCoreHyp (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (lps : List LkName) (rt : BitVec 64) : Prop :=
  ∀ {Δ' e' io' eE' m' Q'}, inv Δ' lps k m' → den.expr e' eE' →
    TcInferPre env lkenv lps Δ' io' eE' →
    (∀ ok r err m'', inv Δ' lps k m'' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ' eE' r) → Q' (ok, r, err, ()) m'') →
    Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q' (fun _ _ _ _ => False)

/-- Unframed cyclic `lk_tc_ensure_sort_core` hypothesis over variable `Δ'`. -/
abbrev TcEnsureSortHyp (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (lps : List LkName) : Prop :=
  ∀ {Δ' e' v' s w m' Q'}, inv Δ' lps k m' →
    denVOf env lkenv lps den.expr Δ' e' v' → env.HasType lps.length Δ'.toVCtx v' (.sort w) →
    (∀ r m'', inv Δ' lps k m'' →
      (r ≠ 0#64 → ∃ uE u', den.expr r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
        env.IsDefEq lps.length Δ'.toVCtx v' (.sort u') (.sort w)) → Q' (r, ()) m'') →
    Γc "lk_tc_ensure_sort_core" t3 t1 (tc, e', s, ()) m' Q' (fun _ _ _ _ => False)

/-- Unframed cyclic `lk_tc_ensure_pi_core` hypothesis at fixed `Δ`. -/
abbrev TcEnsurePiHyp (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {e' v' s w m' Q'}, inv Δ lps k m' →
    denVOf env lkenv lps den.expr Δ e' v' → env.HasType lps.length Δ.toVCtx v' (.sort w) →
    (∀ r m'', inv Δ lps k m'' →
      (r ≠ 0#64 → ∃ nm domE bodyE bi A B,
        den.expr r (.forallE nm domE bodyE bi) ∧
        TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
        env.IsDefEq lps.length Δ.toVCtx v' (.forallE A B) (.sort w)) → Q' (r, ()) m'') →
    Γc "lk_tc_ensure_pi_core" t3 t1 (tc, e', s, ()) m' Q' (fun _ _ _ _ => False)

/-- Unframed cyclic `lk_tc_is_def_eq` hypothesis over variable `Δ'`. -/
abbrev TcIsDefEqHyp (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (lps : List LkName) : Prop :=
  ∀ {Δ' t s t' s' A m' Q'}, inv Δ' lps k m' →
    denVOf env lkenv lps den.expr Δ' t t' → denVOf env lkenv lps den.expr Δ' s s' →
    env.HasType lps.length Δ'.toVCtx t' A → (∃ Ts, env.HasType lps.length Δ'.toVCtx s' Ts) →
    (∀ res m'', inv Δ' lps k m'' →
      (res = 1#32 → env.IsDefEq lps.length Δ'.toVCtx t' s' A) → Q' (res, ()) m'') →
    Γc "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m' Q' (fun _ _ _ _ => False)

/-- Unframed cyclic `lk_tc_whnf` hypothesis at fixed `Δ`. -/
abbrev TcWhnfHyp (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {e' v' A m' Q'}, inv Δ lps k m' →
    denVOf env lkenv lps den.expr Δ e' v' → env.HasType lps.length Δ.toVCtx v' A →
    (∀ r m'', inv Δ lps k m'' →
      (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx v' r' A) → Q' (r, ()) m'') →
    Γc "lk_tc_whnf" t2 t1 (tc, e', ()) m' Q' (fun _ _ _ _ => False)

/-- Framed cyclic `lean__tc_infer_type_core` hypothesis over variable `Δ'`. -/
abbrev TcInferCoreHypF (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (lps : List LkName) (rt : BitVec 64) : Prop :=
  ∀ {Δ' e' io' eE' m' Q'} {F' : Mem 64 → Prop}, (inv Δ' lps k ⋆ F') m' → den.expr e' eE' →
    TcInferPre env lkenv lps Δ' io' eE' →
    (∀ ok r err m'', (inv Δ' lps k ⋆ F') m'' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ' eE' r) → Q' (ok, r, err, ()) m'') →
    Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q' (fun _ _ _ _ => False)

/-- Framed cyclic `lk_tc_ensure_sort_core` hypothesis over variable `Δ'`. -/
abbrev TcEnsureSortHypF (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (lps : List LkName) : Prop :=
  ∀ {Δ' e' v' s w m' Q'} {F' : Mem 64 → Prop}, (inv Δ' lps k ⋆ F') m' →
    denVOf env lkenv lps den.expr Δ' e' v' → env.HasType lps.length Δ'.toVCtx v' (.sort w) →
    (∀ r m'', (inv Δ' lps k ⋆ F') m'' →
      (r ≠ 0#64 → ∃ uE u', den.expr r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
        env.IsDefEq lps.length Δ'.toVCtx v' (.sort u') (.sort w)) → Q' (r, ()) m'') →
    Γc "lk_tc_ensure_sort_core" t3 t1 (tc, e', s, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed cyclic `lk_tc_ensure_pi_core` hypothesis at fixed `Δ`. -/
abbrev TcEnsurePiHypF (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {e' v' s w m' Q'} {F' : Mem 64 → Prop}, (inv Δ lps k ⋆ F') m' →
    denVOf env lkenv lps den.expr Δ e' v' → env.HasType lps.length Δ.toVCtx v' (.sort w) →
    (∀ r m'', (inv Δ lps k ⋆ F') m'' →
      (r ≠ 0#64 → ∃ nm domE bodyE bi A B,
        den.expr r (.forallE nm domE bodyE bi) ∧
        TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
        env.IsDefEq lps.length Δ.toVCtx v' (.forallE A B) (.sort w)) → Q' (r, ()) m'') →
    Γc "lk_tc_ensure_pi_core" t3 t1 (tc, e', s, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed cyclic `lk_tc_is_def_eq` hypothesis over variable `Δ'`. -/
abbrev TcIsDefEqHypF (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (lps : List LkName) : Prop :=
  ∀ {Δ' t s t' s' A m' Q'} {F' : Mem 64 → Prop}, (inv Δ' lps k ⋆ F') m' →
    denVOf env lkenv lps den.expr Δ' t t' → denVOf env lkenv lps den.expr Δ' s s' →
    env.HasType lps.length Δ'.toVCtx t' A → (∃ Ts, env.HasType lps.length Δ'.toVCtx s' Ts) →
    (∀ res m'', (inv Δ' lps k ⋆ F') m'' →
      (res = 1#32 → env.IsDefEq lps.length Δ'.toVCtx t' s' A) → Q' (res, ()) m'') →
    Γc "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m' Q' (fun _ _ _ _ => False)

/-- Framed cyclic `lk_tc_whnf` hypothesis at fixed `Δ`. -/
abbrev TcWhnfHypF (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {e' v' A m' Q'} {F' : Mem 64 → Prop}, (inv Δ lps k ⋆ F') m' →
    denVOf env lkenv lps den.expr Δ e' v' → env.HasType lps.length Δ.toVCtx v' A →
    (∀ r m'', (inv Δ lps k ⋆ F') m'' →
      (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx v' r' A) → Q' (r, ()) m'') →
    Γc "lk_tc_whnf" t2 t1 (tc, e', ()) m' Q' (fun _ _ _ _ => False)

/-- Exact verbatim `Infer` + `instantiate1` (`8`-field) partition of
`EngineWpFullCic2.TcLowerDeepInv` owned by Wave-B Worker `SF-2b1`. -/
structure TcLowerDeepInferPart (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcDen) (Γext : Env) : Prop where
  infer_const_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e nm ls io m Q}, inv Δ lps k m → den.expr e (.const nm ls) →
    TcInferPre env lkenv lps Δ io (.const nm ls) →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.const nm ls) r) → Q (ok, r, err, ()) m') →
    leanTcInferConstantSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  infer_lambda_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e0 io nm dom body bi m Q}, inv Δ lps k m →
    den.expr e0 (.lam nm dom body bi) → TcInferPre env lkenv lps Δ io (.lam nm dom body bi) →
    TcInferCoreHyp env lkenv tc inv den Γc k lps rt →
    TcEnsureSortHyp env lkenv tc inv den Γc k lps →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.lam nm dom body bi) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferLambdaSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_pi_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e0 io nm dom body bi m Q}, inv Δ lps k m →
    den.expr e0 (.forallE nm dom body bi) →
    TcInferPre env lkenv lps Δ io (.forallE nm dom body bi) →
    TcInferCoreHyp env lkenv tc inv den Γc k lps rt →
    TcEnsureSortHyp env lkenv tc inv den Γc k lps →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.forallE nm dom body bi) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferPiSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_app_io_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e fE aE m Q}, inv Δ lps k m → den.expr e (.app fE aE) →
    TcInferPre env lkenv lps Δ true (.app fE aE) →
    (∀ {e' eE' m' Q'}, inv Δ lps k m' → den.expr e' eE' → TcInferPre env lkenv lps Δ true eE' →
      (∀ ok r err m'', inv Δ lps k m'' →
        (ok = true → TcInferPost env lkenv lps den.expr Δ eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', true, ()) m' Q'
        (fun _ _ _ _ => False)) →
    TcEnsurePiHyp env lkenv tc inv den Γc k Δ lps →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.app fE aE) r) → Q (ok, r, err, ()) m') →
    leanTcInferAppSpec Γc (rt, tc, e, true, ()) m Q (fun _ _ _ _ => False)
  infer_let_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e0 io nm ty val body nd m Q}, inv Δ lps k m →
    den.expr e0 (.letE nm ty val body nd) →
    TcInferPre env lkenv lps Δ io (.letE nm ty val body nd) →
    TcInferCoreHyp env lkenv tc inv den Γc k lps rt →
    TcEnsureSortHyp env lkenv tc inv den Γc k lps →
    TcIsDefEqHyp env lkenv tc inv den Γc k lps →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.letE nm ty val body nd) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferLetSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_proj_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e io sn idx pe m Q}, inv Δ lps k m →
    den.expr e (.proj sn idx pe) → TcInferPre env lkenv lps Δ io (.proj sn idx pe) →
    (∀ {e' io' eE' m' Q'}, inv Δ lps k m' → den.expr e' eE' →
      TcInferPre env lkenv lps Δ io' eE' →
      (∀ ok r err m'', inv Δ lps k m'' →
        (ok = true → TcInferPost env lkenv lps den.expr Δ eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q'
        (fun _ _ _ _ => False)) →
    TcWhnfHyp env lkenv tc inv den Γc k Δ lps →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.proj sn idx pe) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferProjSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  inst1_app_sound : ∀ Δ lps k rt fb arg nm domE bodyE bi fE aE f' a' A' A2' B' u m (Q : Post t1),
    inv Δ lps k m → den.expr fb bodyE → den.expr arg aE →
    TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A' B') →
    TrExprS env lkenv lps Δ fE f' → TrExprS env lkenv lps Δ aE a' →
    env.HasType lps.length Δ.toVCtx f' (.forallE A' B') →
    env.HasType lps.length Δ.toVCtx a' A2' →
    env.IsDefEq lps.length Δ.toVCtx A2' A' (.sort u) →
    (∀ res m', inv Δ lps k m' →
      (res ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ (.app fE aE) res) → Q (res, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, fb, arg, ()) m Q (fun _ _ _ _ => False)
  inst1_let_sound : ∀ Δ lps k rt lb lv nm ty val body nd e' A m (Q : Post t1),
    inv Δ lps k m → den.expr lb body → den.expr lv val →
    TrExprS env lkenv lps Δ (.letE nm ty val body nd) e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ res m', inv Δ lps k m' →
      (res ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ res r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (res, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, lb, lv, ()) m Q (fun _ _ _ _ => False)

/-- Definitional compatibility proof: `TcLowerDeepInv` projects directly to
`TcLowerDeepInferPart`. -/
theorem tcLowerDeepInferPart_of_deepInv {env lkenv tc inv den Γext}
    (h : TcLowerDeepInv env lkenv tc inv den Γext) :
    TcLowerDeepInferPart env lkenv tc inv den Γext where
  infer_const_realizes  := h.infer_const_realizes
  infer_lambda_realizes := h.infer_lambda_realizes
  infer_pi_realizes     := h.infer_pi_realizes
  infer_app_io_realizes := h.infer_app_io_realizes
  infer_let_realizes    := h.infer_let_realizes
  infer_proj_realizes   := h.infer_proj_realizes
  inst1_app_sound       := h.inst1_app_sound
  inst1_let_sound       := h.inst1_let_sound

/-- Separation-logic framed counterpart of `TcLowerDeepInferPart`: preserves any separated
stack-frame buffer predicate `F : Mem 64 → Prop` across cyclic callees and requires
`e0.structLooseBVarRange = 0` on `infer_{lambda,pi,let}` (matching `Infer.lean:487`). -/
structure TcLowerDeepInferFramed (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcDen) (Γext : Env) : Prop where
  infer_const_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e nm ls io m Q} {F : Mem 64 → Prop}, (inv Δ lps k ⋆ F) m →
    den.expr e (.const nm ls) → TcInferPre env lkenv lps Δ io (.const nm ls) →
    (∀ ok r err m', (inv Δ lps k ⋆ F) m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.const nm ls) r) → Q (ok, r, err, ()) m') →
    leanTcInferConstantSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  infer_lambda_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e0 io nm dom body bi m Q} {F : Mem 64 → Prop}, (inv Δ lps k ⋆ F) m →
    den.expr e0 (.lam nm dom body bi) → (LkExpr.lam nm dom body bi).structLooseBVarRange = 0 →
    TcInferPre env lkenv lps Δ io (.lam nm dom body bi) →
    TcInferCoreHypF env lkenv tc inv den Γc k lps rt →
    TcEnsureSortHypF env lkenv tc inv den Γc k lps →
    (∀ ok r err m', (inv Δ lps k ⋆ F) m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.lam nm dom body bi) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferLambdaSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_pi_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e0 io nm dom body bi m Q} {F : Mem 64 → Prop}, (inv Δ lps k ⋆ F) m →
    den.expr e0 (.forallE nm dom body bi) →
    (LkExpr.forallE nm dom body bi).structLooseBVarRange = 0 →
    TcInferPre env lkenv lps Δ io (.forallE nm dom body bi) →
    TcInferCoreHypF env lkenv tc inv den Γc k lps rt →
    TcEnsureSortHypF env lkenv tc inv den Γc k lps →
    (∀ ok r err m', (inv Δ lps k ⋆ F) m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.forallE nm dom body bi) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferPiSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_app_io_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e fE aE m Q} {F : Mem 64 → Prop}, (inv Δ lps k ⋆ F) m →
    den.expr e (.app fE aE) → TcInferPre env lkenv lps Δ true (.app fE aE) →
    (∀ {e' eE' m' Q'} {F' : Mem 64 → Prop}, (inv Δ lps k ⋆ F') m' → den.expr e' eE' →
      TcInferPre env lkenv lps Δ true eE' →
      (∀ ok r err m'', (inv Δ lps k ⋆ F') m'' →
        (ok = true → TcInferPost env lkenv lps den.expr Δ eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', true, ()) m' Q'
        (fun _ _ _ _ => False)) →
    TcEnsurePiHypF env lkenv tc inv den Γc k Δ lps →
    (∀ ok r err m', (inv Δ lps k ⋆ F) m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.app fE aE) r) → Q (ok, r, err, ()) m') →
    leanTcInferAppSpec Γc (rt, tc, e, true, ()) m Q (fun _ _ _ _ => False)
  infer_let_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e0 io nm ty val body nd m Q} {F : Mem 64 → Prop}, (inv Δ lps k ⋆ F) m →
    den.expr e0 (.letE nm ty val body nd) →
    (LkExpr.letE nm ty val body nd).structLooseBVarRange = 0 →
    TcInferPre env lkenv lps Δ io (.letE nm ty val body nd) →
    TcInferCoreHypF env lkenv tc inv den Γc k lps rt →
    TcEnsureSortHypF env lkenv tc inv den Γc k lps →
    TcIsDefEqHypF env lkenv tc inv den Γc k lps →
    (∀ ok r err m', (inv Δ lps k ⋆ F) m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.letE nm ty val body nd) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferLetSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_proj_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e io sn idx pe m Q} {F : Mem 64 → Prop}, (inv Δ lps k ⋆ F) m →
    den.expr e (.proj sn idx pe) → TcInferPre env lkenv lps Δ io (.proj sn idx pe) →
    (∀ {e' io' eE' m' Q'} {F' : Mem 64 → Prop}, (inv Δ lps k ⋆ F') m' → den.expr e' eE' →
      TcInferPre env lkenv lps Δ io' eE' →
      (∀ ok r err m'', (inv Δ lps k ⋆ F') m'' →
        (ok = true → TcInferPost env lkenv lps den.expr Δ eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q'
        (fun _ _ _ _ => False)) →
    TcWhnfHypF env lkenv tc inv den Γc k Δ lps →
    (∀ ok r err m', (inv Δ lps k ⋆ F) m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.proj sn idx pe) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferProjSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  inst1_app_sound : ∀ Δ lps k rt fb arg nm domE bodyE bi fE aE f' a' A' A2' B' u m (Q : Post t1)
      (F : Mem 64 → Prop), (inv Δ lps k ⋆ F) m → den.expr fb bodyE → den.expr arg aE →
    TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A' B') →
    TrExprS env lkenv lps Δ fE f' → TrExprS env lkenv lps Δ aE a' →
    env.HasType lps.length Δ.toVCtx f' (.forallE A' B') →
    env.HasType lps.length Δ.toVCtx a' A2' →
    env.IsDefEq lps.length Δ.toVCtx A2' A' (.sort u) →
    (∀ res m', (inv Δ lps k ⋆ F) m' →
      (res ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ (.app fE aE) res) → Q (res, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, fb, arg, ()) m Q (fun _ _ _ _ => False)
  inst1_let_sound : ∀ Δ lps k rt lb lv nm ty val body nd e' A m (Q : Post t1) (F : Mem 64 → Prop),
    (inv Δ lps k ⋆ F) m → den.expr lb body → den.expr lv val →
    TrExprS env lkenv lps Δ (.letE nm ty val body nd) e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ res m', (inv Δ lps k ⋆ F) m' →
      (res ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ res r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (res, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, lb, lv, ()) m Q (fun _ _ _ _ => False)

/-! ## 3. Pure `lk_lctx_mk_pi` Models & Lower-Layer Acyclic Extern Contract (`TcInferLowerExt`) -/

/-- Pure `lk_lctx_mk_pi(..., remDead = 0)` model for `infer_lambda` over `cdecl` telescope `bs`. -/
@[expose] def lkMkPiLamPure (r1E : LkExpr) (fvs : List LkExpr) :
    List (LkName × LkExpr × LkBinderInfo) → LkExpr → LkExpr
  | [], acc => acc
  | (un, d, bi) :: rest, acc =>
    let restRes := lkMkPiLamPure r1E fvs rest acc
    let i := fvs.length - (rest.length + 1)
    .forallE un (d.abstractPure 0 (fvs.take i)) restRes bi

/-- Pure `lk_lctx_mk_pi(..., remDead = 1)` model for `infer_let` over `ldecl` telescope `bs`. -/
@[expose] def lkMkPiLetPure (r1E : LkExpr) (fvs : List LkExpr) :
    List (LkName × LkExpr × LkExpr) → LkExpr → LkExpr
  | [], acc => acc
  | (un, ty, val) :: rest, acc =>
    let restRes := lkMkPiLetPure r1E fvs rest acc
    let i := fvs.length - (rest.length + 1)
    if restRes.hasLooseBVar 0 then
      .letE un (ty.abstractPure 0 (fvs.take i)) (val.abstractPure 0 (fvs.take i)) restRes false
    else restRes.lowerLooseBVarsPure 1 1

/-- Lower-layer acyclic extern & `UnivHeapDen` heap contract covering ONLY non-recursive lower-layer
externs in `lkTcFullRecMod.externs` used by `infer_{const,lambda,pi,app,let,proj}` and
`lk_expr_instantiate1`, framed over any disjoint stack-frame predicate `F : Mem 64 → Prop`. -/
structure TcInferLowerExt (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcDen) (Γext : Env) where
  tcSt : BitVec 64
  denLvls : BitVec 64 → List LkLevel → Prop
  denCInfo : BitVec 64 → LkConstInfo → Prop
  denIndVal : BitVec 64 → LkInductiveVal → Prop
  den_levelEquiv : ∀ Δ lps k m p e1 e2, inv Δ lps k m →
    den.expr p e1 → LkExprLevelEquiv lps e1 e2 → den.expr p e2
  inv_ctx_wf : ∀ Δ lps k m, inv Δ lps k m → env.CtxWF lps.length Δ.toVCtx
  inv_ptrs : ∀ Δ lps k m, inv Δ lps k m →
    (∃ R1, (cell64 tc tcSt ⋆ R1) m) ∧
    (∃ rt R2, (cell64 tcSt rt ⋆ R2) m) ∧
    (∃ pool R3, (cell64 (tcSt + 8#64) pool ⋆ R3) m) ∧
    (∃ envP R4, (cell64 (tcSt + 16#64) envP ⋆ R4) m) ∧
    (∃ ds R5, (cell (t := i32) (tc + 32#64) ds ⋆ R5) m) ∧
    (∃ err R6, (cell (t := i32) (tc + 72#64) err ⋆ R6) m)
  inv_lctx_save : ∀ Δ lps k m (F : Mem 64 → Prop), (inv Δ lps k ⋆ F) m →
    ∃ sh sn R, (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R) m ∧
      ∀ Δ' k' m' (F' : Mem 64 → Prop), (inv Δ' lps k' ⋆ F') m' →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            (inv Δ lps k' ⋆ F') m''
  inc_ok : ∀ Δ lps k o m (F : Mem 64 → Prop) (Q : Post []), (inv Δ lps k ⋆ F) m →
    (∀ m', (inv Δ lps k ⋆ F) m' → Q () m') → Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_ok : ∀ Δ lps k rt o m (F : Mem 64 → Prop) (Q : Post [i32]), (inv Δ lps k ⋆ F) m →
    (∀ r m', (inv Δ lps k ⋆ F) m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  setErr_ok : ∀ Δ lps k c e1 e2 nm m (F : Mem 64 → Prop) (Q : Post []), (inv Δ lps k ⋆ F) m →
    (∀ m', (inv Δ lps k ⋆ F) m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  tag_ok : ∀ Δ lps k e m (F : Mem 64 → Prop) (Q : Post [i32]), (inv Δ lps k ⋆ F) m →
    (∀ t m', (inv Δ lps k ⋆ F) m' →
      (t = 6#32 → ∀ eE, den.expr e eE → ∃ nm d b bi, eE = .lam nm d b bi) →
      (t = 7#32 → ∀ eE, den.expr e eE → ∃ nm d b bi, eE = .forallE nm d b bi) →
      (t = 8#32 → ∀ eE, den.expr e eE → ∃ nm ty v b nd, eE = .letE nm ty v b nd) →
      (t = 4#32 → ∀ eE, den.expr e eE → ∃ nm us, eE = .const nm us) →
      (∀ nm d b bi, den.expr e (.lam nm d b bi) → t = 6#32) →
      (∀ nm d b bi, den.expr e (.forallE nm d b bi) → t = 7#32) →
      (∀ nm ty v b nd, den.expr e (.letE nm ty v b nd) → t = 8#32) → Q (t, ()) m') →
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  ctorGet_ok : ∀ Δ lps k o idx m (F : Mem 64 → Prop) (Q : Post t1), (inv Δ lps k ⋆ F) m →
    (∀ v m', (inv Δ lps k ⋆ F) m' →
      (idx = 0#32 → ∀ uE, den.expr o (.sort uE) → den.level v uE) →
      (idx = 0#32 → ∀ nm ls, den.expr o (.const nm ls) → den.name v nm) →
      (idx = 1#32 → ∀ nm ls, den.expr o (.const nm ls) → denLvls v ls) →
      (idx = 0#32 → ∀ nm d b bi, den.expr o (.lam nm d b bi) → den.name v nm) →
      (idx = 1#32 → ∀ nm d b bi, den.expr o (.lam nm d b bi) → den.expr v d) →
      (idx = 2#32 → ∀ nm d b bi, den.expr o (.lam nm d b bi) → den.expr v b) →
      (idx = 0#32 → ∀ nm d b bi, den.expr o (.forallE nm d b bi) → den.name v nm) →
      (idx = 1#32 → ∀ nm d b bi, den.expr o (.forallE nm d b bi) → den.expr v d) →
      (idx = 2#32 → ∀ nm d b bi, den.expr o (.forallE nm d b bi) → den.expr v b) →
      (idx = 0#32 → ∀ nm ty val b nd, den.expr o (.letE nm ty val b nd) → den.name v nm) →
      (idx = 1#32 → ∀ nm ty val b nd, den.expr o (.letE nm ty val b nd) → den.expr v ty) →
      (idx = 2#32 → ∀ nm ty val b nd, den.expr o (.letE nm ty val b nd) → den.expr v val) →
      (idx = 3#32 → ∀ nm ty val b nd, den.expr o (.letE nm ty val b nd) → den.expr v b) →
      (idx = 0#32 → ∀ sn i pe, den.expr o (.proj sn i pe) → den.name v sn) →
      (idx = 1#32 → ∀ sn i pe, den.expr o (.proj sn i pe) → den.nat v i) →
      (idx = 2#32 → ∀ sn i pe, den.expr o (.proj sn i pe) → den.expr v pe) → Q (v, ()) m') →
    Γext "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q (fun _ _ _ _ => False)
  binderInfo_ok : ∀ Δ lps k e m (F : Mem 64 → Prop) (Q : Post [i32]), (inv Δ lps k ⋆ F) m →
    (∀ bi m', (inv Δ lps k ⋆ F) m' → Q (bi, ()) m') →
    Γext "lk_expr_binder_info" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  hasLooseBvars_ok : ∀ Δ lps k e eE m (F : Mem 64 → Prop) (Q : Post [i32]),
    (inv Δ lps k ⋆ F) m → den.expr e eE →
    (∀ r m', (inv Δ lps k ⋆ F) m' → (r = 0#32 → eE.structLooseBVarRange = 0) → Q (r, ()) m') →
    Γext "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  listLen_ok : ∀ Δ lps k p m (F : Mem 64 → Prop) (Q : Post t1), (inv Δ lps k ⋆ F) m →
    (∀ n m', (inv Δ lps k ⋆ F) m' →
      (∀ xs, den.lps p xs → n.toNat = xs.length) →
      (∀ us, denLvls p us → n.toNat = us.length) → Q (n, ()) m') →
    Γext "lk_list_length" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  listHead_ok : ∀ Δ lps k p m (F : Mem 64 → Prop) (Q : Post t1), (inv Δ lps k ⋆ F) m →
    (∀ hd m', (inv Δ lps k ⋆ F) m' →
      (∀ u us, denLvls p (u :: us) → den.level hd u) →
      (∀ nm nms, den.lps p (nm :: nms) → den.name hd nm) → Q (hd, ()) m') →
    Γext "lk_list_head" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  listTail_ok : ∀ Δ lps k p m (F : Mem 64 → Prop) (Q : Post t1), (inv Δ lps k ⋆ F) m →
    (∀ tl m', (inv Δ lps k ⋆ F) m' →
      (∀ u us, denLvls p (u :: us) → denLvls tl us) → Q (tl, ()) m') →
    Γext "lk_list_tail" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  denLvls_cons_iff : ∀ p us, denLvls p us →
    ((p ≠ 0#64 ∧ (p &&& 1#64) = 0#64) ↔ ∃ u rest, us = u :: rest)
  denLps_cons_iff : ∀ p xs, den.lps p xs →
    ((¬ (p = 0#64 ∨ (p &&& 1#64) ≠ 0#64)) ↔ ∃ nm rest, xs = nm :: rest)
  checkLevel_ok : ∀ Δ lps k u uE m (F : Mem 64 → Prop) (Q : Post [i32]),
    (inv Δ lps k ⋆ F) m → den.level u uE →
    (∀ r m', (inv Δ lps k ⋆ F) m' → (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') →
      Q (r, ()) m') →
    Γext "lk_tc_check_level" t2 [i32] (tc, u, ()) m Q (fun _ _ _ _ => False)
  nameEq_ok : ∀ Δ lps k pool a b na nb m (F : Mem 64 → Prop) (Q : Post [i32]),
    (inv Δ lps k ⋆ F) m → den.name a na → den.name b nb →
    (∀ r m', (inv Δ lps k ⋆ F) m' → (r ≠ 0#32 → na = nb) → Q (r, ()) m') →
    Γext "lk_name_eq" t3 [i32] (pool, a, b, ()) m Q (fun _ _ _ _ => False)
  denName_eq_of_ptr : ∀ a na nb, den.name a na → den.name a nb → na = nb
  envFind_ok : ∀ Δ lps k rt2 pool2 envP nmP nm m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ F) m → den.name nmP nm →
    (∀ ci m', (inv Δ lps k ⋆ F) m' →
      (ci ≠ 0#64 → ∃ cinfo, denCInfo ci cinfo ∧ lkenv.find? nm = some cinfo) → Q (ci, ()) m') →
    Γext "lk_env_find_rt" t4 t1 (rt2, pool2, envP, nmP, ()) m Q (fun _ _ _ _ => False)
  cinfoLparams_ok : ∀ Δ lps k ci cinfo m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ F) m → denCInfo ci cinfo →
    (∀ ps m', (inv Δ lps k ⋆ F) m' → den.lps ps cinfo.toConstantVal.levelParams → Q (ps, ()) m') →
    Γext "lk_cinfo_lparams" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoType_ok : ∀ Δ lps k ci cinfo m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ F) m → denCInfo ci cinfo →
    (∀ ty m', (inv Δ lps k ⋆ F) m' → den.expr ty cinfo.toConstantVal.type → Q (ty, ()) m') →
    Γext "lk_cinfo_type" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsUnsafe_ok : ∀ Δ lps k ci m (F : Mem 64 → Prop) (Q : Post [i32]), (inv Δ lps k ⋆ F) m →
    (∀ r m', (inv Δ lps k ⋆ F) m' → Q (r, ()) m') →
    Γext "lk_cinfo_is_unsafe" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsDefn_ok : ∀ Δ lps k ci m (F : Mem 64 → Prop) (Q : Post [i32]), (inv Δ lps k ⋆ F) m →
    (∀ r m', (inv Δ lps k ⋆ F) m' → Q (r, ()) m') →
    Γext "lk_cinfo_is_defn" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsInduct_ok : ∀ Δ lps k ci cinfo m (F : Mem 64 → Prop) (Q : Post [i32]),
    (inv Δ lps k ⋆ F) m → denCInfo ci cinfo →
    (∀ r m', (inv Δ lps k ⋆ F) m' → (r ≠ 0#32 → ∃ iv, cinfo = .inductInfo iv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_induct" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoVal_ok : ∀ Δ lps k ci m (F : Mem 64 → Prop) (Q : Post t1), (inv Δ lps k ⋆ F) m →
    (∀ v m', (inv Δ lps k ⋆ F) m' →
      (∀ iv, denCInfo ci (.inductInfo iv) → denIndVal v iv) → Q (v, ()) m') →
    Γext "lk_cinfo_val" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  defnValSafety_ok : ∀ Δ lps k dv m (F : Mem 64 → Prop) (Q : Post [i32]), (inv Δ lps k ⋆ F) m →
    (∀ r m', (inv Δ lps k ⋆ F) m' → Q (r, ()) m') →
    Γext "lk_defn_val_safety" t1 [i32] (dv, ()) m Q (fun _ _ _ _ => False)
  indHasProjs_ok : ∀ Δ lps k ivP iv m (F : Mem 64 → Prop) (Q : Post [i32]),
    (inv Δ lps k ⋆ F) m → denIndVal ivP iv →
    (∀ r m', (inv Δ lps k ⋆ F) m' → (r ≠ 0#32 → iv.hasProjections = true) → Q (r, ()) m') →
    Γext "lk_induct_val_has_projections" t1 [i32] (ivP, ()) m Q (fun _ _ _ _ => False)
  indNparams_ok : ∀ Δ lps k ivP iv m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ F) m → denIndVal ivP iv →
    (∀ np m', (inv Δ lps k ⋆ F) m' → ((np &&& 1#64) ≠ 0#64 → (np >>> 1#64).toNat = iv.numParams) →
      Q (np, ()) m') →
    Γext "lk_induct_val_nparams" t1 t1 (ivP, ()) m Q (fun _ _ _ _ => False)
  indCtors_ok : ∀ Δ lps k ivP iv m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ F) m → denIndVal ivP iv →
    (∀ cs m', (inv Δ lps k ⋆ F) m' → den.lps cs iv.ctors → Q (cs, ()) m') →
    Γext "lk_induct_val_ctors" t1 t1 (ivP, ()) m Q (fun _ _ _ _ => False)
  toProjIdx_ok : ∀ Δ lps k idxNat n m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ F) m → den.nat idxNat n →
    (∀ idx m', (inv Δ lps k ⋆ F) m' → (idx ≠ 0xFFFFFFFFFFFFFFFF#64 → idx.toNat = n) →
      Q (idx, ()) m') →
    Γext "lk_tc_to_proj_idx" t1 t1 (idxNat, ()) m Q (fun _ _ _ _ => False)
  box_ok : ∀ Δ lps k i m (F : Mem 64 → Prop) (Q : Post t1), (inv Δ lps k ⋆ F) m →
    (∀ b m', (inv Δ lps k ⋆ F) m' → den.nat b i.toNat → Q (b, ()) m') →
    Γext "lk_box" t1 t1 (i, ()) m Q (fun _ _ _ _ => False)
  mkProj_ok : ∀ Δ lps k rt snP bi peP sn idx peE m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ F) m → den.name snP sn → den.nat bi idx → den.expr peP peE →
    (∀ r m', (inv Δ lps k ⋆ F) m' → (r ≠ 0#64 → den.expr r (.proj sn idx peE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_proj" t4 t1 (rt, snP, bi, peP, ()) m Q (fun _ _ _ _ => False)
  mkSort_ok : ∀ Δ lps k rt u uE m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ F) m → den.level u uE →
    (∀ r m', (inv Δ lps k ⋆ F) m' → (r ≠ 0#64 → den.expr r (.sort uE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_sort" t2 t1 (rt, u, ()) m Q (fun _ _ _ _ => False)
  levelMkIMax_ok : ∀ Δ lps k rt pool uP vP uE vE m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ F) m → den.level uP uE → den.level vP vE →
    (∀ r m', (inv Δ lps k ⋆ F) m' →
      (r ≠ 0#64 → ∃ wE, den.level r wE ∧ ∀ ρ, wE.eval ρ = (LkLevel.imax uE vE).eval ρ) →
      Q (r, ()) m') →
    Γext "lk_level_mk_imax" t4 t1 (rt, pool, uP, vP, ()) m Q (fun _ _ _ _ => False)
  instLParams_ok : ∀ Δ lps k rt pool cty ps ls eE psN lvls m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ F) m → den.expr cty eE → den.lps ps psN → denLvls ls lvls →
    (∀ r m', (inv Δ lps k ⋆ F) m' →
      (r ≠ 0#64 → den.expr r (eE.instantiateLParamsPure psN lvls)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_lparams" t5 t1 (rt, pool, cty, ps, ls, ()) m Q (fun _ _ _ _ => False)
  inst1_ok : ∀ Δ lps k rt bP aP bE aE m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ F) m → den.expr bP bE → den.expr aP aE →
    (∀ r m', (inv Δ lps k ⋆ F) m' →
      (r ≠ 0#64 → den.expr r (bE.instantiatePure 0 [aE] false)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, bP, aP, ()) m Q (fun _ _ _ _ => False)
  instRev_ok : ∀ Δ lps k rt eP eE data sz cap ptrs es (j len : BitVec 64)
      m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m →
    den.expr eP eE → ListRel den.expr ptrs es → j.toNat + len.toNat ≤ ptrs.length →
    (∀ r m', (inv Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m' →
      (r ≠ 0#64 → den.expr r (eE.instantiatePure 0 ((es.drop j.toNat).take len.toNat) true)) →
      Q (r, ()) m') →
    Γext "lk_expr_instantiate_rev" t4 t1 (rt, eP, len, data + j * 8#64, ()) m Q
      (fun _ _ _ _ => False)
  cheapBeta_ok : ∀ Δ lps k rt r0 r0E r0' uR m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ F) m → den.expr r0 r0E → TrExprS env lkenv lps Δ r0E r0' →
    env.HasType lps.length Δ.toVCtx r0' (.sort uR) →
    (∀ r1 m', (inv Δ lps k ⋆ F) m' →
      (r1 ≠ 0#64 → ∃ r1E r1', den.expr r1 r1E ∧ r1E.structLooseBVarRange = 0 ∧
        TrExprS env lkenv lps Δ r1E r1' ∧ env.IsDefEq lps.length Δ.toVCtx r0' r1' (.sort uR)) →
      Q (r1, ()) m') →
    Γext "lk_expr_cheap_beta_reduce" t2 t1 (rt, r0, ()) m Q (fun _ _ _ _ => False)
  mkCdeclFresh_ok : ∀ Δ lps k rt ng bnP dP bi nm dE A' uA avoid
      m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ F) m → den.name bnP nm → den.expr dP dE →
    TrExprS env lkenv lps Δ dE A' → env.HasType lps.length Δ.toVCtx A' (.sort uA) →
    (∀ fv m',
      (fv = 0#64 → (inv Δ lps k ⋆ F) m') →
      (fv ≠ 0#64 → ∃ fid, (inv (Δ.pushLam (some fid) A') lps k ⋆ F) m' ∧
        den.expr fv (.fvar fid) ∧ lkExprNoFVar fid avoid ∧
        (∀ entry ∈ Δ.entries, entry.1 ≠ some fid)) →
      Q (fv, ()) m') →
    Γext "lk_lctx_mk_cdecl_fresh" inferT5i t1 (rt, tc + 8#64, ng, bnP, dP, bi, ()) m Q
      (fun _ _ _ _ => False)
  mkLdeclFresh_ok : ∀ Δ lps k rt ng lnP tyP valP nm tyE valE ty' val' uTy avoid
      m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ F) m → den.name lnP nm → den.expr tyP tyE → den.expr valP valE →
    TrExprS env lkenv lps Δ tyE ty' → TrExprS env lkenv lps Δ valE val' →
    env.HasType lps.length Δ.toVCtx ty' (.sort uTy) → env.HasType lps.length Δ.toVCtx val' ty' →
    (∀ fv m',
      (fv = 0#64 → (inv Δ lps k ⋆ F) m') →
      (fv ≠ 0#64 → ∃ fid, (inv (Δ.pushLet (some fid) ty' val') lps k ⋆ F) m' ∧
        den.expr fv (.fvar fid) ∧ lkExprNoFVar fid avoid ∧
        (∀ entry ∈ Δ.entries, entry.1 ≠ some fid)) →
      Q (fv, ()) m') →
    Γext "lk_lctx_mk_ldecl_fresh" inferT6 t1 (rt, tc + 8#64, ng, lnP, tyP, valP, ()) m Q
      (fun _ _ _ _ => False)
  mkPiLam_ok : ∀ (Δ0 : VLCtx) lps k rt fd fs fc fvPtrs r1 r1E
      (bs : List (LkName × LkName × LkExpr × LkBinderInfo × VExpr))
      m (F : Mem 64 → Prop) (Q : Post t1),
    let bsV := bs.map fun x => (x.1, VLocalDecl.vlam x.2.2.2.2)
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1)
    (inv ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k ⋆ u64VecMem fd fs fc fvPtrs ⋆ F) m →
    den.expr r1 r1E → ListRel den.expr fvPtrs fvs →
    (∀ res m', (inv ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k ⋆ u64VecMem fd fs fc fvPtrs ⋆ F) m' →
      (res ≠ 0#64 → den.expr res (lkMkPiLamPure r1E fvs decls (r1E.abstractPure 0 fvs))) →
      Q (res, ()) m') →
    Γext "lk_lctx_mk_pi" inferT5i t1 (rt, tc + 8#64, fs, fd, r1, 0#32, ()) m Q
      (fun _ _ _ _ => False)
  mkPiLet_ok : ∀ (Δ0 : VLCtx) lps k rt fd fs fc fvPtrs r1 r1E
      (bs : List (LkName × LkName × LkExpr × LkExpr × VExpr × VExpr))
      m (F : Mem 64 → Prop) (Q : Post t1),
    let bsV := bs.map fun x => (x.1, VLocalDecl.vlet x.2.2.2.2.1 x.2.2.2.2.2)
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1)
    (inv ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k ⋆ u64VecMem fd fs fc fvPtrs ⋆ F) m →
    den.expr r1 r1E → ListRel den.expr fvPtrs fvs →
    (∀ res m', (inv ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k ⋆ u64VecMem fd fs fc fvPtrs ⋆ F) m' →
      (res ≠ 0#64 → den.expr res (lkMkPiLetPure r1E fvs decls (r1E.abstractPure 0 fvs))) →
      Q (res, ()) m') →
    Γext "lk_lctx_mk_pi" inferT5i t1 (rt, tc + 8#64, fs, fd, r1, 1#32, ()) m Q
      (fun _ _ _ _ => False)
  validateFvars_ok : ∀ Δ lps k num fvs m (F : Mem 64 → Prop) (Q : Post [i32]),
    (inv Δ lps k ⋆ F) m → (∀ r m', (inv Δ lps k ⋆ F) m' → Q (r, ()) m') →
    Γext "lk_lctx_validate_fvars" t3 [i32] (tc + 8#64, num, fvs, ()) m Q (fun _ _ _ _ => False)
  vecNextCap_ok : ∀ Δ lps k cap want m (F : Mem 64 → Prop) (Q : Post t1), (inv Δ lps k ⋆ F) m →
    (∀ nc m', (inv Δ lps k ⋆ F) m' →
      (nc ≠ 0#64 → want.toNat ≤ nc.toNat ∧ nc.toNat * 8 < 2 ^ 64) → Q (nc, ()) m') →
    Γext "lk_tc_vec_next_cap" t2 t1 (cap, want, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_grow_ok : ∀ Δ lps k rt data sz cap ptrs ncap m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m →
    sz.toNat < ncap.toNat → ncap.toNat * 8 < 2 ^ 64 →
    (∀ raw m',
      (raw = 0#64 → (inv Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m') →
      (raw ≠ 0#64 → (inv Δ lps k ⋆ u64VecMem raw sz ncap ptrs ⋆ F) m') → Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (rt, data, ncap, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_fresh_ok : ∀ Δ lps k rt n m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ F) m → n ≠ 0#64 →
    (∀ raw m',
      (raw = 0#64 → (inv Δ lps k ⋆ F) m') →
      (raw ≠ 0#64 → n.toNat * 8 < 2 ^ 64 ∧ (inv Δ lps k ⋆ region raw (n.toNat * 8) ⋆ F) m') →
      Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (rt, 0#64, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFree_ok : ∀ Δ lps k rt data sz cap ptrs m (F : Mem 64 → Prop) (Q : Post []),
    (inv Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m →
    (∀ m', (inv Δ lps k ⋆ F) m' → Q () m') →
    Γext "lk_tc_u64_vec_free" t2 [] (rt, data, ()) m Q (fun _ _ _ _ => False)
  objVecFree_ok : ∀ Δ lps k rt data sz cap ptrs m (F : Mem 64 → Prop) (Q : Post []),
    (inv Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m →
    (∀ m', (inv Δ lps k ⋆ F) m' → Q () m') →
    Γext "lk_tc_obj_vec_free" t3 [] (rt, data, sz, ()) m Q (fun _ _ _ _ => False)
  getAppNumArgs_ok : ∀ Δ lps k e eE m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ F) m → den.expr e eE →
    (∀ n m', (inv Δ lps k ⋆ F) m' →
      (∃ hdE args, eE = lkApps hdE args ∧ n.toNat = args.length ∧ (∀ f a, hdE ≠ .app f a)) →
      Q (n, ()) m') →
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  fillFwd_ok : ∀ Δ lps k e eE hdE args raw n m (F : Mem 64 → Prop) (Q : Post t1),
    (inv Δ lps k ⋆ region raw (n.toNat * 8) ⋆ F) m → den.expr e eE → eE = lkApps hdE args →
    n.toNat = args.length → n ≠ 0#64 → n.toNat * 8 < 2 ^ 64 → raw ≠ 0#64 →
    (∀ hd m', (∃ ptrs, (inv Δ lps k ⋆ u64VecMem raw n n ptrs ⋆ F) m' ∧
      den.expr hd hdE ∧ ListRel den.expr ptrs args) → Q (hd, ()) m') →
    Γext "lk_tc_u64_vec_fill_fwd" t3 t1 (e, raw, n, ()) m Q (fun _ _ _ _ => False)

end

/-! ## 4. Reusable Framed CPS & Pure Helper Lemmas -/

public section

theorem listRel_append {α β : Type} {R : α → β → Prop} :
    ∀ {xs1 xs2 : List α} {ys1 ys2 : List β},
      ListRel R xs1 ys1 → ListRel R xs2 ys2 → ListRel R (xs1 ++ xs2) (ys1 ++ ys2)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h1 hr1, h2 => .cons h1 (listRel_append hr1 h2)

theorem sep_swap_mid {P A B Q : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ B ⋆ Q) m) : (P ⋆ B ⋆ A ⋆ Q) m := by
  rw [sep_assoc P A, sep_comm A B, ← sep_assoc P B] at h; exact h

theorem sep_reassoc_r {P A B : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ B) m) : (P ⋆ (A ⋆ B)) m := by rwa [← sep_assoc]

theorem sep_reassoc_l {P A B : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ (A ⋆ B)) m) : (P ⋆ A ⋆ B) m := by rwa [sep_assoc]

theorem frame_rd64 {inv : VLCtx → List LkName → Nat → Mem 64 → Prop} {Δ lps k a v m}
    {F : Mem 64 → Prop} {cont : BitVec 64 → Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m) (hcell : ∀ m0, inv Δ lps k m0 → ∃ R, (cell64 a v ⋆ R) m0)
    (hk : cont v m) : mRd64 a cont m := by
  obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp hm
  obtain ⟨R, hR⟩ := hcell m1 h1
  exact ⟨v, R ⋆ Eq m2, by rw [← sep_assoc]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hR, rfl⟩, hk⟩

theorem frame_ex_rd64 {inv : VLCtx → List LkName → Nat → Mem 64 → Prop} {Δ lps k a m}
    {F : Mem 64 → Prop} {cont : BitVec 64 → Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m) (hcell : ∀ m0, inv Δ lps k m0 → ∃ v R, (cell64 a v ⋆ R) m0)
    (hk : ∀ v, cont v m) : mRd64 a cont m := by
  obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp hm
  obtain ⟨v, R, hR⟩ := hcell m1 h1
  exact ⟨v, R ⋆ Eq m2, by rw [← sep_assoc]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hR, rfl⟩, hk v⟩

theorem frame_ex_rd32 {inv : VLCtx → List LkName → Nat → Mem 64 → Prop} {Δ lps k a m}
    {F : Mem 64 → Prop} {cont : BitVec 32 → Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m) (hcell : ∀ m0, inv Δ lps k m0 → ∃ v R, (cell (t := i32) a v ⋆ R) m0)
    (hk : ∀ v, cont v m) : mRd32 a cont m := by
  obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp hm
  obtain ⟨v, R, hR⟩ := hcell m1 h1
  exact ⟨v, R ⋆ Eq m2, by rw [← sep_assoc]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hR, rfl⟩, hk v⟩

theorem framedTcStPool {env lkenv tc inv den Γext}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) {k Δ lps m} {F : Mem 64 → Prop}
    {cont : BitVec 64 → BitVec 64 → Mem 64 → Prop} (hm : (inv Δ lps k ⋆ F) m)
    (hk : ∀ pool, cont hl.tcSt pool m) : mTcStPool tc cont m :=
  frame_rd64 hm (fun m0 h0 => (hl.inv_ptrs Δ lps k m0 h0).1) <|
    frame_ex_rd64 hm (fun m0 h0 => (hl.inv_ptrs Δ lps k m0 h0).2.2.1) hk

theorem framedFail {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps c e1 e2 nm m} {F : Mem 64 → Prop} {cont : BitVec 32 → Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m) (hc : ∀ ec m', (inv Δ lps k ⋆ F) m' → cont ec m') :
    mTcFail Γc tc c e1 e2 nm cont m := by
  dsimp only [mTcFail]
  ecallI hext hl.setErr_ok Δ lps k c e1 e2 nm m F _ hm fun m1 hm1 =>
    frame_ex_rd32 hm1 (fun m0 h0 => (hl.inv_ptrs Δ lps k m0 h0).2.2.2.2.2) fun _ => hc _ m1 hm1

theorem framedErrCode {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps fb m} {F : Mem 64 → Prop} {cont : BitVec 32 → Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m) (hc : ∀ ec m', (inv Δ lps k ⋆ F) m' → cont ec m') :
    mTcErrCode Γc tc fb cont m := by
  refine frame_ex_rd32 hm (fun m0 h0 => (hl.inv_ptrs Δ lps k m0 h0).2.2.2.2.2) fun err => ?_
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]; exact hc err m hm
  · rw [ite_eq_right he]; exact framedFail hl hext hm hc

theorem framedAdoptExpr {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps raw m} {F : Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m) (herr : ∀ ec m', (inv Δ lps k ⋆ F) m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) : mAdoptExpr Γc tc raw onErr onOk m := by
  dsimp only [mAdoptExpr]
  by_cases hr : raw = 0#64
  · rw [ite_eq_left hr]; exact framedFail hl hext hm herr
  · rw [ite_eq_right hr]; exact hok hr

theorem framedAdoptTcRes {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps rt raw m} {F : Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m) (herr : ∀ ec m', (inv Δ lps k ⋆ F) m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) : mAdoptTcRes Γc rt tc raw onErr onOk m := by
  refine frame_ex_rd32 hm (fun m0 h0 => (hl.inv_ptrs Δ lps k m0 h0).2.2.2.2.2) fun err => ?_
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      ecallI hext hl.dec_ok Δ lps k rt raw m F _ hm fun _ m2 hm2 =>
        frame_ex_rd32 hm2 (fun m0 h0 => (hl.inv_ptrs Δ lps k m0 h0).2.2.2.2.2) fun e2 =>
          herr e2 m2 hm2
    · rw [ite_eq_right hr]; exact herr err m hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]; exact framedFail hl hext hm herr
    · rw [ite_eq_right hr0]; exact hok hr0

theorem framedTcFindCinfo {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps nmP nm m} {F : Mem 64 → Prop} {cont : BitVec 64 → Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m) (hnm : den.name nmP nm)
    (hk : ∀ ci m', (inv Δ lps k ⋆ F) m' →
      (ci ≠ 0#64 → ∃ cinfo, hl.denCInfo ci cinfo ∧ lkenv.find? nm = some cinfo) → cont ci m') :
    inferTcFindCinfo Γc tc nmP cont m := by
  dsimp only [inferTcFindCinfo]
  refine frame_rd64 hm (fun m0 h0 => (hl.inv_ptrs Δ lps k m0 h0).1) <|
    frame_ex_rd64 hm (fun m0 h0 => (hl.inv_ptrs Δ lps k m0 h0).2.2.2.1) fun envP => ?_
  by_cases henv : envP ≠ 0#64
  · rw [ite_eq_left henv]
    refine frame_ex_rd64 hm (fun m0 h0 => (hl.inv_ptrs Δ lps k m0 h0).2.1) fun rt2 =>
      frame_ex_rd64 hm (fun m0 h0 => (hl.inv_ptrs Δ lps k m0 h0).2.2.1) fun pool2 => ?_
    ecallI hext hl.envFind_ok Δ lps k rt2 pool2 envP nmP nm m F _ hm hnm hk
  · rw [ite_eq_right henv]; exact hk 0#64 m hm fun h0 => (h0 rfl).elim

theorem framedNameEq {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps pool a b na nb m} {F : Mem 64 → Prop} {cont : Bool → Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m) (ha : den.name a na) (hb : den.name b nb)
    (hk : ∀ eq m', (inv Δ lps k ⋆ F) m' → (eq = true → na = nb) → cont eq m') :
    inferNameEq Γc pool a b cont m := by
  dsimp only [inferNameEq]
  by_cases hab : a = b
  · rw [ite_eq_left hab]; subst hab; exact hk true m hm fun _ => hl.denName_eq_of_ptr a na nb ha hb
  · rw [ite_eq_right hab]
    ecallI hext hl.nameEq_ok Δ lps k pool a b na nb m F _ hm ha hb fun r m1 hm1 hr =>
      hk (decide (r ≠ 0#32)) m1 hm1 fun h => hr (of_decide_eq_true h)

theorem framedLctxSave {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps m} {F : Mem 64 → Prop} {cont : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m)
    (hk : ∀ sh sn m', (inv Δ lps k ⋆ F) m' →
      (∀ Δ' k' m1 (F' : Mem 64 → Prop), (inv Δ' lps k' ⋆ F') m1 →
        ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m1 ∧
          ∀ m2, (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m2 →
            (inv Δ lps k' ⋆ F') m2) → cont sh sn m') :
    inferLctxSave Γc tc cont m := by
  obtain ⟨sh, sn, R, hcells, hrest⟩ := hl.inv_lctx_save Δ lps k m F hm
  have h1 : (cell64 (tc + 8#64) sh ⋆ (cell64 (tc + 16#64) sn ⋆ R)) m := by
    rw [sep_assoc] at hcells; exact hcells
  have h2 : (cell64 (tc + 16#64) sn ⋆ (cell64 (tc + 8#64) sh ⋆ R)) m := by
    rw [sep_comm (cell64 (tc + 8#64) sh), sep_assoc, sep_comm R] at h1; exact h1
  refine ⟨sh, _, h1, sn, _, h2, ?_⟩
  ecallI hext hl.inc_ok Δ lps k sh m F _ hm fun m1 hm1 => hk sh sn m1 hm1 hrest

theorem framedLctxRestore {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ Δ' lps rt sh sn m} {F : Mem 64 → Prop} {cont : Mem 64 → Prop}
    (hrest : ∀ Δ'' k' m' (F' : Mem 64 → Prop), (inv Δ'' lps k' ⋆ F') m' →
      ∃ cur oldN R', (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
        ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
          (inv Δ lps k' ⋆ F') m'')
    (hm : (inv Δ' lps k ⋆ F) m) (hc : ∀ m', (inv Δ lps k ⋆ F) m' → cont m') :
    inferLctxRestore Γc rt tc sh sn cont m := by
  obtain ⟨cur, oldN, R', hmem, hupd⟩ := hrest Δ' k m F hm
  refine ⟨cur, oldN, R', hmem, fun m1 hm1 => ?_⟩
  ecallI hext hl.dec_ok Δ lps k rt cur m1 F _ (hupd m1 hm1) fun _ m2 hm2 => hc m2 hm2

theorem framedObjVecPush {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps rt data sz cap o m} {ptrs : List (BitVec 64)} {F : Mem 64 → Prop}
    {onFail onOk : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m)
    (hfail : ∀ d' s' c' m', (inv Δ lps k ⋆ u64VecMem d' s' c' ptrs ⋆ F) m' → onFail d' s' c' m')
    (hok : ∀ d' c' m', (inv Δ lps k ⋆ u64VecMem d' (sz + 1#64) c' (ptrs ++ [o]) ⋆ F) m' →
      onOk d' (sz + 1#64) c' m') :
    inferObjVecPush Γc rt data sz cap o onFail onOk m := by
  have hstore : ∀ d c m0, sz ≠ c → (inv Δ lps k ⋆ u64VecMem d sz c ptrs ⋆ F) m0 →
      mWr64 (d + sz * 8#64) o (onOk d (sz + 1#64) c) m0 := fun d c m0 hne hm0 => by
    have hmP : ((inv Δ lps k ⋆ F) ⋆ u64VecMem d sz c ptrs) m0 := by
      rw [sep_assoc, sep_comm (u64VecMem d sz c ptrs), ← sep_assoc] at hm0; exact hm0
    obtain ⟨old, R, hcell, hupd⟩ := u64VecMem_push_write hne hmP
    refine ⟨old, R, hcell, fun m' hm' => hok d c m' ?_⟩
    have t := hupd m' hm'; rw [sep_assoc, sep_comm F, ← sep_assoc] at t; exact t
  dsimp only [inferObjVecPush]
  by_cases hfull : sz = cap
  · rw [ite_eq_left hfull]
    by_cases hle : (sz + 1#64).ule cap = true
    · rw [ite_eq_left hle]; exfalso
      by_cases hc0 : cap = 0#64
      · subst hc0; rw [hfull] at hle; revert hle; decide
      · obtain ⟨_, _, _, _, hIV, _⟩ := sep_iff.mp hm
        obtain ⟨_, _, _, _, _, hv⟩ := sep_iff.mp hIV
        simp only [u64VecMem, hc0, ↓reduceIte] at hv
        have hcap8 := hv.2.2.2.1; have hule := BitVec.ule_iff_toNat_le.mp hle
        rw [hfull, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)] at hule; omega
    · rw [ite_eq_right hle]
      have hszlt : sz.toNat + 1 < 2 ^ 64 := by
        by_cases hc0 : cap = 0#64
        · rw [hfull, hc0]; decide
        · obtain ⟨_, _, _, _, hIV, _⟩ := sep_iff.mp hm
          obtain ⟨_, _, _, _, _, hv⟩ := sep_iff.mp hIV
          simp only [u64VecMem, hc0, ↓reduceIte] at hv; rw [hfull]; omega
      have hwant : (sz + 1#64).toNat = sz.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hszlt]
      ecallI hext hl.vecNextCap_ok Δ lps k cap (sz + 1#64) m (u64VecMem data sz cap ptrs ⋆ F) _
        (sep_reassoc_r hm) fun nc m1 hm1 hnc => ?_
      have hm1L := sep_reassoc_l hm1; dsimp only
      by_cases hnc0 : nc = 0#64
      · rw [ite_eq_left hnc0]
        ecallI hext hl.dec_ok Δ lps k rt o m1 (u64VecMem data sz cap ptrs ⋆ F) _
          hm1 fun _ m2 hm2 => hfail data sz cap m2 (sep_reassoc_l hm2)
      · rw [ite_eq_right hnc0]
        obtain ⟨hleNc, hnc8⟩ := hnc hnc0
        have hltNc : sz.toNat < nc.toNat := by omega
        ecallI hext hl.u64VecAlloc_grow_ok Δ lps k rt data sz cap ptrs nc m1 F _ hm1L hltNc hnc8
          fun raw m2 hraw0 hrawNe => ?_
        dsimp only
        by_cases hr0 : raw = 0#64
        · rw [ite_eq_left hr0]
          ecallI hext hl.dec_ok Δ lps k rt o m2 (u64VecMem data sz cap ptrs ⋆ F) _
            (sep_reassoc_r (hraw0 hr0)) fun _ m3 hm3 => hfail data sz cap m3 (sep_reassoc_l hm3)
        · rw [ite_eq_right hr0]
          exact hstore raw nc m2 (fun heq => by rw [heq] at hltNc; exact Nat.lt_irrefl _ hltNc)
            (hrawNe hr0)
  · rw [ite_eq_right hfull]; exact hstore data cap m hfull hm

theorem framedCollectAppArgs {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps rt e eE m} {F : Mem 64 → Prop}
    {cont : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m) (hde : den.expr e eE)
    (hoom : ∀ m', (inv Δ lps k ⋆ u64VecMem 0#64 0#64 0#64 [] ⋆ F) m' → cont 0#64 0#64 0#64 m')
    (hok : ∀ data nargs hd ptrs hdE args m',
      (inv Δ lps k ⋆ u64VecMem data nargs nargs ptrs ⋆ F) m' →
      eE = lkApps hdE args → nargs.toNat = args.length → (∀ f a, hdE ≠ .app f a) →
      den.expr hd hdE → ListRel den.expr ptrs args → cont data nargs hd m') :
    collectAppArgsSpec Γc rt e cont m := by
  dsimp only [collectAppArgsSpec]
  ecallI hext hl.getAppNumArgs_ok Δ lps k e eE m F _ hm hde
    fun n m1 hm1 ⟨hdE, args, hsp, hlen, hna⟩ => ?_
  dsimp only
  by_cases hn0 : n = 0#64
  · rw [ite_eq_left hn0]
    have hnil : args = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hn0]; rfl)
    subst hnil; rw [lkApps_nil] at hsp; subst hsp
    have hm1' : (inv Δ lps k ⋆ u64VecMem 0#64 0#64 0#64 [] ⋆ F) m1 := by
      have t := u64VecMem_empty_intro hm1
      rw [sep_assoc, sep_comm F, ← sep_assoc] at t; exact t
    exact hok 0#64 0#64 e [] eE [] m1 hm1' rfl rfl hna hde .nil
  · rw [ite_eq_right hn0]
    ecallI hext hl.u64VecAlloc_fresh_ok Δ lps k rt n m1 F _ hm1 hn0 fun raw m2 hr0 hrNe => ?_
    dsimp only
    by_cases hraw0 : raw = 0#64
    · rw [ite_eq_left hraw0]
      have hm2' : (inv Δ lps k ⋆ u64VecMem 0#64 0#64 0#64 [] ⋆ F) m2 := by
        have t := u64VecMem_empty_intro (hr0 hraw0)
        rw [sep_assoc, sep_comm F, ← sep_assoc] at t; exact t
      exact hoom m2 hm2'
    · rw [ite_eq_right hraw0]
      obtain ⟨hn8, hm2⟩ := hrNe hraw0
      ecallI hext hl.fillFwd_ok Δ lps k e eE hdE args raw n m2 F _ hm2 hde hsp hlen hn0 hn8 hraw0
        fun hd m3 ⟨ptrs, hm3, hdHd, hrel⟩ =>
          hok raw n hd ptrs hdE args m3 hm3 hsp hlen hna hdHd hrel

theorem framedEnsureSort {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps rt e v s w m} {F : Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hES : TcEnsureSortHypF env lkenv tc inv den Γc k lps)
    (hm : (inv Δ lps k ⋆ F) m) (hdv : denVOf env lkenv lps den.expr Δ e v)
    (hvT : env.HasType lps.length Δ.toVCtx v (.sort w))
    (herr : ∀ ec m', (inv Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ r uE u' m', (inv Δ lps k ⋆ F) m' → den.expr r (.sort uE) →
      lkLevelToVLevel lps uE = some u' →
      env.IsDefEq lps.length Δ.toVCtx v (.sort u') (.sort w) → onOk r m') :
    inferEnsureSortCall Γc rt tc e s onErr onOk m := by
  dsimp only [inferEnsureSortCall, cCall1]
  exact cCall_intro <| hES (s := s) (F' := F) hm hdv hvT fun raw m1 hm1 hraw =>
    framedAdoptTcRes hl hext hm1 herr fun hr0 =>
      let ⟨uE, u', hd, hlu, hdeq⟩ := hraw hr0; hok raw uE u' m1 hm1 hd hlu hdeq

theorem framedEnsurePi {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps rt e v s w m} {F : Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hEP : TcEnsurePiHypF env lkenv tc inv den Γc k Δ lps)
    (hm : (inv Δ lps k ⋆ F) m) (hdv : denVOf env lkenv lps den.expr Δ e v)
    (hvT : env.HasType lps.length Δ.toVCtx v (.sort w))
    (herr : ∀ ec m', (inv Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ r nm domE bodyE bi A B m', (inv Δ lps k ⋆ F) m' →
      den.expr r (.forallE nm domE bodyE bi) →
      TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) →
      env.IsDefEq lps.length Δ.toVCtx v (.forallE A B) (.sort w) → onOk r m') :
    inferEnsurePiCall Γc rt tc e s onErr onOk m := by
  dsimp only [inferEnsurePiCall, cCall1]
  exact cCall_intro <| hEP (s := s) (F' := F) hm hdv hvT fun raw m1 hm1 hraw =>
    framedAdoptTcRes hl hext hm1 herr fun hr0 =>
      let ⟨nm, domE, bodyE, bi, A, B, hd, htr, hdeq⟩ := hraw hr0
      hok raw nm domE bodyE bi A B m1 hm1 hd htr hdeq

theorem framedWhnf {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps rt e v A m} {F : Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hW : TcWhnfHypF env lkenv tc inv den Γc k Δ lps)
    (hm : (inv Δ lps k ⋆ F) m) (hdv : denVOf env lkenv lps den.expr Δ e v)
    (hvT : env.HasType lps.length Δ.toVCtx v A)
    (herr : ∀ ec m', (inv Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ r r' m', (inv Δ lps k ⋆ F) m' → denVOf env lkenv lps den.expr Δ r r' →
      env.IsDefEq lps.length Δ.toVCtx v r' A → onOk r m') :
    inferWhnfCall Γc rt tc e onErr onOk m := by
  dsimp only [inferWhnfCall, cCall1]
  exact cCall_intro <| hW (F' := F) hm hdv hvT fun raw m1 hm1 hraw =>
    framedAdoptTcRes hl hext hm1 herr fun hr0 =>
      let ⟨r', hdr', hdeq⟩ := hraw hr0; hok raw r' m1 hm1 hdr' hdeq

theorem framedIsDefEq {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps t s t' s' A m} {F : Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    (hD : TcIsDefEqHypF env lkenv tc inv den Γc k lps)
    (hm : (inv Δ lps k ⋆ F) m) (hdt : denVOf env lkenv lps den.expr Δ t t')
    (hds : denVOf env lkenv lps den.expr Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (herr : ∀ ec m', (inv Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ eq m', (inv Δ lps k ⋆ F) m' →
      (eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) → onOk eq m') :
    inferIsDefEqCall Γc tc t s onErr onOk m := by
  dsimp only [inferIsDefEqCall, cCall1]
  refine cCall_intro <| hD (F' := F) hm hdt hds htT hsT fun res m1 hm1 hres => ?_
  by_cases h2 : res = 2#32
  · rw [ite_eq_left h2]; exact framedErrCode hl hext hm1 herr
  · rw [ite_eq_right h2]
    exact hok (decide (res = 1#32)) m1 hm1 fun h => hres (of_decide_eq_true h)

theorem u64VecMem_len {P Q : Mem 64 → Prop} {data sz cap ptrs m}
    (hm : (P ⋆ u64VecMem data sz cap ptrs ⋆ Q) m) : ptrs.length = sz.toNat := by
  obtain ⟨_, _, _, _, hPV, _⟩ := sep_iff.mp hm
  obtain ⟨_, _, _, _, _, hv⟩ := sep_iff.mp hPV
  by_cases hc0 : cap = 0#64
  · simp only [u64VecMem, hc0, ↓reduceIte] at hv; rw [hv.2.1, hv.2.2.1]; rfl
  · simp only [u64VecMem, hc0, ↓reduceIte] at hv; exact hv.2.1

theorem u64VecMem_rd64 {P Q : Mem 64 → Prop} {data sz cap ptrs i m}
    {cont : BitVec 64 → Mem 64 → Prop}
    (hm : (P ⋆ u64VecMem data sz cap ptrs ⋆ Q) m) (hlt : i.toNat < ptrs.length)
    (hk : cont ptrs[i.toNat] m) : mRd64 (data + i * 8#64) cont m := by
  have hm' : (u64VecMem data sz cap ptrs ⋆ (P ⋆ Q)) m := by
    rw [sep_comm P, sep_assoc] at hm; exact hm
  obtain ⟨R, hR⟩ := u64VecMem_getElem_cell hm' hlt
  exact ⟨ptrs[i.toNat], R, hR, hk⟩

theorem lkExpr_instantiatePure_forallE (nm : LkName) (t b : LkExpr) (bi : LkBinderInfo) (o : Nat)
    (s : List LkExpr) (r : Bool) :
    (LkExpr.forallE nm t b bi).instantiatePure o s r =
      .forallE nm (t.instantiatePure o s r) (b.instantiatePure (o + 1) s r) bi := by
  cases s with | nil => simp only [lkExpr_instantiatePure_nil] | cons _ _ => rfl

end

-- Pure `instantiatePure` / `abstractPure` round-trip lemmas for `infer_{lambda,pi,let}`.
private theorem absP_nil (e : LkExpr) (o : Nat) : e.abstractPure o [] = e := by
  unfold LkExpr.abstractPure; rfl
private theorem instP_app' (f a : LkExpr) (o : Nat) (s : List LkExpr) (r : Bool) :
    (LkExpr.app f a).instantiatePure o s r =
      .app (f.instantiatePure o s r) (a.instantiatePure o s r) := by
  cases s with | nil => simp only [lkExpr_instantiatePure_nil] | cons _ _ => rfl
private theorem instP_lam' (nm : LkName) (t b : LkExpr) (bi : LkBinderInfo) (o : Nat)
    (s : List LkExpr) (r : Bool) :
    (LkExpr.lam nm t b bi).instantiatePure o s r =
      .lam nm (t.instantiatePure o s r) (b.instantiatePure (o + 1) s r) bi := by
  cases s with | nil => simp only [lkExpr_instantiatePure_nil] | cons _ _ => rfl
private theorem instP_forallE' (nm : LkName) (t b : LkExpr) (bi : LkBinderInfo) (o : Nat)
    (s : List LkExpr) (r : Bool) :
    (LkExpr.forallE nm t b bi).instantiatePure o s r =
      .forallE nm (t.instantiatePure o s r) (b.instantiatePure (o + 1) s r) bi :=
  lkExpr_instantiatePure_forallE nm t b bi o s r
private theorem instP_letE' (nm : LkName) (t v b : LkExpr) (nd : Bool) (o : Nat)
    (s : List LkExpr) (r : Bool) :
    (LkExpr.letE nm t v b nd).instantiatePure o s r =
      .letE nm (t.instantiatePure o s r) (v.instantiatePure o s r) (b.instantiatePure (o + 1) s r)
        nd := by
  cases s with | nil => simp only [lkExpr_instantiatePure_nil] | cons _ _ => rfl
private theorem instP_mdata' (md : LkMData) (e : LkExpr) (o : Nat) (s : List LkExpr) (r : Bool) :
    (LkExpr.mdata md e).instantiatePure o s r = .mdata md (e.instantiatePure o s r) := by
  cases s with | nil => simp only [lkExpr_instantiatePure_nil] | cons _ _ => rfl
private theorem instP_proj' (sn : LkName) (i : Nat) (e : LkExpr) (o : Nat) (s : List LkExpr)
    (r : Bool) :
    (LkExpr.proj sn i e).instantiatePure o s r = .proj sn i (e.instantiatePure o s r) := by
  cases s with | nil => simp only [lkExpr_instantiatePure_nil] | cons _ _ => rfl
private theorem absP_app' (f a : LkExpr) (o : Nat) (s : List LkExpr) :
    (LkExpr.app f a).abstractPure o s = .app (f.abstractPure o s) (a.abstractPure o s) := by
  cases s with | nil => simp only [absP_nil] | cons _ _ => rfl
private theorem absP_lam' (nm : LkName) (t b : LkExpr) (bi : LkBinderInfo) (o : Nat)
    (s : List LkExpr) :
    (LkExpr.lam nm t b bi).abstractPure o s =
      .lam nm (t.abstractPure o s) (b.abstractPure (o + 1) s) bi := by
  cases s with | nil => simp only [absP_nil] | cons _ _ => rfl
private theorem absP_forallE' (nm : LkName) (t b : LkExpr) (bi : LkBinderInfo) (o : Nat)
    (s : List LkExpr) :
    (LkExpr.forallE nm t b bi).abstractPure o s =
      .forallE nm (t.abstractPure o s) (b.abstractPure (o + 1) s) bi := by
  cases s with | nil => simp only [absP_nil] | cons _ _ => rfl
private theorem absP_letE' (nm : LkName) (t v b : LkExpr) (nd : Bool) (o : Nat) (s : List LkExpr) :
    (LkExpr.letE nm t v b nd).abstractPure o s =
      .letE nm (t.abstractPure o s) (v.abstractPure o s) (b.abstractPure (o + 1) s) nd := by
  cases s with | nil => simp only [absP_nil] | cons _ _ => rfl
private theorem absP_mdata' (md : LkMData) (e : LkExpr) (o : Nat) (s : List LkExpr) :
    (LkExpr.mdata md e).abstractPure o s = .mdata md (e.abstractPure o s) := by
  cases s with | nil => simp only [absP_nil] | cons _ _ => rfl
private theorem absP_proj' (sn : LkName) (i : Nat) (e : LkExpr) (o : Nat) (s : List LkExpr) :
    (LkExpr.proj sn i e).abstractPure o s = .proj sn i (e.abstractPure o s) := by
  cases s with | nil => simp only [absP_nil] | cons _ _ => rfl

public section

theorem lkExpr_instantiatePure_fvars_bvr_le {ids : List LkName} :
    ∀ {e : LkExpr} {off : Nat}, e.structLooseBVarRange ≤ off + ids.length →
      (e.instantiatePure off (ids.map LkExpr.fvar) true).structLooseBVarRange ≤ off := by
  intro e; induction e with
  | bvar i =>
    intro off hb
    by_cases hne : (ids.map LkExpr.fvar).isEmpty = true
    · have h0 : ids.length = 0 := by
        have := List.isEmpty_iff.mp hne; simp at this; simp [this]
      unfold LkExpr.instantiatePure; rw [ite_eq_left hne]
      simp only [LkExpr.structLooseBVarRange] at hb ⊢; omega
    · unfold LkExpr.instantiatePure; rw [ite_eq_right hne]; dsimp only
      by_cases hlt : i < off
      · rw [ite_eq_left hlt]; exact hlt
      · rw [ite_eq_right hlt]
        have hrel : i - off < (ids.map LkExpr.fvar).length := by
          simp only [List.length_map]; have : i + 1 ≤ off + ids.length := hb; omega
        rw [ite_eq_left hrel]; simp only [↓reduceIte]
        have hidx : ids.length - 1 - (i - off) < ids.length := by
          simp only [List.length_map] at hrel; omega
        have hget : (ids.map LkExpr.fvar).getD ((ids.map LkExpr.fvar).length - 1 - (i - off))
            (.bvar 0) = .fvar ids[ids.length - 1 - (i - off)] := by
          simp [List.getD, List.getElem?_eq_getElem hidx]
        rw [hget]
        have hlift : (LkExpr.fvar ids[ids.length - 1 - (i - off)]).liftLooseBVarsPure 0 off =
            .fvar ids[ids.length - 1 - (i - off)] := by
          unfold LkExpr.liftLooseBVarsPure; split <;> rfl
        simp [hlift, LkExpr.structLooseBVarRange]
  | app _ _ ih1 ih2 =>
    intro off hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [instP_app']; exact Nat.max_le.mpr ⟨ih1 hb.1, ih2 hb.2⟩
  | lam _ _ _ _ ih1 ih2 =>
    intro off hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [instP_lam']; simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    have h2 := ih2 (off := off + 1) (by omega); exact ⟨ih1 hb.1, by omega⟩
  | forallE _ _ _ _ ih1 ih2 =>
    intro off hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [instP_forallE']; simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    have h2 := ih2 (off := off + 1) (by omega); exact ⟨ih1 hb.1, by omega⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    intro off hb; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [instP_letE']; simp only [LkExpr.structLooseBVarRange, Nat.max_le]
    have h3 := ih3 (off := off + 1) (by omega); exact ⟨⟨ih1 hb.1.1, ih2 hb.1.2⟩, by omega⟩
  | mdata _ _ ih => intro off hb; rw [instP_mdata']; exact ih hb
  | proj _ _ _ ih => intro off hb; rw [instP_proj']; exact ih hb
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro off _; unfold LkExpr.instantiatePure; split <;> exact Nat.zero_le _

end

private theorem lkAbstractScan_ids_some (off n : Nat) (id : LkName) :
    ∀ (ids : List LkName) (i : Nat), ids.Nodup → i + ids.length = n →
      ∀ (j : Nat) (_hj : j < ids.length), ids[j] = id →
        lkAbstractScan off n (.fvar id) (ids.map LkExpr.fvar) i =
          some (off + n - (i + j) - 1)
  | [], _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | fid :: rest, i, hnd, hlen, j, hj, hEq => by
    simp only [List.nodup_cons] at hnd
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hEq; subst hEq
      have hnone : lkAbstractScan off n (.fvar fid) (rest.map LkExpr.fvar) (i + 1) = none := by
        have hnot : fid ∉ rest := hnd.1; clear hlen hj hnd; generalize i + 1 = k
        induction rest generalizing k with
        | nil => rfl
        | cons q _ ihq =>
          simp only [List.mem_cons, not_or] at hnot
          simp [lkAbstractScan, ihq hnot.2 (k + 1), beq_eq_false_iff_ne.mpr hnot.1]
      simp [lkAbstractScan, hnone]
    | succ k =>
      simp only [List.getElem_cons_succ] at hEq
      have hrec := lkAbstractScan_ids_some off n id rest (i + 1) hnd.2 (by simp at hlen; omega)
        k (Nat.lt_of_succ_lt_succ hj) hEq
      simp [lkAbstractScan, hrec, show i + 1 + k = i + (k + 1) by omega]

private theorem lkAbstractScan_ids_none (off n : Nat) (id : LkName) :
    ∀ (ids : List LkName) (i : Nat), (∀ fid ∈ ids, fid ≠ id) →
      lkAbstractScan off n (.fvar id) (ids.map LkExpr.fvar) i = none
  | [], _, _ => rfl
  | fid :: rest, i, hnot => by
    have hbf : (id == fid) = false :=
      beq_eq_false_iff_ne.mpr (Ne.symm (hnot fid List.mem_cons_self))
    simp [lkAbstractScan, lkAbstractScan_ids_none off n id rest (i + 1)
      (fun x hx => hnot x (List.mem_cons_of_mem _ hx)), hbf]

public section

theorem lkExpr_abstractPure_instantiatePure_rev {ids : List LkName} (hnd : ids.Nodup) :
    ∀ {e : LkExpr} {off : Nat}, e.structLooseBVarRange ≤ off + ids.length →
      (∀ id ∈ ids, lkExprNoFVar id e) →
      (e.instantiatePure off (ids.map LkExpr.fvar) true).abstractPure off
        (ids.map LkExpr.fvar) = e := by
  intro e; induction e with
  | bvar i =>
    intro off hb _
    by_cases hne : (ids.map LkExpr.fvar).isEmpty = true
    · unfold LkExpr.instantiatePure LkExpr.abstractPure; rw [ite_eq_left hne, ite_eq_left hne]
    · unfold LkExpr.instantiatePure; rw [ite_eq_right hne]; dsimp only
      by_cases hlt : i < off
      · rw [ite_eq_left hlt]; unfold LkExpr.abstractPure; rw [ite_eq_right hne]
      · rw [ite_eq_right hlt]
        have hrel : i - off < (ids.map LkExpr.fvar).length := by
          simp only [List.length_map]; have : i + 1 ≤ off + ids.length := hb; omega
        rw [ite_eq_left hrel]; simp only [↓reduceIte]
        have hidx : ids.length - 1 - (i - off) < ids.length := by
          simp only [List.length_map] at hrel; omega
        have hget : (ids.map LkExpr.fvar).getD ((ids.map LkExpr.fvar).length - 1 - (i - off))
            (.bvar 0) = .fvar ids[ids.length - 1 - (i - off)] := by
          simp [List.getD, List.getElem?_eq_getElem hidx]
        rw [hget]
        have hlift : (LkExpr.fvar ids[ids.length - 1 - (i - off)]).liftLooseBVarsPure 0 off =
            .fvar ids[ids.length - 1 - (i - off)] := by
          unfold LkExpr.liftLooseBVarsPure; split <;> rfl
        have hiBound : i + 1 ≤ off + ids.length := hb
        have hrel' : i - off < ids.length := by simpa only [List.length_map] using hrel
        have hcalc : off + ids.length - (0 + (ids.length - 1 - (i - off))) - 1 = i := by omega
        rw [hlift]; by_cases ho0 : off = 0
        · subst ho0; simp only [↓reduceIte]
          unfold LkExpr.abstractPure; rw [ite_eq_right hne]; dsimp only
          rw [List.length_map,
            lkAbstractScan_ids_some 0 ids.length ids[ids.length - 1 - (i - 0)] ids 0 hnd
              (Nat.zero_add _) (ids.length - 1 - (i - 0)) hidx rfl]
          exact congrArg LkExpr.bvar hcalc
        · simp only [ho0, ↓reduceIte]
          unfold LkExpr.abstractPure; rw [ite_eq_right hne]; dsimp only
          rw [List.length_map,
            lkAbstractScan_ids_some off ids.length ids[ids.length - 1 - (i - off)] ids 0 hnd
              (Nat.zero_add _) (ids.length - 1 - (i - off)) hidx rfl]
          exact congrArg LkExpr.bvar hcalc
  | fvar nm =>
    intro off _ hfr
    have hne : ∀ id ∈ ids, id ≠ nm := fun id hid => fun heq => (hfr id hid) heq.symm
    by_cases hem : (ids.map LkExpr.fvar).isEmpty = true
    · unfold LkExpr.instantiatePure LkExpr.abstractPure; rw [ite_eq_left hem, ite_eq_left hem]
    · unfold LkExpr.instantiatePure; rw [ite_eq_right hem]; dsimp only
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; dsimp only
      rw [lkAbstractScan_ids_none off _ nm ids 0 hne]
  | app _ _ ih1 ih2 =>
    intro off hb hfr; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [instP_app', absP_app', ih1 hb.1 (fun id h => (hfr id h).1),
      ih2 hb.2 (fun id h => (hfr id h).2)]
  | lam _ _ _ _ ih1 ih2 =>
    intro off hb hfr; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [instP_lam', absP_lam', ih1 hb.1 (fun id h => (hfr id h).1),
      ih2 (off := off + 1) (by omega) (fun id h => (hfr id h).2)]
  | forallE _ _ _ _ ih1 ih2 =>
    intro off hb hfr; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [instP_forallE', absP_forallE', ih1 hb.1 (fun id h => (hfr id h).1),
      ih2 (off := off + 1) (by omega) (fun id h => (hfr id h).2)]
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    intro off hb hfr; simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hb
    rw [instP_letE', absP_letE', ih1 hb.1.1 (fun id h => (hfr id h).1),
      ih2 hb.1.2 (fun id h => (hfr id h).2.1),
      ih3 (off := off + 1) (by omega) (fun id h => (hfr id h).2.2)]
  | mdata _ _ ih => intro off hb hfr; rw [instP_mdata', absP_mdata', ih hb hfr]
  | proj _ _ _ ih => intro off hb hfr; rw [instP_proj', absP_proj', ih hb hfr]
  | mvar id =>
    intro off _ _
    have hmNone : ∀ (xs : List LkName) (n k : Nat),
        lkAbstractScan off n (.mvar id) (xs.map LkExpr.fvar) k = none := by
      intro xs n; induction xs with
      | nil => intro _; rfl
      | cons _ _ ihx => intro k; simp [lkAbstractScan, ihx (k + 1)]
    by_cases hem : (ids.map LkExpr.fvar).isEmpty = true
    · simp [LkExpr.instantiatePure, LkExpr.abstractPure, hem]
    · unfold LkExpr.instantiatePure; rw [ite_eq_right hem]; dsimp only
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; dsimp only; rw [hmNone ids _ 0]
  | sort _ | const _ _ | lit _ =>
    intro off _ _; by_cases hem : (ids.map LkExpr.fvar).isEmpty = true <;>
      simp [LkExpr.instantiatePure, LkExpr.abstractPure, hem]

end

/-! ## 5. Direct Unframed/Framed Proofs (`inst1_app`, `inst1_let`, `infer_const`) -/

public section

/-- **Direct Unframed Proof #1 (`inst1_app_sound`)**: discharges `TcLowerDeepInv.inst1_app_sound`
directly from `TcInferCicMeta` + `TcInferLowerExt` with ZERO framing bridge assumptions! -/
theorem inst1_app_sound_of_lower {env lkenv tc inv den Γext}
    (hmC : TcInferCicMeta env lkenv den.expr)
    (hl : TcInferLowerExt env lkenv tc inv den Γext)
    {Δ lps k rt fb arg nm domE bodyE bi fE aE f' a' A' A2' B' u m} {F : Mem 64 → Prop}
    {Q : Post t1}
    (hm : (inv Δ lps k ⋆ F) m) (hfb : den.expr fb bodyE) (harg : den.expr arg aE)
    (htrPi : TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A' B'))
    (htrF : TrExprS env lkenv lps Δ fE f') (htrA : TrExprS env lkenv lps Δ aE a')
    (hfT : env.HasType lps.length Δ.toVCtx f' (.forallE A' B'))
    (haT : env.HasType lps.length Δ.toVCtx a' A2')
    (hconv : env.IsDefEq lps.length Δ.toVCtx A2' A' (.sort u))
    (hQ : ∀ res m', (inv Δ lps k ⋆ F) m' →
      (res ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ (.app fE aE) res) → Q (res, ()) m') :
    Γext "lk_expr_instantiate1" t3 t1 (rt, fb, arg, ()) m Q (fun _ _ _ _ => False) := by
  have hwf : env.CtxWF lps.length Δ.toVCtx := by
    obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp hm; exact hl.inv_ctx_wf Δ lps k m1 h1
  cases htrPi with | forallE _ htrBody =>
  have ha' : env.HasType lps.length Δ.toVCtx a' A' := VEnv.HasType.defeq hconv haT
  have htrRet : TrExprS env lkenv lps Δ (bodyE.instantiatePure 0 [aE] false) (B'.inst a' 0) :=
    trExprS_instantiate1_lam hmC.closed htrBody htrA ha'
  have happT : env.HasType lps.length Δ.toVCtx (.app f' a') (B'.inst a' 0) :=
    VEnv.HasType.app hfT ha'
  obtain ⟨uR, huR⟩ := hmC.hasType_isType hwf happT
  exact hl.inst1_ok Δ lps k rt fb arg bodyE aE m F Q hm hfb harg fun res m' hm' hres =>
    hQ res m' hm' fun hr0 =>
      ⟨_, .app f' a', B'.inst a' 0, uR, hres hr0,
        .app htrF htrA hfT haT hconv htrRet, .app htrF htrA, htrRet, happT, huR⟩

/-- **Direct Unframed Proof #2 (`inst1_let_sound`)**: discharges `TcLowerDeepInv.inst1_let_sound`
directly from `TcInferCicMeta` + `TcInferLowerExt` with ZERO framing bridge assumptions! -/
theorem inst1_let_sound_of_lower {env lkenv tc inv den Γext}
    (hmC : TcInferCicMeta env lkenv den.expr)
    (hl : TcInferLowerExt env lkenv tc inv den Γext)
    {Δ lps k rt lb lv nm ty val body nd e' A m} {F : Mem 64 → Prop} {Q : Post t1}
    (hm : (inv Δ lps k ⋆ F) m) (hlb : den.expr lb body) (hlv : den.expr lv val)
    (htrLet : TrExprS env lkenv lps Δ (.letE nm ty val body nd) e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ res m', (inv Δ lps k ⋆ F) m' →
      (res ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ res r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (res, ()) m') :
    Γext "lk_expr_instantiate1" t3 t1 (rt, lb, lv, ()) m Q (fun _ _ _ _ => False) := by
  cases htrLet with | letE _ hval _ _ hbody =>
  have htrInst : TrExprS env lkenv lps Δ (body.instantiatePure 0 [val] false) e' :=
    trExprS_instantiate1_let hmC.closed hbody hval
  exact hl.inst1_ok Δ lps k rt lb lv body val m F Q hm hlb hlv fun res m' hm' hres =>
    hQ res m' hm' fun hr0 => ⟨e', ⟨_, hres hr0, htrInst⟩, heT⟩

end

private theorem checkLevelsLoop_framed {env lkenv tc inv den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc inv den Γext) (hext : ExtSub Γext Γc)
    {k Δ lps} {F : Mem 64 → Prop} {onOk : Mem 64 → Prop} {Q : Post tExpE}
    (hFail : ∀ ec m', (inv Δ lps k ⋆ F) m' → Q (false, 0#64, ec, ()) m') :
    ∀ (us : List LkLevel) (cur : BitVec 64) (m : Mem 64),
      (inv Δ lps k ⋆ F) m → hl.denLvls cur us →
      (∀ us' m', (inv Δ lps k ⋆ F) m' → lkLevelsToVLevels lps us = some us' → onOk m') →
      leanTcCheckLevelsLoop Γc tc onOk Q (us.length + 1) cur m
  | [], cur, m, hm, hdl, hOk => by
    dsimp only [leanTcCheckLevelsLoop]
    have hnot : ¬ (cur ≠ 0#64 ∧ (cur &&& 1#64) = 0#64) := fun h => by
      obtain ⟨_, _, hc⟩ := (hl.denLvls_cons_iff cur [] hdl).mp h; cases hc
    rw [ite_eq_right hnot]; exact hOk [] m hm rfl
  | u :: rest, cur, m, hm, hdl, hOk => by
    dsimp only [leanTcCheckLevelsLoop]
    have hcons : cur ≠ 0#64 ∧ (cur &&& 1#64) = 0#64 :=
      (hl.denLvls_cons_iff cur (u :: rest) hdl).mpr ⟨u, rest, rfl⟩
    rw [ite_eq_left hcons]
    ecallI hext hl.listHead_ok Δ lps k cur m F _ hm fun hd m1 hm1 hhd _ => ?_
    ecallI hext hl.checkLevel_ok Δ lps k hd u m1 F _ hm1 (hhd u rest hdl) fun ok m2 hm2 hok => ?_
    dsimp only
    by_cases h0 : ok = 0#32
    · rw [ite_eq_left h0]; exact framedErrCode hl hext hm2 hFail
    · rw [ite_eq_right h0]; obtain ⟨u', hu'⟩ := hok h0
      ecallI hext hl.listTail_ok Δ lps k cur m2 F _ hm2 fun tl m3 hm3 htl => ?_
      exact checkLevelsLoop_framed hl hext hFail rest tl m3 hm3 (htl u rest hdl)
        fun rest' m' hm' hrest' =>
          hOk (u' :: rest') m' hm' (by simp [lkLevelsToVLevels, hu', hrest'])

public section

/-- **Direct Unframed/Framed Proof #3 (`infer_const_realizes`)**: walks every branch and
`leanTcCheckLevelsLoop` of compiled `leanTcInferConstantSpec`! -/
theorem infer_const_realizes_of_lower {env lkenv tc inv den Γext}
    (heP : TcEnvProjMeta env lkenv) (hl : TcInferLowerExt env lkenv tc inv den Γext)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {k Δ lps rt e nm ls io m Q} {F : Mem 64 → Prop}
    (hm : (inv Δ lps k ⋆ F) m) (hd : den.expr e (.const nm ls))
    (hpre : TcInferPre env lkenv lps Δ io (.const nm ls))
    (hQ : ∀ ok r err m', (inv Δ lps k ⋆ F) m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.const nm ls) r) → Q (ok, r, err, ()) m') :
    leanTcInferConstantSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hFail : ∀ ec m', (inv Δ lps k ⋆ F) m' → Q (false, 0#64, ec, ()) m' :=
    fun ec m' hm' => hQ false 0#64 ec m' hm' fun hc => by cases hc
  dsimp only [leanTcInferConstantSpec]
  refine framedTcStPool hl hm fun pool => ?_
  ecallI hext hl.ctorGet_ok Δ lps k e 0#32 m F _ hm
    fun nmP m1 hm1 _ hnm _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  have hdNm : den.name nmP nm := hnm rfl nm ls hd
  ecallI hext hl.ctorGet_ok Δ lps k e 1#32 m1 F _ hm1
    fun lsP m2 hm2 _ _ hls _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  have hdLs : hl.denLvls lsP ls := hls rfl nm ls hd
  refine framedTcFindCinfo hl hext hm2 hdNm fun ci m3 hm3 hci => ?_
  dsimp only [leanTcInferConstAfterCi]
  by_cases hci0 : ci = 0#64
  · rw [ite_eq_left hci0]; exact framedFail hl hext hm3 hFail
  · rw [ite_eq_right hci0]
    obtain ⟨cinfo, hdCi, hfind⟩ := hci hci0
    obtain ⟨vc, hvc, _, huv, htrTy, uTy, htyT⟩ := heP.trEnv.consts_tr nm cinfo hfind
    ecallI hext hl.cinfoLparams_ok Δ lps k ci cinfo m3 F _ hm3 hdCi fun psP m4 hm4 hdPs => ?_
    ecallI hext hl.listLen_ok Δ lps k psP m4 F _ hm4 fun np m5 hm5 hnp _ => ?_
    ecallI hext hl.listLen_ok Δ lps k lsP m5 F _ hm5 fun nl m6 hm6 _ hnl => ?_
    dsimp only
    by_cases hlenNe : np ≠ nl
    · rw [ite_eq_left hlenNe]; exact framedFail hl hext hm6 hFail
    · rw [ite_eq_right hlenNe]
      have hlenEq : ls.length = cinfo.toConstantVal.levelParams.length := by
        have heq : np = nl := Decidable.of_not_not hlenNe
        rw [← hnl ls hdLs, ← heq, hnp _ hdPs]
      have hinstTy : ∀ us' m7, (inv Δ lps k ⋆ F) m7 → lkLevelsToVLevels lps ls = some us' →
          cCall1 Γc "lk_cinfo_type" t1 i64 (ci, ()) (fun cty =>
            cCall1 Γc "lk_expr_instantiate_lparams" t5 i64 (rt, pool, cty, psP, lsP, ())
              (fun res => mAdoptExpr Γc tc res (fun ec m' => Q (false, 0#64, ec, ()) m')
                (fun v m' => Q (true, v, 0#32, ()) m'))) m7 := fun us' m7 hm7 hus' => by
        have ⟨husLen, hwfU⟩ := lkLevelsToVLevels_wf hus'
        have husUvars : us'.length = vc.uvars := husLen.trans (hlenEq.trans huv.symm)
        have htrRaw : TrExprS env lkenv lps Δ
            (lkExprInstantiateLParamsRaw cinfo.toConstantVal.type
              cinfo.toConstantVal.levelParams ls)
            (vc.type.instL us') :=
          trExprS_instantiateLParamsRaw hlenEq hus' (heP.const_proj_instL hlenEq hus') htrTy
        have hleEquiv := lkExpr_instantiateLParamsPure_levelEquiv_raw hlenEq hus'
          (trExprS_levelsValid htrTy)
        have htySort :
            env.HasType lps.length Δ.toVCtx (vc.type.instL us') (.sort (uTy.inst us')) := by
          simpa [VEnv.HasType, VExpr.instL] using
            vEnv_isDefEq_append_tail (Γtail := Δ.toVCtx) (htyT.instL hwfU)
        ecallI hext hl.cinfoType_ok Δ lps k ci cinfo m7 F _ hm7 hdCi fun cty m8 hm8 hdCty => ?_
        ecallI hext hl.instLParams_ok Δ lps k rt pool cty psP lsP cinfo.toConstantVal.type
          cinfo.toConstantVal.levelParams ls m8 F _ hm8 hdCty hdPs hdLs fun res m9 hm9 hres => ?_
        refine framedAdoptExpr hl hext hm9 hFail fun hr0 => ?_
        have hdRaw : den.expr res (lkExprInstantiateLParamsRaw cinfo.toConstantVal.type
            cinfo.toConstantVal.levelParams ls) := by
          obtain ⟨m9a, _, _, _, h9a, _⟩ := sep_iff.mp hm9
          exact hl.den_levelEquiv Δ lps k m9a res _ _ h9a (hres hr0) hleEquiv
        exact hQ true res 0#32 m9 hm9 fun _ =>
          ⟨_, .const (lkNameToVName nm) us', vc.type.instL us', uTy.inst us', hdRaw,
            .const hfind hvc hus' husUvars htrRaw, .const hus', htrRaw,
            VEnv.HasType.const hvc husUvars hwfU, htySort⟩
      cases io
      · simp only [↓reduceIte]
        have hRunLvls : ∀ mx, (inv Δ lps k ⋆ F) mx →
            ∃ n, leanTcCheckLevelsLoop Γc tc _ Q n lsP mx := fun mx hmx =>
          ⟨ls.length + 1, checkLevelsLoop_framed hl hext hFail ls lsP mx hmx hdLs hinstTy⟩
        have hChkDef : ∀ m7, (inv Δ lps k ⋆ F) m7 →
            cCall1 Γc "lk_cinfo_is_defn" t1 i32 (ci, ()) (fun isd m8 =>
              if isd ≠ 0#32 then cCall1 Γc "lk_cinfo_val" t1 i64 (ci, ()) (fun dv =>
                cCall1 Γc "lk_defn_val_safety" t1 i32 (dv, ()) (fun dsf m9 =>
                  if dsf = 2#32 then mRd32 (tc + 32#64) (fun ds m10 =>
                    if ds = 1#32 then mTcFail Γc tc 13#32 e 0#64 nmP
                      (fun ec m' => Q (false, 0#64, ec, ()) m') m10
                    else ∃ n, leanTcCheckLevelsLoop Γc tc _ Q n lsP m10) m9
                  else ∃ n, leanTcCheckLevelsLoop Γc tc _ Q n lsP m9)) m8
              else ∃ n, leanTcCheckLevelsLoop Γc tc _ Q n lsP m8) m7 := fun m7 hm7 => by
          ecallI hext hl.cinfoIsDefn_ok Δ lps k ci m7 F _ hm7 fun isd m8 hm8 => ?_; dsimp only
          by_cases hisd : isd ≠ 0#32
          · rw [ite_eq_left hisd]
            ecallI hext hl.cinfoVal_ok Δ lps k ci m8 F _ hm8 fun dv m9 hm9 _ => ?_
            ecallI hext hl.defnValSafety_ok Δ lps k dv m9 F _ hm9 fun dsf m10 hm10 => ?_; dsimp only
            by_cases hdsf : dsf = 2#32
            · rw [ite_eq_left hdsf]
              refine frame_ex_rd32 hm10 (fun m0 h0 => (hl.inv_ptrs Δ lps k m0 h0).2.2.2.2.1)
                fun ds => ?_
              by_cases hds1 : ds = 1#32
              · rw [ite_eq_left hds1]; exact framedFail hl hext hm10 hFail
              · rw [ite_eq_right hds1]; exact hRunLvls m10 hm10
            · rw [ite_eq_right hdsf]; exact hRunLvls m10 hm10
          · rw [ite_eq_right hisd]; exact hRunLvls m8 hm8
        ecallI hext hl.cinfoIsUnsafe_ok Δ lps k ci m6 F _ hm6 fun isu m7 hm7 => ?_; dsimp only
        by_cases hisu : isu ≠ 0#32
        · rw [ite_eq_left hisu]
          refine frame_ex_rd32 hm7 (fun m0 h0 => (hl.inv_ptrs Δ lps k m0 h0).2.2.2.2.1)
            fun ds => ?_
          by_cases hds0 : ds ≠ 0#32
          · rw [ite_eq_left hds0]; exact framedFail hl hext hm7 hFail
          · rw [ite_eq_right hds0]; exact hChkDef m7 hm7
        · rw [ite_eq_right hisu]; exact hChkDef m7 hm7
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨_, _, htrC, _⟩ := hpre rfl
        cases htrC with | const hus' => exact hinstTy _ m6 hm6 hus'

end

/-! ## 6. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 ext_mem_by_anyI
#assert_std3 cCall_extSub
#assert_std3 toLevelEquivTcDen
#assert_std3 toLevelEquivTcDen_of_union
#assert_std3 toLevelEquivTcDen_expr_closed
#assert_std3 toLevelEquivTcDen_sort_closed
#assert_std3 toLevelEquivTcDen_mdata_le
#assert_std3 u64VecMem
#assert_std3 u64VecMem_empty_intro
#assert_std3 u64VecMem_getElem_cell
#assert_std3 u64VecMem_push_write
#assert_std3 TcInferCicMeta
#assert_std3 TrProjFieldPrefix
#assert_std3 trProjFieldPrefix_to_fields
#assert_std3 TrProjPeelPrefix
#assert_std3 trProjPeelPrefix_to_peelParams
#assert_std3 TcEnvProjMeta
#assert_std3 TcInferCoreHyp
#assert_std3 TcEnsureSortHyp
#assert_std3 TcEnsurePiHyp
#assert_std3 TcIsDefEqHyp
#assert_std3 TcWhnfHyp
#assert_std3 TcInferCoreHypF
#assert_std3 TcEnsureSortHypF
#assert_std3 TcEnsurePiHypF
#assert_std3 TcIsDefEqHypF
#assert_std3 TcWhnfHypF
#assert_std3 TcLowerDeepInferPart
#assert_std3 tcLowerDeepInferPart_of_deepInv
#assert_std3 TcLowerDeepInferFramed
#assert_std3 lkMkPiLamPure
#assert_std3 lkMkPiLetPure
#assert_std3 TcInferLowerExt
#assert_std3 listRel_append
#assert_std3 sep_swap_mid
#assert_std3 sep_reassoc_r
#assert_std3 sep_reassoc_l
#assert_std3 frame_rd64
#assert_std3 frame_ex_rd64
#assert_std3 frame_ex_rd32
#assert_std3 framedTcStPool
#assert_std3 framedFail
#assert_std3 framedErrCode
#assert_std3 framedAdoptExpr
#assert_std3 framedAdoptTcRes
#assert_std3 framedTcFindCinfo
#assert_std3 framedNameEq
#assert_std3 framedLctxSave
#assert_std3 framedLctxRestore
#assert_std3 framedObjVecPush
#assert_std3 framedCollectAppArgs
#assert_std3 framedEnsureSort
#assert_std3 framedEnsurePi
#assert_std3 framedWhnf
#assert_std3 framedIsDefEq
#assert_std3 u64VecMem_len
#assert_std3 u64VecMem_rd64
#assert_std3 lkExpr_instantiatePure_forallE
#assert_std3 lkExpr_instantiatePure_fvars_bvr_le
#assert_std3 lkExpr_abstractPure_instantiatePure_rev
#assert_std3 inst1_app_sound_of_lower
#assert_std3 inst1_let_sound_of_lower
#assert_std3 infer_const_realizes_of_lower

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
