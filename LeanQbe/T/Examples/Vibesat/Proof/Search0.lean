/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Src.Search
public import LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
public import LeanQbe.T.Examples.Kissat.Proof.Search.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Internal.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Limits.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Extend.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Collect.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Decide.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Restart.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Reorder.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Walk.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Compact.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Reduce.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Analyze.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Parse.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Dimacs.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Probe.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Lucky.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Eliminate.Spec
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp8
import LeanQbe.T.Examples.Vibesat.Proof.SearchHelpers
import LeanQbe.T.Examples.Kissat.Proof.Search.CalleeShim0
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts4
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep

/-!
# Canonical WP & Segment Certificate for `Vibesat.Src.Search` (`Vibesat.Proof.Search`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proof.Search

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec

@[expose] public def kissatSearchDeps : List SpecEntry :=
  Kissat.Proof.Internal.Spec.specs ++ Kissat.Proof.Limits.Spec.specs ++
  Kissat.Proof.Extend.Spec.specs ++ Kissat.Proof.Collect.Spec.specs ++
  Kissat.Proof.Tiers.Spec.specs ++ Kissat.Proof.Decide.Spec.specs ++
  Kissat.Proof.Restart.Spec.specs ++ Kissat.Proof.Reorder.Spec.specs ++
  Kissat.Proof.Walk.Spec.specs ++ Kissat.Proof.Compact.Spec.specs ++
  Kissat.Proof.Backtrack.Spec.specs ++ Kissat.Proof.Reduce.Spec.specs ++
  Kissat.Proof.Analyze.Spec.specs ++ Kissat.Proof.Parse.Spec.specs ++
  Kissat.Proof.Dimacs.Spec.specs ++ Kissat.Proof.Probe.Spec.specs ++
  Kissat.Proof.Lucky.Spec.specs ++ Kissat.Proof.Eliminate.Spec.specs ++
  Kissat.Proof.PropSearch.Spec.specs

private def renameEnv (Γ : Env) (oldSym newSym : Sym) : Env :=
  fun f as rs xs m Q X => Γ (if f == oldSym then newSym else f) as rs xs m Q X

mutual
private inductive RenameCallRel (oldSym newSym : Sym) :
    ∀ {rs : List Ty}, Expr Val Cont rs → Expr Val Cont rs → Prop
  | ret {rs : List Ty} (a : Tup (Arg Val) rs) : RenameCallRel oldSym newSym (.ret a) (.ret a)
  | hlt {rs : List Ty} : RenameCallRel oldSym newSym (.hlt (rs := rs)) .hlt
  | let_ {bs rs : List Ty} (op : Op Val bs)
      {k₁ k₂ : Tup Val bs → Expr Val Cont rs}
      (hk : ∀ v, RenameCallRel oldSym newSym (k₁ v) (k₂ v)) :
      RenameCallRel oldSym newSym (.let_ op k₁) (.let_ op k₂)
  | load {t : Ty} {rs : List Ty} (a : Arg Val i64)
      {k₁ k₂ : Val t → Expr Val Cont rs}
      (hk : ∀ v, RenameCallRel oldSym newSym (k₁ v) (k₂ v)) :
      RenameCallRel oldSym newSym (.load t a k₁) (.load t a k₂)
  | store {t : Ty} {rs : List Ty} (v : Arg Val t) (a : Arg Val i64)
      {k₁ k₂ : Expr Val Cont rs} (hk : RenameCallRel oldSym newSym k₁ k₂) :
      RenameCallRel oldSym newSym (.store v a k₁) (.store v a k₂)
  | jnz {rs : List Ty} (c : Arg Val .bool) {t₁ t₂ e₁ e₂ : Expr Val Cont rs}
      (ht : RenameCallRel oldSym newSym t₁ t₂)
      (he : RenameCallRel oldSym newSym e₁ e₂) :
      RenameCallRel oldSym newSym (.jnz c t₁ e₁) (.jnz c t₂ e₂)
  | jump {ts rs : List Ty} (j : Cont ts) (as : Tup (Arg Val) ts) :
      RenameCallRel oldSym newSym (.jump (rs := rs) j as) (.jump j as)
  | group {rs : List Ty} {bss : List (List Ty)}
      {bs₁ bs₂ : Tup Cont bss → Blocks Val Cont rs bss}
      {e₁ e₂ : Tup Cont bss → Expr Val Cont rs}
      (hbs : ∀ js, RenameBlocksRel oldSym newSym (bs₁ js) (bs₂ js))
      (he : ∀ js, RenameCallRel oldSym newSym (e₁ js) (e₂ js)) :
      RenameCallRel oldSym newSym (.group bs₁ e₁) (.group bs₂ e₂)
  | call {as bs rs : List Ty} (f g : Sym) (args : Tup (Arg Val) as)
      {k₁ k₂ : Tup Val bs → Expr Val Cont rs}
      (hfg : g = if f == oldSym then newSym else f)
      (hk : ∀ v, RenameCallRel oldSym newSym (k₁ v) (k₂ v)) :
      RenameCallRel oldSym newSym (.call f args k₁) (.call g args k₂)
  | exit {cs rs : List Ty} (g : Sym) (as : Tup (Arg Val) cs) :
      RenameCallRel oldSym newSym (.exit (rs := rs) g as) (.exit g as)

private inductive RenameBlocksRel (oldSym newSym : Sym) :
    ∀ {rs : List Ty} {bss : List (List Ty)}, Blocks Val Cont rs bss → Blocks Val Cont rs bss → Prop
  | nil {rs : List Ty} : RenameBlocksRel oldSym newSym (rs := rs) .nil .nil
  | cons {rs ts : List Ty} {bss : List (List Ty)}
      {b₁ b₂ : Tup Val ts → Expr Val Cont rs}
      {bs₁ bs₂ : Blocks Val Cont rs bss}
      (hb : ∀ xs, RenameCallRel oldSym newSym (b₁ xs) (b₂ xs))
      (hbs : RenameBlocksRel oldSym newSym bs₁ bs₂) :
      RenameBlocksRel oldSym newSym (.cons b₁ bs₁) (.cons b₂ bs₂)
end

mutual
private theorem closed_renameBlocks {Γ : Env} {oldSym newSym : Sym} {X : XPost} :
    ∀ {rs : List Ty} {bss : List (List Ty)}
      {bs₁ bs₂ : Blocks Val Cont rs bss} {Q : Post rs} {Js : Tup Cont bss},
      RenameBlocksRel oldSym newSym bs₁ bs₂ →
      (Closed (renameEnv Γ oldSym newSym) Q X bs₁ Js ↔ Closed Γ Q X bs₂ Js)
  | _, [], .nil, .nil, _, (), .nil => Iff.rfl
  | _, _ :: _, .cons _ _, .cons _ _, Q, (_, Js'), .cons hb hbs => by
    have ih := @closed_renameBlocks Γ oldSym newSym X _ _ _ _ Q Js' hbs
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun xs m hm => h1 xs m ((wp_renameCall (hb xs)).2 hm), ih.1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun xs m hm => h1 xs m ((wp_renameCall (hb xs)).1 hm), ih.2 h2⟩

private theorem wp_renameCall {Γ : Env} {oldSym newSym : Sym} {X : XPost} :
    ∀ {rs : List Ty} {e₁ e₂ : Expr Val Cont rs},
      RenameCallRel oldSym newSym e₁ e₂ →
      ∀ {Q : Post rs} {m : Mem 64},
        wp (renameEnv Γ oldSym newSym) Q X e₁ m ↔ wp Γ Q X e₂ m
  | _, _, _, .ret _, _, _ => Iff.rfl
  | _, _, _, .hlt, _, _ => Iff.rfl
  | _, _, _, .let_ _ hk, _, _ =>
    ⟨fun h => Op.wp_mono (fun r hr => (wp_renameCall (hk r)).1 hr) h,
     fun h => Op.wp_mono (fun r hr => (wp_renameCall (hk r)).2 hr) h⟩
  | _, _, _, .load _ hk, _, _ =>
    ⟨fun ⟨v, hv, cont⟩ => ⟨v, hv, (wp_renameCall (hk v)).1 cont⟩,
     fun ⟨v, hv, cont⟩ => ⟨v, hv, (wp_renameCall (hk v)).2 cont⟩⟩
  | _, _, _, .store _ _ hk, _, _ =>
    ⟨fun ⟨hs, cont⟩ => ⟨hs, (wp_renameCall hk).1 cont⟩,
     fun ⟨hs, cont⟩ => ⟨hs, (wp_renameCall hk).2 cont⟩⟩
  | _, _, _, .jnz _ ht he, _, _ =>
    ⟨fun ⟨h1, h2⟩ => ⟨fun hc => (wp_renameCall ht).1 (h1 hc),
        fun hc => (wp_renameCall he).1 (h2 hc)⟩,
     fun ⟨h1, h2⟩ => ⟨fun hc => (wp_renameCall ht).2 (h1 hc),
        fun hc => (wp_renameCall he).2 (h2 hc)⟩⟩
  | _, _, _, .jump _ _, _, _ => Iff.rfl
  | _, _, _, .group hbs he, _, _ => by
    constructor
    · intro h Js hCl
      have hc := (closed_renameBlocks (hbs Js)).2 hCl
      exact (wp_renameCall (he Js)).1 (h Js hc)
    · intro h Js hCl
      have hc := (closed_renameBlocks (hbs Js)).1 hCl
      exact (wp_renameCall (he Js)).2 (h Js hc)
  | _, _, _, .call f g args hfg hk, _, _ => by
    subst hfg
    constructor
    · rintro ⟨P, E, hcall, hP, hE⟩
      exact ⟨P, E, hcall, fun r m' hp => (wp_renameCall (hk r)).1 (hP r m' hp), hE⟩
    · rintro ⟨P, E, hcall, hP, hE⟩
      exact ⟨P, E, hcall, fun r m' hp => (wp_renameCall (hk r)).2 (hP r m' hp), hE⟩
  | _, _, _, .exit _ _, _, _ => Iff.rfl
end

public theorem vibesat_simplify_m6_wp {Γ : Env} (hDeps : Γ.Sat kissatSearchDeps) :
    ∀ xs m Q X, Kissat.Proof.Search.Spec.simplifySpec xs m Q X →
      Func.wp Γ Search.vibesat_simplify_m6.body xs m Q X :=
  fun xs m Q X hs => kissat_simplify_legacy_wp hDeps xs m Q X hs

private theorem vibesat_search_m6_rel :
    ∀ p, RenameCallRel "kissat_simplify" "vibesat_simplify_m6"
      (Kissat.Src.Search.kissat_search.body Val Cont p)
      (Search.vibesat_search_m6.body Val Cont p) := by
  intro p
  unfold Search.vibesat_search_m6 Kissat.Src.Search.kissat_search
  unfold Search.vibesat_search_m6_body Kissat.Src.Search.kissat_search_body
  repeat (first
    | exact RenameCallRel.ret _
    | exact RenameCallRel.hlt
    | exact RenameCallRel.jump _ _
    | exact RenameCallRel.exit _ _
    | refine RenameCallRel.let_ _ (fun _ => ?_)
    | refine RenameCallRel.load _ (fun _ => ?_)
    | refine RenameCallRel.store _ _ ?_
    | refine RenameCallRel.jnz _ ?_ ?_
    | refine RenameCallRel.group (fun _ => ?_) (fun _ => ?_)
    | refine RenameCallRel.call _ _ _ rfl (fun _ => ?_)
    | exact RenameBlocksRel.nil
    | refine RenameBlocksRel.cons (fun _ => ?_) ?_)

public theorem vibesat_search_m6_wp {Γ : Env} (hDeps : Γ.Sat kissatSearchDeps)
    (hSimp : Γ.Has "vibesat_simplify_m6" Kissat.Proof.Search.Spec.simplifySpec) :
    ∀ xs m Q X, Kissat.Proof.Search.Spec.searchSpec xs m Q X →
      Func.wp Γ Search.vibesat_search_m6.body xs m Q X := by
  intro xs m Q X hPre
  unfold Func.wp
  refine (wp_renameCall (vibesat_search_m6_rel xs)).1 ?_
  have hDeps' : (renameEnv Γ "kissat_simplify" "vibesat_simplify_m6").Sat
      Kissat.Proof.Search.searchDeps := by
    intro e he xs' m' Q' X' hs'
    have hne : (e.name == "kissat_simplify") = false := by
      have hmem : e.name ∈ Kissat.Proof.Search.searchDeps.map SpecEntry.name :=
        List.mem_map_of_mem he
      cases hc : (e.name == "kissat_simplify")
      · rfl
      · have hEq : e.name = "kissat_simplify" := beq_iff_eq.mp hc
        rw [hEq] at hmem
        have hNot : "kissat_simplify" ∉ Kissat.Proof.Search.searchDeps.map SpecEntry.name := by
          change "kissat_simplify" ∉ kissatSearchDeps.map SpecEntry.name
          decide
        exact absurd hmem hNot
    simpa [renameEnv, hne] using hDeps e he xs' m' Q' X' hs'
  have hSimp' : (renameEnv Γ "kissat_simplify" "vibesat_simplify_m6").Has
      "kissat_simplify" Kissat.Proof.Search.Spec.simplifySpec := by
    intro xs' m' Q' X' hs'
    simpa [renameEnv] using hSimp xs' m' Q' X' hs'
  exact kissat_search_legacy_wp hDeps' hSimp' xs m Q X hPre

@[expose] public def vibesatSearchDeps : List SpecEntry :=
  kissatSearchDeps ++
    [⟨"vibesat_xorgauss_wasm", [i64, i64], [i64], vibesatXorgaussWasmSpec, true⟩]

@[expose] public def WasmVmCellMem (vmCtx memBase memLen memCap : BitVec 64) :
    Mem 64 → Prop :=
  cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
    cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat

@[expose] public def wasmOptFrame (vmCtx memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  if vmCtx = 0#64 then R else WasmVmCellMem vmCtx memBase memLen memCap ⋆ R

@[expose] public def vibesatPreprocessSpec : Spec [i64, i64] [i64] :=
  fun args m Q _ =>
    match args with
    | (h, vmCtx, ()) =>
      ∃ c F0 ext s memBase memLen memCap R,
        h = c.hdr ∧
        Kissat.Proof.Spec.FullM6HdrInv c F0 ext s ∧
        s.core.cur_level = 0 ∧
        Wasm.WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen memCap
          (fun hm => (Kissat.Proof.Spec.FullM6HdrMem c ext s ⋆ R) hm) m ∧
        ∀ r c' ext' s' memLen' m',
          Kissat.Proof.Spec.FullCfgCompat c c' →
          memLen.toNat ≤ memLen'.toNat →
          Kissat.Proof.Spec.FullM6HdrCfgOk c' →
          Kissat.Proof.Spec.M6HdrExtOk ext' →
          s'.LengthsOk c' →
          (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
          s'.core.fuel.toNat ≤ s.core.fuel.toNat →
          (r = 20#64 → F0.Unsat) →
          (r = 1#64 → Kissat.Proof.Spec.FullM6HdrInv c' F0 ext' s' ∧ s'.core.cur_level = 0) →
          (r = 10#64 → s'.scratch.extend_len ≤ c'.extend_cap) →
          Wasm.WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
            (fun hm => (Kissat.Proof.Spec.FullM6HdrMem c' ext' s' ⋆ R) hm) m' →
          Q (r, ()) m'

@[expose] public def vibesatUnitUnsatForced (cnfBytes : List UInt8)
    (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat) : Prop :=
  ∃ mv nc i0,
    cnf_ptr ≠ 0#64 ∧ work_ptr ≠ 0#64 ∧ 0 < fuel.toNat ∧
    (8 - work_ptr.toNat % 8) % 8 + Kissat.Src.fullM6ExtBytes +
      Kissat.Proof.Spec.fullFixedBytes mv + nc * 40 + 136 ≤ wlen ∧
    i0 ≤ cnfBytes.length ∧
    Kissat.Ref.parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) ∧
    Kissat.Proof.Spec.UnitUnsatTrace mv (List.replicate (2 * mv) 0#8) (cnfBytes.drop i0) nc

@[expose] public def vibesatSolveBytesWasmPost (cnfBytes : List UInt8)
    (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat) (r : BitVec 64) : Prop :=
  (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
  (r = 20#64 → ∃ cnf, Kissat.Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
  (vibesatUnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → r = 20#64)

@[expose] public def vibesatSolveBytesWasmSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    match args with
    | (cnf_ptr, cnf_len, work_ptr, work_len, fuel, vmCtx, ()) =>
      ∃ (cnfBytes : List UInt8) (wlen : Nat) (memBase memLen memCap : BitVec 64)
        (R : Mem 64 → Prop),
        Kissat.Proof.Spec.Solver.SolveBytesPre cnf_ptr cnf_len work_ptr work_len cnfBytes wlen ∧
        Wasm.WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen memCap
          (fun hm =>
            (Kissat.Proof.Spec.Solver.solveBytesMem cnf_ptr work_ptr cnfBytes wlen ⋆ R) hm) m ∧
        ∀ r memLen' m',
          memLen.toNat ≤ memLen'.toNat →
          vibesatSolveBytesWasmPost cnfBytes cnf_ptr work_ptr fuel wlen r →
          Wasm.WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
            (fun hm =>
              (Kissat.Proof.Spec.Solver.solveBytesMem cnf_ptr work_ptr cnfBytes wlen ⋆ R) hm)
            m' →
          Q (r, ()) m'

@[expose] public def vibesatSearchSpecs : List SpecEntry :=
  [ ⟨"vibesat_preprocess_m6", [i64, i64], [i64], vibesatPreprocessSpec, true⟩
  , ⟨"vibesat_simplify_m6", [i64, .bool, .bool], [i64],
      Kissat.Proof.Search.Spec.simplifySpec, true⟩
  , ⟨"vibesat_search_m6", [i64], [i64], Kissat.Proof.Search.Spec.searchSpec, true⟩
  , ⟨"vibesat_solve_bytes_wasm", [i64, i64, i64, i64, i64, i64], [i64],
      vibesatSolveBytesWasmSpec, true⟩
  , ⟨"vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      Kissat.Proof.Spec.Solver.solveBytesSpec, true⟩ ]

public theorem wasmMemInv_pack {vmCtx memBase memLen memCap : BitVec 64}
    {A R : Mem 64 → Prop} {m : Mem 64}
    (h : Wasm.WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen memCap (A ⋆ R) m) :
    (vmCtx ≠ 0#64 → memLen.toNat ≤ memCap.toNat) ∧
      (A ⋆ wasmOptFrame vmCtx memBase memLen memCap R) m := by
  by_cases h0 : vmCtx = 0#64
  · subst h0
    have hb : ((0#64 : BitVec 64) != 0#64) = false := rfl
    rw [hb] at h
    dsimp only [Wasm.WasmMemInv] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    simp only [wasmOptFrame, ↓reduceIte]
    exact ⟨fun hc => absurd rfl hc, h⟩
  · have hb : (vmCtx != 0#64) = true := bne_iff_ne.mpr h0
    rw [hb] at h
    dsimp only [Wasm.WasmMemInv] at h
    simp only [↓reduceIte] at h
    rcases h with ⟨hle, hm⟩
    refine ⟨fun _ => hle, ?_⟩
    simp only [wasmOptFrame, h0, ↓reduceIte, WasmVmCellMem]
    have h1 : ((cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat) ⋆ (A ⋆ R)) m := by
      simpa only [sep_assoc] using hm
    simpa only [sep_comm, sep_assoc] using h1

public theorem wasmMemInv_unpack {vmCtx memBase memLen memCap : BitVec 64}
    (hle : vmCtx ≠ 0#64 → memLen.toNat ≤ memCap.toNat)
    {A R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ wasmOptFrame vmCtx memBase memLen memCap R) m) :
    Wasm.WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen memCap (A ⋆ R) m := by
  by_cases h0 : vmCtx = 0#64
  · subst h0
    have hb : ((0#64 : BitVec 64) != 0#64) = false := rfl
    rw [hb]
    simp only [wasmOptFrame, ↓reduceIte] at h
    exact h
  · have hb : (vmCtx != 0#64) = true := bne_iff_ne.mpr h0
    rw [hb]
    dsimp only [Wasm.WasmMemInv]
    simp only [↓reduceIte, wasmOptFrame, h0, WasmVmCellMem] at h ⊢
    refine ⟨hle h0, ?_⟩
    have h1 : ((cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat) ⋆ (A ⋆ R)) m := by
      simpa only [sep_comm, sep_assoc] using h
    simpa only [sep_assoc] using h1

private theorem wp_m6_guard_ne {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Kissat.Proof.Spec.FullCfg} {ext : List (BitVec 64)}
    {s : Kissat.Proof.Spec.FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (off : Nat) (f : Kissat.Proof.Spec.HdrWordField)
    (hoff : Kissat.Proof.Spec.HdrWordField.ofOff? off = some f)
    {eThen eElse : Expr Val Cont rs}
    (hthen : f.get c s ≠ 0#64 → wp Γ Q X eThen m)
    (helse : f.get c s = 0#64 → wp Γ Q X eElse m)
    (hm : (Kissat.Proof.Spec.FullM6HdrMem c ext s ⋆ R) m) :
    wp Γ Q X
      (.let_ (op2 (.add i64) (.var c.hdr) (.imm (BitVec.ofNat 64 off))) fun p =>
        .load i64 (.var p.fst) fun ld =>
          .let_ (op2 (.cmp .ne i64 .bool rfl) (.var ld) (.imm 0#64)) fun b =>
            .jnz (.var b.fst) eThen eElse) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
  refine ⟨f.get c s, m6Hdr_load_off f off hoff hm, ?_⟩
  dsimp only [Ty.hasFloat, liftCmp, CmpOp.evalBits]
  exact ⟨fun hc => hthen (bne_iff_ne.mp hc), fun hc => helse (bne_eq_false_iff_eq.mp hc)⟩

private theorem wp_m6_guard_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Kissat.Proof.Spec.FullCfg} {ext : List (BitVec 64)}
    {s : Kissat.Proof.Spec.FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (off : Nat) (f : Kissat.Proof.Spec.HdrWordField)
    (hoff : Kissat.Proof.Spec.HdrWordField.ofOff? off = some f)
    {eThen eElse : Expr Val Cont rs}
    (hthen : f.get c s = 0#64 → wp Γ Q X eThen m)
    (helse : f.get c s ≠ 0#64 → wp Γ Q X eElse m)
    (hm : (Kissat.Proof.Spec.FullM6HdrMem c ext s ⋆ R) m) :
    wp Γ Q X
      (.let_ (op2 (.add i64) (.var c.hdr) (.imm (BitVec.ofNat 64 off))) fun p =>
        .load i64 (.var p.fst) fun ld =>
          .let_ (op2 (.cmp .eq i64 .bool rfl) (.var ld) (.imm 0#64)) fun b =>
            .jnz (.var b.fst) eThen eElse) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
  refine ⟨f.get c s, m6Hdr_load_off f off hoff hm, ?_⟩
  dsimp only [Ty.hasFloat, liftCmp, CmpOp.evalBits]
  exact ⟨fun hc => hthen (beq_iff_eq.mp hc), fun hc => helse (beq_eq_false_iff_ne.mp hc)⟩

private theorem deps_kissatSearch {Γ : Env} (hDeps : Γ.Sat vibesatSearchDeps) :
    Γ.Sat Kissat.Proof.Search.searchDeps := by
  intro e he
  exact hDeps e (List.mem_append_left _ he)

private theorem deps_has_vibesat_xorgauss {Γ : Env} (hDeps : Γ.Sat vibesatSearchDeps) :
    Γ.Has "vibesat_xorgauss_wasm" vibesatXorgaussWasmSpec := by
  intro xs m Q X hs
  exact hDeps ⟨"vibesat_xorgauss_wasm", [i64, i64], [i64], vibesatXorgaussWasmSpec, true⟩
    (by simp [vibesatSearchDeps]) xs m Q X hs

private theorem wp_m6_guard_gt0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Kissat.Proof.Spec.FullCfg} {ext : List (BitVec 64)}
    {s : Kissat.Proof.Spec.FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (off : Nat) (f : Kissat.Proof.Spec.HdrWordField)
    (hoff : Kissat.Proof.Spec.HdrWordField.ofOff? off = some f)
    {eThen eElse : Expr Val Cont rs}
    (hthen : f.get c s ≠ 0#64 → wp Γ Q X eThen m)
    (helse : f.get c s = 0#64 → wp Γ Q X eElse m)
    (hm : (Kissat.Proof.Spec.FullM6HdrMem c ext s ⋆ R) m) :
    wp Γ Q X
      (.let_ (op2 (.add i64) (.var c.hdr) (.imm (BitVec.ofNat 64 off))) fun p =>
        .load i64 (.var p.fst) fun ld =>
          .let_ (op2 (.cmp .ugt i64 .bool rfl) (.var ld) (.imm 0#64)) fun b =>
            .jnz (.var b.fst) eThen eElse) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
  refine ⟨f.get c s, m6Hdr_load_off f off hoff hm, ?_⟩
  dsimp only [Ty.hasFloat, liftCmp, CmpOp.evalBits]
  constructor
  · intro hc
    apply hthen
    intro hz
    rw [hz] at hc
    exact absurd hc (by decide)
  · intro hc
    apply helse
    exact BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero (Nat.not_lt.mp fun h0 =>
      Bool.noConfusion
        ((decide_eq_true (show (0#64 : BitVec 64) < f.get c s from h0)).symm.trans hc)))

private theorem fullM6HdrInv_incon_unsat {c : Kissat.Proof.Spec.FullCfg} {F0 : CNF Nat}
    {ext : List (BitVec 64)} {s : Kissat.Proof.Spec.FullState}
    (hinv : Kissat.Proof.Spec.FullM6HdrInv c F0 ext s) (hne : s.core.inconsistent ≠ 0#64) :
    F0.Unsat := by
  obtain ⟨_, hw⟩ := hinv.sparse.1.witness
  exact hw.ext_sound.2 (hw.inconsistent_sound hne)

private theorem fullM6HdrInv_extend_le {c : Kissat.Proof.Spec.FullCfg} {F0 : CNF Nat}
    {ext : List (BitVec 64)} {s : Kissat.Proof.Spec.FullState}
    (hinv : Kissat.Proof.Spec.FullM6HdrInv c F0 ext s) :
    s.scratch.extend_len ≤ c.extend_cap :=
  hinv.sparse.2.2.2.1.2

private theorem wp_m6_set_limits {Γ : Env} (hDeps : Γ.Sat vibesatSearchDeps)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Kissat.Proof.Spec.FullCfg} {F0 : CNF Nat} {ext : List (BitVec 64)}
    {s : Kissat.Proof.Spec.FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : Kissat.Proof.Spec.FullM6HdrInv c F0 ext s)
    (hm : (Kissat.Proof.Spec.FullM6HdrMem c ext s ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ s' m',
      Kissat.Proof.Spec.FullM6HdrInv c F0 ext s' →
      s'.core = s.core →
      s'.scratch.extend_len = s.scratch.extend_len →
      (Kissat.Proof.Spec.FullM6HdrMem c ext s' ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "kissat_scale_delta_probe"
        (.var c.hdr, .imm 100#64, ()) fun c35 =>
        .let_ (op2 (.add i64) (.var c.hdr) (.imm 976#64)) fun v36 =>
          .store (.var c35.fst) (.var v36.fst)
            (.call (as := [i64, i64]) (bs := [i64]) "kissat_scale_delta_probe"
              (.var c.hdr, .imm 500#64, ()) fun c37 =>
              .let_ (op2 (.add i64) (.var c.hdr) (.imm 992#64)) fun v38 =>
                .store (.var c37.fst) (.var v38.fst) k)) m := by
  have hkDeps := deps_kissatSearch hDeps
  have hsd := Kissat.Proof.Search.deps_has_scale_delta hkDeps
  refine search_call_scale_delta 100#64 rfl hsd hinv hm (fun d1 => ?_)
  c0_hstraight
  have hst1 := m6Hdr_store_scr .probe_limit 976 rfl rfl rfl d1 hinv hm
  rw [wp_store]
  refine ⟨hst1.1, search_call_scale_delta 500#64 rfl hsd hst1.2.1 hst1.2.2
    (fun d2 => ?_)⟩
  c0_hstraight
  have hst2 := m6Hdr_store_scr .elim_limit 992 rfl rfl rfl d2
    hst1.2.1 hst1.2.2
  rw [wp_store]
  exact ⟨hst2.1, hk _ _ hst2.2.1 rfl rfl hst2.2.2⟩

private theorem step_guard_ne {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Kissat.Proof.Spec.FullCfg} {ext : List (BitVec 64)}
    {s : Kissat.Proof.Spec.FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (a : Val i64) (ha : a = c.hdr) (off : Nat) (f : Kissat.Proof.Spec.HdrWordField)
    (hoff : Kissat.Proof.Spec.HdrWordField.ofOff? off = some f)
    {eThen eElse : Expr Val Cont rs}
    (hthen : f.get c s ≠ 0#64 → wp Γ Q X eThen m)
    (helse : f.get c s = 0#64 → wp Γ Q X eElse m)
    (hm : (Kissat.Proof.Spec.FullM6HdrMem c ext s ⋆ R) m) :
    wp Γ Q X
      (.let_ (op2 (.add i64) (.var a) (.imm (BitVec.ofNat 64 off))) fun p =>
        .load i64 (.var p.fst) fun ld =>
          .let_ (op2 (.cmp .ne i64 .bool rfl) (.var ld) (.imm 0#64)) fun b =>
            .jnz (.var b.fst) eThen eElse) m := by
  subst ha; exact wp_m6_guard_ne off f hoff hthen helse hm

private theorem step_guard_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Kissat.Proof.Spec.FullCfg} {ext : List (BitVec 64)}
    {s : Kissat.Proof.Spec.FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (a : Val i64) (ha : a = c.hdr) (off : Nat) (f : Kissat.Proof.Spec.HdrWordField)
    (hoff : Kissat.Proof.Spec.HdrWordField.ofOff? off = some f)
    {eThen eElse : Expr Val Cont rs}
    (hthen : f.get c s = 0#64 → wp Γ Q X eThen m)
    (helse : f.get c s ≠ 0#64 → wp Γ Q X eElse m)
    (hm : (Kissat.Proof.Spec.FullM6HdrMem c ext s ⋆ R) m) :
    wp Γ Q X
      (.let_ (op2 (.add i64) (.var a) (.imm (BitVec.ofNat 64 off))) fun p =>
        .load i64 (.var p.fst) fun ld =>
          .let_ (op2 (.cmp .eq i64 .bool rfl) (.var ld) (.imm 0#64)) fun b =>
            .jnz (.var b.fst) eThen eElse) m := by
  subst ha; exact wp_m6_guard_eq off f hoff hthen helse hm

private theorem step_guard_gt0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Kissat.Proof.Spec.FullCfg} {ext : List (BitVec 64)}
    {s : Kissat.Proof.Spec.FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (a : Val i64) (ha : a = c.hdr) (off : Nat) (f : Kissat.Proof.Spec.HdrWordField)
    (hoff : Kissat.Proof.Spec.HdrWordField.ofOff? off = some f)
    {eThen eElse : Expr Val Cont rs}
    (hthen : f.get c s ≠ 0#64 → wp Γ Q X eThen m)
    (helse : f.get c s = 0#64 → wp Γ Q X eElse m)
    (hm : (Kissat.Proof.Spec.FullM6HdrMem c ext s ⋆ R) m) :
    wp Γ Q X
      (.let_ (op2 (.add i64) (.var a) (.imm (BitVec.ofNat 64 off))) fun p =>
        .load i64 (.var p.fst) fun ld =>
          .let_ (op2 (.cmp .ugt i64 .bool rfl) (.var ld) (.imm 0#64)) fun b =>
            .jnz (.var b.fst) eThen eElse) m := by
  subst ha; exact wp_m6_guard_gt0 off f hoff hthen helse hm

private theorem step_set_limits {Γ : Env} (hDeps : Γ.Sat vibesatSearchDeps)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Kissat.Proof.Spec.FullCfg} {F0 : CNF Nat} {ext : List (BitVec 64)}
    {s : Kissat.Proof.Spec.FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (a : Val i64) (ha : a = c.hdr)
    (hinv : Kissat.Proof.Spec.FullM6HdrInv c F0 ext s)
    (hm : (Kissat.Proof.Spec.FullM6HdrMem c ext s ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ s' m',
      Kissat.Proof.Spec.FullM6HdrInv c F0 ext s' →
      s'.core = s.core →
      s'.scratch.extend_len = s.scratch.extend_len →
      (Kissat.Proof.Spec.FullM6HdrMem c ext s' ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "kissat_scale_delta_probe"
        (.var a, .imm 100#64, ()) fun c35 =>
        .let_ (op2 (.add i64) (.var a) (.imm 976#64)) fun v36 =>
          .store (.var c35.fst) (.var v36.fst)
            (.call (as := [i64, i64]) (bs := [i64]) "kissat_scale_delta_probe"
              (.var a, .imm 500#64, ()) fun c37 =>
              .let_ (op2 (.add i64) (.var a) (.imm 992#64)) fun v38 =>
                .store (.var c37.fst) (.var v38.fst) k)) m := by
  subst ha; exact wp_m6_set_limits hDeps hinv hm hk

private def vibesatPrepMeasure (c : Kissat.Proof.Spec.FullCfg)
    (s : Kissat.Proof.Spec.FullState) : Nat :=
  s.core.fuel.toNat * (c.max_vars + 2) + (c.max_vars + 1 - s.core.trail_end)

private theorem vibesatPrepMeasure_lt_of_trail {c : Kissat.Proof.Spec.FullCfg}
    {s0 s1 : Kissat.Proof.Spec.FullState} (hl1 : s1.LengthsOk c)
    (hfl : s1.core.fuel.toNat ≤ s0.core.fuel.toNat)
    (hte : s0.core.trail_end < s1.core.trail_end) :
    vibesatPrepMeasure c s1 < vibesatPrepMeasure c s0 := by
  unfold vibesatPrepMeasure
  have h1 := hl1.core_ok.trail_end_le
  have h2 := hl1.core_ok.cur_vars_le
  rcases Nat.eq_or_lt_of_le hfl with heq | hlt
  · rw [heq]; omega
  · have hm : s1.core.fuel.toNat + 1 ≤ s0.core.fuel.toNat := hlt
    have hmul := Nat.mul_le_mul_right (c.max_vars + 2) hm
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

private abbrev vibesatPrepL50Expr (h : Val i64) : Expr Val Cont [i64] :=
  .group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 1024)) fun p39 =>
        .load i64 (Arg.var p39.fst) fun ld =>
          .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p40 =>
            .jnz (Arg.var p40.fst) (.ret (Arg.imm 20, ()))
              (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 760)) fun p41 =>
                .load i64 (Arg.var p41.fst) fun ld =>
                  .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p42 =>
                    .jnz (Arg.var p42.fst) (.ret (Arg.imm 0, ()))
                      (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 792)) fun p43 =>
                        .load i64 (Arg.var p43.fst) fun ld =>
                          .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                            (Arg.var ld, Arg.imm 0, ())) fun p44 =>
                            .jnz (Arg.var p44.fst) (.ret (Arg.imm 10, ()))
                              (.call (as := [i64, i64]) (bs := [i64])
                                "kissat_scale_delta_probe" (Arg.var h, Arg.imm 100, ()) fun p45 =>
                                .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 976)) fun p46 =>
                                  .store (Arg.var p45.fst) (Arg.var p46.fst)
                                    (.call (as := [i64, i64]) (bs := [i64])
                                      "kissat_scale_delta_probe"
                                      (Arg.var h, Arg.imm 500, ()) fun p47 =>
                                      .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 992)) fun q =>
                                        .store (Arg.var p47.fst) (Arg.var q.fst)
                                          (.ret (Arg.imm 1, ()))))))) .nil)
    (fun Js =>
      .call (as := [i64]) (bs := [.bool]) "kissat_compacting" (Arg.var h, ()) fun p38 =>
        .jnz (Arg.var p38.fst)
          (.call (as := [i64]) (bs := [i64]) "kissat_compact" (Arg.var h, ()) fun p =>
            .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 20, ())) fun p39 =>
              .jnz (Arg.var p39.fst) (.ret (Arg.imm 20, ()))
                (.let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var p.fst, Arg.imm 1, ())) fun p2 =>
                  .jnz (Arg.var p2.fst) (.ret (Arg.imm 0, ())) (.jump Js.fst ())))
          (.jump Js.fst ()))

private theorem vibesat_prep_l50_wp {Γ : Env} (hDeps : Γ.Sat vibesatSearchDeps)
    {c0 c : Kissat.Proof.Spec.FullCfg} {F0 : CNF Nat} {ext : List (BitVec 64)}
    {s0 s : Kissat.Proof.Spec.FullState} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hc0 : Kissat.Proof.Spec.FullCfgCompat c0 c)
    (hinv : Kissat.Proof.Spec.FullM6HdrInv c F0 ext s) (hl0 : s.core.cur_level = 0)
    (hfl : s.core.fuel.toNat ≤ s0.core.fuel.toNat)
    (hm : (Kissat.Proof.Spec.FullM6HdrMem c ext s ⋆ R) m)
    (hk : ∀ r c' ext' s' m',
      Kissat.Proof.Spec.FullCfgCompat c0 c' → s'.LengthsOk c' →
      Kissat.Proof.Spec.FullM6HdrCfgOk c' → Kissat.Proof.Spec.M6HdrExtOk ext' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
      s'.core.fuel.toNat ≤ s0.core.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → Kissat.Proof.Spec.FullM6HdrInv c' F0 ext' s' ∧ s'.core.cur_level = 0) →
      (r = 10#64 → s'.scratch.extend_len ≤ c'.extend_cap) →
      (Kissat.Proof.Spec.FullM6HdrMem c' ext' s' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (vibesatPrepL50Expr c0.hdr) m := by
  have hkDeps := deps_kissatSearch hDeps
  dsimp only [vibesatPrepL50Expr]
  refine wp_join0 (fun m1 => ∃ c1 ext1 s1,
      Kissat.Proof.Spec.FullCfgCompat c0 c1 ∧ Kissat.Proof.Spec.FullM6HdrInv c1 F0 ext1 s1 ∧
      s1.core.cur_level = 0 ∧ s1.core.fuel.toNat ≤ s0.core.fuel.toNat ∧
      (Kissat.Proof.Spec.FullM6HdrMem c1 ext1 s1 ⋆ R) m1) ?_ ?_
  · intro _ m1 ⟨c1, ext1, s1, hc1, hinv1, hl1, hfl1, hm1⟩
    refine step_guard_ne c0.hdr hc1.hdr.symm 1024 .inconsistent rfl (fun hinc => ?_)
      (fun _ => ?_) hm1
    · c0_hstraight
      exact hk 20#64 c1 ext1 s1 m1 hc1 hinv1.sparse.lengths hinv1.cfgOk hinv1.extOk
        (.inr (.inr (.inr rfl))) hfl1 (fun _ => fullM6HdrInv_incon_unsat hinv1 hinc)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm1
    · refine step_guard_ne c0.hdr hc1.hdr.symm 760 .oom rfl (fun _ => ?_) (fun _ => ?_) hm1
      · c0_hstraight
        exact hk 0#64 c1 ext1 s1 m1 hc1 hinv1.sparse.lengths hinv1.cfgOk hinv1.extOk
          (.inl rfl) hfl1 (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          (fun h => absurd h (by decide)) hm1
      · refine step_guard_eq c0.hdr hc1.hdr.symm 792 .unassigned rfl (fun _ => ?_)
          (fun _ => ?_) hm1
        · c0_hstraight
          exact hk 10#64 c1 ext1 s1 m1 hc1 hinv1.sparse.lengths hinv1.cfgOk hinv1.extOk
            (.inr (.inr (.inl rfl))) hfl1 (fun h => absurd h (by decide))
            (fun h => absurd h (by decide)) (fun _ => fullM6HdrInv_extend_le hinv1) hm1
        · refine step_set_limits hDeps c0.hdr hc1.hdr.symm hinv1 hm1
            fun s2 m2 hinv2 hcore2 _ hm2 => ?_
          c0_hstraight
          exact hk 1#64 c1 ext1 _ _ hc1 hinv2.sparse.lengths hinv2.cfgOk hinv2.extOk
            (.inr (.inl rfl)) (hcore2 ▸ hfl1) (fun h => absurd h (by decide))
            (fun _ => ⟨hinv2, hcore2 ▸ hl1⟩) (fun h => absurd h (by decide)) hm2
  · intro J50 hJ50
    refine search_call_compact_needed (by simp [vals, hc0.hdr])
      (Kissat.Proof.Search.deps_has_compact_needed hkDeps) hinv hm fun b m_cn hm_cn => ?_
    c0_hstraight
    refine wp_jnz_decide (b = true) (by cases b <;> rfl) (fun _ => ?_) (fun _ => ?_)
    · refine search_call_compact (by simp [vals, hc0.hdr])
        (Kissat.Proof.Search.deps_has_compact hkDeps) hinv hm_cn
        fun r c' ext' s' m' hc' hinv' _ _ hfl' h20 h1 hm' => ?_
      c0_hstraight
      refine jnz_bv_eq rfl (fun eq20 => ?_) (fun _ => ?_)
      · c0_hstraight
        exact hk 20#64 c' ext' s' m' (fullCfgCompat_trans hc0 hc')
          hinv'.sparse.lengths hinv'.cfgOk hinv'.extOk (.inr (.inr (.inr rfl)))
          (Nat.le_trans hfl' hfl) (fun _ => h20 eq20) (fun h => absurd h (by decide))
          (fun h => absurd h (by decide)) hm'
      · c0_hstraight
        refine jnz_bv_ne rfl (fun _ => ?_) (fun eq1 => ?_) <;> c0_hstraight
        · exact hk 0#64 c' ext' s' m' (fullCfgCompat_trans hc0 hc')
            hinv'.sparse.lengths hinv'.cfgOk hinv'.extOk (.inl rfl) (Nat.le_trans hfl' hfl)
            (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
            (fun h => absurd h (by decide)) hm'
        · exact hJ50 m' ⟨c', ext', s', fullCfgCompat_trans hc0 hc', hinv',
            h1 eq1, Nat.le_trans hfl' hfl, hm'⟩
    · c0_hstraight
      exact hJ50 m_cn ⟨c, ext, s, hc0, hinv, hl0, hfl, hm_cn⟩

private abbrev vibesatPrepProbeExpr (h : Val i64) : Expr Val Cont [i64] :=
  .call (as := [i64, i64]) (bs := [i64]) "kissat_scale_delta_probe"
    (Arg.var h, Arg.imm 100, ()) fun p26 =>
    .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 976)) fun p27 =>
      .store (Arg.var p26.fst) (Arg.var p27.fst)
        (.call (as := [i64, i64]) (bs := [i64]) "kissat_scale_delta_probe"
          (Arg.var h, Arg.imm 500, ()) fun p28 =>
          .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 992)) fun p29 =>
            .store (Arg.var p28.fst) (Arg.var p29.fst)
              (.call (as := [i64, .bool]) (bs := [i64]) "kissat_probe"
                (Arg.var h, Arg.imm true, ()) fun p30 =>
                .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p30.fst, Arg.imm 20, ())) fun p31 =>
                  .jnz (Arg.var p31.fst) (.ret (Arg.imm 20, ()))
                    (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 1024)) fun p32 =>
                      .load i64 (Arg.var p32.fst) fun ld =>
                        .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ()))
                          fun p33 =>
                          .jnz (Arg.var p33.fst) (.ret (Arg.imm 20, ()))
                            (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 760)) fun p34 =>
                              .load i64 (Arg.var p34.fst) fun ld =>
                                .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ()))
                                  fun p35 =>
                                  .jnz (Arg.var p35.fst) (.ret (Arg.imm 0, ()))
                                    (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 168)) fun p36 =>
                                      .load i64 (Arg.var p36.fst) fun ld =>
                                        .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                          (Arg.var ld, Arg.imm 0, ())) fun p37 =>
                                          .jnz (Arg.var p37.fst) (.ret (Arg.imm 0, ()))
                                            (vibesatPrepL50Expr h))))))

private theorem vibesat_prep_probe_wp {Γ : Env} (hDeps : Γ.Sat vibesatSearchDeps)
    {c0 c : Kissat.Proof.Spec.FullCfg} {F0 : CNF Nat} {ext : List (BitVec 64)}
    {s0 s : Kissat.Proof.Spec.FullState} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hc0 : Kissat.Proof.Spec.FullCfgCompat c0 c)
    (hinv : Kissat.Proof.Spec.FullM6HdrInv c F0 ext s) (hl0 : s.core.cur_level = 0)
    (hfl : s.core.fuel.toNat ≤ s0.core.fuel.toNat)
    (hm : (Kissat.Proof.Spec.FullM6HdrMem c ext s ⋆ R) m)
    (hk : ∀ r c' ext' s' m',
      Kissat.Proof.Spec.FullCfgCompat c0 c' → s'.LengthsOk c' →
      Kissat.Proof.Spec.FullM6HdrCfgOk c' → Kissat.Proof.Spec.M6HdrExtOk ext' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
      s'.core.fuel.toNat ≤ s0.core.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → Kissat.Proof.Spec.FullM6HdrInv c' F0 ext' s' ∧ s'.core.cur_level = 0) →
      (r = 10#64 → s'.scratch.extend_len ≤ c'.extend_cap) →
      (Kissat.Proof.Spec.FullM6HdrMem c' ext' s' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (vibesatPrepProbeExpr c0.hdr) m := by
  have hkDeps := deps_kissatSearch hDeps
  dsimp only [vibesatPrepProbeExpr]
  refine step_set_limits hDeps c0.hdr hc0.hdr.symm hinv hm fun s3 m3 hinv3 hcore3 _ hm3 => ?_
  refine search_call_probe true (by simp [vals, hc0.hdr])
    (Kissat.Proof.Search.deps_has_probe hkDeps) hinv3 (hcore3 ▸ hl0) hm3
    fun r ext' s' m' hlen' hext' hflp hr h20 h1 hm' => ?_
  c0_hstraight
  refine jnz_bv_eq rfl (fun eq20 => ?_) (fun ne20 => ?_)
  · c0_hstraight
    exact hk 20#64 c ext' s' m' hc0 hlen' hinv3.cfgOk hext' (.inr (.inr (.inr rfl)))
      (Nat.le_trans hflp (hcore3 ▸ hfl)) (fun _ => h20 eq20)
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm'
  · have ⟨hinv4, hl4⟩ := h1 (Or.resolve_right hr ne20)
    have hfl4 : s'.core.fuel.toNat ≤ s0.core.fuel.toNat := Nat.le_trans hflp (hcore3 ▸ hfl)
    refine step_guard_ne c0.hdr hc0.hdr.symm 1024 .inconsistent rfl (fun hinc => ?_)
      (fun _ => ?_) hm'
    · c0_hstraight
      exact hk 20#64 c ext' s' m' hc0 hinv4.sparse.lengths hinv4.cfgOk hinv4.extOk
        (.inr (.inr (.inr rfl))) hfl4 (fun _ => fullM6HdrInv_incon_unsat hinv4 hinc)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm'
    · refine step_guard_ne c0.hdr hc0.hdr.symm 760 .oom rfl (fun _ => ?_) (fun _ => ?_) hm'
      · c0_hstraight
        exact hk 0#64 c ext' s' m' hc0 hinv4.sparse.lengths hinv4.cfgOk hinv4.extOk
          (.inl rfl) hfl4 (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          (fun h => absurd h (by decide)) hm'
      · refine step_guard_eq c0.hdr hc0.hdr.symm 168 .fuel rfl (fun _ => ?_) (fun _ => ?_) hm'
        · c0_hstraight
          exact hk 0#64 c ext' s' m' hc0 hinv4.sparse.lengths hinv4.cfgOk hinv4.extOk
            (.inl rfl) hfl4 (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
            (fun h => absurd h (by decide)) hm'
        · exact vibesat_prep_l50_wp hDeps hc0 hinv4 hl4 hfl4 hm' hk

private abbrev vibesatPrepSweepExpr (h : Val i64) (Js23 : Cont []) : Expr Val Cont [i64] :=
  .group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 512)) fun p =>
          .store (t := i64) (Arg.imm 0) (Arg.var p.fst) (.jump Js23 ())) .nil)
        (fun Js78 =>
          .group (sig := [[]]) (fun Js80 => Blocks.cons (fun _ =>
            .jnz (Arg.imm true)
              (.call (as := [i64]) (bs := [i64]) "kissat_sparse_collect" (Arg.var h, ()) fun p20 =>
                .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p20.fst, Arg.imm 2, ())) fun p21 =>
                  .jnz (Arg.var p21.fst) (.ret (Arg.imm 20, ()))
                    (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p20.fst, Arg.imm 3, ()))
                      fun p22 =>
                      .jnz (Arg.var p22.fst) (.jump Js78.fst ())
                        (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 760)) fun p23 =>
                          .load i64 (Arg.var p23.fst) fun ld =>
                            .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ()))
                              fun p24 =>
                              .jnz (Arg.var p24.fst) (.jump Js78.fst ())
                                (.call (as := [i64]) (bs := [i64]) "kissat_search_propagate"
                                  (Arg.var h, ()) fun p25 =>
                                  .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                    (Arg.var p25.fst, Arg.imm 1, ())) fun p26 =>
                                    .jnz (Arg.var p26.fst) (.ret (Arg.imm 20, ()))
                                      (.let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                        (Arg.var p25.fst, Arg.imm 2, ())) fun p27 =>
                                        .jnz (Arg.var p27.fst) (.jump Js78.fst ())
                                          (.let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                            (Arg.var p20.fst, Arg.imm 0, ())) fun p28 =>
                                            .jnz (Arg.var p28.fst)
                                              (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 152))
                                                fun p29 =>
                                                .load i64 (Arg.var p29.fst) fun ld1 =>
                                                  .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 144))
                                                    fun q =>
                                                    .load i64 (Arg.var q.fst) fun ld2 =>
                                                      .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                                                        (Arg.var ld1, Arg.var ld2, ())) fun cnd =>
                                                        .jnz (Arg.var cnd.fst) (.jump Js78.fst ())
                                                          (.jump Js80.fst ()))
                                              (.jump Js80.fst ())))))))
              (.jump Js78.fst ())) .nil)
            (fun Js80 => .jump Js80.fst ()))) .nil)
    (fun Js77 =>
      .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 512)) fun p18 =>
        .load i64 (Arg.var p18.fst) fun ld =>
          .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p19 =>
            .jnz (Arg.var p19.fst) (.jump Js77.fst ())
              (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 144)) fun q =>
                .load i64 (Arg.var q.fst) fun ld =>
                  .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun q2 =>
                    .jnz (Arg.var q2.fst) (.jump Js77.fst ()) (.jump Js23 ())))

private theorem vibesat_prep_sweep_wp {Γ : Env} (hDeps : Γ.Sat vibesatSearchDeps)
    {c : Kissat.Proof.Spec.FullCfg} {F0 : CNF Nat} {ext : List (BitVec 64)}
    {s0 s : Kissat.Proof.Spec.FullState} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {Js23 : Cont []}
    (hJ23 : ∀ ext' s' m',
      Kissat.Proof.Spec.FullM6HdrInv c F0 ext' s' → s'.core.cur_level = 0 →
      s'.core.fuel.toNat ≤ s0.core.fuel.toNat →
      (Kissat.Proof.Spec.FullM6HdrMem c ext' s' ⋆ R) m' → Js23 () m')
    (hinv : Kissat.Proof.Spec.FullM6HdrInv c F0 ext s) (hl0 : s.core.cur_level = 0)
    (hfl : s.core.fuel.toNat ≤ s0.core.fuel.toNat)
    (hm : (Kissat.Proof.Spec.FullM6HdrMem c ext s ⋆ R) m)
    (hk : ∀ r c' ext' s' m',
      Kissat.Proof.Spec.FullCfgCompat c c' → s'.LengthsOk c' →
      Kissat.Proof.Spec.FullM6HdrCfgOk c' → Kissat.Proof.Spec.M6HdrExtOk ext' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
      s'.core.fuel.toNat ≤ s0.core.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → Kissat.Proof.Spec.FullM6HdrInv c' F0 ext' s' ∧ s'.core.cur_level = 0) →
      (r = 10#64 → s'.scratch.extend_len ≤ c'.extend_cap) →
      (Kissat.Proof.Spec.FullM6HdrMem c' ext' s' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (vibesatPrepSweepExpr c.hdr Js23) m := by
  have hkDeps := deps_kissatSearch hDeps
  dsimp only [vibesatPrepSweepExpr]
  refine wp_join0 (fun m1 => ∃ ext1 s1, Kissat.Proof.Spec.FullM6HdrInv c F0 ext1 s1 ∧
      s1.core.cur_level = 0 ∧ s1.core.fuel.toNat ≤ s0.core.fuel.toNat ∧
      (Kissat.Proof.Spec.FullM6HdrMem c ext1 s1 ⋆ R) m1) ?_ ?_
  · intro _ m1 ⟨ext1, s1, hinv1, hl1, hfl1, hm1⟩
    refine wp_join0 (fun m2 => ∃ ext2 s2, Kissat.Proof.Spec.FullM6HdrInv c F0 ext2 s2 ∧
        s2.core.cur_level = 0 ∧ s2.core.fuel.toNat ≤ s0.core.fuel.toNat ∧
        (Kissat.Proof.Spec.FullM6HdrMem c ext2 s2 ⋆ R) m2) ?_ ?_
    · intro _ m2 ⟨ext2, s2, hinv2, hl2, hfl2, hm2⟩
      c0_hstraight
      have ⟨hok, hinv3, hm3⟩ := m6Hdr_store_unflushed0 hinv2 hm2
      rw [wp_store]
      exact ⟨hok, hJ23 ext2 _ _ hinv3 hl2 hfl2 hm3⟩
    · intro J78 hJ78
      refine wp_while_state0
        (fun st : Kissat.Proof.Spec.FullState × List (BitVec 64) => vibesatPrepMeasure c st.1)
        (fun st m' => Kissat.Proof.Spec.FullM6HdrInv c F0 st.2 st.1 ∧ st.1.core.cur_level = 0 ∧
          st.1.core.fuel.toNat ≤ s0.core.fuel.toNat ∧
          (Kissat.Proof.Spec.FullM6HdrMem c st.2 st.1 ⋆ R) m')
        (fun J80 hJ80 => by c0_hstraight; exact hJ80 (s1, ext1) m1 ⟨hinv1, hl1, hfl1, hm1⟩)
        (fun _ ⟨sa, exta⟩ ma ⟨hinva, hla, hfla, hma⟩ ih => ?_)
      refine wp_jnz_true rfl ?_
      refine search_call_arena_sweep (by simp [vals])
        (Kissat.Proof.Search.deps_has_arena_sweep hkDeps) hinva hla hma
        fun r1 s1' m1' hinv1' _ hl1' hfl1' hr1 _ hte1 h20_1 _ hm1' => ?_
      c0_hstraight
      refine jnz_bv_eq rfl (fun eq2 => ?_) (fun ne2 => ?_)
      · c0_hstraight
        exact hk 20#64 c exta s1' m1' (fullCfgCompat_refl c)
          hinv1'.sparse.lengths hinv1'.cfgOk hinv1'.extOk (.inr (.inr (.inr rfl))) (hfl1' ▸ hfla)
          (fun _ => h20_1 eq2) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm1'
      · c0_hstraight
        refine jnz_bv_eq rfl (fun _ => ?_) (fun ne3 => ?_)
        · c0_hstraight; exact hJ78 m1' ⟨exta, s1', hinv1', hl1', hfl1' ▸ hfla, hm1'⟩
        · refine step_guard_ne c.hdr rfl 760 .oom rfl (fun _ => ?_) (fun _ => ?_) hm1'
          · c0_hstraight; exact hJ78 m1' ⟨exta, s1', hinv1', hl1', hfl1' ▸ hfla, hm1'⟩
          · refine search_call_propagate (by simp [vals])
              (Kissat.Proof.Search.deps_has_propagate hkDeps) hinv1' hm1'
              fun r2 ext2' s2' m2' hinv2' _ hl2' hfl2' hr2 hte2 h0_2 h1_2 _ hm2' => ?_
            have hl2_eq : s2'.core.cur_level = 0 := hl2'.trans hl1'
            have hfl2_le : s2'.core.fuel.toNat ≤ s0.core.fuel.toNat :=
              Nat.le_trans hfl2' (hfl1' ▸ hfla)
            c0_hstraight
            refine jnz_bv_eq rfl (fun eq1 => ?_) (fun ne1 => ?_)
            · obtain ⟨F_cur, _, _, _, hw2, hconfl⟩ := h1_2 eq1
              c0_hstraight
              exact hk 20#64 c ext2' s2' m2' (fullCfgCompat_refl c)
                hinv2'.sparse.lengths hinv2'.cfgOk hinv2'.extOk (.inr (.inr (.inr rfl))) hfl2_le
                (fun _ => Kissat.Proof.Spec.level0_unsat_of_conflict_okW hw2 hl2_eq hconfl)
                (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm2'
            · c0_hstraight
              refine jnz_bv_eq rfl (fun _ => ?_) (fun ne2_2 => ?_)
              · c0_hstraight; exact hJ78 m2' ⟨ext2', s2', hinv2', hl2_eq, hfl2_le, hm2'⟩
              · have hr2_0 : r2 = 0#64 := by
                  rcases hr2 with rfl | rfl | rfl
                  · rfl
                  · exact absurd rfl ne1
                  · exact absurd rfl ne2_2
                have hprop_eq := (h0_2 hr2_0).1
                c0_hstraight
                refine jnz_bv_eq rfl (fun _ => ?_) (fun ne0 => ?_)
                · c0_hstraight
                  rw [wp_load]
                  refine ⟨_, m6Hdr_load_off .propagated 152 rfl hm2', ?_⟩
                  c0_hstraight
                  rw [wp_load]
                  refine ⟨_, m6Hdr_load_off .trail_end 144 rfl hm2', ?_⟩
                  c0_hstraight
                  have hlt2 := fullM6HdrInv_nat_lt hinv2'
                  refine jnz_bv_ule_nat hlt2.2.2.2 hlt2.2.2.1 rfl
                    (fun _ => by
                      c0_hstraight; exact hJ78 m2' ⟨ext2', s2', hinv2', hl2_eq, hfl2_le, hm2'⟩)
                    (fun hlt => absurd hprop_eq (by omega))
                · have hr1_1 : r1 = 1#64 := by
                    rcases hr1 with rfl | rfl | rfl | rfl
                    · exact absurd rfl ne0
                    · rfl
                    · exact absurd rfl ne2
                    · exact absurd rfl ne3
                  have hte_lt : sa.core.trail_end < s2'.core.trail_end :=
                    Nat.lt_of_lt_of_le (hte1 hr1_1) hte2
                  c0_hstraight
                  exact ih (s2', ext2') m2'
                    (vibesatPrepMeasure_lt_of_trail hinv2'.sparse.lengths (hfl1' ▸ hfl2') hte_lt)
                    ⟨hinv2', hl2_eq, hfl2_le, hm2'⟩
  · intro J77 hJ77
    refine step_guard_gt0 c.hdr rfl 512 .unflushed rfl
      (fun _ => by c0_hstraight; exact hJ77 m ⟨ext, s, hinv, hl0, hfl, hm⟩)
      (fun _ => step_guard_gt0 c.hdr rfl 144 .trail_end rfl
        (fun _ => by c0_hstraight; exact hJ77 m ⟨ext, s, hinv, hl0, hfl, hm⟩)
        (fun _ => by c0_hstraight; exact hJ23 ext s m hinv hl0 hfl hm) hm) hm

private abbrev vibesatPrepXgExpr (h vm : Val i64) : Expr Val Cont [i64] :=
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => vibesatPrepProbeExpr h) .nil) fun Js =>
    .let_ (Op.mk (.cmp .ne i64 .bool rfl) (.var vm, .imm 0, ())) fun p7 =>
      .jnz (.var p7.fst)
        (.let_ (op2 (.add i64) (.var h) (.imm 1024)) fun p8 =>
          .load i64 (.var p8.fst) fun ld =>
            .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var ld, .imm 0, ())) fun p9 =>
              .jnz (.var p9.fst)
                (.let_ (op2 (.add i64) (.var h) (.imm 160)) fun p10 =>
                  .load i64 (.var p10.fst) fun ld =>
                    .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var ld, .imm 0, ())) fun p11 =>
                      .jnz (.var p11.fst)
                        (.let_ (op2 (.add i64) (.var h) (.imm 1016)) fun p12 =>
                          .load i64 (.var p12.fst) fun ld =>
                            .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var ld, .imm 0, ())) fun p13 =>
                              .jnz (.var p13.fst)
                                (.let_ (op2 (.add i64) (.var h) (.imm 792)) fun p14 =>
                                  .load i64 (.var p14.fst) fun ld =>
                                    .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ld, .imm 0, ()))
                                      fun p15 =>
                                      .jnz (.var p15.fst)
                                        (.call (as := [i64, i64]) (bs := [i64])
                                          "vibesat_xorgauss_wasm" (.var h, .var vm, ()) fun p =>
                                          .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                            (.var p.fst, .imm 20, ())) fun p16 =>
                                            .jnz (.var p16.fst) (.ret (.var p.fst, ()))
                                              (.let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                                (.var p.fst, .imm 10, ())) fun p17 =>
                                                .jnz (.var p17.fst) (.ret (.var p.fst, ()))
                                                  (.let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                                    (.var p.fst, .imm 0, ())) fun p18 =>
                                                    .jnz (.var p18.fst) (.ret (.imm 0, ()))
                                                      (.let_ (op2 (.add i64) (.var h) (.imm 1024))
                                                        fun p19 =>
                                                        .load i64 (.var p19.fst) fun ld =>
                                                          .let_ (Op.mk (.cmp .ne i64 .bool rfl)
                                                            (.var ld, .imm 0, ())) fun p20 =>
                                                            .jnz (.var p20.fst) (.ret (.imm 20, ()))
                                                              (.let_ (op2 (.add i64) (.var h)
                                                                (.imm 760)) fun p21 =>
                                                                .load i64 (.var p21.fst) fun ld =>
                                                                  .let_ (Op.mk (.cmp .ne i64 .bool
                                                                    rfl) (.var ld, .imm 0, ()))
                                                                    fun p22 =>
                                                                    .jnz (.var p22.fst)
                                                                      (.ret (.imm 0, ()))
                                                                      (.let_ (op2 (.add i64)
                                                                        (.var h) (.imm 168))
                                                                        fun p23 =>
                                                                        .load i64 (.var p23.fst)
                                                                          fun ld =>
                                                                          .let_ (Op.mk (.cmp .eq i64
                                                                            .bool rfl) (.var ld,
                                                                            .imm 0, ())) fun p24 =>
                                                                            .jnz (.var p24.fst)
                                                                              (.ret (.imm 0, ()))
                                                                              (.let_ (op2 (.add i64)
                                                                                (.var h) (.imm 792))
                                                                                fun p25 =>
                                                                                .load i64
                                                                                  (.var p25.fst)
                                                                                  fun ld =>
                                                                                  .let_ (Op.mk
                                                                                    (.cmp .eq i64
                                                                                      .bool rfl)
                                                                                    (.var ld,
                                                                                      .imm 0, ()))
                                                                                    fun p26 =>
                                                                                    .jnz
                                                                                      (.var p26.fst)
                                                                                      (.ret
                                                                                        (.imm 10,
                                                                                          ()))
                                                                                      (.jump Js.fst
                                                                                        ()))))))))
                                        (.jump Js.fst ()))
                                (.jump Js.fst ()))
                        (.jump Js.fst ()))
                (.jump Js.fst ()))
        (.jump Js.fst ())

private theorem vibesat_prep_j24_wp {Γ : Env} (hDeps : Γ.Sat vibesatSearchDeps)
    {c0 c : Kissat.Proof.Spec.FullCfg} {F0 : CNF Nat} {ext : List (BitVec 64)}
    {s0 s : Kissat.Proof.Spec.FullState} {vm memBase memLen memCap : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {eJ24 : Expr Val Cont [i64]}
    (hJ24 : wp Γ Q X eJ24 m = wp Γ Q X (vibesatPrepXgExpr c0.hdr vm) m)
    (hc0 : Kissat.Proof.Spec.FullCfgCompat c0 c)
    (hinv : Kissat.Proof.Spec.FullM6HdrInv c F0 ext s) (hl0 : s.core.cur_level = 0)
    (hfl : s.core.fuel.toNat ≤ s0.core.fuel.toNat)
    (hvmCap : vm ≠ 0#64 → memLen.toNat ≤ memCap.toNat)
    (hm : (Kissat.Proof.Spec.FullM6HdrMem c ext s ⋆ wasmOptFrame vm memBase memLen memCap R) m)
    (hk : ∀ r c' ext' s' memLen' m',
      Kissat.Proof.Spec.FullCfgCompat c0 c' →
      memLen.toNat ≤ memLen'.toNat →
      (vm ≠ 0#64 → memLen'.toNat ≤ memCap.toNat) →
      Kissat.Proof.Spec.FullM6HdrCfgOk c' →
      Kissat.Proof.Spec.M6HdrExtOk ext' →
      s'.LengthsOk c' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
      s'.core.fuel.toNat ≤ s0.core.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → Kissat.Proof.Spec.FullM6HdrInv c' F0 ext' s' ∧ s'.core.cur_level = 0) →
      (r = 10#64 → s'.scratch.extend_len ≤ c'.extend_cap) →
      (Kissat.Proof.Spec.FullM6HdrMem c' ext' s' ⋆ wasmOptFrame vm memBase memLen' memCap R) m' →
      Q (r, ()) m') :
    wp Γ Q X eJ24 m := by
  rw [hJ24]
  refine wp_join0 (fun m1 => ∃ c1 ext1 s1 memLen1,
      Kissat.Proof.Spec.FullCfgCompat c0 c1 ∧ Kissat.Proof.Spec.FullM6HdrInv c1 F0 ext1 s1 ∧
      s1.core.cur_level = 0 ∧ memLen.toNat ≤ memLen1.toNat ∧
      (vm ≠ 0#64 → memLen1.toNat ≤ memCap.toNat) ∧
      s1.core.fuel.toNat ≤ s0.core.fuel.toNat ∧
      (Kissat.Proof.Spec.FullM6HdrMem c1 ext1 s1 ⋆
        wasmOptFrame vm memBase memLen1 memCap R) m1) ?_ ?_
  · intro _ m1 ⟨c1, ext1, s1, memLen1, hc1, hinv1, hl1, hml1, hcap1, hfl1, hm1⟩
    have hk1 : ∀ r c' ext' s' m',
        Kissat.Proof.Spec.FullCfgCompat c0 c' → s'.LengthsOk c' →
        Kissat.Proof.Spec.FullM6HdrCfgOk c' → Kissat.Proof.Spec.M6HdrExtOk ext' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        s'.core.fuel.toNat ≤ s0.core.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → Kissat.Proof.Spec.FullM6HdrInv c' F0 ext' s' ∧ s'.core.cur_level = 0) →
        (r = 10#64 → s'.scratch.extend_len ≤ c'.extend_cap) →
        (Kissat.Proof.Spec.FullM6HdrMem c' ext' s' ⋆ wasmOptFrame vm memBase memLen1 memCap R) m' →
        Q (r, ()) m' := fun r c' ext' s' m' hcc' hlen' hcfg' hext' hr hfl' h20 h1 h10 hm' =>
      hk r c' ext' s' memLen1 m' hcc' hml1 hcap1 hcfg' hext' hlen' hr hfl' h20 h1 h10 hm'
    exact vibesat_prep_probe_wp hDeps hc1 hinv1 hl1 hfl1 hm1 hk1
  · intro J24 hJ24
    c0_hstraight
    refine jnz_bv_ne rfl (fun hvm => ?_) (fun _ => ?_)
    · refine step_guard_eq c0.hdr hc0.hdr.symm 1024 .inconsistent rfl (fun _ => ?_)
        (fun _ => ?_) hm
      · refine step_guard_eq c0.hdr hc0.hdr.symm 160 .cur_level rfl (fun _ => ?_)
          (fun _ => ?_) hm
        · refine step_guard_eq c0.hdr hc0.hdr.symm 1016 .dense_mode rfl (fun _ => ?_)
            (fun _ => ?_) hm
          · refine step_guard_gt0 c0.hdr hc0.hdr.symm 792 .unassigned rfl (fun _ => ?_)
              (fun _ => ?_) hm
            · have hm_pk := wasmMemInv_unpack hvmCap hm
              have hvm_b : (vm != 0#64) = true := bne_iff_ne.mpr hvm
              rw [hvm_b] at hm_pk
              refine wp_call_of_spec _ _ ((deps_has_vibesat_xorgauss hDeps) _ _ _ _ ?_)
              dsimp only [vals, Arg.val]
              unfold vibesatXorgaussWasmSpec
              refine ⟨c, F0, ext, s, memBase, memLen, memCap, R, hc0.hdr.symm, hvm, hinv, hl0,
                hm_pk, fun r' ext' s' memLen' m' hinv' hml' hr' hl' hfl' h20' h10' hm' => ?_⟩
              have hm'_un := wasmMemInv_pack (by
                unfold XorGaussSpec.WasmVmFrame at hm'
                rw [← hvm_b] at hm'
                exact hm')
              have hle_tot : s'.core.fuel.toNat ≤ s0.core.fuel.toNat := Nat.le_trans hfl' hfl
              c0_hstraight
              refine jnz_bv_eq rfl (fun eq20 => ?_) (fun ne20 => ?_)
              · c0_hstraight; rw [eq20]
                exact hk 20#64 c ext' s' memLen' m' hc0 hml' hm'_un.1 hinv'.cfgOk hinv'.extOk
                  hinv'.sparse.lengths (.inr (.inr (.inr rfl))) hle_tot (fun _ => h20' eq20)
                  (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm'_un.2
              · c0_hstraight
                refine jnz_bv_eq rfl (fun eq10 => ?_) (fun ne10 => ?_)
                · c0_hstraight; rw [eq10]
                  exact hk 10#64 c ext' s' memLen' m' hc0 hml' hm'_un.1 hinv'.cfgOk hinv'.extOk
                    hinv'.sparse.lengths (.inr (.inr (.inl rfl))) hle_tot
                    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                    (fun _ => h10' eq10) hm'_un.2
                · c0_hstraight
                  refine jnz_bv_eq rfl (fun eq0 => ?_) (fun _ => ?_)
                  · c0_hstraight
                    exact hk 0#64 c ext' s' memLen' m' hc0 hml' hm'_un.1 hinv'.cfgOk hinv'.extOk
                      hinv'.sparse.lengths (.inl rfl) hle_tot (fun h => absurd h (by decide))
                      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm'_un.2
                  · refine step_guard_ne c0.hdr hc0.hdr.symm 1024 .inconsistent rfl
                      (fun hinc => ?_) (fun _ => ?_) hm'_un.2
                    · c0_hstraight
                      exact hk 20#64 c ext' s' memLen' m' hc0 hml' hm'_un.1 hinv'.cfgOk hinv'.extOk
                        hinv'.sparse.lengths (.inr (.inr (.inr rfl))) hle_tot
                        (fun _ => fullM6HdrInv_incon_unsat hinv' hinc)
                        (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm'_un.2
                    · refine step_guard_ne c0.hdr hc0.hdr.symm 760 .oom rfl (fun _ => ?_)
                        (fun _ => ?_) hm'_un.2
                      · c0_hstraight
                        exact hk 0#64 c ext' s' memLen' m' hc0 hml' hm'_un.1 hinv'.cfgOk
                          hinv'.extOk hinv'.sparse.lengths (.inl rfl) hle_tot
                          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                          (fun h => absurd h (by decide)) hm'_un.2
                      · refine step_guard_eq c0.hdr hc0.hdr.symm 168 .fuel rfl (fun _ => ?_)
                          (fun _ => ?_) hm'_un.2
                        · c0_hstraight
                          exact hk 0#64 c ext' s' memLen' m' hc0 hml' hm'_un.1 hinv'.cfgOk
                            hinv'.extOk hinv'.sparse.lengths (.inl rfl) hle_tot
                            (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                            (fun h => absurd h (by decide)) hm'_un.2
                        · refine step_guard_eq c0.hdr hc0.hdr.symm 792 .unassigned rfl
                            (fun _ => ?_) (fun _ => ?_) hm'_un.2
                          · c0_hstraight
                            exact hk 10#64 c ext' s' memLen' m' hc0 hml' hm'_un.1 hinv'.cfgOk
                              hinv'.extOk hinv'.sparse.lengths (.inr (.inr (.inl rfl))) hle_tot
                              (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                              (fun _ => fullM6HdrInv_extend_le hinv') hm'_un.2
                          · c0_hstraight
                            exact hJ24 m' ⟨c, ext', s', memLen', hc0, hinv', hl', hml', hm'_un.1,
                              hle_tot, hm'_un.2⟩
            · c0_hstraight
              exact hJ24 m ⟨c, ext, s, memLen, hc0, hinv, hl0, Nat.le_refl _, hvmCap, hfl, hm⟩
          · c0_hstraight
            exact hJ24 m ⟨c, ext, s, memLen, hc0, hinv, hl0, Nat.le_refl _, hvmCap, hfl, hm⟩
        · c0_hstraight
          exact hJ24 m ⟨c, ext, s, memLen, hc0, hinv, hl0, Nat.le_refl _, hvmCap, hfl, hm⟩
      · c0_hstraight
        exact hJ24 m ⟨c, ext, s, memLen, hc0, hinv, hl0, Nat.le_refl _, hvmCap, hfl, hm⟩
    · c0_hstraight
      exact hJ24 m ⟨c, ext, s, memLen, hc0, hinv, hl0, Nat.le_refl _, hvmCap, hfl, hm⟩

public theorem vibesat_preprocess_m6_wp {Γ : Env} (hDeps : Γ.Sat vibesatSearchDeps) :
    SpecEntry.Impl Γ Vibesat.Src.Search.vibesat_preprocess_m6
      ⟨"vibesat_preprocess_m6", [i64, i64], [i64], vibesatPreprocessSpec, true⟩ := by
  refine ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X hs => ?_⟩
  rcases xs with ⟨h, vm, ⟨⟩⟩
  dsimp only [Vibesat.Src.Search.vibesat_preprocess_m6] at m Q X hs ⊢
  change vibesatPreprocessSpec (h, vm, ()) m Q X at hs
  unfold vibesatPreprocessSpec at hs
  obtain ⟨c, F0, ext, s, memBase, memLen, memCap, R, rfl, hinv, hl0, hm_raw, hk⟩ := hs
  obtain ⟨hvmCap, hm⟩ := wasmMemInv_pack hm_raw
  have hkDeps := deps_kissatSearch hDeps
  have hk' : ∀ r c' ext' s' memLen' m',
      Kissat.Proof.Spec.FullCfgCompat c c' →
      memLen.toNat ≤ memLen'.toNat →
      (vm ≠ 0#64 → memLen'.toNat ≤ memCap.toNat) →
      Kissat.Proof.Spec.FullM6HdrCfgOk c' →
      Kissat.Proof.Spec.M6HdrExtOk ext' →
      s'.LengthsOk c' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
      s'.core.fuel.toNat ≤ s.core.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → Kissat.Proof.Spec.FullM6HdrInv c' F0 ext' s' ∧ s'.core.cur_level = 0) →
      (r = 10#64 → s'.scratch.extend_len ≤ c'.extend_cap) →
      (Kissat.Proof.Spec.FullM6HdrMem c' ext' s' ⋆ wasmOptFrame vm memBase memLen' memCap R) m' →
      Q (r, ()) m' := fun r c' ext' s' memLen' m' hc' hml' hcap' hcfg' hext' hlen'
          hr hfl' h20' h1' h10' hm' =>
    hk r c' ext' s' memLen' m' hc' hml' hcfg' hext' hlen' hr hfl' h20' h1' h10'
      (wasmMemInv_unpack hcap' hm')
  dsimp only [Func.wp, Vibesat.Src.Search.vibesat_preprocess_m6_body]
  refine step_guard_ne c.hdr rfl 760 .oom rfl (fun _ => ?_) (fun _ => ?_) hm
  · c0_hstraight
    exact hk' 0#64 c ext s memLen m (fullCfgCompat_refl c)
      (Nat.le_refl _) hvmCap hinv.cfgOk hinv.extOk hinv.sparse.lengths (.inl rfl) (Nat.le_refl _)
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) hm
  · refine step_guard_eq c.hdr rfl 168 .fuel rfl (fun _ => ?_) (fun _ => ?_) hm
    · c0_hstraight
      exact hk' 0#64 c ext s memLen m (fullCfgCompat_refl c)
        (Nat.le_refl _) hvmCap hinv.cfgOk hinv.extOk hinv.sparse.lengths (.inl rfl) (Nat.le_refl _)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) hm
    · c0_hstraight
      rw [wp_load]; refine ⟨_, m6Hdr_load_off .search_ticks 600 rfl hm, ?_⟩
      refine search_call_lucky_late (by simp [vals])
        (Kissat.Proof.Search.deps_has_lucky_late hkDeps) hinv hm
        fun r1 ext1 s1 m1 hlen1 hext1 hr1 hfl1 h20_1 h02_1 h10_1 hm1 => ?_
      c0_hstraight
      have ⟨hok, hlen1', hcore1', hextlen1', hm1'⟩ :=
        m6Hdr_store_search_ticks_len s.scratch.search_ticks hlen1 hm1
      rw [wp_store]; refine ⟨hok, ?_⟩
      c0_hstraight
      refine jnz_bv_eq rfl (fun eq20 => ?_) (fun ne20 => ?_)
      · c0_hstraight; rw [eq20]
        exact hk' 20#64 c ext1 _ memLen _ (fullCfgCompat_refl c)
          (Nat.le_refl _) hvmCap hinv.cfgOk hext1 hlen1' (.inr (.inr (.inr rfl))) (hcore1' ▸ hfl1)
          (fun _ => h20_1 eq20) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm1'
      · c0_hstraight
        refine jnz_bv_eq rfl (fun eq10 => ?_) (fun ne10 => ?_)
        · c0_hstraight; rw [eq10]
          exact hk' 10#64 c ext1 _ memLen _ (fullCfgCompat_refl c)
            (Nat.le_refl _) hvmCap hinv.cfgOk hext1 hlen1' (.inr (.inr (.inl rfl))) (hcore1' ▸ hfl1)
            (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
            (fun _ => hextlen1' ▸ h10_1 eq10) hm1'
        · have hr02 : r1 = 0#64 ∨ r1 = 2#64 := by
            rcases hr1 with rfl | rfl | rfl | rfl
            · exact .inl rfl
            · exact .inr rfl
            · exact absurd rfl ne10
            · exact absurd rfl ne20
          have ⟨hinv1, hl1⟩ := h02_1 hr02
          have hinv1' : Kissat.Proof.Spec.FullM6HdrInv c F0 ext1
              (Kissat.Proof.Spec.HdrWordField.search_ticks.set s1 s.scratch.search_ticks) :=
            Kissat.Proof.Spec.fullM6HdrInv_upd_scrHdr .search_ticks rfl hinv1 s.scratch.search_ticks
          have hl1' :
              (Kissat.Proof.Spec.HdrWordField.search_ticks.set
                s1 s.scratch.search_ticks).core.cur_level = 0 :=
            hcore1' ▸ hl1
          refine step_guard_ne c.hdr rfl 1024 .inconsistent rfl (fun hinc => ?_) (fun _ => ?_) hm1'
          · c0_hstraight
            exact hk' 20#64 c ext1 _ memLen _ (fullCfgCompat_refl c)
              (Nat.le_refl _) hvmCap hinv1'.cfgOk hinv1'.extOk hinv1'.sparse.lengths
              (.inr (.inr (.inr rfl))) (hcore1' ▸ hfl1)
              (fun _ => fullM6HdrInv_incon_unsat hinv1' hinc)
              (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm1'
          · refine search_call_propagate (by simp [vals])
              (Kissat.Proof.Search.deps_has_propagate hkDeps) hinv1' hm1'
              fun r2 ext2 s2 m2 hinv2 _ hl2 hfl2 _ _ _ h1_2 _ hm2 => ?_
            have hl2_eq : s2.core.cur_level = 0 := hl2.trans hl1'
            have hfl2_le : s2.core.fuel.toNat ≤ s.core.fuel.toNat :=
              Nat.le_trans hfl2 (hcore1' ▸ hfl1)
            c0_hstraight
            refine jnz_bv_eq rfl (fun eq1 => ?_) (fun _ => ?_)
            · obtain ⟨F_cur, _, _, _, hw2, hconfl⟩ := h1_2 eq1
              c0_hstraight
              exact hk' 20#64 c ext2 s2 memLen m2 (fullCfgCompat_refl c)
                (Nat.le_refl _) hvmCap hinv2.cfgOk hinv2.extOk hinv2.sparse.lengths
                (.inr (.inr (.inr rfl))) hfl2_le
                (fun _ => Kissat.Proof.Spec.level0_unsat_of_conflict_okW hw2 hl2_eq hconfl)
                (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm2
            · refine step_guard_ne c.hdr rfl 760 .oom rfl (fun _ => ?_) (fun _ => ?_) hm2
              · c0_hstraight
                exact hk' 0#64 c ext2 s2 memLen m2 (fullCfgCompat_refl c)
                  (Nat.le_refl _) hvmCap hinv2.cfgOk hinv2.extOk hinv2.sparse.lengths
                  (.inl rfl) hfl2_le (fun h => absurd h (by decide))
                  (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm2
              · refine step_guard_eq c.hdr rfl 168 .fuel rfl (fun _ => ?_) (fun _ => ?_) hm2
                · c0_hstraight
                  exact hk' 0#64 c ext2 s2 memLen m2 (fullCfgCompat_refl c)
                    (Nat.le_refl _) hvmCap hinv2.cfgOk hinv2.extOk hinv2.sparse.lengths
                    (.inl rfl) hfl2_le (fun h => absurd h (by decide))
                    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm2
                · refine wp_join0 (fun m3 => ∃ ext3 s3,
                      Kissat.Proof.Spec.FullM6HdrInv c F0 ext3 s3 ∧
                      s3.core.cur_level = 0 ∧ s3.core.fuel.toNat ≤ s.core.fuel.toNat ∧
                      (Kissat.Proof.Spec.FullM6HdrMem c ext3 s3 ⋆
                        wasmOptFrame vm memBase memLen memCap R) m3) ?_ ?_
                  · intro _ m3 ⟨ext3, s3, hinv3, hl3, hfl3, hm3⟩
                    refine wp_join0 (fun m4 => ∃ c4 ext4 s4,
                        Kissat.Proof.Spec.FullCfgCompat c c4 ∧
                        Kissat.Proof.Spec.FullM6HdrInv c4 F0 ext4 s4 ∧
                        s4.core.cur_level = 0 ∧ s4.core.fuel.toNat ≤ s.core.fuel.toNat ∧
                        (Kissat.Proof.Spec.FullM6HdrMem c4 ext4 s4 ⋆
                          wasmOptFrame vm memBase memLen memCap R) m4) ?_ ?_
                    · intro _ m4 ⟨c4, ext4, s4, hc4, hinv4, hl4, hfl4, hm4⟩
                      refine step_guard_ne c.hdr hc4.hdr.symm 1024 .inconsistent rfl
                        (fun hinc => ?_) (fun _ => ?_) hm4
                      · c0_hstraight
                        exact hk' 20#64 c4 ext4 s4 memLen m4 hc4 (Nat.le_refl _) hvmCap
                          hinv4.cfgOk hinv4.extOk hinv4.sparse.lengths
                          (.inr (.inr (.inr rfl))) hfl4
                          (fun _ => fullM6HdrInv_incon_unsat hinv4 hinc)
                          (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm4
                      · refine step_guard_ne c.hdr hc4.hdr.symm 760 .oom rfl (fun _ => ?_)
                          (fun _ => ?_) hm4
                        · c0_hstraight
                          exact hk' 0#64 c4 ext4 s4 memLen m4 hc4 (Nat.le_refl _) hvmCap
                            hinv4.cfgOk hinv4.extOk hinv4.sparse.lengths (.inl rfl) hfl4
                            (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                            (fun h => absurd h (by decide)) hm4
                        · refine step_guard_eq c.hdr hc4.hdr.symm 792 .unassigned rfl
                            (fun _ => ?_) (fun _ => ?_) hm4
                          · c0_hstraight
                            exact hk' 10#64 c4 ext4 s4 memLen m4 hc4 (Nat.le_refl _) hvmCap
                              hinv4.cfgOk hinv4.extOk hinv4.sparse.lengths
                              (.inr (.inr (.inl rfl))) hfl4 (fun h => absurd h (by decide))
                              (fun h => absurd h (by decide))
                              (fun _ => fullM6HdrInv_extend_le hinv4) hm4
                          · exact vibesat_prep_j24_wp hDeps rfl hc4 hinv4 hl4 hfl4 hvmCap hm4 hk'
                    · intro J23 hJ23
                      c0_hstraight
                      rw [wp_load]
                      refine ⟨_, m6Hdr_load_off .trail_end 144 rfl hm3, ?_⟩
                      c0_hstraight
                      refine jnz_bv_ult0
                        (fullM6HdrInv_nat_lt hinv3).2.2.1 rfl
                        (fun _ => ?_) (fun _ => ?_)
                      · c0_hstraight
                        rw [wp_load]
                        refine ⟨_, m6Hdr_load_off .unassigned 792 rfl hm3, ?_⟩
                        c0_hstraight
                        refine jnz_bv_ult rfl (fun _ => ?_) (fun _ => ?_)
                        · refine search_call_compact (by simp [vals])
                            (Kissat.Proof.Search.deps_has_compact hkDeps) hinv3 hm3
                            fun rc c' ext' s' m' hc' hinv' _ _ hfl' h20c h1c hm' => ?_
                          c0_hstraight
                          refine jnz_bv_eq rfl (fun eq20 => ?_) (fun _ => ?_)
                          · c0_hstraight
                            exact hk' 20#64 c' ext' s' memLen m' hc' (Nat.le_refl _) hvmCap
                              hinv'.cfgOk hinv'.extOk hinv'.sparse.lengths
                              (.inr (.inr (.inr rfl))) (Nat.le_trans hfl' hfl3)
                              (fun _ => h20c eq20) (fun h => absurd h (by decide))
                              (fun h => absurd h (by decide)) hm'
                          · c0_hstraight
                            refine jnz_bv_ne rfl (fun _ => ?_)
                              (fun eq1 => ?_) <;> c0_hstraight
                            · exact hk' 0#64 c' ext' s' memLen m' hc' (Nat.le_refl _) hvmCap
                                hinv'.cfgOk hinv'.extOk hinv'.sparse.lengths
                                (.inl rfl) (Nat.le_trans hfl' hfl3) (fun h => absurd h (by decide))
                                (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm'
                            · exact hJ23 m' ⟨c', ext', s', hc', hinv', h1c eq1,
                                Nat.le_trans hfl' hfl3, hm'⟩
                        · c0_hstraight
                          exact hJ23 m3 ⟨c, ext3, s3, fullCfgCompat_refl c,
                            hinv3, hl3, hfl3, hm3⟩
                      · c0_hstraight
                        exact hJ23 m3 ⟨c, ext3, s3, fullCfgCompat_refl c,
                          hinv3, hl3, hfl3, hm3⟩
                  · intro J23_w hJ23_w
                    exact vibesat_prep_sweep_wp hDeps
                      (fun ext' s' m' hi hl hf hm' => hJ23_w m' ⟨ext', s', hi, hl, hf, hm'⟩)
                      hinv2 hl2_eq hfl2_le hm2
                      (fun r c' ext' s' m' hc' hlen' hcfg' hext' hr hfl' h20' h1' h10' hm' =>
                        hk' r c' ext' s' memLen m' hc' (Nat.le_refl _) hvmCap hcfg' hext' hlen'
                          hr hfl' h20' h1' h10' hm')


end LeanQbe.T.Examples.Vibesat.Proof.Search
