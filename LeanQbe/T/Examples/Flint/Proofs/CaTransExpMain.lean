/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
public import LeanQbe.T.Examples.Flint.Proofs.CaSqrtReuse
public import LeanQbe.T.Examples.Flint.Proofs.CaTrans
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proof for `ca_exp` (`Flint/Proofs/CaTransExpMain.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for Fn 46 (`ca_exp`) of `Flint/Src/Ca.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Pure Helpers for Single-Term Mpoly Extraction -/

private theorem mpolyEncodeExps_length_em {nv : Nat} {ts : List MpolyTerm}
    (hlen : ∀ t ∈ ts, t.exp.length = nv) : (mpolyEncodeExps ts).length = ts.length * nv := by
  induction ts with
  | nil => simp [mpolyEncodeExps]
  | cons t rest ih =>
    have ht := hlen t (List.mem_cons_self ..)
    have hr := ih (fun u hu => hlen u (List.mem_cons_of_mem _ hu))
    simp only [mpolyEncodeExps, List.flatMap_cons, List.length_append, List.length_map,
      ht, List.length_cons, Nat.succ_mul]
    rw [← mpolyEncodeExps, hr]; omega

private theorem mpolyEncodeExps_getElem {nv : Nat} {ts : List MpolyTerm}
    (hlen : ∀ t ∈ ts, t.exp.length = nv) {i v : Nat} (hi : i < ts.length) (hv : v < nv) :
    i * nv + v < (mpolyEncodeExps ts).length ∧
    (mpolyEncodeExps ts)[i * nv + v]'(by
      have := mpolyEncodeExps_length_em hlen; rw [this]
      calc i * nv + v < i * nv + nv := Nat.add_lt_add_left hv _
        _ = (i + 1) * nv := by rw [Nat.succ_mul]
        _ ≤ ts.length * nv := Nat.mul_le_mul_right nv hi) =
      BitVec.ofNat 32 ((ts[i]'hi).exp[v]'(by rw [hlen _ (List.getElem_mem hi)]; exact hv)) := by
  induction ts generalizing i with
  | nil => cases hi
  | cons t rest ih =>
    have htLen : t.exp.length = nv := hlen t (List.mem_cons_self ..)
    have hrestLen : ∀ u ∈ rest, u.exp.length = nv := fun u hu => hlen u (List.mem_cons_of_mem _ hu)
    have henc : mpolyEncodeExps (t :: rest) = t.exp.map (BitVec.ofNat 32) ++ mpolyEncodeExps rest :=
      by
      simp [mpolyEncodeExps]
    have hlt : i * nv + v < (mpolyEncodeExps (t :: rest)).length := by
      rw [mpolyEncodeExps_length_em hlen]
      calc i * nv + v < i * nv + nv := Nat.add_lt_add_left hv _
        _ = (i + 1) * nv := by rw [Nat.succ_mul]
        _ ≤ (t :: rest).length * nv := Nat.mul_le_mul_right nv hi
    refine ⟨hlt, ?_⟩
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h1 : v < (t.exp.map (BitVec.ofNat 32)).length := by simp [htLen, hv]
      simp only [henc, List.getElem_append_left h1, List.getElem_map]
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      have hih := ih hrestLen hj
      have hge : (t.exp.map (BitVec.ofNat 32)).length ≤ (j + 1) * nv + v := by
        simp only [List.length_map, htLen, Nat.succ_mul]; omega
      have hsub : (j + 1) * nv + v - (t.exp.map (BitVec.ofNat 32)).length = j * nv + v := by
        simp only [List.length_map, htLen, Nat.succ_mul]; omega
      simp only [henc, List.getElem_append_right hge, List.getElem_cons_succ]
      simpa only [hsub] using hih.2

private theorem mpolyIsCanonical_single {nv : Nat} {t : MpolyTerm}
    (hc : t.coeff ≠ 0) (hl : t.exp.length = nv) : mpolyIsCanonical ⟨nv, [t]⟩ :=
  ⟨fun u hu => by simp at hu; subst hu; exact ⟨hc, hl⟩, by simp [mpolyTermsSorted]⟩

private theorem list_eq_replicate_zero {xs : List Nat} {nv : Nat}
    (hlen : xs.length = nv) (hall : ∀ j : Nat, (hj : j < nv) → xs[j]'(hlen ▸ hj) = 0) :
    xs = List.replicate nv 0 := by
  apply List.ext_getElem
  · rw [hlen, List.length_replicate]
  · intro j h1 h2; rw [List.getElem_replicate]; exact hall j (hlen ▸ h1)

private theorem bv32_ofNat_eq_zero_of_lt {e : Nat} (hlt : e < 2 ^ 32)
    (h0 : BitVec.ofNat 32 e = 0#32) : e = 0 := by
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
  simpa using h1

private theorem list_set_take_prefix {α : Type _} {xs ys : List α} {v : Nat}
    (hv : v < ys.length) (hvX : v < xs.length) (hpref : xs.take v = ys.take v) :
    (xs.set v (ys[v]'hv)).take (v + 1) = ys.take (v + 1) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (Nat.succ_le_of_lt hvX), Nat.min_eq_left (Nat.succ_le_of_lt hv)]
  · intro j h1 h2
    simp only [List.getElem_take]
    by_cases hje : j = v
    · subst hje; simp [List.getElem_set_self]
    · have hjlt : j < v := by
        simp only [List.length_take, List.length_set] at h1; omega
      rw [List.getElem_set_ne (Ne.symm hje)]
      have h3 := congrArg (fun l => l[j]?) hpref
      rw [List.getElem?_take_of_lt hjlt, List.getElem?_take_of_lt hjlt,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h3
      exact Option.some.inj h3

private theorem evalMpolyC_take_succ_em (nv : Nat) (ts : List MpolyTerm) (env : Nat → CComplex)
    {i : Nat} (hi : i < ts.length) :
    evalMpolyC ⟨nv, ts.take (i + 1)⟩ env =
      CComplex.cAdd (evalMpolyC ⟨nv, ts.take i⟩ env)
        (evalMpolyC ⟨nv, [ts[i]'hi]⟩ env) := by
  have hts : ts.take (i + 1) = ts.take i ++ [ts[i]'hi] := List.take_succ_eq_append_getElem hi
  unfold evalMpolyC; rw [hts, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.foldl_cons, List.foldl_nil, zero_cAdd_pair]

private theorem caComplexDiv_add_left_em {a b d : CComplex} (hd : d ≠ (0, 0)) :
    caComplexDiv (CComplex.cAdd a b) d =
      CComplex.cAdd (caComplexDiv a d) (caComplexDiv b d) := by
  rw [cComplex_cDiv_eq_iff hd]
  have h1 := cComplex_cDiv_mul_cancel hd (z := a)
  have h2 := cComplex_cDiv_mul_cancel hd (z := b)
  let qa := caComplexDiv a d; let qb := caComplexDiv b d
  have hdist : CComplex.cMul (CComplex.cAdd qa qb) d =
      CComplex.cAdd (CComplex.cMul qa d) (CComplex.cMul qb d) := by
    apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
  rw [hdist, h1, h2]

private theorem bigInt_denotes_zero_iff_em {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 1#64 ↔ z = 0 := by
  constructor
  · intro heq; subst heq; exact bigInt_denotes_one_eq_zero hd
  · intro hz; subst hz
    rcases hd with ⟨_, heq⟩ | ⟨hni, _⟩
    · rw [heq]; unfold encodeInline; decide
    · exact absurd (by unfold isInlineInt; omega) hni

/-! ## 2. Single-Term Builder Helper (`caExp_build_term_wp`) -/

private abbrev caExpBuildTermExpr (arenaPtr term xPtr : BitVec 64) (nv i : Nat)
    (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .call (as := [i64]) (bs := []) "ca_init" (Arg.var term, ()) fun _ =>
  .load i64 (Arg.var xPtr) fun ldFi =>
  .store (t := i64) (Arg.var ldFi) (Arg.var term)
  (.let_ { code := .add i64, args := (Arg.var term, Arg.imm 96, ()) } fun pNv1 =>
   .store (t := i64) (Arg.var (BitVec.ofNat 64 nv)) (Arg.var pNv1.1)
   (.let_ { code := .add i64, args := (Arg.var term, Arg.imm 136, ()) } fun pNv2 =>
    .store (t := i64) (Arg.var (BitVec.ofNat 64 nv)) (Arg.var pNv2.1)
    (.let_ { code := .add i64, args := (Arg.var term, Arg.imm 64, ()) } fun pNum =>
     .call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_fit_length"
       (Arg.var arenaPtr, Arg.var pNum.1, Arg.imm 1, ()) fun rF1 =>
     .let_
       { code := .cmp .eq i64 .bool rfl, args := (Arg.var rF1.1, Arg.imm 0, ()) } fun bF1 =>
     .jnz (Arg.var bF1.1) (.ret (Arg.imm 0, ()))
       (.let_ { code := .add i64, args := (Arg.var term, Arg.imm 104, ()) } fun pDen =>
        .call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_fit_length"
          (Arg.var arenaPtr, Arg.var pDen.1, Arg.imm 1, ()) fun rF2 =>
        .let_
          { code := .cmp .eq i64 .bool rfl, args := (Arg.var rF2.1, Arg.imm 0, ()) } fun bF2 =>
        .jnz (Arg.var bF2.1) (.ret (Arg.imm 0, ()))
          (.let_ { code := .add i64, args := (Arg.var term, Arg.imm 64, ()) } fun pTC1 =>
           .load i64 (Arg.var pTC1.1) fun ldTC1 =>
           .let_ { code := .mul i64, args := (Arg.imm 0, Arg.imm 8, ()) } fun z0 =>
           .let_ { code := .add i64, args := (Arg.var ldTC1, Arg.var z0.1, ()) } fun pTC10 =>
           .let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 64, ()) } fun pXC1 =>
           .load i64 (Arg.var pXC1.1) fun ldXC1 =>
           .let_
             { code := .mul i64, args := (Arg.var (BitVec.ofNat 64 i), Arg.imm 8, ()) } fun pI8 =>
           .let_ { code := .add i64, args := (Arg.var ldXC1, Arg.var pI8.1, ()) } fun pXCi =>
           .load i64 (Arg.var pXCi.1) fun ldXCi =>
           .store (t := i64) (Arg.var ldXCi) (Arg.var pTC10.1)
           (.let_ { code := .add i64, args := (Arg.var term, Arg.imm 104, ()) } fun pTD1 =>
            .load i64 (Arg.var pTD1.1) fun ldTD1 =>
            .let_ { code := .mul i64, args := (Arg.imm 0, Arg.imm 8, ()) } fun z1 =>
            .let_ { code := .add i64, args := (Arg.var ldTD1, Arg.var z1.1, ()) } fun pTD10 =>
            .let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 104, ()) } fun pXD1 =>
            .load i64 (Arg.var pXD1.1) fun ldXD1 =>
            .let_ { code := .mul i64, args := (Arg.imm 0, Arg.imm 8, ()) } fun z2 =>
            .let_ { code := .add i64, args := (Arg.var ldXD1, Arg.var z2.1, ()) } fun pXD10 =>
            .load i64 (Arg.var pXD10.1) fun ldXD0 =>
            .store (t := i64) (Arg.var ldXD0) (Arg.var pTD10.1)
            (.group (sig := [[i64]]) (fun Js =>
               Blocks.cons (fun vP =>
                 .let_
                   { code := .cmp .ult i64 .bool rfl, args :=
                     (Arg.var vP.1, Arg.var (BitVec.ofNat 64 nv), ()) } fun bv =>
                 .jnz (Arg.var bv.1)
                   (.let_
                     { code := .add i64, args := (Arg.var term, Arg.imm 72, ()) } fun pTE =>
                    .load i64 (Arg.var pTE.1) fun ldTE =>
                    .let_ { code := .mul i64, args := (Arg.var vP.1, Arg.imm 4, ()) } fun v4a =>
                    .let_
                      { code := .add i64, args := (Arg.var ldTE, Arg.var v4a.1, ()) } fun pTEv =>
                    .let_
                      { code := .add i64, args := (Arg.var xPtr, Arg.imm 72, ()) } fun pXE =>
                    .load i64 (Arg.var pXE.1) fun ldXE =>
                    .let_
                      { code := .mul i64, args :=
                        (Arg.var (BitVec.ofNat 64 i), Arg.var (BitVec.ofNat 64 nv), ()) } fun inv =>
                    .let_
                      { code := .add i64, args := (Arg.var inv.1, Arg.var vP.1, ()) } fun idx =>
                    .let_
                      { code := .mul i64, args := (Arg.var idx.1, Arg.imm 4, ()) } fun idx4 =>
                    .let_
                      { code := .add i64, args := (Arg.var ldXE, Arg.var idx4.1, ()) } fun pXEv =>
                    .load i32 (Arg.var pXEv.1) fun ldXEv =>
                    .store (t := i32) (Arg.var ldXEv) (Arg.var pTEv.1)
                    (.let_
                      { code := .add i64, args := (Arg.var term, Arg.imm 112, ()) } fun pTDE =>
                     .load i64 (Arg.var pTDE.1) fun ldTDE =>
                     .let_ { code := .mul i64, args := (Arg.var vP.1, Arg.imm 4, ()) } fun v4b =>
                     .let_
                       { code := .add i64, args := (Arg.var ldTDE, Arg.var v4b.1, ()) } fun pTDEv =>
                     .store (t := i32) (Arg.imm (0 : BitVec 32)) (Arg.var pTDEv.1)
                     (.let_
                       { code := .add i64, args := (Arg.var vP.1, Arg.imm 1, ()) } fun vNext =>
                      .jump Js.1 (Arg.var vNext.1, ()))))
                   (.let_
                     { code := .add i64, args := (Arg.var term, Arg.imm 80, ()) } fun pL1 =>
                    .store (t := i64) (Arg.imm 1) (Arg.var pL1.1)
                    (.let_
                      { code := .add i64, args := (Arg.var term, Arg.imm 120, ()) } fun pL2 =>
                     .store (t := i64) (Arg.imm 1) (Arg.var pL2.1) (k vP.1))))
               Blocks.nil) (fun Js => .jump Js.1 (Arg.imm 0, ())))))))))

private theorem caExp_fit_pre {p : BitVec 64} {nv : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ F) m) :
    ∃ D, (WithDom (fun m0 => ∃ c e : BitVec 64,
      (cell64 p c ⋆ cell64 (p + 8#64) e ⋆ cell64 (p + 16#64) 0#64 ⋆
       cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv)) m0) D ⋆ F) m := by
  obtain ⟨mN, mON, huN, hdN, hN, hON⟩ := sep_iff.mp (by framecalc using hm :
    ((cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv)) ⋆ F) m)
  exact withDom_intro (sep_iff.mpr ⟨mN, mON, huN, hdN, ⟨0#64, 0#64, hN⟩, hON⟩)

set_option maxHeartbeats 500000 in
private theorem caExp_build_term_wp (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr acc term efac : BitVec 64}
    {st stI : PoolState} {ar arI : ArenaState} {cs csI : CaCtxState}
    {fi nv i : Nat} {Nx : FmpzMpoly} {d0 : Int} {accE : CaElemRef}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mI : Mem 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hStepI : CaStep st stI ar arI cs csI)
    (hnvN : Nx.nvars = nv) (hnvLt : nv < 2 ^ 24)
    (hCanN : mpolyIsCanonical Nx) (hU32N : mpolyExpsU32 Nx.terms) (hd0Nz : d0 ≠ 0)
    (hiLt : i < Nx.terms.length) (_hLenNLt56 : Nx.terms.length < 2 ^ 56)
    (hmI : (CaCtxFullAt L ctx stI arI csI ⋆ CaFullAt stI acc accE ⋆ CaFullSlot term ⋆
            CaFullSlot efac ⋆
            CaUnaryPre L stI csI resPtr xPtr
              (.mpolyQ fi Nx ⟨nv, [⟨d0, List.replicate nv 0⟩]⟩) R) mI)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hCont : ∀ (ar' : ArenaState) (m' : Mem 64),
      ar'.Wf → arI.Extends ar' →
      (CaCtxFullAt L ctx stI ar' csI ⋆ CaFullAt stI acc accE ⋆
       CaFullReduceAt stI term
         (.mpolyQ fi ⟨nv, [Nx.terms[i]'hiLt]⟩ ⟨nv, [⟨d0, List.replicate nv 0⟩]⟩) ⋆
       CaFullSlot efac ⋆
       CaUnaryPre L stI csI resPtr xPtr (.mpolyQ fi Nx ⟨nv, [⟨d0, List.replicate nv 0⟩]⟩) R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 nv)) m') :
    wp Γ Q X (caExpBuildTermExpr L.arenaPtr term xPtr nv i k) mI := by
  dsimp only [caExpBuildTermExpr]
  let Dx : FmpzMpoly := ⟨nv, [⟨d0, List.replicate nv 0⟩]⟩
  let ti : MpolyTerm := Nx.terms[i]'hiLt
  have htiMem : ti ∈ Nx.terms := List.getElem_mem hiLt
  have htiCan := hCanN.1 ti htiMem
  have htiLen : ti.exp.length = nv := by rw [← hnvN]; exact htiCan.2
  have hlenAll : ∀ t ∈ Nx.terms, t.exp.length = nv := fun t ht => by
    rw [← hnvN]; exact (hCanN.1 t ht).2
  obtain ⟨mS0, mOS0, huS0, hdS0, ⟨DT0, hS0⟩, hOS0⟩ := sep_iff.mp
    (by framecalc using hmI : (CaFullSlot term ⋆ _) mI)
  have hmHdr := sep_iff.mpr ⟨mS0, mOS0, huS0, hdS0, hS0, hOS0⟩
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨stI, _, hStepI.1, by framecalc using hmHdr, fun m1 hm1 => ?_⟩
  dsimp only; wp_unfold
  have hRdX1 : CaReads stI m1 xPtr (.mpolyQ fi Nx Dx) :=
    caUnaryPre_to_caReads_full (by framecalc using hm1 :
      (CaCtxFullAt L ctx stI arI csI ⋆ CaUnaryPre L stI csI resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _)
        m1)
  refine ⟨BitVec.ofNat 64 fi, hRdX1.1, ?_⟩
  unfold CaInitAt at hm1
  obtain ⟨hs1, hm2⟩ := store_cell64 (m := m1) (BitVec.ofNat 64 fi)
    (by framecalc using hm1 : (cell64 term 0#64 ⋆ _) m1)
  refine ⟨hs1, ?_⟩; generalize storeMem m1 i64 term (BitVec.ofNat 64 fi) = ms1 at hm2 ⊢
  obtain ⟨hs2, hm3⟩ := store_cell64 (BitVec.ofNat 64 nv)
    (by framecalc using hm2 : (cell64 (term + 96#64) 0#64 ⋆ _) ms1)
  refine ⟨hs2, ?_⟩; generalize storeMem ms1 i64 (term + 96#64) (BitVec.ofNat 64 nv) = ms2 at hm3 ⊢
  obtain ⟨hs3, hm4⟩ := store_cell64 (BitVec.ofNat 64 nv)
    (by framecalc using hm3 : (cell64 (term + 136#64) 0#64 ⋆ _) ms2)
  refine ⟨hs3, ?_⟩; generalize storeMem ms2 i64 (term + 136#64) (BitVec.ofNat 64 nv) = ms3 at hm4 ⊢
  obtain ⟨Fa, hSpA, hReA⟩ := caCtxFullAt_split_arena (by framecalc using hm4 :
    (CaCtxFullAt L ctx stI arI csI ⋆ _) ms3)
  obtain ⟨DN, hFit1Pre⟩ := caExp_fit_pre (p := term + 64#64) (nv := nv) (m := ms3)
    (F := FlintArenaAt L.arenaPtr arI ⋆ Fa ⋆ CaFullAt stI acc accE ⋆ CaFullSlot efac ⋆
      CaUnaryPre L stI csI resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆
      cell64 term (BitVec.ofNat 64 fi) ⋆ cell64 (term + 8#64) 0#64 ⋆
      BigRat.AtRat stI (term + 16#64) 0 ⋆ FmpqPolyEmptySlot (term + 32#64) ⋆
      cell64 (term + 104#64) 0#64 ⋆ cell64 (term + 112#64) 0#64 ⋆
      cell64 (term + 120#64) 0#64 ⋆ cell64 (term + 128#64) 0#64 ⋆
      cell64 (term + 136#64) (BitVec.ofNat 64 nv) ⋆ MemDom DT0)
    (by
      simp only [BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = 72#64 by decide,
        show (64#64 : BitVec 64) + 16#64 = 80#64 by decide,
        show (64#64 : BitVec 64) + 24#64 = 88#64 by decide,
        show (64#64 : BitVec 64) + 32#64 = 96#64 by decide]
      framecalc using hSpA)
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨arI, nv, DN, _, hStepI.2.2.1, hnvLt, by framecalc using hFit1Pre,
    fun rc1 ar1 dN' cN eN allocN csN esN mF1 hrc1 har1 hE1 _ => ?_⟩
  dsimp only; refine ⟨fun h11 hAlN1 hAlNLt hcsNL hesNL hmF1 => ?_, fun h01 hmF1 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    wp_unfold
    have hmF1W := sep_mono (P' := cell64 (term + 64#64) cN ⋆ cell64 (term + 64#64 + 8#64) eN ⋆
        cell64 (term + 64#64 + 16#64) 0#64 ⋆
        cell64 (term + 64#64 + 24#64) (BitVec.ofNat 64 allocN) ⋆
        cell64 (term + 64#64 + 32#64) (BitVec.ofNat 64 nv) ⋆ array64 cN csN ⋆
        array (t := i32) eN esN)
      (fun _ h => h.1) (by framecalc using hmF1 : (WithDom _ dN' ⋆ _) mF1)
    obtain ⟨DD, hFit2Pre⟩ := caExp_fit_pre (p := term + 104#64) (nv := nv) (m := mF1)
      (F := FlintArenaAt L.arenaPtr ar1 ⋆ Fa ⋆ CaFullAt stI acc accE ⋆ CaFullSlot efac ⋆
        CaUnaryPre L stI csI resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆
        cell64 term (BitVec.ofNat 64 fi) ⋆ cell64 (term + 8#64) 0#64 ⋆
        BigRat.AtRat stI (term + 16#64) 0 ⋆ FmpqPolyEmptySlot (term + 32#64) ⋆
        cell64 (term + 64#64) cN ⋆ cell64 (term + 64#64 + 8#64) eN ⋆
        cell64 (term + 64#64 + 16#64) 0#64 ⋆
        cell64 (term + 64#64 + 24#64) (BitVec.ofNat 64 allocN) ⋆
        cell64 (term + 64#64 + 32#64) (BitVec.ofNat 64 nv) ⋆
        array64 cN csN ⋆ array (t := i32) eN esN ⋆ MemDom DT0)
      (by
        simp only [BitVec.add_assoc, show (104#64 : BitVec 64) + 8#64 = 112#64 by decide,
          show (104#64 : BitVec 64) + 16#64 = 120#64 by decide,
          show (104#64 : BitVec 64) + 24#64 = 128#64 by decide,
          show (104#64 : BitVec 64) + 32#64 = 136#64 by decide]
        framecalc using hmF1W)
    refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
    refine ⟨ar1, nv, DD, _, har1, hnvLt, by framecalc using hFit2Pre,
      fun rc2 ar2 dD' cD eD allocD csD esD mF2 hrc2 har2 hE2 _ => ?_⟩
    have hE02 := ArenaState.Extends.trans hE1 hE2
    dsimp only; refine ⟨fun h12 hAlD1 hAlDLt hcsDL hesDL hmF2 => ?_, fun h02 hmF2 => ?_⟩
    · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
      wp_unfold
      have hmF2W := sep_mono (P' := cell64 (term + 104#64) cD ⋆ cell64 (term + 104#64 + 8#64) eD ⋆
          cell64 (term + 104#64 + 16#64) 0#64 ⋆
            cell64 (term + 104#64 + 24#64) (BitVec.ofNat 64 allocD) ⋆
          cell64 (term + 104#64 + 32#64) (BitVec.ofNat 64 nv) ⋆ array64 cD csD ⋆
            array (t := i32) eD esD)
        (fun _ h => h.1) (by framecalc using hmF2 : (WithDom _ dD' ⋆ _) mF2)
      have hmF2Ctx := hReA ar2 _ mF2 (by framecalc using hmF2W)
      have hAlN1' : 1 ≤ allocN := by simpa using hAlN1
      have hAlD1' : 1 ≤ allocD := by simpa using hAlD1
      have hAlNPos : 0 < csN.length := by omega
      have hAlDPos : 0 < csD.length := by omega
      -- Step A: `term->mq.num.coeffs[0] = x->mq.num.coeffs[i]`
      have hRdX2 : CaReads stI mF2 xPtr (.mpolyQ fi Nx Dx) :=
        caUnaryPre_to_caReads_full (by framecalc using hmF2Ctx :
          (CaCtxFullAt L ctx stI ar2 csI ⋆ CaUnaryPre L stI csI resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆
            _) mF2)
      obtain ⟨mXN, hSubXN, cXN, _, hsXN, cTailXN, _, _, _, hhsXNLen, _, _, hDenXN, hCellsXN⟩ :=
        hRdX2.2.2.2.2.1
      have hhiN : i < hsXN.length := by dsimp only at hhsXNLen; omega
      have hDenTi := bigIntListDenotes_getElem hDenXN i hhiN (by simp [hiLt])
      simp only [List.getElem_map] at hDenTi
      have hldCXN : loadVal mF2 i64 (xPtr + 64#64) = some cXN :=
        loadVal_of_memSub hSubXN (loadVal_cell64 (by framecalc using hCellsXN))
      have hldXCi : loadVal mF2 i64 (cXN + BitVec.ofNat 64 i * 8) = some (hsXN[i]'hhiN) := by
        have hv := loadVal_of_memSub hSubXN (loadVal_array64 (i := i) (by simp; omega)
          (by framecalc using hCellsXN : (array64 cXN (hsXN ++ cTailXN) ⋆ _) mXN))
        rw [List.getElem_append_left hhiN] at hv
        have hmul : BitVec.ofNat 64 i * (8 : BitVec 64) = BitVec.ofNat 64 (8 * i) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
          rw [Nat.mod_mul_mod, Nat.mul_comm]
        rwa [hmul]
      let hCi := hsXN[i]'hhiN
      refine ⟨cN, loadVal_cell64 (by framecalc using hmF2Ctx), cXN, hldCXN, hCi, hldXCi, ?_⟩
      obtain ⟨hsC1, hmC1⟩ := store_array64 (a := cN) (xs := csN) (i := 0) hCi hAlNPos
        (by framecalc using hmF2Ctx : (array64 cN csN ⋆ _) mF2)
      have hcN0 : cN + (0 : BitVec 64) * 8 = cN + BitVec.ofNat 64 (8 * 0) := by bv_normalize
      rw [hcN0]; refine ⟨hsC1, ?_⟩
      generalize storeMem mF2 i64 (cN + BitVec.ofNat 64 (8 * 0)) hCi = mC1 at hmC1 ⊢
      -- Step B: `term->mq.den.coeffs[0] = x->mq.den.coeffs[0]` (read directly from `mC1`!)
      have hRdXC1 : CaReads stI mC1 xPtr (.mpolyQ fi Nx Dx) :=
        caUnaryPre_to_caReads_full (by framecalc using hmC1 :
          (CaCtxFullAt L ctx stI ar2 csI ⋆ CaUnaryPre L stI csI resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆
            _) mC1)
      obtain ⟨mXD, hSubXD, cXD, _, hsXD, cTailXD, _, _, _, hhsXDLen, _, _, hDenXD, hCellsXD⟩ :=
        hRdXC1.2.2.2.2.2
      have h0D : 0 < hsXD.length := by simp [Dx] at hhsXDLen; omega
      have hDenD0 := bigIntListDenotes_getElem hDenXD 0 h0D (by simp [Dx])
      simp only [Dx, List.map_cons, List.getElem_cons_zero] at hDenD0
      have hldCXD : loadVal mC1 i64 (xPtr + 104#64) = some cXD := by
        have hv := loadVal_of_memSub hSubXD (loadVal_cell64 (by framecalc using hCellsXD))
        rwa [BitVec.add_assoc, show (64#64 : BitVec 64) + 40#64 = 104#64 by decide] at hv
      have hldXD0 : loadVal mC1 i64 (cXD + (0 : BitVec 64) * 8) = some (hsXD[0]'h0D) := by
        have hv := loadVal_of_memSub hSubXD (loadVal_array64 (i := 0) (by simp; omega)
          (by framecalc using hCellsXD : (array64 cXD (hsXD ++ cTailXD) ⋆ _) mXD))
        rw [List.getElem_append_left h0D] at hv
        simpa
          [show cXD + (0 : BitVec 64) * 8 = cXD + BitVec.ofNat 64 (8 * 0) by bv_normalize] using hv
      let hCd := hsXD[0]'h0D
      refine ⟨cD, loadVal_cell64 (by framecalc using hmC1), cXD, hldCXD, hCd, hldXD0, ?_⟩
      obtain ⟨hsC2, hmC2⟩ := store_array64 (a := cD) (xs := csD) (i := 0) hCd hAlDPos
        (by framecalc using hmC1 : (array64 cD csD ⋆ _) mC1)
      have hcD0 : cD + (0 : BitVec 64) * 8 = cD + BitVec.ofNat 64 (8 * 0) := by bv_normalize
      rw [hcD0]; refine ⟨hsC2, ?_⟩
      generalize storeMem mC1 i64 (cD + BitVec.ofNat 64 (8 * 0)) hCd = mC2 at hmC2 ⊢
      -- Step C: Inner loop `v = 0 .. nv`: copy `ti.exp` and `0` into `eN[0..nv-1]` and
      -- `eD[0..nv-1]`
      let tiEnc : List (BitVec 32) := ti.exp.map (BitVec.ofNat 32)
      let zEnc : List (BitVec 32) := List.replicate nv (0#32 : BitVec 32)
      let InvV : Nat × List (BitVec 32) × List (BitVec 32) → Prop := fun ⟨v, curN, curD⟩ =>
        v ≤ nv ∧ curN.length = allocN * nv ∧ curD.length = allocD * nv ∧
        curN.take v = tiEnc.take v ∧ curD.take v = zEnc.take v
      let MemV : Nat × List (BitVec 32) × List (BitVec 32) → Mem 64 → Prop := fun ⟨_, curN, curD⟩ =>
        CaCtxFullAt L ctx stI ar2 csI ⋆ CaFullAt stI acc accE ⋆ CaFullSlot efac ⋆
        CaUnaryPre L stI csI resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆
        cell64 term (BitVec.ofNat 64 fi) ⋆ cell64 (term + 8#64) 0#64 ⋆
        BigRat.AtRat stI (term + 16#64) 0 ⋆ FmpqPolyEmptySlot (term + 32#64) ⋆
        cell64 (term + 64#64) cN ⋆ cell64 (term + 64#64 + 8#64) eN ⋆
        cell64 (term + 64#64 + 16#64) 0#64 ⋆
          cell64 (term + 64#64 + 24#64) (BitVec.ofNat 64 allocN) ⋆
        cell64 (term + 64#64 + 32#64) (BitVec.ofNat 64 nv) ⋆
        array64 cN (csN.set 0 hCi) ⋆ array (t := i32) eN curN ⋆
        cell64 (term + 104#64) cD ⋆ cell64 (term + 104#64 + 8#64) eD ⋆
        cell64 (term + 104#64 + 16#64) 0#64 ⋆
          cell64 (term + 104#64 + 24#64) (BitVec.ofNat 64 allocD) ⋆
        cell64 (term + 104#64 + 32#64) (BitVec.ofNat 64 nv) ⋆
        array64 cD (csD.set 0 hCd) ⋆ array (t := i32) eD curD ⋆ MemDom DT0
      refine wp_while_record (α := Nat × List (BitVec 32) × List (BitVec 32))
        (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => nv - s.1) InvV MemV emp
        (fun Jv hJv => by
          wp_unfold
          exact hJv (0, esN, esD) mC2 ⟨Nat.zero_le _, hesNL, hesDL, rfl, rfl⟩
            (by dsimp only [MemV]; framecalc using hmC2))
        (fun Jv ⟨v, curN, curD⟩ mlV ⟨hvLe, hLenN, hLenD, hPrN, hPrD⟩ hmlV ihV => ?_)
      simp only [Blocks.get]; wp_unfold; dsimp only [MemV] at hmlV
      have hvNat : (BitVec.ofNat 64 v).toNat = v := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      fbranch hvLt hvGe
      · -- Inside loop (`v < nv`)
        have hvLt' : v < nv := by rw [hvNat, hnvNat] at hvLt; exact hvLt
        have hvLtN : v < curN.length := by
          rw [hLenN]; calc v < nv := hvLt'
            _ = 1 * nv := (Nat.one_mul nv).symm
            _ ≤ allocN * nv := Nat.mul_le_mul_right nv hAlN1'
        have hvLtD : v < curD.length := by
          rw [hLenD]; calc v < nv := hvLt'
            _ = 1 * nv := (Nat.one_mul nv).symm
            _ ≤ allocD * nv := Nat.mul_le_mul_right nv hAlD1'
        have hRdXV : CaReads stI mlV xPtr (.mpolyQ fi Nx Dx) :=
          caUnaryPre_to_caReads_full (by framecalc using hmlV :
            (CaCtxFullAt L ctx stI ar2 csI ⋆ CaUnaryPre L stI csI resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆
              _) mlV)
        obtain ⟨mE, hSubE, _, eXV, _, _, eTailXV, _, _, _, _, _, _, hCellsE⟩ := hRdXV.2.2.2.2.1
        have hldEXV : loadVal mlV i64 (xPtr + 72#64) = some eXV := by
          have hv := loadVal_of_memSub hSubE (loadVal_cell64 (by framecalc using hCellsE :
            (cell64 (xPtr + 64#64 + 8#64) eXV ⋆ _) mE))
          rwa [BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = 72#64 by decide] at hv
        have ⟨hIdxLt, hEncEq⟩ := mpolyEncodeExps_getElem hlenAll hiLt hvLt'
        have hIdxBv : (BitVec.ofNat 64 i * BitVec.ofNat 64 nv + BitVec.ofNat 64 v) *
          (4 : BitVec 64) =
            BitVec.ofNat 64 (4 * (i * nv + v)) := by
          rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add,
            show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
        have hldExp : loadVal mlV i32
            (eXV + (BitVec.ofNat 64 i * BitVec.ofNat 64 nv + BitVec.ofNat 64 v) * 4) =
            some (tiEnc[v]'(by simp [tiEnc, htiLen, hvLt'])) := by
          have hv := loadVal_of_memSub hSubE (loadVal_array (t := i32) (i := i * nv + v) (by decide)
            (by simp; omega)
              (by framecalc using hCellsE :
                (array (t := i32) eXV (mpolyEncodeExps Nx.terms ++ eTailXV) ⋆ _) mE))
          rw [List.getElem_append_left hIdxLt, hEncEq] at hv
          change loadVal mlV i32 (eXV + BitVec.ofNat 64 (4 * (i * nv + v))) = _ at hv
          rw [hIdxBv]; simpa [tiEnc, ti] using hv
        have hldEN : loadVal mlV i64 (term + 72#64) = some eN := by
          have hv :=
            loadVal_cell64 (by framecalc using hmlV : (cell64 (term + 64#64 + 8#64) eN ⋆ _) mlV)
          rwa [BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = 72#64 by decide] at hv
        have hv4 : BitVec.ofNat 64 v * (4 : BitVec 64) = BitVec.ofNat 64 (4 * v) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (4 : BitVec 64).toNat = 4 from rfl]
          rw [Nat.mod_mul_mod, Nat.mul_comm]
        refine ⟨eN, hldEN,
          eXV, hldEXV, tiEnc[v]'(by simp [tiEnc, htiLen, hvLt']), hldExp, ?_⟩
        rw [hv4]
        obtain ⟨hsE1, hmE1⟩ := store_array (t := i32) (a := eN) (xs := curN) (i := v)
          (tiEnc[v]'(by simp [tiEnc, htiLen, hvLt'])) (by decide) hvLtN
          (by framecalc using hmlV : (array (t := i32) eN curN ⋆ _) mlV)
        refine ⟨hsE1, ?_⟩
        generalize storeMem mlV i32 (eN + BitVec.ofNat 64 (4 * v))
          (tiEnc[v]'(by simp [tiEnc, htiLen, hvLt'])) = mE1 at hmE1 ⊢
        have hldED : loadVal mE1 i64 (term + 112#64) = some eD := by
          have hv :=
            loadVal_cell64 (by framecalc using hmE1 : (cell64 (term + 104#64 + 8#64) eD ⋆ _) mE1)
          rwa [BitVec.add_assoc, show (104#64 : BitVec 64) + 8#64 = 112#64 by decide] at hv
        refine ⟨eD, hldED, ?_⟩
        obtain ⟨hsE2, hmE2⟩ := store_array (t := i32) (a := eD) (xs := curD) (i := v)
          (0#32 : BitVec 32) (by decide) hvLtD
          (by framecalc using hmE1 : (array (t := i32) eD curD ⋆ _) mE1)
        refine ⟨hsE2, ?_⟩
        generalize storeMem mE1 i32 (eD + BitVec.ofNat 64 (4 * v)) (0#32 : BitVec 32) =
          mE2 at hmE2 ⊢
        rw [bv64_ofNat_add_one (by omega)]
        refine ihV (v + 1, curN.set v (tiEnc[v]'(by simp [tiEnc, htiLen, hvLt'])), curD.set v 0#32)
          mE2 (by dsimp only; omega)
          ⟨by omega, by simp [hLenN], by simp [hLenD],
           list_set_take_prefix (by simp [tiEnc, htiLen, hvLt']) hvLtN hPrN,
           by have h0 : (0#32 : BitVec 32) = zEnc[v]'(by simp [zEnc, hvLt']) := by simp [zEnc]
              rw [h0]; exact list_set_take_prefix (by simp [zEnc, hvLt']) hvLtD hPrD⟩
          (by dsimp only [MemV]; framecalc using hmE2)
      -- Loop exit (`v = nv`): store `length = 1` for num and den, pack `CaFullReduceAt`, call
      -- `hCont`!
      ·
        have hvEq : v = nv := by rw [hvNat, hnvNat] at hvGe; omega
        subst v
        obtain ⟨hsL1, hmL1⟩ := store_cell64 (m := mlV) 1#64
          (by framecalc using hmlV : (cell64 (term + 80#64) 0#64 ⋆ _) mlV)
        refine ⟨hsL1, ?_⟩; generalize storeMem mlV i64 (term + 80#64) 1#64 = mL1 at hmL1 ⊢
        obtain ⟨hsL2, hmL2⟩ := store_cell64 1#64
          (by framecalc using hmL1 : (cell64 (term + 120#64) 0#64 ⋆ _) mL1)
        refine ⟨hsL2, ?_⟩; generalize storeMem mL1 i64 (term + 120#64) 1#64 = mL2 at hmL2 ⊢
        -- Retire `MemDom DT0`, pack `CaFullReduceAt stI term (.mpolyQ fi ⟨nv, [ti]⟩ Dx)`!
        have hCurNEq : curN = mpolyEncodeExps [ti] ++ curN.drop nv := by
          have h1 : mpolyEncodeExps [ti] = tiEnc := by simp [mpolyEncodeExps, tiEnc]
          have h2 : tiEnc.take nv = tiEnc := List.take_of_length_le (by simp [tiEnc, htiLen])
          rw [h1, ← h2, ← hPrN, List.take_append_drop]
        have hCurDEq : curD = mpolyEncodeExps Dx.terms ++ curD.drop nv := by
          have h1 : mpolyEncodeExps Dx.terms = zEnc := by
            simp [Dx, mpolyEncodeExps, zEnc, List.map_replicate]
          have h2 : zEnc.take nv = zEnc := List.take_of_length_le (by simp [zEnc])
          rw [h1, ← h2, ← hPrD, List.take_append_drop]
        have hCsNEq : csN.set 0 hCi = [hCi] ++ csN.tail := by
          cases csN with
          | nil => simp at hAlNPos
          | cons _ tl => rfl
        have hCsDEq : csD.set 0 hCd = [hCd] ++ csD.tail := by
          cases csD with
          | nil => simp at hAlDPos
          | cons _ tl => rfl
        have hPack : (CaCtxFullAt L ctx stI ar2 csI ⋆ CaFullAt stI acc accE ⋆
            CaFullReduceAt stI term (.mpolyQ fi ⟨nv, [ti]⟩ Dx) ⋆ CaFullSlot efac ⋆
            CaUnaryPre L stI csI resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ MemDom DT0) mL2 := by
          have hBigRat := sep_mono (P' := BigRat.Slot (term + 16#64))
            (fun _ h => bigRatAtRat_to_slot h)
              (by framecalc using hmL2 : (BigRat.AtRat stI (term + 16#64) 0 ⋆ _) mL2)
          have hFmpqReg := sep_mono (P' := region (term + 32#64) 32)
            (fun m0 h => by
              obtain ⟨cP, hd0, hf⟩ := h
              have ha : array64 (term + 32#64) [cP, hd0, 0#64, 0#64] m0 := by
                simp only [array64]; framecalc using hf
              exact array64_to_region (by simp) ha)
            (by framecalc using hBigRat : (FmpqPolyEmptySlot (term + 32#64) ⋆ _) mL2)
          obtain ⟨mTN, mOTN, huTN, hdTN, hTN, hOTN⟩ := sep_iff.mp (by framecalc using hFmpqReg :
            ((cell64 (term + 64#64) cN ⋆ cell64 (term + 64#64 + 8#64) eN ⋆
              cell64 (term + 64#64 + 16#64) 1#64 ⋆
                cell64 (term + 64#64 + 24#64) (BitVec.ofNat 64 allocN) ⋆
              cell64 (term + 64#64 + 32#64) (BitVec.ofNat 64 nv) ⋆
              array64 cN (csN.set 0 hCi) ⋆ array (t := i32) eN curN) ⋆ _) mL2)
          have hMpN : FmpzMpolyAt stI (term + 64#64) ⟨nv, [ti]⟩ mTN := by
            refine ⟨cN, eN, [hCi], csN.tail, curN.drop nv,
              mpolyIsCanonical_single htiCan.1 htiLen,
              fun t ht => by simp at ht; subst ht; exact hU32N ti htiMem,
              rfl, by simp [List.length_tail, hcsNL]; omega,
              by
                simp only
                  [List.length_drop, hLenN, List.length_tail, hcsNL, Nat.sub_mul, Nat.one_mul],
              ⟨hDenTi, trivial⟩, ?_⟩
            have hAlEq : 1 + csN.tail.length = allocN := by simp [List.length_tail, hcsNL]; omega
            rw [← hCsNEq, ← hCurNEq]
            simp only [List.length_cons, List.length_nil, Nat.zero_add, hAlEq]
            exact hTN
          have ht1 := sep_iff.mpr ⟨mTN, mOTN, huTN, hdTN, hMpN, hOTN⟩
          obtain ⟨mTD, mOTD, huTD, hdTD, hTD, hOTD⟩ := sep_iff.mp (by framecalc using ht1 :
            ((cell64 (term + 104#64) cD ⋆ cell64 (term + 104#64 + 8#64) eD ⋆
              cell64 (term + 104#64 + 16#64) 1#64 ⋆
                cell64 (term + 104#64 + 24#64) (BitVec.ofNat 64 allocD) ⋆
              cell64 (term + 104#64 + 32#64) (BitVec.ofNat 64 nv) ⋆
              array64 cD (csD.set 0 hCd) ⋆ array (t := i32) eD curD) ⋆ _) mL2)
          have hMpD : FmpzMpolyAt stI (term + 104#64) Dx mTD := by
            refine ⟨cD, eD, [hCd], csD.tail, curD.drop nv,
              mpolyIsCanonical_single hd0Nz (List.length_replicate ..),
              fun t ht e he =>
                by simp [Dx] at ht; subst ht; simp at he; rcases he with ⟨_, rfl⟩; decide,
              rfl, by simp [List.length_tail, hcsDL]; omega,
              by
                simp only
                  [List.length_drop, hLenD, List.length_tail, hcsDL, Nat.sub_mul, Nat.one_mul, Dx],
              ⟨hDenD0, trivial⟩, ?_⟩
            have hAlEq : 1 + csD.tail.length = allocD := by simp [List.length_tail, hcsDL]; omega
            rw [← hCsDEq, ← hCurDEq]
            simp only [Dx, List.length_cons, List.length_nil, Nat.zero_add, hAlEq]
            exact hTD
          have ht2 := sep_iff.mpr ⟨mTD, mOTD, huTD, hdTD, hMpD, hOTD⟩
          dsimp only [CaFullReduceAt]; framecalc using ht2
        obtain ⟨arF, harF, hExtF, hmF⟩ :=
          caCtxFullAt_retire_any (m := mL2) (P := MemDom DT0) har2 (by framecalc using hPack)
        exact hCont arF mL2 harF (ArenaState.Extends.trans hE02 hExtF) (by framecalc using hmF)
    · subst h02; fbranch _hok2 hbad2
      · wp_unfold
        have hmF2Ctx := hReA ar2 _ mF2 (by framecalc using hmF2)
        have s1 :=
          sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
          (by framecalc using hmF2Ctx :
            (CaUnaryPre L stI csI resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) mF2)
        exact hFail stI ar2 csI _ mF2 (CaStep.trans hStepI (CaStep.of_arena hStepI.1 har2 hE02))
          (by framecalc using s1)
      · exact absurd rfl hbad2
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold
      have hmF1Ctx := hReA ar1 _ mF1 (by framecalc using hmF1)
      have s1 :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
        (by framecalc using hmF1Ctx :
          (CaUnaryPre L stI csI resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _) mF1)
      exact hFail stI ar1 csI _ mF1 (CaStep.trans hStepI (CaStep.of_arena hStepI.1 har1 hE1))
        (by framecalc using s1)
    · exact absurd rfl hbad1

/-! ## 3. Main Theorem: `ca_exp_wp` (Fn 46) -/

private theorem caExp_term_step_wp (Γ : Env) (hT : CaTransLaws)
    (hReduce : Γ.Has "ca_reduce_in_field" caReduceInFieldFullSpec)
    (hExpSingle : Γ.Has "ca_exp_single" caExpSingleFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr acc term efac : BitVec 64}
    {st stI : PoolState} {ar arB : ArenaState} {cs csI : CaCtxState}
    {fi nv i : Nat} {Nx : FmpzMpoly} {d0 : Int} {es : List Nat} {ideal : List FmpzMpoly}
    {isVieta : Bool} {sc : Int} {vp : FmpzPoly} {accE : CaElemRef}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Ji : Cont [i64, i64]} {mB : Mem 64}
    (hcsWf : cs.Wf L) (hcsIWf : csI.Wf L) (hStepI : CaStep st stI ar arB cs csI)
    (hGetF : cs.fields[fi]? = some (.mpoly es ideal isVieta sc vp))
    (hFWf : (CaFieldEntry.mpoly es ideal isVieta sc vp).Wf cs.exts)
    (hnvN : Nx.nvars = es.length) (hnvEq : nv = es.length)
    (hCanQ : mpolyQIsCanonical ⟨Nx, ⟨nv, [⟨d0, List.replicate nv 0⟩]⟩⟩)
    (hU32N : mpolyExpsU32 Nx.terms) (hU32D : mpolyExpsU32 [⟨d0, List.replicate nv 0⟩])
    (hd0Nz : d0 ≠ 0) (hd0CNe : (CReal.ofRat (d0 : Rat), (0 : CReal)) ≠ (0, 0))
    (hiLt' : i < Nx.terms.length) (hLenNLt56 : Nx.terms.length < 2 ^ 56)
    (hwfAcc : CaElemWf csI accE)
    (hscAcc : caFieldScale cs (caElemFieldIdx (.mpolyQ fi Nx ⟨nv, [⟨d0, List.replicate nv 0⟩]⟩)) =
      1 → caFieldScale csI (caElemFieldIdx accE) = 1)
    (hDenAcc : cs.LogNonzero →
      caDen csI.toRef accE = some (caComplexExp
        (caComplexDiv
          (evalMpolyC ⟨nv, Nx.terms.take i⟩
            ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env)
          (CReal.ofRat (d0 : Rat), 0))))
    (hmB : (CaCtxFullAt L ctx stI arB csI ⋆ CaFullAt stI acc accE ⋆
      CaFullReduceAt stI term
        (.mpolyQ fi ⟨nv, [Nx.terms[i]'hiLt']⟩ ⟨nv, [⟨d0, List.replicate nv 0⟩]⟩) ⋆
      CaFullSlot efac ⋆
      CaUnaryPre L stI csI resPtr xPtr
        (.mpolyQ fi Nx ⟨nv, [⟨d0, List.replicate nv 0⟩]⟩) R) mB)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hNext : ∀ (stM : PoolState) (arM : ArenaState) (csM : CaCtxState) (accM : CaElemRef)
      (mM : Mem 64), CaStep st stM ar arM cs csM → CaElemWf csM accM →
      (caFieldScale cs (caElemFieldIdx (.mpolyQ fi Nx ⟨nv, [⟨d0, List.replicate nv 0⟩]⟩)) = 1 →
        caFieldScale csM (caElemFieldIdx accM) = 1) →
      (cs.LogNonzero →
        caDen csM.toRef accM = some (caComplexExp
          (caComplexDiv
            (evalMpolyC ⟨nv, Nx.terms.take (i + 1)⟩
              ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env)
            (CReal.ofRat (d0 : Rat), 0)))) →
      (CaCtxFullAt L ctx stM arM csM ⋆ CaFullAt stM acc accM ⋆ CaFullSlot term ⋆ CaFullSlot efac ⋆
        CaUnaryPre L stM csM resPtr xPtr
          (.mpolyQ fi Nx ⟨nv, [⟨d0, List.replicate nv 0⟩]⟩) R) mM →
      Ji (BitVec.ofNat 64 nv, BitVec.ofNat 64 (i + 1), ()) mM) :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "ca_reduce_in_field"
        (Arg.var ctx, Arg.var term, ()) fun rR =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rR.1, Arg.imm 0, ()) } fun bR =>
       .jnz (Arg.var bR.1) (.ret (Arg.imm 0, ()))
         (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_exp_single"
           (Arg.var ctx, Arg.var efac, Arg.var term, ()) fun rE =>
          .let_
            { code := .cmp .eq i64 .bool rfl, args := (Arg.var rE.1, Arg.imm 0, ()) } fun bE =>
          .jnz (Arg.var bE.1) (.ret (Arg.imm 0, ()))
            (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
              (Arg.var ctx, Arg.var acc, Arg.var acc, Arg.var efac, ()) fun rM =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var rM.1, Arg.imm 0, ()) } fun bM =>
             .jnz (Arg.var bM.1) (.ret (Arg.imm 0, ()))
               (.let_
                 { code := .add i64, args := (Arg.var (BitVec.ofNat 64 i), Arg.imm 1, ()) }
                   fun iN =>
                .jump Ji (Arg.var (BitVec.ofNat 64 nv), Arg.var iN.1, ()))))) mB := by
  subst hnvEq
  let env := ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env
  have hDenD0Eq : evalMpolyC ⟨es.length, [⟨d0, List.replicate es.length 0⟩]⟩ env =
      (CReal.ofRat (d0 : Rat), 0) := by
    simp only [evalMpolyC, List.foldl_cons, List.foldl_nil, evalMonomialCAux_zeros]
    apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
  have hfiLt : fi < cs.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
  have hCanN : mpolyIsCanonical Nx := hCanQ.2.1
  let ti := Nx.terms[i]'hiLt'
  let DxC : FmpzMpoly := ⟨es.length, [⟨d0, List.replicate es.length 0⟩]⟩
  let termE0 : CaElemRef := .mpolyQ fi ⟨es.length, [ti]⟩ DxC
  have hGetFI : csI.fields[fi]? = some (.mpoly es ideal isVieta sc vp) := by
    rw [hStepI.2.2.2.2.1.2.2.2.2.1 fi hfiLt, hGetF]
  have htiCan := hCanN.1 ti (List.getElem_mem hiLt')
  have htiLen : ti.exp.length = es.length := by rw [← hnvN]; exact htiCan.2
  have hRedWf : CaElemReduceWf csI termE0 :=
    ⟨es, ideal, isVieta, sc, vp, hGetFI, rfl, rfl,
     mpolyIsCanonical_single htiCan.1 htiLen,
     mpolyIsCanonical_single hd0Nz (List.length_replicate ..), by simp [DxC],
     fun t ht => by simp at ht; subst ht; exact hU32N ti (List.getElem_mem hiLt'),
     fun t ht e he => by simp [DxC] at ht; subst ht; simp at he; rcases he with ⟨_, rfl⟩; decide⟩
  have hEnvEq : ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef csI.exts).env = env :=
    congrArg CaFieldRef.env (caFieldEntry_toRef_mono hStepI.2.2.2.2.1 hFWf)
  have hDenTerm0 : caDen csI.toRef termE0 =
      some (caComplexDiv (evalMpolyC ⟨es.length, [ti]⟩ env) (CReal.ofRat (d0 : Rat), 0)) := by
    simp only [caDen, termE0, DxC, CaCtxState.toRef, List.getElem?_map, hGetFI, Option.map_some]
    rw [hEnvEq, hDenD0Eq]; simp only [hd0CNe, ↓reduceIte]
  have hscFiI : caFieldScale cs (caElemFieldIdx (.mpolyQ fi Nx DxC)) = 1 →
      caFieldScale csI fi = 1 := fun hscX => by
    change caFieldScale csI (caElemFieldIdx (.mpolyQ fi Nx DxC)) = 1
    rw [caFieldScale_elem_mono (x := .mpolyQ fi Nx DxC) hcsWf hStepI.2.2.2.2.1
      ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, rfl, hCanQ, hU32N, hU32D⟩]
    exact hscX
  refine wp_call_spec hReduce ?_; dsimp only [vals, Arg.val]
  refine ⟨L, stI, arB, csI, termE0, _, hStepI.1, hStepI.2.2.1, hRedWf, by framecalc using hmB,
    fun rcR stR arR termE mR hrcR hPR => ?_⟩
  have hStepR := CaStep.trans hStepI (CaStep.of_poly hPR)
  dsimp only; refine ⟨fun h1R hwfT hscT hDenT _ hmR => ?_, fun h0R hmR => ?_⟩
  · subst h1R; fbranch hbadR _hokR; · exact absurd hbadR (by decide)
    have hscT1 : caFieldScale cs (caElemFieldIdx (.mpolyQ fi Nx DxC)) = 1 →
        caFieldScale csI (caElemFieldIdx termE) = 1 := fun h => hscT (hscFiI h)
    have hDenT' : caDen csI.toRef termE =
        some (caComplexDiv (evalMpolyC ⟨es.length, [ti]⟩ env) (CReal.ofRat (d0 : Rat), 0)) :=
      hDenT _ hDenTerm0
    have hExpPre : (CaCtxFullAt L ctx stR arR csI ⋆
        CaUnaryPre L stR csI efac term termE
          (CaFullAt stR term termE ⋆ CaFullAt stI acc accE ⋆
           CaUnaryPre L stI csI resPtr xPtr (.mpolyQ fi Nx DxC) R)) mR :=
      caFullSlot_readable_to_unaryPre_ctx (by framecalc using hmR)
        (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt stI acc accE ⋆
          CaUnaryPre L stI csI resPtr xPtr (.mpolyQ fi Nx DxC) R) (by framecalc using hR)))
    refine wp_call_spec hExpSingle ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stR, arR, csI, termE, _, hStepR.1, hStepR.2.2.1, hwfT,
      Or.inl ⟨_, hDenT'⟩, hExpPre, fun rcE stE arE csE efacE mE hrcE hStepE => ?_⟩
    have hStepE0 := CaStep.trans hStepR hStepE
    dsimp only; refine ⟨fun h1E hwfE hscE hDenE _ hmE => ?_, fun h0E hmE => ?_⟩
    · subst h1E; fbranch hbadE _hokE; · exact absurd hbadE (by decide)
      have hscE1 : caFieldScale cs (caElemFieldIdx (.mpolyQ fi Nx DxC)) = 1 →
          caFieldScale csE (caElemFieldIdx efacE) = 1 := fun h => hscE (hscT1 h)
      have hPoolIE := PoolState.Extends.trans hPR.2.1 hStepE.2.1
      have hmEAcc := sep_mono (P' := CaFullAt stE acc accE) (fun _ h => CaFullAt.mono hPoolIE h)
        (by framecalc using hmE : (CaFullAt stI acc accE ⋆ _) mE)
      have hmEU := sep_mono (P' := CaUnaryPre L stE csE resPtr xPtr (.mpolyQ fi Nx DxC) R)
        (fun _ h => caTrans_unaryPre_mono hPoolIE hStepE.2.2.2.2.1 h)
        (by framecalc using hmEAcc :
          (CaUnaryPre L stI csI resPtr xPtr (.mpolyQ fi Nx DxC) R ⋆ _) mE)
      have hMulPre : (CaCtxFullAt L ctx stE arE csE ⋆
          CaBinPre L stE csE acc acc efac accE efacE
            (CaFullAt stE efac efacE ⋆ CaFullAt stR term termE ⋆
             CaUnaryPre L stE csE resPtr xPtr (.mpolyQ fi Nx DxC) R)) mE := by
        obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hmEU :
          (CaCtxFullAt L ctx stE arE csE ⋆ (CaFullAt stE acc accE ⋆
            (CaFullAt stE efac efacE ⋆ CaFullAt stR term termE ⋆
             CaUnaryPre L stE csE resPtr xPtr (.mpolyQ fi Nx DxC) R))) mE)
        exact sep_iff.mpr ⟨mC, mO, hu, hd, hC,
          caFullAt_caReads_to_binPre_self (L := L) (st := stE) (cs := csE) hO
            (fun _ hR => caFullAt_to_caReads (R := CaFullAt stR term termE ⋆
              CaUnaryPre L stE csE resPtr xPtr (.mpolyQ fi Nx DxC) R) (by framecalc using hR))⟩
      have hwfAccE := caElemWf_mono_ctx hStepE.2.2.2.2.1 hwfAcc
      have hscAccE : caFieldScale cs (caElemFieldIdx (.mpolyQ fi Nx DxC)) = 1 →
          caFieldScale csE (caElemFieldIdx accE) = 1 := fun h => by
        rw [caFieldScale_elem_mono hcsIWf hStepE.2.2.2.2.1 hwfAcc]; exact hscAcc h
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stE, arE, csE, accE, efacE, _, hStepE0.1, hStepE0.2.2.1, hwfAccE, hwfE,
        hMulPre, fun rcM stM arM csM accM mM hrcM hStepM => ?_⟩
      have hStepM0 := CaStep.trans hStepE0 hStepM
      dsimp only; refine ⟨fun h1M hwfM hscM hDenM _ _ hmM => ?_, fun h0M hmM => ?_⟩
      · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
        wp_unfold
        have s1 := sep_mono (P' := CaFullSlot term) (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using hmM : (CaFullAt stR term termE ⋆ _) mM)
        have s2 := sep_mono (P' := CaFullSlot efac) (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using s1 : (CaFullAt stE efac efacE ⋆ _) mM)
        have s3 := sep_mono (P' := CaUnaryPre L stM csM resPtr xPtr (.mpolyQ fi Nx DxC) R)
          (fun _ h => caTrans_unaryPre_mono hStepM.2.1 hStepM.2.2.2.2.1 h)
          (by framecalc using s2 :
            (CaUnaryPre L stE csE resPtr xPtr (.mpolyQ fi Nx DxC) R ⋆ _) mM)
        rw [bv64_ofNat_add_one (by omega)]
        refine hNext stM arM csM accM mM hStepM0 hwfM (fun h => hscM (hscAccE h) (hscE1 h))
          (fun hLN => ?_) (by framecalc using s3)
        have hAccEq := hDenAcc hLN
        have hEfacEq := hDenE _ hDenT' (hStepR.2.2.2.2.2.2 hLN)
        have hM := hDenM _ _
          (caDen_mono_ctx hcsIWf hStepE.2.2.2.2.1 hAccEq) hEfacEq
        rw [hM, ← hT.caComplexExp_add, ← caComplexDiv_add_left_em hd0CNe,
          ← evalMpolyC_take_succ_em es.length Nx.terms env hiLt']
      · subst h0M; fbranch _hokM hbadM
        · wp_unfold
          have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
            (fun _ h => caTrans_unaryPre_to_caFullSlot h)
            (by framecalc using hmM :
              (CaUnaryPre L stE csE resPtr xPtr (.mpolyQ fi Nx DxC) R ⋆ _) mM)
          exact hFail stM arM csM _ mM hStepM0 (by framecalc using s1)
        · exact absurd rfl hbadM
    · subst h0E; fbranch _hokE hbadE
      · wp_unfold
        have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
          (fun _ h => caTrans_unaryPre_to_caFullSlot h)
          (by framecalc using hmE : (CaUnaryPre L stI csI resPtr xPtr (.mpolyQ fi Nx DxC) R ⋆ _) mE)
        exact hFail stE arE csE _ mE hStepE0 (by framecalc using s1)
      · exact absurd rfl hbadE
  · subst h0R; fbranch _hokR hbadR
    · wp_unfold
      have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
        (fun _ h => caTrans_unaryPre_to_caFullSlot h)
        (by framecalc using hmR : (CaUnaryPre L stI csI resPtr xPtr (.mpolyQ fi Nx DxC) R ⋆ _) mR)
      exact hFail stR arR csI _ mR hStepR (by framecalc using s1)
    · exact absurd rfl hbadR

private theorem caExp_ld_special {st : PoolState} {cs : CaCtxState} {xPtr : BitVec 64}
    {x : CaElemRef} {m : Mem 64} (hwfX : CaElemWf cs x) (hRd : CaReads st m xPtr x) :
    ∃ sp : BitVec 64, loadVal m i64 (xPtr + 8#64) = some sp ∧
      (sp = 0#64 ↔ ∀ tag, x ≠ .special tag) := by
  cases x with
  | rat _ => exact ⟨0#64, hRd.2.1, ⟨fun _ _ h => (by cases h), fun _ => rfl⟩⟩
  | nf _ _ => exact ⟨0#64, hRd.2.1, ⟨fun _ _ h => (by cases h), fun _ => rfl⟩⟩
  | mpolyQ _ _ _ => exact ⟨0#64, hRd.2.1, ⟨fun _ _ h => (by cases h), fun _ => rfl⟩⟩
  | special tag =>
    have hNz : BitVec.ofNat 64 tag ≠ 0#64 := fun h => by
      have h1 := congrArg BitVec.toNat h
      have hPos : 0 < tag := hwfX.1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwfX.2, show (0#64 : BitVec 64).toNat = 0 from rfl]
        at h1
      omega
    exact ⟨BitVec.ofNat 64 tag, hRd.2.1, ⟨fun h => absurd h hNz, fun h => absurd rfl (h tag)⟩⟩

private theorem caExp_alloc3_slots {acc term efac : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region acc 144 ⋆ region term 144 ⋆ region efac 144 ⋆ F) m) :
    (CaFullSlot acc ⋆ CaFullSlot term ⋆ CaFullSlot efac ⋆ F) m := by
  have s1 := sep_mono (P' := CaFullSlot acc) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using hm : (region acc 144 ⋆ _) m)
  have s2 := sep_mono (P' := CaFullSlot term) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using s1 : (region term 144 ⋆ _) m)
  have s3 := sep_mono (P' := CaFullSlot efac) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using s2 : (region efac 144 ⋆ _) m)
  framecalc using s3

private theorem caExp_field_ne_zero {L : CaCtxLayout} {cs : CaCtxState} {fi : Nat}
    (hcsWf : cs.Wf L) (hfiLt : fi < cs.fields.length)
    (hNeQQ : cs.fields[fi]? ≠ some .qq) (h0 : BitVec.ofNat 64 fi = 0) : False := by
  have h1 : fi < L.fieldCap := Nat.lt_of_lt_of_le hfiLt hcsWf.2.2.1
  have : L.fieldCap < 2 ^ 24 := hcsWf.1.2.2.2.2.2.2.1
  have h2 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    show (0 : BitVec 64).toNat = 0 from rfl] at h2
  subst h2; exact hNeQQ hcsWf.2.2.2.2.1

private theorem caExp_ret_special_wp (Γ : Env) (hInit : Γ.Has "ca_init" caInitFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {x : CaElemRef}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf) (hcsWf : cs.Wf L) (hIsSp : ∃ tag, x = .special tag)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (xr : CaElemRef) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr →
        (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs' (caElemFieldIdx xr) = 1) →
        (∀ z : CComplex, caDen cs.toRef x = some z → cs.LogNonzero →
          caDen cs'.toRef xr = some (caComplexExp z)) →
        ((∃ tag, x = .special tag) → ∃ tag, xr = .special tag) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m' →
        Q (0#64, ()) m')) :
    wp Γ Q X
      (.call (as := [i64]) (bs := []) "ca_init" (Arg.var resPtr, ()) fun _ =>
       .let_ { code := .add i64, args := (Arg.var resPtr, Arg.imm 8, ()) } fun pSp =>
       .store (t := i64) (Arg.imm 1) (Arg.var pSp.1) (.ret (Arg.imm 1, ()))) m := by
  have hmSl :=
    sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
    (by framecalc using hm : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m)
  obtain ⟨mS0, mOS0, huS0, hdS0, ⟨DR0, hS0⟩, hOS0⟩ := sep_iff.mp
    (by framecalc using hmSl : (CaFullSlot resPtr ⋆ _) m)
  have hmHdr := sep_iff.mpr ⟨mS0, mOS0, huS0, hdS0, hS0, hOS0⟩
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hst, by framecalc using hmHdr, fun m1 hm1 => ?_⟩
  dsimp only; wp_unfold
  have hm1Rat := sep_mono (P' := CaFullAt st resPtr (.rat 0)) (fun _ h => caInitAt_to_rat0 h)
    (by framecalc using hm1 : (CaInitAt st resPtr ⋆ _) m1)
  dsimp only [CaFullAt] at hm1Rat
  obtain ⟨hst1, hm2⟩ :=
    store_cell64 (m := m1) 1#64 (by framecalc using hm1Rat : (cell64 (resPtr + 8#64) 0#64 ⋆ _) m1)
  refine ⟨hst1, ?_⟩
  generalize storeMem m1 i64 (resPtr + 8#64) 1#64 = ms1 at hm2 ⊢
  have hAtSp :
    (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st resPtr (.special 1) ⋆ MemDom DR0 ⋆ R) ms1 := by
    obtain ⟨mR, mOR, huR, hdR, hR, hOR⟩ := sep_iff.mp (by framecalc using hm2 :
      ((cell64 resPtr 0#64 ⋆ cell64 (resPtr + 8#64) 1#64 ⋆ BigRat.AtRat st (resPtr + 16#64) 0 ⋆
        region (resPtr + 32#64) 112) ⋆ (CaCtxFullAt L ctx st ar cs ⋆ MemDom DR0 ⋆ R)) ms1)
    have hSp1 : CaFullAt st resPtr (.special 1) mR := caInitAt_to_special hR
    have ht :
      (CaFullAt st resPtr (.special 1) ⋆ (CaCtxFullAt L ctx st ar cs ⋆ MemDom DR0 ⋆ R)) ms1 :=
      sep_iff.mpr ⟨mR, mOR, huR, hdR, hSp1, hOR⟩
    framecalc using ht
  obtain ⟨arF, harF, hExtF, hmF⟩ :=
    caCtxFullAt_retire_any (m := ms1) (P := MemDom DR0) har (by framecalc using hAtSp)
  exact (hQ 1#64 st arF cs (.special 1) ms1 (Or.inr rfl) (CaStep.of_arena hst harF hExtF)).1 rfl
    ⟨by decide, by decide⟩ (fun _ => caFieldScale_zero hcsWf)
    (fun _ hz _ => by obtain ⟨tag, rfl⟩ := hIsSp; simp [caDen] at hz)
    (fun _ => ⟨1, rfl⟩) (by framecalc using hmF)

set_option maxHeartbeats 600000 in
theorem ca_exp_wp (Γ : Env) (hT : CaTransLaws)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hOne : Γ.Has "ca_one" caOneFullSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hReduce : Γ.Has "ca_reduce_in_field" caReduceInFieldFullSpec)
    (hExpSingle : Γ.Has "ca_exp_single" caExpSingleFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec) :
    ∀ xs m Q X, caExpFullSpec xs m Q X → Func.wp Γ ca_exp.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, x, R, hst, har, hwfX, hDefOrSp, hm, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (by framecalc using hmF)
  dsimp only [Func.wp, ca_exp, ca_exp_body]
  wp_unfold
  have hRdX0 : CaReads st m xPtr x :=
    caUnaryPre_to_caReads_full (P := emp) (by framecalc using hm)
  -- Branch 1: `if (x->special != CA_SPECIAL_NONE)`
  obtain ⟨spX, hldSp, hSpIff⟩ := caExp_ld_special hwfX hRdX0
  refine ⟨spX, hldSp, ?_⟩
  fbranch hSpNz hSp0
  · have hIsSp : ∃ tag, x = .special tag := by
      cases x with
      | special tag => exact ⟨tag, rfl⟩
      | rat _ | nf _ _ | mpolyQ _ _ _ =>
        exact absurd (hSpIff.mpr (fun _ h => by cases h)) hSpNz
    exact caExp_ret_special_wp Γ hInit hst har hcsWf hIsSp hm hQ
  have hNotSp : ∀ tag, x ≠ .special tag := hSpIff.mp hSp0
  have hExZx : ∃ zx, caDen cs.toRef x = some zx :=
    hDefOrSp.elim id (fun ⟨tag, hEq⟩ => absurd hEq (hNotSp tag))
  obtain ⟨zx, hDenX⟩ := hExZx
  have hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs' (caElemFieldIdx xr) = 1) →
      (cs.LogNonzero → caDen cs'.toRef xr = some (caComplexExp zx)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m' :=
    fun st' ar' cs' xr P m' hSt' hwfR hscR hDenR hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      exact (hQ 1#64 st' arF cs' xr m' (Or.inr rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).1 rfl hwfR hscR
        (fun z hz hLN => by rw [Option.some.inj (hz.symm.trans hDenX)]; exact hDenR hLN)
        (fun ⟨tag, hx⟩ => absurd hx (hNotSp tag)) (by framecalc using hmF)
  -- Join `J0`: after `if (x->field_idx == 0 && x->q.num == BI_ZERO)`
  refine wp_join0 (fun m0 => m = m0) (fun _ m0 hm0 => ?_) (fun J0 hJ0 => ?_)
  rotate_left
  · wp_unfold
    cases x with
    | special tag => exact absurd rfl (hNotSp tag)
    | nf fi _ =>
      refine ⟨BitVec.ofNat 64 fi, hRdX0.1, ?_⟩
      fbranch hfi0 _hfiNz
      · exact False.elim (caExp_field_ne_zero hcsWf hwfX.1
          (by obtain ⟨_, _, hG⟩ := hwfX.2.1; rw [hG]; intro h; cases h) hfi0)
      · exact hJ0 m rfl
    | mpolyQ fi _ _ =>
      refine ⟨BitVec.ofNat 64 fi, hRdX0.1, ?_⟩
      fbranch hfi0 _hfiNz
      · obtain ⟨_, _, _, _, _, hG, _⟩ := hwfX
        exact False.elim (caExp_field_ne_zero hcsWf (List.getElem?_eq_some_iff.mp hG).1
          (by rw [hG]; intro h; cases h) hfi0)
      · exact hJ0 m rfl
    | rat q =>
      refine ⟨0#64, hRdX0.1, ?_⟩
      fbranch _h0 hbad; rotate_left; · exact absurd rfl hbad
      obtain ⟨mQ, hSubQ, hn, _, hQCells, hDenN, _⟩ := hRdX0.2.2
      refine ⟨hn, loadVal_of_memSub hSubQ (loadVal_cell64 (by framecalc using hQCells)), ?_⟩
      fbranch hZero _hNz
      · have hq0 : q = 0 := by
          have hn0 : q.num = 0 := (bigInt_denotes_zero_iff_em hDenN).mp hZero
          exact Rat.ext hn0 (by have h1 := q.reduced; rw [hn0] at h1; simpa using h1)
        have hmSl :=
          sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
          (by framecalc using hm : (CaUnaryPre L st cs resPtr xPtr (.rat q) R ⋆ _) m)
        refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st, ar, cs, _, hst, har, by framecalc using hmSl, fun ar1 m1 har1 hE1 hm1 => ?_⟩
        dsimp only; wp_unfold
        refine hSucc st ar1 cs (.rat 1) emp m1 (CaStep.of_arena hst har1 hE1) trivial
          (fun _ => caFieldScale_zero hcsWf) (fun _ => ?_) (by framecalc using hm1)
        have hzx0 : zx = (0, 0) := by
          simp only [caDen, hq0, CReal.ofRat_zero] at hDenX; exact (Option.some.inj hDenX).symm
        rw [hzx0, hT.caComplexExp_zero]; simp [caDen, CReal.ofRat_one]
      · exact hJ0 m rfl
  -- Inside `J0`: load `f = &ctx->fields[x->field_idx]`, join `Jfb` -> `ca_exp_single`
  cases hm0; simp only [Blocks.get]; wp_unfold
  have hldFi : loadVal m i64 xPtr = some (BitVec.ofNat 64 (caElemFieldIdx x)) := by
    cases x with
    | rat _ => exact hRdX0.1
    | nf _ _ => exact hRdX0.1
    | mpolyQ _ _ _ => exact hRdX0.1
    | special tag => exact absurd rfl (hNotSp tag)
  refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hm),
    BitVec.ofNat 64 (caElemFieldIdx x), hldFi, ?_⟩
  rw [bv64_mul_96_sm]
  refine wp_join0 (fun mF => m = mF) (fun _ mF hmF => by
    cases hmF; simp only [Blocks.get]
    refine wp_call_spec hExpSingle ?_; dsimp only [vals, Arg.val]
    exact ⟨L, st, ar, cs, x, R, hst, har, hwfX, Or.inl ⟨zx, hDenX⟩, hm, hQ⟩)
    (fun Jfb hJfb => ?_)
  wp_unfold
  -- Split `x`: only `.mpolyQ` has `f->kind == 2`!
  cases x with
  | special tag => exact absurd rfl (hNotSp tag)
  | rat q =>
    obtain ⟨_, hUnp⟩ :=
      caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    have h0Lt : 0 < cs.fields.length := (List.getElem?_eq_some_iff.mp hcsWf.2.2.2.2.1).1
    obtain ⟨_, hF0⟩ := caFieldArrayAt_split_sm h0Lt
      (by framecalc using hUnp : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
    have hEq0 : cs.fields[0]'h0Lt = .qq :=
      Option.some.inj ((List.getElem?_eq_getElem h0Lt).symm.trans hcsWf.2.2.2.2.1)
    rw [hEq0] at hF0; dsimp only [CaFieldFullAt] at hF0
    have hldK : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * 0)) = some 0#64 :=
      loadVal_cell64 (by framecalc using hF0)
    exact ⟨0#64, hldK, fun h => absurd h (by decide), fun _ => hJfb m rfl⟩
  | nf fi poly =>
    obtain ⟨hfiLt, ⟨extIdx, nfMod, hGetF⟩, _⟩ := hwfX
    obtain ⟨_, hUnp⟩ :=
      caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    obtain ⟨_, hF⟩ := caFieldArrayAt_split_sm hfiLt
      (by framecalc using hUnp : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
    have hFEq : cs.fields[fi]'hfiLt = .nf extIdx nfMod :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
    rw [hFEq] at hF; unfold CaFieldFullAt at hF
    obtain ⟨mF, _, huF, hdF, ⟨_, hFCells⟩, _⟩ := sep_iff.mp hF
    have hldK : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) = some 1#64 :=
      loadVal_of_memSub (by rw [← huF]; exact memSub_union_left hdF)
        (loadVal_cell64 (by framecalc using hFCells))
    exact ⟨1#64, hldK, fun h => absurd h (by decide), fun _ => hJfb m rfl⟩
  | mpolyQ fi Nx Dx =>
    obtain ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩ := hwfX
    have hfiLt : fi < cs.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
    have hFWf := hcsWf.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hGetF)
    let nv := es.length
    have hnvLt : nv < 2 ^ 24 := hFWf.2.2.1
    obtain ⟨_, hUnp⟩ :=
      caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    obtain ⟨_, hF⟩ := caFieldArrayAt_split_sm hfiLt
      (by framecalc using hUnp : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
    have hFEq : cs.fields[fi]'hfiLt = .mpoly es ideal isVieta sc vp :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
    rw [hFEq] at hF; unfold CaFieldFullAt at hF
    obtain ⟨mF, _, huF, hdF, ⟨_, _, _, _, _, _, _, hFCells⟩, _⟩ := sep_iff.mp hF
    have hldK : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) = some 2#64 :=
      loadVal_of_memSub (by rw [← huF]; exact memSub_union_left hdF)
        (loadVal_cell64 (by framecalc using hFCells))
    refine ⟨2#64, hldK, fun _ => ?_, fun h => absurd rfl h⟩
    -- Check `x->mq.num.length > 1` and `x->mq.den.length == 1`
    obtain ⟨mXN, hSubXN, _, _, hsN, cTailN, _, _, _, hhsNLen, hAlNLt, _, _, hCellsN⟩ :=
      hRdX0.2.2.2.2.1
    obtain
      ⟨mXD, hSubXD, _, eXD, hsD, cTailD, eTailD, hCanD, hU32D', hhsDLen, hAlDLt, _, _, hCellsD⟩ :=
        hRdX0.2.2.2.2.2
    dsimp only at hhsNLen hAlNLt hCanD hU32D' hhsDLen hAlDLt
    have hldLenN : loadVal m i64 (xPtr + 80#64) = some (BitVec.ofNat 64 Nx.terms.length) := by
      have hv := loadVal_of_memSub hSubXN (loadVal_cell64 (by framecalc using hCellsN :
        (cell64 (xPtr + 64#64 + 16#64) (BitVec.ofNat 64 Nx.terms.length) ⋆ _) mXN))
      rwa [BitVec.add_assoc, show (64#64 : BitVec 64) + 16#64 = 80#64 by decide] at hv
    have hldLenD : loadVal m i64 (xPtr + 120#64) = some (BitVec.ofNat 64 Dx.terms.length) := by
      have hv := loadVal_of_memSub hSubXD (loadVal_cell64 (by framecalc using hCellsD :
        (cell64 (xPtr + 64#64 + 40#64 + 16#64) (BitVec.ofNat 64 Dx.terms.length) ⋆ _) mXD))
      rwa [BitVec.add_assoc, BitVec.add_assoc,
        show (64#64 : BitVec 64) + (40#64 + 16#64) = 120#64 by decide] at hv
    have hldNv : loadVal m i64 (xPtr + 96#64) = some (BitVec.ofNat 64 nv) := by
      have hv := loadVal_of_memSub hSubXN (loadVal_cell64 (by framecalc using hCellsN :
        (cell64 (xPtr + 64#64 + 32#64) (BitVec.ofNat 64 Nx.nvars) ⋆ _) mXN))
      rw [hnvN] at hv
      rwa [BitVec.add_assoc, show (64#64 : BitVec 64) + 32#64 = 96#64 by decide] at hv
    refine ⟨BitVec.ofNat 64 Nx.terms.length, hldLenN, ?_⟩
    fbranch hLenNGt1 _hLenNLe1; rotate_left; · exact hJfb m rfl
    refine ⟨BitVec.ofNat 64 Dx.terms.length, hldLenD, ?_⟩
    fbranch hLenDEq1 _hLenDNe1; rotate_left; · exact hJfb m rfl
    have hDxLen1 : Dx.terms.length = 1 := by
      have h1 := congrArg BitVec.toNat hLenDEq1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (1 : BitVec 64).toNat = 1 from rfl]
        at h1
      exact h1
    have ⟨dTerm, hDxEq⟩ : ∃ dT : MpolyTerm, Dx.terms = [dT] := by
      cases hdt : Dx.terms with
      | nil => simp [hdt] at hDxLen1
      | cons t tl =>
        cases tl with
        | nil => exact ⟨t, rfl⟩
        | cons _ _ => simp [hdt] at hDxLen1
    have hdTermCan := hCanD.1 dTerm (by rw [hDxEq]; exact List.mem_cons_self ..)
    have hd0Nz : dTerm.coeff ≠ 0 := hdTermCan.1
    have hdExpLen : dTerm.exp.length = nv := by
      change dTerm.exp.length = es.length; rw [← hnvD]; exact hdTermCan.2
    refine ⟨BitVec.ofNat 64 nv, hldNv, ?_⟩
    -- Join `JdenCheck` (`[i64, i64]` `(den_const, v)`)
    refine wp_join_state (α := BitVec 64 × BitVec 64) (fun dv => (dv.1, dv.2, ()))
      (fun ⟨dc, _⟩ mDC => m = mDC ∧ (dc ≠ 0#64 → dTerm.exp = List.replicate nv 0))
      (fun _ ⟨dc, _⟩ mDC ⟨hmDC, hDcImp⟩ => ?_)
      (fun Jdc hJdc => ?_)
    rotate_left
    · -- Loop `while (v < nv)` checking `x->mq.den.exps[v] == 0u`
      let InvD : Nat → Prop := fun v =>
        v ≤ nv ∧ ∀ j : Nat, j < v → (hj : j < dTerm.exp.length) → dTerm.exp[j]'hj = 0
      let MemD : Nat → Mem 64 → Prop := fun _ m' => m' = m
      refine wp_while_record (α := Nat) (proj := fun v => (BitVec.ofNat 64 v, ()))
        (μ := fun v => nv - v) InvD MemD emp
        (fun Jv hJv => by
          wp_unfold; have h0 : MemD 0 m := rfl
          exact hJv 0 m ⟨Nat.zero_le _, fun _ hj _ => by omega⟩ (by framecalc using h0))
        (fun Jv v mlV ⟨hvLe, hall0⟩ hmlV ihV => ?_)
      simp only [Blocks.get]; wp_unfold
      have hmlEq : m = mlV := (by framecalc using hmlV : MemD v mlV).symm
      cases hmlEq
      have hvNat : (BitVec.ofNat 64 v).toNat = v := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      fbranch hvLt hvGe
      · have hvLt' : v < nv := by rw [hvNat, hnvNat] at hvLt; exact hvLt
        have hldEXD : loadVal m i64 (xPtr + 112#64) = some eXD := by
          have hv := loadVal_of_memSub hSubXD (loadVal_cell64 (by framecalc using hCellsD :
            (cell64 (xPtr + 64#64 + 40#64 + 8#64) eXD ⋆ _) mXD))
          rwa [BitVec.add_assoc, BitVec.add_assoc,
            show (64#64 : BitVec 64) + (40#64 + 8#64) = 112#64 by decide] at hv
        have hlenDAll : ∀ t ∈ Dx.terms, t.exp.length = nv := fun t ht => by
          change t.exp.length = es.length; rw [← hnvD]; exact (hCanD.1 t ht).2
        have ⟨hIdxLt, hEncEq⟩ := mpolyEncodeExps_getElem hlenDAll (i := 0) (v := v)
          (by omega) hvLt'
        have hldEv : loadVal m i32 (eXD + BitVec.ofNat 64 v * 4) =
            some (BitVec.ofNat 32 (dTerm.exp[v]'(by omega))) := by
          have hv := loadVal_of_memSub hSubXD (loadVal_array (t := i32) (i := v) (by decide)
            (by simp; omega) (by framecalc using hCellsD :
              (array (t := i32) eXD (mpolyEncodeExps Dx.terms ++ eTailD) ⋆ _) mXD))
          have hv4 : BitVec.ofNat 64 v * (4 : BitVec 64) = BitVec.ofNat 64 (4 * v) := by
            apply BitVec.eq_of_toNat_eq
            simp only
              [BitVec.toNat_mul, BitVec.toNat_ofNat, show (4 : BitVec 64).toNat = 4 from rfl]
            rw [Nat.mod_mul_mod, Nat.mul_comm]
          rw [List.getElem_append_left (by simpa using hIdxLt)] at hv
          have h0Eq : (Dx.terms[0]'(by omega)) = dTerm := by simp [hDxEq]
          have hEnc0 : (mpolyEncodeExps Dx.terms)[v]'(by simpa using hIdxLt) =
              BitVec.ofNat 32 (dTerm.exp[v]'(by omega)) := by
            have h1 := hEncEq; simp only [Nat.zero_mul, Nat.zero_add, h0Eq] at h1; exact h1
          change loadVal m i32 (eXD + BitVec.ofNat 64 (4 * v)) = _ at hv
          rw [hv4, ← hEnc0]; exact hv
        refine ⟨eXD, hldEXD, BitVec.ofNat 32 (dTerm.exp[v]'(by omega)), hldEv, ?_⟩
        fbranch hEvNz hEv0
        · exact hJdc (0#64, BitVec.ofNat 64 v) m ⟨rfl, fun h => absurd rfl h⟩
        · have he0 : dTerm.exp[v]'(by omega) = 0 :=
            bv32_ofNat_eq_zero_of_lt (hU32D' dTerm (by rw [hDxEq]; exact List.mem_cons_self ..) _
              (List.getElem_mem _)) hEv0
          rw [bv64_ofNat_add_one (by omega)]
          refine ihV (v + 1) m (by omega) ⟨by omega, fun j hj hjl => ?_⟩
            (by have h0 : MemD (v + 1) m := rfl; framecalc using h0)
          by_cases hje : j = v
          · subst hje; exact he0
          · exact hall0 j (by omega) hjl
      · have hvEq : v = nv := by rw [hvNat, hnvNat] at hvGe; omega
        subst v
        exact hJdc (1#64, BitVec.ofNat 64 nv) m
          ⟨rfl, fun _ => list_eq_replicate_zero hdExpLen (fun j hj => hall0 j hj (by omega))⟩
    -- Inside `JdenCheck`
    cases hmDC; simp only [Blocks.get]; wp_unfold
    fbranch hdcNz hdc0
    rotate_left; · exact hJfb m rfl
    have hDxConst : Dx = ⟨nv, [⟨dTerm.coeff, List.replicate nv 0⟩]⟩ := by
      have hExpEq := hDcImp hdcNz
      cases Dx with
      | mk nvs ts =>
        dsimp only at hnvD hDxEq; subst hnvD; subst hDxEq
        congr 1; congr 1; cases dTerm; dsimp only at hExpEq; rw [hExpEq]
    subst hDxConst
    -- Alloc `acc, term, efac`, call `ca_one(ctx, acc)`, loop `i = 0 .. Nx.terms.length`!
    refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
      L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
    refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
      (by framecalc using hm) (fun acc ar1 m1 har1 hE1 hm1 => ?_)
    refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
      (by framecalc using hm1) (fun term ar2 m2 har2 hE2 hm2 => ?_)
    refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
      (by framecalc using hm2) (fun efac ar3 m3 har3 hE3 hm3 => ?_)
    have hE03 := ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2 hE3)
    have hStep03 := CaStep.of_arena (cs := cs) hst har3 hE03
    have hFailA : Q (0#64, ()) m3 := by
      have s1 :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
        (by framecalc using hm3 : (CaUnaryPre L st cs resPtr xPtr _ R ⋆ _) m3)
      exact hFail st ar3 cs _ m3 hStep03 (by framecalc using s1)
    fbranch hacc0 haccNz; · exact hFailA
    fbranch hterm0 htermNz; · exact hFailA
    fbranch hefac0 hefacNz; · exact hFailA
    simp only [show acc ≠ 0#64 from haccNz, show term ≠ 0#64 from htermNz,
      show efac ≠ 0#64 from hefacNz, ↓reduceIte] at hm3
    have hm3Sl := caExp_alloc3_slots (m := m3) (by framecalc using hm3)
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ar3, cs, _, hst, har3, by framecalc using hm3Sl, fun ar4 m4 har4 hE4 hm4 => ?_⟩
    have hStep04 := CaStep.trans hStep03 (CaStep.of_arena hst har4 hE4)
    dsimp only
    let env := ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env
    have hDenD0Eq : evalMpolyC ⟨nv, [⟨dTerm.coeff, List.replicate nv 0⟩]⟩ env =
        (CReal.ofRat (dTerm.coeff : Rat), 0) := by
      simp only [evalMpolyC, List.foldl_cons, List.foldl_nil, evalMonomialCAux_zeros]
      apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
    have hd0CNe : (CReal.ofRat (dTerm.coeff : Rat), (0 : CReal)) ≠ (0, 0) := fun h => by
      have := (CReal.ofRat_inj (p := (dTerm.coeff : Rat)) (q := 0)).mp (congrArg Prod.fst h)
      exact hd0Nz (Rat.intCast_inj.mp this)
    have hzxEq : zx = caComplexDiv (evalMpolyC Nx env) (CReal.ofRat (dTerm.coeff : Rat), 0) := by
      simp only [caDen, CaCtxState.toRef, List.getElem?_map, hGetF, Option.map_some] at hDenX
      have hde : evalMpolyC ⟨nv, [⟨dTerm.coeff, List.replicate nv 0⟩]⟩
          ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs.exts).env =
          (CReal.ofRat (dTerm.coeff : Rat), 0) := hDenD0Eq
      rw [hde] at hDenX; simp only [hd0CNe, ↓reduceIte] at hDenX
      exact (Option.some.inj hDenX).symm
    -- Loop `while (i < x->mq.num.length)` (`[i64, i64]` `(v, i)`)
    let InvI : BitVec 64 × Nat × PoolState × ArenaState × CaCtxState × CaElemRef → Prop :=
      fun ⟨_, i, stI, arI, csI, accE⟩ =>
        i ≤ Nx.terms.length ∧ CaStep st stI ar arI cs csI ∧ CaElemWf csI accE ∧
        (caFieldScale cs
          (caElemFieldIdx (.mpolyQ fi Nx ⟨nv, [⟨dTerm.coeff, List.replicate nv 0⟩]⟩)) = 1 →
          caFieldScale csI (caElemFieldIdx accE) = 1) ∧
        (cs.LogNonzero →
          caDen csI.toRef accE = some (caComplexExp
            (caComplexDiv (evalMpolyC ⟨nv, Nx.terms.take i⟩ env)
              (CReal.ofRat (dTerm.coeff : Rat), 0))))
    let MemI : BitVec 64 × Nat × PoolState × ArenaState × CaCtxState × CaElemRef → Mem 64 → Prop :=
      fun ⟨_, _, stI, arI, csI, accE⟩ =>
        CaCtxFullAt L ctx stI arI csI ⋆ CaFullAt stI acc accE ⋆ CaFullSlot term ⋆ CaFullSlot efac ⋆
        CaUnaryPre L stI csI resPtr xPtr
          (.mpolyQ fi Nx ⟨nv, [⟨dTerm.coeff, List.replicate nv 0⟩]⟩) R
    have hLenNLt56 : Nx.terms.length < 2 ^ 56 := by omega
    refine wp_while_record (α := BitVec 64 × Nat × PoolState × ArenaState × CaCtxState × CaElemRef)
      (proj := fun s => (s.1, BitVec.ofNat 64 s.2.1, ()))
      (μ := fun s => Nx.terms.length - s.2.1) InvI MemI emp
      (fun Ji hJi => by
        wp_unfold
        refine hJi (_, 0, st, ar4, cs, .rat 1) m4 ⟨Nat.zero_le _, hStep04, trivial,
          fun _ => caFieldScale_zero hcsWf, fun _ => ?_⟩ (by dsimp only [MemI]; framecalc using hm4)
        have h0 : evalMpolyC ⟨nv, Nx.terms.take 0⟩ env = (0, 0) := rfl
        have hdiv0 : caComplexDiv (0, 0) (CReal.ofRat (dTerm.coeff : Rat), 0) = (0, 0) := by
          rw [cComplex_cDiv_eq_iff hd0CNe]; exact (CComplex.zero_cMul _).symm
        rw [h0, hdiv0, hT.caComplexExp_zero]; simp [caDen, CReal.ofRat_one])
      (fun Ji ⟨vCur, i, stI, arI, csI, accE⟩ mlI ⟨hiLe, hStepI, hwfAcc, hscAcc, hDenAcc⟩ hmlI ihI =>
        ?_)
    simp only [Blocks.get]; wp_unfold; dsimp only [MemI] at hmlI
    have hcsIWf : csI.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hmlI : (CaCtxFullAt L ctx stI arI csI ⋆ _) mlI)).1
    have hRdXI : CaReads stI mlI xPtr (.mpolyQ fi Nx ⟨nv, [⟨dTerm.coeff, List.replicate nv 0⟩]⟩) :=
      caUnaryPre_to_caReads_full (by framecalc using hmlI :
        (CaCtxFullAt L ctx stI arI csI ⋆ CaUnaryPre L stI csI resPtr xPtr _ R ⋆ _) mlI)
    have hldLenNI : loadVal mlI i64 (xPtr + 80#64) = some (BitVec.ofNat 64 Nx.terms.length) := by
      obtain ⟨mN, hSubN, _, _, _, _, _, _, _, _, _, _, _, hCellsNI⟩ := hRdXI.2.2.2.2.1
      have hv := loadVal_of_memSub hSubN (loadVal_cell64 (by framecalc using hCellsNI :
        (cell64 (xPtr + 64#64 + 16#64) (BitVec.ofNat 64 Nx.terms.length) ⋆ _) mN))
      rwa [BitVec.add_assoc, show (64#64 : BitVec 64) + 16#64 = 80#64 by decide] at hv
    refine ⟨BitVec.ofNat 64 Nx.terms.length, hldLenNI, ?_⟩
    have hiNat : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlenNat : (BitVec.ofNat 64 Nx.terms.length).toNat = Nx.terms.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    fbranch hiLt hiGe
    · -- Inside loop (`i < Nx.terms.length`)
      have hiLt' : i < Nx.terms.length := by rw [hiNat, hlenNat] at hiLt; exact hiLt
      have hCanN : mpolyIsCanonical Nx := hCanQ.2.1
      refine caExp_build_term_wp Γ hInit hFit
        (k := fun vOut =>
          .call (as := [i64, i64]) (bs := [i64]) "ca_reduce_in_field"
            (Arg.var ctx, Arg.var term, ()) fun rR =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rR.1, Arg.imm 0, ()) } fun bR =>
          .jnz (Arg.var bR.1) (.ret (Arg.imm 0, ()))
            (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_exp_single"
              (Arg.var ctx, Arg.var efac, Arg.var term, ()) fun rE =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var rE.1, Arg.imm 0, ()) } fun bE =>
             .jnz (Arg.var bE.1) (.ret (Arg.imm 0, ()))
               (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
                 (Arg.var ctx, Arg.var acc, Arg.var acc, Arg.var efac, ()) fun rM =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args := (Arg.var rM.1, Arg.imm 0, ()) }
                    fun bM =>
                .jnz (Arg.var bM.1) (.ret (Arg.imm 0, ()))
                  (.let_
                    { code := .add i64, args := (Arg.var (BitVec.ofNat 64 i), Arg.imm 1, ()) }
                      fun iN =>
                   .jump Ji (Arg.var vOut, Arg.var iN.1, ())))))
        hStepI hnvN hnvLt hCanN hU32N hd0Nz hiLt' hLenNLt56
        (by framecalc using hmlI) hFail (fun arB mB harB hEB hmB => ?_)
      have hStepB := CaStep.trans hStepI (CaStep.of_arena hStepI.1 harB hEB)
      exact caExp_term_step_wp Γ hT hReduce hExpSingle hMul hcsWf hcsIWf hStepB hGetF hFWf
        hnvN rfl hCanQ hU32N hU32D hd0Nz hd0CNe hiLt' hLenNLt56 hwfAcc hscAcc hDenAcc
        hmB hFail (fun stM arM csM accM mM hStM hwfM hscM hDenM hmM =>
          ihI (BitVec.ofNat 64 nv, i + 1, stM, arM, csM, accM) mM (by dsimp only; omega)
            ⟨by omega, hStM, hwfM, hscM, hDenM⟩ (by dsimp only [MemI]; framecalc using hmM))
    · -- Loop exit (`i = Nx.terms.length`): `return ca_copy_struct(ctx, res, acc)`!
      have hiEq : i = Nx.terms.length := by rw [hiNat, hlenNat] at hiGe; omega
      subst hiEq
      have hmRes :=
        sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caTrans_unaryPre_to_caFullSlot h)
        (by framecalc using hmlI : (CaUnaryPre L stI csI resPtr xPtr _ R ⋆ _) mlI)
      have hCpPre : (CaCtxFullAt L ctx stI arI csI ⋆
          CaUnaryPre L stI csI resPtr acc accE
            (CaFullAt stI acc accE ⋆ CaFullSlot term ⋆ CaFullSlot efac ⋆ R)) mlI :=
        caFullSlot_readable_to_unaryPre_ctx (by framecalc using hmRes)
          (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullSlot term ⋆ CaFullSlot efac ⋆ R)
            (by framecalc using hR)))
      refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
      refine Or.inl ⟨L, stI, arI, csI, accE, _, hStepI.1, hStepI.2.2.1, hwfAcc, hCpPre,
        fun rcC arC mC hrcC harC hEC => ?_⟩
      have hStepC := CaStep.trans hStepI (CaStep.of_arena hStepI.1 harC hEC)
      dsimp only; refine ⟨fun h1C hmC => ?_, fun h0C hmC => ?_⟩
      · subst h1C; wp_unfold
        refine hSucc stI arC csI accE _ mC hStepC hwfAcc hscAcc (fun hLN => ?_)
          (by framecalc using hmC)
        have htake : Nx.terms.take Nx.terms.length = Nx.terms := List.take_length
        have hNxEq : (⟨nv, Nx.terms⟩ : FmpzMpoly) = Nx := by
          cases Nx; dsimp only at hnvN; subst hnvN; rfl
        rw [htake, hNxEq, ← hzxEq] at hDenAcc
        exact hDenAcc hLN
      · subst h0C; wp_unfold
        exact hFail stI arC csI _ mC hStepC (by framecalc using hmC)

#assert_std3 ca_exp_wp

end

end LeanQbe.T.Examples.Flint.Proofs
