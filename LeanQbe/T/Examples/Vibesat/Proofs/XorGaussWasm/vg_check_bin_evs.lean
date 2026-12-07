/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_bin_evs
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd16
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_popcnt32
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_binary
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.BytesUnaligned

/-!
# WP Soundness Proof for `vg_check_bin_evs` (`Vibesat.Proofs.XorGaussWasm.vg_check_bin_evs`)

Verifies `Part1.vg_check_bin_evs_body` against `Spec.XorGaussWasm.vgCheckBinEvsSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
open Kraken.Bedrock2.Test

private theorem xorMaskClause_k2 {v0 v1 mask : Nat} (hmask : mask < 4) :
    xorMaskClause [v0, v1] mask = [2 * v0 + mask % 2, 2 * v1 + (mask / 2) % 2] := by
  have hr : List.range ([v0, v1] : List Nat).length = [0, 1] := rfl
  simp only [xorMaskClause, hr, List.map_cons, List.map_nil, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, mkLit]
  rcases (by omega : mask = 0 ∨ mask = 1 ∨ mask = 2 ∨ mask = 3) with rfl | rfl | rfl | rfl <;>
    simp

private theorem vg_bin_ev_sound {curVars : Nat} {vals : List (BitVec 8)}
    {F_cur : List (List Nat)} {wmem0 wmem : List UInt8}
    {baseOff gmOff nBase b0 mask : Nat} {l0 l1 : BitVec 32}
    (hBaseBnd : baseOff + 32 * nBase ≤ gmOff) (hGmBnd : gmOff + 4 * nBase ≤ wmem.length)
    (hpre : ∀ i < gmOff, wmem[i]? = wmem0[i]?)
    (hWf : ∀ b < nBase, BaseRecWf wmem0 baseOff curVars vals b)
    (hSound : GotMaskSound wmem baseOff gmOff nBase F_cur)
    (hb0 : b0 < nBase) (hmask : mask < 4) (hknd2 : baseRecKind wmem baseOff b0 = 2)
    (hpop : (swarPopcnt32 (BitVec.ofNat 32 mask) &&& 1#32).toNat =
      (baseRecRhs wmem baseOff b0).toNat ^^^ 1)
    (hl0 : l0 = (rdU32At wmem (baseOff + 32 * b0 + 12) <<< 1) |||
      (BitVec.ofNat 32 mask &&& 1#32))
    (hl1 : l1 = (rdU32At wmem (baseOff + 32 * b0 + 16) <<< 1) |||
      ((BitVec.ofNat 32 mask >>> 1) &&& 1#32))
    (hCurVars : curVars < 2 ^ 30)
    (hEnt : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat])) :
    GotMaskSound
      (wrU32Bytes wmem (gmOff + 4 * b0)
        (rdU32At wmem (gmOff + 4 * b0) ||| (1#32 <<< BitVec.ofNat 32 mask)))
      baseOff gmOff nBase F_cur := by
  have hkLe5 : ∀ b < nBase, baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 →
      baseRecK wmem baseOff b ≤ 5 := by
    intro b hb hkb
    have h32 : 32 * b + 32 ≤ 32 * nBase := by omega
    have hwb := hWf b hb
    have hkeq : baseRecKind wmem0 baseOff b = baseRecKind wmem baseOff b := by
      simp only [baseRecKind]; exact congrArg UInt8.toNat (rdU8_congr (hpre _ (by omega))).symm
    have hke : baseRecK wmem baseOff b = baseRecK wmem0 baseOff b := by
      simp only [baseRecK]; exact congrArg UInt8.toNat (rdU8_congr (hpre _ (by omega)))
    dsimp only [BaseRecWf] at hwb; rw [hkeq] at hwb
    rcases hkb with hk2 | hk3
    · rw [hk2] at hwb; simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hwb
      rcases hwb.2.1 with ⟨_, h2⟩ | ⟨h23, _⟩ <;> omega
    · rw [hk3] at hwb; simp only [show (3 : Nat) ≠ 1 by decide, ↓reduceIte] at hwb
      rcases hwb.2.1 with ⟨h32', _⟩ | ⟨_, _, h5⟩ <;> omega
  have h32b : 32 * b0 + 32 ≤ 32 * nBase := by omega
  have hkeq0 : baseRecKind wmem0 baseOff b0 = 2 := by
    rw [← hknd2]; simp only [baseRecKind]
    exact congrArg UInt8.toNat (rdU8_congr (hpre _ (by omega))).symm
  have hk2 : baseRecK wmem baseOff b0 = 2 := by
    have hwb := hWf b0 hb0
    have hke : baseRecK wmem baseOff b0 = baseRecK wmem0 baseOff b0 := by
      simp only [baseRecK]; exact congrArg UInt8.toNat (rdU8_congr (hpre _ (by omega)))
    dsimp only [BaseRecWf] at hwb; rw [hkeq0] at hwb
    simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hwb
    rcases hwb.2.1 with ⟨_, h2⟩ | ⟨h23, _⟩ <;> omega
  let v0 := rdU32At wmem (baseOff + 32 * b0 + 12)
  let v1 := rdU32At wmem (baseOff + 32 * b0 + 16)
  have hvars : baseRecVars wmem baseOff b0 = [v0.toNat, v1.toNat] := by
    dsimp only [baseRecVars]
    have hk' : (rdU8 wmem (baseOff + 32 * b0 + 1)).toNat = 2 := hk2
    rw [hk']; have hr2 : List.range 2 = [0, 1] := rfl; simp [hr2, v0, v1]
  have hvarsLt : ∀ v ∈ baseRecVars wmem baseOff b0, v < curVars := by
    intro v hv
    have hwb := hWf b0 hb0
    have hveq : baseRecVars wmem baseOff b0 = baseRecVars wmem0 baseOff b0 := by
      dsimp only [baseRecVars]
      have hke : (rdU8 wmem (baseOff + 32 * b0 + 1)).toNat =
          (rdU8 wmem0 (baseOff + 32 * b0 + 1)).toNat :=
        congrArg UInt8.toNat (rdU8_congr (hpre _ (by omega)))
      rw [hke]; apply List.map_congr_left; intro t ht; rw [List.mem_range] at ht
      have hk3 : baseRecK wmem0 baseOff b0 = 2 := by
        rw [← hk2]; simp only [baseRecK]
        exact congrArg UInt8.toNat (rdU8_congr (hpre _ (by omega))).symm
      have htk : t < 2 := by rw [← hk3]; exact ht
      exact congrArg BitVec.toNat (rdU32At_congr fun k hk => hpre _ (by omega))
    dsimp only [BaseRecWf] at hwb; rw [hkeq0] at hwb
    simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hwb
    rw [hveq] at hv; exact (hwb.2.2.2 v hv).1
  have hv0Lt : v0.toNat < 2 ^ 31 := by
    have h0 := hvarsLt v0.toNat (by rw [hvars]; simp); omega
  have hv1Lt : v1.toNat < 2 ^ 31 := by
    have h1 := hvarsLt v1.toNat (by rw [hvars]; simp); omega
  have hl0n : l0.toNat = 2 * v0.toNat + mask % 2 := by
    rw [hl0]; dsimp only [v0] at hv0Lt
    rcases (by omega : mask = 0 ∨ mask = 1 ∨ mask = 2 ∨ mask = 3) with rfl | rfl | rfl | rfl
    · change (v0 <<< 1 ||| 0#32).toNat = _; dsimp only [v0]; wnf_omega
    · change (v0 <<< 1 ||| 1#32).toNat = _; dsimp only [v0]; wnf_omega
    · change (v0 <<< 1 ||| 0#32).toNat = _; dsimp only [v0]; wnf_omega
    · change (v0 <<< 1 ||| 1#32).toNat = _; dsimp only [v0]; wnf_omega
  have hl1n : l1.toNat = 2 * v1.toNat + (mask / 2) % 2 := by
    rw [hl1]; dsimp only [v1] at hv1Lt
    rcases (by omega : mask = 0 ∨ mask = 1 ∨ mask = 2 ∨ mask = 3) with rfl | rfl | rfl | rfl
    · change (v1 <<< 1 ||| 0#32).toNat = _; dsimp only [v1]; wnf_omega
    · change (v1 <<< 1 ||| 0#32).toNat = _; dsimp only [v1]; wnf_omega
    · change (v1 <<< 1 ||| 1#32).toNat = _; dsimp only [v1]; wnf_omega
    · change (v1 <<< 1 ||| 1#32).toNat = _; dsimp only [v1]; wnf_omega
  have hEnt' : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (xorMaskClause (baseRecVars wmem baseOff b0) mask)) := by
    rw [hvars, xorMaskClause_k2 hmask, ← hl0n, ← hl1n]; exact hEnt
  exact got_mask_sound_set hb0 hBaseBnd hGmBnd hkLe5 hSound (Or.inl hknd2)
    (by rw [hk2]; omega) hpop hEnt'

private theorem bv64_add_nat (x : BitVec 64) (k : Nat) (hk : x.toNat + k < 2 ^ 64) :
    (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by wnf_omega

private theorem bv64_ofNat_add (n : Nat) (b : BitVec 64) (k : Nat)
    (hbk : b.toNat = k := by decide) :
    BitVec.ofNat 64 n + b = BitVec.ofNat 64 (n + k) := by
  subst hbk; wnf_omega

private theorem bv64_recAddr_eq (outOff : BitVec 64) (b : BitVec 32)
    (_hb : outOff.toNat + 32 + 32 * b.toNat < 2 ^ 64) :
    outOff + 32 + BitVec.setWidth 64 b * 32 =
      BitVec.ofNat 64 (outOff.toNat + 32 + 32 * b.toNat) := by wnf_omega

private theorem bv64_gmAddr_eq (memBase : BitVec 64) (b : BitVec 32) (gmOff : Nat) :
    memBase + BitVec.ofNat 64 gmOff + BitVec.setWidth 64 b * 4 =
      memBase + BitVec.ofNat 64 (gmOff + 4 * b.toNat) := by wnf_omega

private theorem vg_bin_bev_addrs (outOff : BitVec 64) (nBase nCev : BitVec 32)
    (e gmOff wlen : Nat)
    (hBevBnd : outOff.toNat + 32 + 32 * nBase.toNat + 12 * nCev.toNat + 16 * (e + 1) ≤ gmOff)
    (hGmLen : gmOff ≤ wlen) (hw64 : wlen < 2 ^ 64) :
    let bevOffN := outOff.toNat + 32 + 32 * nBase.toNat + 12 * nCev.toNat + 16 * e
    let bevAddr :=
      ((outOff + 32 + BitVec.setWidth 64 nBase * 32) + BitVec.setWidth 64 nCev * 12) +
        BitVec.ofNat 64 e * 16
    bevOffN + 16 ≤ gmOff ∧
    bevOffN + 16 ≤ wlen ∧
    bevOffN + 16 < 2 ^ 64 ∧
    bevAddr = BitVec.ofNat 64 bevOffN ∧
    bevAddr.toNat + 4 ≤ wlen ∧
    (bevAddr + 4).toNat + 2 ≤ wlen ∧
    (bevAddr + 8).toNat + 4 ≤ wlen ∧
    (bevAddr + 12).toNat + 4 ≤ wlen ∧
    (BitVec.ofNat 64 bevOffN).toNat = bevOffN ∧
    (BitVec.ofNat 64 (bevOffN + 4)).toNat = bevOffN + 4 ∧
    (BitVec.ofNat 64 (bevOffN + 8)).toNat = bevOffN + 8 ∧
    (BitVec.ofNat 64 (bevOffN + 12)).toNat = bevOffN + 12 := by
  intro bevOffN bevAddr
  have heq : bevAddr = BitVec.ofNat 64 bevOffN := by
    dsimp only [bevAddr, bevOffN]; wnf_omega
  refine ⟨by omega, by omega, by omega, heq,
    by rw [heq]; wnf_omega, by rw [heq]; wnf_omega, by rw [heq]; wnf_omega, by rw [heq]; wnf_omega,
    by wnf_omega, by wnf_omega, by wnf_omega, by wnf_omega⟩

private theorem vg_bin_rec_addrs (outOff : BitVec 64) (bBv nBaseBv : BitVec 32)
    (gmOff wlen : Nat) (hb : bBv.toNat < nBaseBv.toNat)
    (hBaseBnd : outOff.toNat + 32 + 32 * nBaseBv.toNat ≤ gmOff)
    (hGmBnd : gmOff + 4 * nBaseBv.toNat ≤ wlen) (hw64 : wlen < 2 ^ 64) :
    let recOffN := outOff.toNat + 32 + 32 * bBv.toNat
    let recAddr := outOff + 32 + BitVec.setWidth 64 bBv * 32
    recOffN + 32 ≤ gmOff ∧
    gmOff + 4 * bBv.toNat + 4 ≤ wlen ∧
    recOffN + 32 ≤ wlen ∧
    recOffN + 32 < 2 ^ 64 ∧
    recAddr = BitVec.ofNat 64 recOffN ∧
    recOffN + 1 ≤ wlen ∧
    recOffN + 2 + 1 ≤ wlen ∧
    recOffN + 12 + 4 ≤ wlen ∧
    recOffN + 16 + 4 ≤ wlen ∧
    (BitVec.ofNat 64 recOffN).toNat = recOffN ∧
    (BitVec.ofNat 64 recOffN + 2).toNat = recOffN + 2 ∧
    (BitVec.ofNat 64 recOffN + 12).toNat = recOffN + 12 ∧
    (BitVec.ofNat 64 recOffN + 16).toNat = recOffN + 16 := by
  intro recOffN recAddr
  exact ⟨by omega, by omega, by omega, by omega, bv64_recAddr_eq outOff bBv (by omega),
    by omega, by omega, by omega, by omega,
    by wnf_omega, by wnf_omega, by wnf_omega, by wnf_omega⟩

local macro "mkOp" code:term "," args:term : term =>
  `({ sig := _, code := $code, args := $args })

private def vgBinEvRecExpr (hp memBase gotMaskAddr recAddr : Val i64) (bBv maskBv l0 l1 : Val i32)
    (afterStore : Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  .call (as := [i64, i64]) (bs := [i32]) "vg_rd8" (.var memBase, .var recAddr, ()) fun p =>
  .let_ (mkOp (.cmp .ne i32 .bool rfl), (.var p.fst, .imm 2#32, ())) fun p =>
  .jnz (.var p.fst) (.ret (.imm false, ()))
  (.let_ (mkOp (.add i64), (.var recAddr, .imm 2#64, ())) fun p =>
   .call (as := [i64, i64]) (bs := [i32]) "vg_rd8" (.var memBase, .var p.fst, ()) fun p =>
   .call (as := [i32]) (bs := [i32]) "vg_popcnt32" (.var maskBv, ()) fun p_1 =>
   .let_ (mkOp (.and i32), (.var p_1.fst, .imm 1#32, ())) fun p_2 =>
   .let_ (mkOp (.xor i32), (.var p.fst, .imm 1#32, ())) fun p =>
   .let_ (mkOp (.cmp .ne i32 .bool rfl), (.var p_2.fst, .var p.fst, ())) fun p =>
   .jnz (.var p.fst) (.ret (.imm false, ()))
   (.let_ (mkOp (.shl i32), (.imm 1#32, .var maskBv, ())) fun p =>
    .let_ (mkOp (.zext 32 64), (.var bBv, ())) fun p_3 =>
    .let_ (mkOp (.mul i64), (.var p_3.fst, .imm 4#64, ())) fun p_4 =>
    .let_ (mkOp (.add i64), (.var gotMaskAddr, .var p_4.fst, ())) fun p_5 =>
    .load i32 (.var p_5.fst) fun ld =>
    .let_ (mkOp (.and i32), (.var ld, .var p.fst, ())) fun p_6 =>
    .let_ (mkOp (.cmp .ne i32 .bool rfl), (.var p_6.fst, .imm 0#32, ())) fun p_7 =>
    .jnz (.var p_7.fst) (.ret (.imm false, ()))
    (.let_ (mkOp (.add i64), (.var recAddr, .imm 12#64, ())) fun p_8 =>
     .call (as := [i64, i64]) (bs := [i32]) "vg_rd32" (.var memBase, .var p_8.fst, ()) fun p_9 =>
     .let_ (mkOp (.add i64), (.var recAddr, .imm 16#64, ())) fun p_10 =>
     .call (as := [i64, i64]) (bs := [i32]) "vg_rd32" (.var memBase, .var p_10.fst, ()) fun p_11 =>
     .let_ (mkOp (.shl i32), (.var p_9.fst, .imm 1#32, ())) fun p_12 =>
     .let_ (mkOp (.and i32), (.var maskBv, .imm 1#32, ())) fun p_13 =>
     .let_ (mkOp (.or i32), (.var p_12.fst, .var p_13.fst, ())) fun p_14 =>
     .let_ (mkOp (.cmp .ne i32 .bool rfl), (.var l0, .var p_14.fst, ())) fun p_15 =>
     .jnz (.var p_15.fst) (.ret (.imm false, ()))
     (.let_ (mkOp (.shl i32), (.var p_11.fst, .imm 1#32, ())) fun p_16 =>
      .let_ (mkOp (.lshr i32), (.var maskBv, .imm 1#32, ())) fun p_17 =>
      .let_ (mkOp (.and i32), (.var p_17.fst, .imm 1#32, ())) fun p_18 =>
      .let_ (mkOp (.or i32), (.var p_16.fst, .var p_18.fst, ())) fun p_19 =>
      .let_ (mkOp (.cmp .ne i32 .bool rfl), (.var l1, .var p_19.fst, ())) fun p_20 =>
      .jnz (.var p_20.fst) (.ret (.imm false, ()))
      (.call (as := [i64, i32, i32]) (bs := [Ty.bool]) "kissat_has_binary"
        (.var hp, .var l0, .var l1, ()) fun p_21 =>
       .jnz (.var p_21.fst)
         (.let_ (mkOp (.zext 32 64), (.var bBv, ())) fun p_22 =>
          .let_ (mkOp (.mul i64), (.var p_22.fst, .imm 4#64, ())) fun p_23 =>
          .let_ (mkOp (.add i64), (.var gotMaskAddr, .var p_23.fst, ())) fun p_lhs =>
          .let_ (mkOp (.zext 32 64), (.var bBv, ())) fun p_24 =>
          .let_ (mkOp (.mul i64), (.var p_24.fst, .imm 4#64, ())) fun p_25 =>
          .let_ (mkOp (.add i64), (.var gotMaskAddr, .var p_25.fst, ())) fun p_rhs =>
          .load i32 (.var p_rhs.fst) fun ld2 =>
          .let_ (mkOp (.or i32), (.var ld2, .var p.fst, ())) fun p_26 =>
          .store (t := i32) (.var p_26.fst) (.var p_lhs.fst) afterStore)
         (.ret (.imm false, ())))))))

private theorem vg_bin_ev_rec_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    (hBin : Γ.Has "kissat_has_binary" hasBinarySpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp memBase outOff gotMaskAddr : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem0 wmem : List UInt8} {gmOff nBase : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {bBv maskBv l0 l1 : BitVec 32}
    {afterStore : Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hcurVars_lt : h.cur_vars.toNat < 2 ^ 30)
    (hwlen' : wmem.length = wmem0.length) (hw64' : wmem.length < 2 ^ 64)
    (hGm : gotMaskAddr = memBase + BitVec.ofNat 64 gmOff)
    (hBaseBnd : outOff.toNat + 32 + 32 * nBase ≤ gmOff)
    (hGmBndW : gmOff + 4 * nBase ≤ wmem.length)
    (hpre : ∀ i < gmOff, wmem[i]? = wmem0[i]?)
    (hWf : ∀ b < nBase, BaseRecWf wmem0 (outOff.toNat + 32) h.cur_vars.toNat vs.values b)
    (hSound' : GotMaskSound wmem (outOff.toNat + 32) gmOff nBase F_cur)
    (hb : bBv.toNat < nBase) (hmask4 : maskBv.toNat < 4)
    (hm' : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) ml)
    (hFail : Q (false, ()) ml)
    (hAfter :
      let wmem' := wrU32Bytes wmem (gmOff + 4 * bBv.toNat)
        (rdU32At wmem (gmOff + 4 * bBv.toNat) |||
          (1#32 <<< BitVec.ofNat 32 maskBv.toNat))
      ∀ (m' : Mem 64),
        wmem'.length = wmem0.length →
        (∀ i < gmOff, wmem'[i]? = wmem0[i]?) →
        GotMaskSound wmem' (outOff.toNat + 32) gmOff nBase F_cur →
        (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
        wp Γ Q X afterStore m') :
    wp Γ Q X
      (vgBinEvRecExpr hp memBase gotMaskAddr
        (BitVec.ofNat 64 (outOff.toNat + 32 + 32 * bBv.toNat)) bBv maskBv l0 l1 afterStore)
      ml := by
  have hnB : bBv.toNat < nBase := hb
  let recOffN := outOff.toNat + 32 + 32 * bBv.toNat
  have hrecBnd : recOffN + 32 ≤ gmOff := by dsimp only [recOffN]; omega
  have hgm4W : gmOff + 4 * bBv.toNat + 4 ≤ wmem.length := by omega
  have hrec32_lt64 : recOffN + 32 < 2 ^ 64 := by omega
  have hrec_nat : (BitVec.ofNat 64 recOffN).toNat = recOffN := by wnf_omega
  have hrec2 : (BitVec.ofNat 64 recOffN + 2#64).toNat = recOffN + 2 := by wnf_omega
  have hrec12 : (BitVec.ofNat 64 recOffN + 12#64).toNat = recOffN + 12 := by wnf_omega
  have hrec16 : (BitVec.ofNat 64 recOffN + 16#64).toNat = recOffN + 16 := by wnf_omega
  unfold vgBinEvRecExpr
  refine prep_vg_rd8 hRd8 (by rw [hrec_nat]; omega) hw64' hm' ?_
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [Nat.mod_eq_of_lt (by omega : outOff.toNat + 32 + 32 * bBv.toNat < 2 ^ 64)] at hc
      have hknd2 : baseRecKind wmem (outOff.toNat + 32) bBv.toNat = 2 := by
        have hm1 : BitVec.ofNat 32 (rdU8 wmem recOffN).toNat = 2#32 := hc
        simpa [baseRecKind, recOffN] using congrArg BitVec.toNat hm1
      refine prep_vg_rd8 hRd8 (by rw [hrec2]; omega) hw64' hm' ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wasm_vg_popcnt32 hPop ?_
          dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              have hpopEq : (swarPopcnt32 (BitVec.ofNat 32 maskBv.toNat) &&& 1#32).toNat =
                  (baseRecRhs wmem (outOff.toNat + 32) bBv.toNat).toNat ^^^ 1 := by
                have hmb : BitVec.ofNat 32 maskBv.toNat = maskBv := by simp
                rw [hmb]
                have h1lt : (rdU8 wmem (recOffN + 2)).toNat < 2 ^ 32 :=
                  Nat.lt_trans (rdU8 _ _).toBitVec.isLt (by decide)
                have hm1 : swarPopcnt32 maskBv &&& 1#32 =
                    BitVec.ofNat 32 (rdU8 wmem ((recOffN + 2) % 2 ^ 64)).toNat ^^^ 1#32 := by
                  assumption
                rw [Nat.mod_eq_of_lt (by omega : recOffN + 2 < 2 ^ 64)] at hm1
                simpa [baseRecRhs, recOffN, BitVec.toNat_xor, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt h1lt] using congrArg BitVec.toNat hm1
              have hgmAddr : gotMaskAddr + BitVec.setWidth 64 bBv * 4 =
                  memBase + BitVec.ofNat 64 (gmOff + 4 * bBv.toNat) := by
                rw [hGm]; exact bv64_gmAddr_eq memBase bBv gmOff
              have hldGm : loadVal ml i32 (gotMaskAddr + BitVec.setWidth 64 bBv * 4) =
                  some (rdU32At wmem (gmOff + 4 * bBv.toNat)) := by
                rw [hgmAddr]
                exact load_wmem_u32_at (R := SearchPrepMem hp h ext vs ⋆ R)
                  hgm4W hw64' rfl (by framecalc)
              rw [wp_load]
              refine ⟨rdU32At wmem (gmOff + 4 * bBv.toNat), hldGm, ?_⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine prep_vg_rd32 hRd32 (by rw [hrec12]; omega) hw64' hm' ?_
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine prep_vg_rd32 hRd32 (by rw [hrec16]; omega) hw64' hm' ?_
                      rw [hrec12, hrec16]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hl0Eq : l0 =
                              (rdU32At wmem (outOff.toNat + 32 + 32 * bBv.toNat + 12) <<<
                                1) ||| (BitVec.ofNat 32 maskBv.toNat &&& 1#32) := by
                            simpa [recOffN] using (by assumption : l0 = _)
                          have hl1Eq : l1 =
                              (rdU32At wmem (outOff.toNat + 32 + 32 * bBv.toNat + 16) <<<
                                1) ||| ((BitVec.ofNat 32 maskBv.toNat >>> 1) &&& 1#32) := by
                            simpa [recOffN] using (by assumption : l1 = _)
                          have hm_prep : (SearchPrepMem hp h ext vs ⋆
                              (wasmMemBytes memBase wmem ⋆ R)) ml := by framecalc
                          refine ⟨_, _,
                            prep_hasBinary_call hBin hx (a := l0) (b := l1) hm_prep,
                            ?_, fun _ _ _ _ hf => False.elim hf⟩
                          rintro ⟨ok_bin, ⟨⟩⟩ m' ⟨hbin, hmEq⟩
                          subst m'
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have ⟨_, _, _, _, hent⟩ := hbin (by assumption)
                              have hSound'' := vg_bin_ev_sound
                                (baseOff := outOff.toNat + 32) (gmOff := gmOff)
                                (nBase := nBase) (b0 := bBv.toNat) (mask := maskBv.toNat)
                                (l0 := l0) (l1 := l1)
                                hBaseBnd hGmBndW hpre hWf hSound' hnB hmask4
                                hknd2 hpopEq hl0Eq hl1Eq hcurVars_lt hent
                              rw [wp_load]
                              refine ⟨rdU32At wmem (gmOff + 4 * bBv.toNat), hldGm, ?_⟩
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rw [wp_store]
                                  have hst := store_bytes_u32 (m := ml)
                                    (base := memBase) (bs := wmem)
                                    (off := gmOff + 4 * bBv.toNat)
                                    (rdU32At wmem (gmOff + 4 * bBv.toNat) |||
                                      (1#32 <<< maskBv))
                                    (R := SearchPrepMem hp h ext vs ⋆ R)
                                    hgm4W (Nat.le_of_lt hw64')
                                    (by unfold wasmMemBytes at hm'; framecalc)
                                  rw [← hgmAddr] at hst
                                  refine ⟨hst.1, ?_⟩
                                  have hshlEq : (1#32 <<< maskBv) =
                                      (1#32 <<< BitVec.ofNat 32 maskBv.toNat) := by simp
                                  let valW := rdU32At wmem (gmOff + 4 * bBv.toNat) |||
                                    (1#32 <<< BitVec.ofNat 32 maskBv.toNat)
                                  let wmem' := wrU32Bytes wmem (gmOff + 4 * bBv.toNat) valW
                                  have hlen' : wmem'.length = wmem0.length := by
                                    rw [wrU32Bytes_length hgm4W, hwlen']
                                  have hpre' : ∀ i < gmOff, wmem'[i]? = wmem0[i]? := by
                                    intro i hi
                                    rw [wrU32Bytes_getElem?_ne hgm4W (Or.inl (by omega))]
                                    exact hpre i hi
                                  exact hAfter _ hlen' hpre' hSound'' (by
                                    dsimp only [wmem', valW, wrU32Bytes, wasmMemBytes, Arg.val]
                                    rw [Nat.mod_eq_of_lt (by omega : maskBv.toNat < 32),
                                      show (1#32 <<< maskBv.toNat) = (1#32 <<< maskBv) from rfl]
                                    have h2 := hst.2
                                    simp only [List.append_assoc, ← hshlEq] at h2 ⊢
                                    framecalc)

/-- WP soundness proof for `vg_check_bin_evs` against `vgCheckBinEvsSpec`. -/
public theorem vg_check_bin_evs_wp (Γ : Env)
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd16 : Γ.Has "vg_rd16" vgRd16Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    (hBin : Γ.Has "kissat_has_binary" hasBinarySpec) :
    ∀ a m Q X, vgCheckBinEvsSpec a m Q X → Func.wp Γ Part1.vg_check_bin_evs_body a m Q X := by
  rintro ⟨hp, memBase, outOff, gotMaskAddr, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, wmem0, memCap, gmOff, R,
      hx, hwlen, hcap, hGm, hBevBnd, hGmBnd, hWf, hSound, hMem, hPost⟩
  dsimp only [vxgNBase, vxgNCev, vxgNBev, vxgBaseOff, vxgCevOff, vxgBevOff]
    at hBevBnd hGmBnd hWf hSound
  have hw64 : wmem0.length < 2 ^ 64 := by omega
  have hcurVars_lt : h.cur_vars.toNat < 2 ^ 30 := by
    have h1 := hx.bounds.dense.cur_vars_le
    have h2 := hx.bounds.dense.max_vars_lt
    unfold dimacsBound at h2
    omega
  let nBaseBv := rdU32At wmem0 (outOff.toNat + 8)
  let nCevBv := rdU32At wmem0 (outOff.toNat + 12)
  let nBevBv := rdU32At wmem0 (outOff.toNat + 16)
  have hGmBnd' : gmOff + 4 * nBaseBv.toNat ≤ wmem0.length := by
    dsimp only [nBaseBv]; omega
  have hBaseBnd' : outOff.toNat + 32 + 32 * nBaseBv.toNat ≤ gmOff := by
    dsimp only [nBaseBv]; omega
  have hBevBnd' : outOff.toNat + 32 + 32 * nBaseBv.toNat + 12 * nCevBv.toNat +
      16 * nBevBv.toNat ≤ gmOff := by
    dsimp only [nBaseBv, nCevBv, nBevBv]; omega
  have hGmLen : gmOff ≤ wmem0.length := by omega
  have hnBev64Lt : nBevBv.toNat < 2 ^ 64 := Nat.lt_trans nBevBv.isLt (by decide)
  have ho8 : (outOff + 8).toNat = outOff.toNat + 8 := bv64_add_nat outOff 8 (by omega)
  have ho12 : (outOff + 12).toNat = outOff.toNat + 12 := bv64_add_nat outOff 12 (by omega)
  have ho16 : (outOff + 16).toNat = outOff.toNat + 16 := bv64_add_nat outOff 16 (by omega)
  unfold Func.wp Part1.vg_check_bin_evs_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine prep_vg_rd32 hRd32 (by rw [ho8]; omega) hw64 hMem ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          refine prep_vg_rd32 hRd32 (by rw [ho12]; omega) hw64 hMem ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              refine prep_vg_rd32 hRd32 (by rw [ho16]; omega) hw64 hMem ?_
              rw [ho8, ho12, ho16]
              sym =>
                fsteps_nogrp
                fwhile (proj := fun st : Nat × List UInt8 => (BitVec.ofNat 64 st.1, ()))
                  (μ := fun st => nBevBv.toNat - st.1)
                  (inv := fun st =>
                    st.1 ≤ nBevBv.toNat ∧
                    st.2.length = wmem0.length ∧
                    (∀ i < gmOff, st.2[i]? = wmem0[i]?) ∧
                    (∀ i, gmOff + 4 * nBaseBv.toNat ≤ i → i < memCap → st.2[i]? = wmem0[i]?) ∧
                    GotMaskSound st.2 (outOff.toNat + 32) gmOff nBaseBv.toNat F_cur)
                  (mem := fun st => SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase st.2)
                  (R := R)
                · fsteps_nogrp
                  fjump (st := (0, wmem0))
                  · ftactic =>
                      exact ⟨Nat.zero_le _, rfl, fun _ _ => rfl, fun _ _ _ => rfl, hSound⟩
                  · ftactic => exact hMem
                · tactic =>
                    rename Nat × List UInt8 => st
                    rename Mem 64 => ml
                    have he_le : st.1 ≤ nBevBv.toNat := by assumption
                    have hwlen' : st.2.length = wmem0.length := by assumption
                    have hpre : ∀ i < gmOff, st.2[i]? = wmem0[i]? := by assumption
                    have hpostR : ∀ i, gmOff + 4 * nBaseBv.toNat ≤ i → i < memCap →
                        st.2[i]? = wmem0[i]? := by assumption
                    have hSound' : GotMaskSound st.2 (outOff.toNat + 32) gmOff nBaseBv.toNat
                        F_cur := by assumption
                    have hm' : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase st.2 ⋆ R) ml := by
                      framecalc
                    rcases st with ⟨e, wmem⟩
                    dsimp only at he_le hwlen' hpre hpostR hSound' hm' ⊢
                    have hw64' : wmem.length < 2 ^ 64 := hwlen' ▸ hw64
                    have he_lt64 : e < 2 ^ 64 := by
                      have := nBevBv.isLt; omega
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have he : e < nBevBv.toNat := by
                            dsimp only [nBevBv] at hnBev64Lt ⊢
                            have h1 := hc; wnf_omega
                          have hbevE : outOff.toNat + 32 + 32 * nBaseBv.toNat + 12 * nCevBv.toNat +
                              16 * (e + 1) ≤ gmOff := by
                            exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16 he) _)
                              hBevBnd'
                          have hGmLen' : gmOff ≤ wmem.length := hwlen'.symm ▸ hGmLen
                          have hGmBndW : gmOff + 4 * nBaseBv.toNat ≤ wmem.length :=
                            hwlen'.symm ▸ hGmBnd'
                          have ⟨hbevBnd', hbevW, _, hbev_eq, hbev4W, hbev4_2W, hbev8W, hbev12W,
                              hbev_nat, hbev4_nat, hbev8_nat, hbev12_nat⟩ :=
                            vg_bin_bev_addrs outOff nBaseBv nCevBv e gmOff wmem.length
                              hbevE hGmLen' hw64'
                          let bevOffN := outOff.toNat + 32 + 32 * nBaseBv.toNat +
                            12 * nCevBv.toNat + 16 * e
                          refine prep_vg_rd32 hRd32 hbev4W hw64' hm' ?_
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine prep_vg_rd16 hRd16 hbev4_2W hw64' hm' ?_
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine prep_vg_rd32 hRd32 hbev8W hw64' hm' ?_
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine prep_vg_rd32 hRd32 hbev12W hw64' hm' ?_
                                      rw [show ((outOff + 32 + BitVec.setWidth 64 nBaseBv * 32) +
                                          BitVec.setWidth 64 nCevBv * 12) +
                                            BitVec.ofNat 64 e * 16 =
                                          BitVec.ofNat 64 bevOffN from hbev_eq]
                                      rw [bv64_ofNat_add bevOffN 4 4, bv64_ofNat_add bevOffN 8 8,
                                        bv64_ofNat_add bevOffN 12 12]
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            exact hPost false wmem ml hwlen' hpre hpostR
                                              (fun h => by cases h) hm'
                                        · ftactic =>
                                            exact hPost false wmem ml hwlen' hpre hpostR
                                              (fun h => by cases h) hm'
                                        · ftactic =>
                                            have hbev_lt64 : bevOffN < 2 ^ 64 := by omega
                                            have hbev4_lt64 : bevOffN + 4 < 2 ^ 64 := by omega
                                            rw [Nat.mod_eq_of_lt hbev4_lt64] at hc
                                            let bBv := rdU32At wmem bevOffN
                                            let maskBv := rdU16At wmem (bevOffN + 4)
                                            have hb : bBv.toNat < nBaseBv.toNat := by
                                              rename_i hc1
                                              rw [Nat.mod_eq_of_lt hbev_lt64] at hc1
                                              dsimp only [bBv, nBaseBv] at *; wnf_omega
                                            have hmask4 : maskBv.toNat < 4 := by
                                              change ¬ (4#32 : BitVec 32).toNat ≤ maskBv.toNat
                                                at hc
                                              wnf_omega
                                            let recOffN := outOff.toNat + 32 + 32 * bBv.toNat
                                            have ⟨_, hgm4W, _, _, hrecOff_eq, _, _, _, _,
                                                _, _, _, _⟩ :=
                                              vg_bin_rec_addrs outOff bBv nBaseBv gmOff wmem.length
                                                hb hBaseBnd' hGmBndW hw64'
                                            rw [hbev_nat, hbev4_nat, hbev8_nat, hbev12_nat]
                                            rw [show outOff + 32 +
                                                BitVec.setWidth 64 (rdU32At wmem bevOffN) * 32 =
                                                BitVec.ofNat 64 recOffN from hrecOff_eq]
                                            refine vg_bin_ev_rec_wp hRd32 hRd8 hPop hBin
                                              hx hcurVars_lt hwlen' hw64' hGm hBaseBnd' hGmBndW
                                              hpre hWf hSound' hb hmask4 hm'
                                              (hPost false wmem ml hwlen' hpre hpostR
                                                (fun h => by cases h) hm')
                                              ?_
                                            dsimp only
                                            intro m'' hlen'' hpre' hSound'' hm''
                                            have hpostR' : ∀ i, gmOff + 4 * nBaseBv.toNat ≤ i →
                                                i < memCap →
                                                (wrU32Bytes wmem (gmOff + 4 * bBv.toNat)
                                                  (rdU32At wmem (gmOff + 4 * bBv.toNat) |||
                                                    (1#32 <<< BitVec.ofNat 32 maskBv.toNat)))[i]? =
                                                  wmem0[i]? := by
                                              intro i hi1 hi2
                                              rw [wrU32Bytes_getElem?_ne hgm4W (Or.inr (by omega))]
                                              exact hpostR i hi1 hi2
                                            sym =>
                                              fsteps_nogrp
                                              ftactic => rw [bv64_ofNat_add e 1 1]
                                              fjump (st := (e + 1, wrU32Bytes wmem
                                                (gmOff + 4 * bBv.toNat)
                                                (rdU32At wmem (gmOff + 4 * bBv.toNat) |||
                                                  (1#32 <<< BitVec.ofNat 32 maskBv.toNat))))
                                              · ftactic => omega
                                              · ftactic =>
                                                  exact ⟨he, hlen'', hpre', hpostR', hSound''⟩
                                              · ftactic => framecalc
                      · ftactic =>
                          exact hPost true wmem ml hwlen' hpre hpostR (fun _ => hSound') hm'

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
