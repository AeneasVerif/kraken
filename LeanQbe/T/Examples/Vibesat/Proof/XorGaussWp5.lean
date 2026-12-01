/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0StepTactics
import LeanQbe.T.Logic.C0HeadStepTactics
import LeanQbe.T.Logic.ProofKitTactics
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Vibesat.Proof.XorF2
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp1
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp3
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp4

/-!
# Canonical WP Proof for `vg_check_deriv_steps` (`XorGaussWp5`)

Completes Phase-3 strictly read-only host `VXG1` derivation-step verification
(`vg_check_deriv_steps_wp` matching `vgCheckDerivStepsSpec`), composing
`XorGaussWp3` / `XorGaussWp4` loop lemmas with source-toggling and outer-step
induction.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp5

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp3
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp4

local macro "mkOp" code:term "," args:term : term =>
  `({ sig := _, code := $code, args := $args })

private theorem bv64_add_nat_eq (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem bv64_add_lit (a b : Nat) :
    BitVec.ofNat 64 a + OfNat.ofNat b = BitVec.ofNat 64 (a + b) :=
  bv64_add_nat_eq a b

private theorem bv64_add_base_eq (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, bv64_add_nat_eq]

private theorem bv64_add_base_lit (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + OfNat.ofNat b = base + BitVec.ofNat 64 (a + b) :=
  bv64_add_base_eq base a b

private theorem bv64_mul4_eq (n : Nat) :
    BitVec.ofNat 64 n * 4#64 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem bv64_mul4_lit (n : Nat) :
    BitVec.ofNat 64 n * OfNat.ofNat 4 = BitVec.ofNat 64 (4 * n) :=
  bv64_mul4_eq n

private theorem bv8_zext32_xor (a b : BitVec 8) :
    (a.setWidth 32 ^^^ b.setWidth 32) = (a ^^^ b).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_xor, BitVec.toNat_setWidth]

private theorem bv32_ofNat_u8 (b : UInt8) :
    BitVec.ofNat 32 b.toNat = b.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 256 := b.toBitVec.isLt
  simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem rdU16At_lt16 (wmem : List UInt8) (off : Nat) :
    (rdU16At wmem off).toNat < 2 ^ 16 := by
  dsimp only [rdU16At]
  have hb0 : (rdU8 wmem off).toNat < 256 := (rdU8 wmem off).toBitVec.isLt
  have hb1 : (rdU8 wmem (off + 1)).toNat < 256 := (rdU8 wmem (off + 1)).toBitVec.isLt
  have hsum : (rdU8 wmem off).toNat + 256 * (rdU8 wmem (off + 1)).toNat < 2 ^ 16 := by omega
  have h32 : (rdU8 wmem off).toNat + 256 * (rdU8 wmem (off + 1)).toNat < 2 ^ 32 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
  exact hsum

private theorem rdU16At_trunc_zext (wmem : List UInt8) (off : Nat) :
    (BitVec.truncate 16 (rdU16At wmem off)).setWidth 32 = rdU16At wmem off := by
  have hlt := rdU16At_lt16 wmem off
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

private theorem rdU8_congr {w1 w2 : List UInt8} {off : Nat} (h : w1[off]? = w2[off]?) :
    rdU8 w1 off = rdU8 w2 off := by
  dsimp only [rdU8]; rw [h]

private theorem xorVarsSound_of_mrkZero {F_cur : List (List Nat)} {mv : Nat}
    {ovs : List Nat} {rhs : BitVec 8} {mrkEnd : List (BitVec 8)}
    (hz : ∀ v < mv, mrkEnd[v]?.getD 0#8 = 0#8)
    (heq : ∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
      (xorMrkSum mrkEnd α mv != xorEvalVars α ovs) = (rhs == 1#8)) :
    XorVarsSound (cnfOfClauses F_cur) ovs (rhs == 1#8) := by
  intro α hSat
  have hm0 := xorMrkSum_zero α hz
  simpa [hm0] using heq α hSat

private theorem wp_call_vg_rd32 {Γ : Env} (hSpecs : Γ.Sat xorGaussSpecs)
    {memBase : BitVec 64} {wmem : List UInt8} {off : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i32] → Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hoff : off + 4 ≤ wmem.length) (hwlt : wmem.length < 2 ^ 64)
    (hm : (wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (rdU32At wmem off, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
      (.var memBase, .var (BitVec.ofNat 64 off), ()) k) m := by
  have hRd32 := XorGaussWp0.has_vg_rd32 hSpecs
  simp only [wp, vals, Arg.val]
  let Q' : Post [i32] := fun r m' => r = (rdU32At wmem off, ()) ∧ m' = m
  refine ⟨Q', X, hRd32 _ m Q' X ⟨wmem, R, ?_, hwlt, hm, ?_⟩, ?_, fun _ _ _ _ hx => hx⟩
  · have hoff64 : off < 2 ^ 64 := by omega
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64] using hoff
  · have hoff64 : off < 2 ^ 64 := by omega
    refine ⟨?_, rfl⟩
    congr 1; simp [BitVec.toNat_ofNat]
  · rintro r m' ⟨rfl, rfl⟩; exact hk

private theorem wp_call_vg_rd8 {Γ : Env} (hSpecs : Γ.Sat xorGaussSpecs)
    {memBase : BitVec 64} {wmem : List UInt8} {off : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i32] → Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hoff : off + 1 ≤ wmem.length) (hwlt : wmem.length < 2 ^ 64)
    (hm : (wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (rdU8 wmem off).toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
      (.var memBase, .var (BitVec.ofNat 64 off), ()) k) m := by
  have hRd8 := XorGaussWp0.has_vg_rd8 hSpecs
  simp only [wp, vals, Arg.val]
  let Q' : Post [i32] := fun r m' => r = (BitVec.ofNat 32 (rdU8 wmem off).toNat, ()) ∧ m' = m
  refine ⟨Q', X, hRd8 _ m Q' X ⟨wmem, R, ?_, hwlt, hm, ?_⟩, ?_, fun _ _ _ _ hx => hx⟩
  · have hoff64 : off < 2 ^ 64 := by omega
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64] using hoff
  · have hoff64 : off < 2 ^ 64 := by omega
    refine ⟨?_, rfl⟩
    congr 1; simp [BitVec.toNat_ofNat]
  · rintro r m' ⟨rfl, rfl⟩; exact hk

private def vgDerivSrcsLoopExpr
    (memBase baseOff roAddr soAddr tqAddr tqCap pMark nb stepCur : Val i64)
    (nSrcs outId : Val i32)
    (afterLoop : Val i32 → Val i64 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .group (fun Js_1 =>
    .cons (fun (p_72 : Tup Val [i32, i64, i32, i32]) =>
      .let_ (mkOp (.cmp .ult i32 .bool rfl),
          (.var p_72.snd.snd.snd.fst, .var nSrcs, ())) fun p_73 =>
      .jnz (.var p_73.fst)
        (.let_ (mkOp (.add i64), (.var stepCur, .imm 12#64, ())) fun p_74 =>
         .let_ (mkOp (.zext 32 64), (.var p_72.snd.snd.snd.fst, ())) fun p_75 =>
         .let_ (mkOp (.mul i64), (.var p_75.fst, .imm 4#64, ())) fun p_76 =>
         .let_ (mkOp (.add i64), (.var p_74.fst, .var p_76.fst, ())) fun p_77 =>
         .call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
           (.var memBase, .var p_77.fst, ()) fun p_78 =>
         .group (fun _Js =>
           .cons (fun (_ : Tup Val []) =>
             .call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
               (.var pMark, .var tqAddr, .var p_72.snd.fst, ())
               fun (_ : Tup Val []) => .ret (.imm 0#32, ())) .nil) fun Js =>
         .let_ (mkOp (.cmp .uge i32 .bool rfl),
             (.var p_78.fst, .var outId, ())) fun p_79 =>
         .jnz (.var p_79.fst) (.jump Js.fst ())
           (.group (fun _Js_2 =>
              .cons (fun (_ : Tup Val []) =>
                .let_ (mkOp (.zext 32 64), (.var p_78.fst, ())) fun p_80 =>
                .let_ (mkOp (.add i64), (.var roAddr, .var p_80.fst, ())) fun p_82 =>
                .load i8 (.var p_82.fst) fun ld =>
                .let_ (mkOp (.trunc 32 8), (.imm 1#32, ())) fun p_83 =>
                .let_ (mkOp (.zext 8 32), (.var ld, ())) fun p_84 =>
                .let_ (mkOp (.zext 8 32), (.var p_83.fst, ())) fun p_85 =>
                .let_ (mkOp (.cmp .ne i32 .bool rfl),
                    (.var p_84.fst, .var p_85.fst, ())) fun p_86 =>
                .jnz (.var p_86.fst) (.jump Js.fst ())
                  (.group (fun _Js =>
                     .cons (fun (p : Tup Val [i32, i64]) =>
                       .let_ (mkOp (.add i32),
                           (.var p_72.snd.snd.snd.fst, .imm 1#32, ())) fun p_87 =>
                       .jump Js_1.fst
                         (.var p.fst, .var p.snd.fst, .var p_78.fst, .var p_87.fst, ()))
                     .nil) fun Js =>
                   .let_ (mkOp (.zext 32 64), (.var p_78.fst, ())) fun p_87 =>
                   .let_ (mkOp (.cmp .ult i64 .bool rfl),
                       (.var p_87.fst, .var nb, ())) fun p_88 =>
                   .jnz (.var p_88.fst)
                     (.let_ (mkOp (.zext 32 64), (.var p_78.fst, ())) fun p_89 =>
                      .let_ (mkOp (.mul i64), (.var p_89.fst, .imm 32#64, ())) fun p_90 =>
                      .let_ (mkOp (.add i64), (.var baseOff, .var p_90.fst, ())) fun p_91 =>
                      .let_ (mkOp (.add i64), (.var p_91.fst, .imm 1#64, ())) fun p_92 =>
                      .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
                        (.var memBase, .var p_92.fst, ()) fun p_93 =>
                      .let_ (mkOp (.add i64), (.var p_91.fst, .imm 2#64, ())) fun p_94 =>
                      .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
                        (.var memBase, .var p_94.fst, ()) fun p_95 =>
                      .let_ (mkOp (.xor i32),
                          (.var p_72.fst, .var p_95.fst, ())) fun p_96 =>
                      vgDerivBaseToggleLoopExpr memBase tqAddr pMark tqCap p_91.fst p_93.fst
                        (fun p_tcnt => .jump Js.fst (.var p_96.fst, .var p_tcnt, ()))
                        p_72.snd.fst)
                     (.let_ (mkOp (.zext 32 64), (.var p_78.fst, ())) fun p_89 =>
                      .let_ (mkOp (.sub i64), (.var p_89.fst, .var nb, ())) fun p_90 =>
                      .let_ (mkOp (.mul i64), (.var p_90.fst, .imm 4#64, ())) fun p_91 =>
                      .let_ (mkOp (.add i64), (.var soAddr, .var p_91.fst, ())) fun p_92 =>
                      .load i32 (.var p_92.fst) fun ld =>
                      .let_ (mkOp (.zext 32 64), (.var ld, ())) fun p_93 =>
                      .let_ (mkOp (.add i64), (.var memBase, .var p_93.fst, ())) fun p_94 =>
                      .let_ (mkOp (.add i64), (.var p_94.fst, .imm 4#64, ())) fun p_95 =>
                      .load i16 (.var p_95.fst) fun ld =>
                      .let_ (mkOp (.zext 16 32), (.var ld, ())) fun p_96 =>
                      .let_ (mkOp (.add i64), (.var p_93.fst, .imm 6#64, ())) fun p_97 =>
                      .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
                        (.var memBase, .var p_97.fst, ()) fun p_98 =>
                      .let_ (mkOp (.add i64), (.var p_93.fst, .imm 7#64, ())) fun p_99 =>
                      .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
                        (.var memBase, .var p_99.fst, ()) fun p_100 =>
                      .let_ (mkOp (.xor i32),
                          (.var p_72.fst, .var p_100.fst, ())) fun p_101 =>
                      .let_ (mkOp (.add i64), (.var p_93.fst, .imm 12#64, ())) fun p_102 =>
                      .let_ (mkOp (.zext 32 64), (.var p_96.fst, ())) fun p_103 =>
                      .let_ (mkOp (.mul i64), (.var p_103.fst, .imm 4#64, ())) fun p_104 =>
                      .let_ (mkOp (.add i64), (.var p_102.fst, .var p_104.fst, ())) fun p_105 =>
                      vgDerivToggleLoopExpr false memBase tqAddr pMark tqCap p_105.fst p_98.fst
                        (fun p_tcnt => .jump Js.fst (.var p_101.fst, .var p_tcnt, ()))
                        p_72.snd.fst))) .nil) fun Js_2 =>
            .let_ (mkOp (.cmp .ugt i32 .bool rfl),
                (.var p_72.snd.snd.snd.fst, .imm 0#32, ())) fun p =>
            .jnz (.var p.fst)
              (.let_ (mkOp (.cmp .ule i32 .bool rfl),
                  (.var p_78.fst, .var p_72.snd.snd.fst, ())) fun p =>
               .jnz (.var p.fst) (.jump Js.fst ()) (.jump Js_2.fst ()))
              (.jump Js_2.fst ())))
        (afterLoop p_72.fst p_72.snd.fst)) .nil)
    fun Js_1 => .jump Js_1.fst (.imm 0#32, .imm 0#64, .imm 0#32, .imm 0#32, ())

private theorem vg_deriv_srcs_base_wp {Γ : Env} (hSpecs : Γ.Sat xorGaussSpecs)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem0 wmem : List UInt8}
    {memBase : BitVec 64} {baseOff roOff tqOff tqCap nb tcnt src : Nat}
    {parity8 : BitVec 8} {mrkCur : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {Js : Cont [i32, i64]} {Q : Post [i32]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hwlen : wmem.length = wmem0.length)
    (hwlt : wmem0.length < 2 ^ 32)
    (hpres0 : ∀ i < roOff + nb, wmem[i]? = wmem0[i]?)
    (hBaseOut : baseOff + 32 * nb ≤ roOff)
    (hroFit : roOff + nb ≤ tqOff)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (htcntLe : tcnt ≤ tqCap)
    (hsrcLt : src < nb)
    (hBaseRow : let k := baseRecK wmem0 baseOff src
      let vs := baseRecVars wmem0 baseOff src
      let rhs := baseRecRhs wmem0 baseOff src
      1 ≤ k ∧ k ≤ 5 ∧ rhs.toNat ≤ 1 ∧ (∀ v ∈ vs, v < s.core.cur_vars) ∧
        XorVarsSound (cnfOfClauses F_cur) vs (rhs == 1#8))
    (hpar8 : parity8.toNat ≤ 1)
    (hxorInit : ∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
      xorMrkSum mrkCur α s.core.cur_vars = (parity8 == 1#8))
    (hmrkLen : mrkCur.length = c.max_vars)
    (hmrkDom : ∀ v < s.core.cur_vars, mrkCur[v]?.getD 0#8 = 0#8 ∨ mrkCur[v]?.getD 0#8 = 1#8)
    (hmrkZeroOut : ∀ v < s.core.cur_vars,
      (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkCur[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, s.core.cur_vars ≤ v → v < c.max_vars → mrkCur[v]? = s.core.mrk[v]?)
    (htqLt : ∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat < s.core.cur_vars)
    (hm : (FullM6HdrMem c ext { s with core := { s.core with mrk := mrkCur } } ⋆
      wasmMemBytes memBase wmem ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, ()) m')
    (hCont : ∀ (parity8' : BitVec 8) (tcnt' : Nat) (mrk' : List (BitVec 8))
      (wmem' : List UInt8) (m' : Mem 64),
      parity8'.toNat ≤ 1 →
      (∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
        xorMrkSum mrk' α s.core.cur_vars = (parity8' == 1#8)) →
      wmem'.length = wmem0.length →
      tcnt' ≤ tqCap →
      (∀ i < tqOff + 4 * tcnt, wmem'[i]? = wmem[i]?) →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (∀ j < tcnt', (rdU32At wmem' (tqOff + 4 * j)).toNat < s.core.cur_vars) →
      mrk'.length = c.max_vars →
      (∀ v < s.core.cur_vars, mrk'[v]?.getD 0#8 = 0#8 ∨ mrk'[v]?.getD 0#8 = 1#8) →
      (∀ v < s.core.cur_vars,
        (∀ j < tcnt', (rdU32At wmem' (tqOff + 4 * j)).toNat ≠ v) → mrk'[v]?.getD 0#8 = 0#8) →
      (∀ v, s.core.cur_vars ≤ v → v < c.max_vars → mrk'[v]? = s.core.mrk[v]?) →
      (FullM6HdrMem c ext { s with core := { s.core with mrk := mrk' } } ⋆
        wasmMemBytes memBase wmem' ⋆ R) m' →
      Js (parity8'.setWidth 32, BitVec.ofNat 64 tcnt', ()) m') :
    wp Γ Q X
      (.let_ (mkOp (.zext 32 64), (.var (BitVec.ofNat 32 src), ())) fun p_89 =>
       .let_ (mkOp (.mul i64), (.var p_89.fst, .imm 32#64, ())) fun p_90 =>
       .let_ (mkOp (.add i64), (.var (BitVec.ofNat 64 baseOff), .var p_90.fst, ())) fun p_91 =>
       .let_ (mkOp (.add i64), (.var p_91.fst, .imm 1#64, ())) fun p_92 =>
       .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
         (.var memBase, .var p_92.fst, ()) fun p_93 =>
       .let_ (mkOp (.add i64), (.var p_91.fst, .imm 2#64, ())) fun p_94 =>
       .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
         (.var memBase, .var p_94.fst, ()) fun p_95 =>
       .let_ (mkOp (.xor i32), (.var (parity8.setWidth 32), .var p_95.fst, ())) fun p_96 =>
       vgDerivBaseToggleLoopExpr memBase (memBase + BitVec.ofNat 64 tqOff) c.pMark
         (BitVec.ofNat 64 tqCap) p_91.fst p_93.fst
         (fun p_tcnt => .jump Js (.var p_96.fst, .var p_tcnt, ()))
         (BitVec.ofNat 64 tcnt)) m := by
  rcases hBaseRow with ⟨_, hkLe5, hrhsLe, hvsLt, hvsSnd⟩
  have hwlen_lt64 : wmem.length < 2 ^ 64 := by omega
  have hrow_fit : baseOff + 32 * src + 32 ≤ roOff := by
    have : 32 * src + 32 ≤ 32 * nb := by omega
    omega
  have hrow_le_w : baseOff + 32 * src + 32 ≤ wmem.length := by omega
  have hrow_off_eq : BitVec.ofNat 64 baseOff + (BitVec.ofNat 32 src).setWidth 64 * 32#64 =
      BitVec.ofNat 64 (baseOff + 32 * src) := by
    have hsrc_lt32 : src < 2 ^ 32 := by omega
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mul_comm]
  have hk_rd_eq : rdU8 wmem (baseOff + 32 * src + 1) = rdU8 wmem0 (baseOff + 32 * src + 1) :=
    rdU8_congr (hpres0 _ (by omega))
  have hrhs_rd_eq : rdU8 wmem (baseOff + 32 * src + 2) = rdU8 wmem0 (baseOff + 32 * src + 2) :=
    rdU8_congr (hpres0 _ (by omega))
  have hk_eq : (rdU8 wmem (baseOff + 32 * src + 1)).toNat = baseRecK wmem0 baseOff src := by
    dsimp only [baseRecK]; rw [hk_rd_eq]
  have hrhs_eq_0 : baseRecRhs wmem baseOff src = baseRecRhs wmem0 baseOff src := by
    dsimp only [baseRecRhs]; rw [hrhs_rd_eq]
  have hvs_eq_0 : baseRecVars wmem baseOff src = baseRecVars wmem0 baseOff src := by
    dsimp only [baseRecVars, baseRecK]
    rw [hk_rd_eq]
    refine List.map_congr_left fun t ht => ?_
    simp only [List.mem_range] at ht
    have ht_lt : t < baseRecK wmem0 baseOff src := ht
    rw [rdU32At_congr fun q hq => hpres0 (baseOff + 32 * src + 12 + 4 * t + q) (by omega)]
  have hk_nat : (BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 1)).toNat).toNat =
      baseRecK wmem0 baseOff src := by
    simp [BitVec.toNat_ofNat, hk_eq]
  have hvsLt_w : ∀ t < (BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 1)).toNat).toNat,
      (rdU32At wmem (baseOff + 32 * src + 12 + 4 * t)).toNat < s.core.cur_vars := by
    intro t ht
    rw [hk_nat] at ht
    rw [rdU32At_congr fun q hq => hpres0 (baseOff + 32 * src + 12 + 4 * t + q) (by omega)]
    exact hvsLt _ (by
      dsimp only [baseRecVars]
      exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
  c0_hfast_nogrp
  rw [hrow_off_eq, bv64_add_nat_eq]
  refine wp_call_vg_rd8 hSpecs (wmem := wmem) (R := FullM6HdrMem c ext
      { s with core := { s.core with mrk := mrkCur } } ⋆ R)
    (by omega) hwlen_lt64 (sep_cast hm (by ac_rfl)) ?_
  c0_hfast_nogrp
  rw [bv64_add_nat_eq]
  refine wp_call_vg_rd8 hSpecs (wmem := wmem) (R := FullM6HdrMem c ext
      { s with core := { s.core with mrk := mrkCur } } ⋆ R)
    (by omega) hwlen_lt64 (sep_cast hm (by ac_rfl)) ?_
  c0_hfast_nogrp
  have hsrcOff : baseOff + 32 * src + 12 +
      4 * (BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 1)).toNat).toNat ≤ wmem0.length := by
    rw [hk_nat]; omega
  have hsrcDisj : baseOff + 32 * src + 12 +
      4 * (BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 1)).toNat).toNat ≤ tqOff := by
    rw [hk_nat]; omega
  have hrhs_8 : BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 2)).toNat =
      (baseRecRhs wmem0 baseOff src).setWidth 32 := by
    rw [← hrhs_eq_0]; dsimp only [baseRecRhs]
    rw [bv32_ofNat_u8]
    congr 1; apply BitVec.eq_of_toNat_eq
    have h256 : (rdU8 wmem (baseOff + 32 * src + 2)).toNat < 256 := (rdU8 _ _).toBitVec.isLt
    simp only [UInt8.toNat_toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h256]
  have hxor_parity : (parity8.setWidth 32 ^^^
      BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 2)).toNat) =
      (parity8 ^^^ baseRecRhs wmem0 baseOff src).setWidth 32 := by
    rw [hrhs_8, bv8_zext32_xor]
  rw [hxor_parity]
  have hmv_ge : s.core.cur_vars ≤ mrkCur.length := by
    rw [hmrkLen]; exact hInv.sparseW.1.core_ok.cur_vars_le
  have htog := xorVarsSound_of_mrkToggle hrhsLe hvsSnd hvsLt mrkCur parity8 hpar8 hmv_ge
    hmrkDom hxorInit
  refine vg_deriv_base_toggle_loop_wp hSpecs hInv hwlen hwlt hpres0 hroFit htqFit htcntLe
    hsrcOff hsrcDisj hvsLt_w hmrkLen hmrkDom hmrkZeroOut hmrkTail htqLt hm hFail ?_
  intro wmemEnd mEnd
  dsimp only
  intro hwEndLen htcntEndLe hwPresInit hwPres0 htqLtEnd hmrkEndLen
    hmrkEndZero hmrkEndTail hmEnd
  t_wp_unfold
  have hsrcVars_eq : List.map (fun t => (rdU32At wmem (baseOff + 32 * src + 12 + 4 * t)).toNat)
      (List.range (BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 1)).toNat).toNat) =
      baseRecVars wmem0 baseOff src := by
    rw [hk_nat, ← hvs_eq_0]; dsimp only [baseRecVars]; rw [← hk_eq]
  have hmrkEnd_eq : List.foldl
      (fun mrk v => if h : v < mrk.length then mrk.set v (mrk[v] ^^^ 1#8) else mrk) mrkCur
      (List.map (fun t => (rdU32At wmem (baseOff + 32 * src + 12 + 4 * t)).toNat)
        (List.range (BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 1)).toNat).toNat)) =
      List.foldl (fun mrk v => if h : v < mrk.length then mrk.set v (mrk[v] ^^^ 1#8) else mrk)
        mrkCur (baseRecVars wmem0 baseOff src) := by
    rw [hsrcVars_eq]
  rw [hmrkEnd_eq] at hmEnd hmrkEndLen hmrkEndZero hmrkEndTail
  exact hCont (parity8 ^^^ baseRecRhs wmem0 baseOff src)
    (tcnt + (BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 1)).toNat).toNat) _
    wmemEnd mEnd htog.2.1 htog.2.2.2 hwEndLen htcntEndLe hwPresInit hwPres0 htqLtEnd
    hmrkEndLen htog.2.2.1 hmrkEndZero hmrkEndTail hmEnd

private theorem vg_deriv_srcs_deriv_wp {Γ : Env} (hSpecs : Γ.Sat xorGaussSpecs)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem0 wmem : List UInt8}
    {memBase : BitVec 64} {roOff soOff outEnd tqOff tqCap nb st tcnt src : Nat}
    {parity8 : BitVec 8} {mrkCur : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {Js : Cont [i32, i64]} {Q : Post [i32]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hwlen : wmem.length = wmem0.length)
    (hwlt : wmem0.length < 2 ^ 32)
    (hpres0 : ∀ i < roOff + nb, wmem[i]? = wmem0[i]?)
    (houtRo : outEnd ≤ roOff)
    (hroFit : roOff + nb ≤ tqOff)
    (hsoEnd : soOff + 4 * st ≤ tqOff)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (htcntLe : tcnt ≤ tqCap)
    (hsLo : nb ≤ src)
    (hsHi : src < nb + st)
    (hDeriv : let sc := (rdU32At wmem (soOff + 4 * (src - nb))).toNat
      DerivStepSound wmem outEnd s.core.cur_vars nb (src - nb) sc F_cur)
    (hpar8 : parity8.toNat ≤ 1)
    (hxorInit : ∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
      xorMrkSum mrkCur α s.core.cur_vars = (parity8 == 1#8))
    (hmrkLen : mrkCur.length = c.max_vars)
    (hmrkDom : ∀ v < s.core.cur_vars, mrkCur[v]?.getD 0#8 = 0#8 ∨ mrkCur[v]?.getD 0#8 = 1#8)
    (hmrkZeroOut : ∀ v < s.core.cur_vars,
      (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkCur[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, s.core.cur_vars ≤ v → v < c.max_vars → mrkCur[v]? = s.core.mrk[v]?)
    (htqLt : ∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat < s.core.cur_vars)
    (hm : (FullM6HdrMem c ext { s with core := { s.core with mrk := mrkCur } } ⋆
      wasmMemBytes memBase wmem ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, ()) m')
    (hCont : ∀ (parity8' : BitVec 8) (tcnt' : Nat) (mrk' : List (BitVec 8))
      (wmem' : List UInt8) (m' : Mem 64),
      parity8'.toNat ≤ 1 →
      (∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
        xorMrkSum mrk' α s.core.cur_vars = (parity8' == 1#8)) →
      wmem'.length = wmem0.length →
      tcnt' ≤ tqCap →
      (∀ i < tqOff + 4 * tcnt, wmem'[i]? = wmem[i]?) →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (∀ j < tcnt', (rdU32At wmem' (tqOff + 4 * j)).toNat < s.core.cur_vars) →
      mrk'.length = c.max_vars →
      (∀ v < s.core.cur_vars, mrk'[v]?.getD 0#8 = 0#8 ∨ mrk'[v]?.getD 0#8 = 1#8) →
      (∀ v < s.core.cur_vars,
        (∀ j < tcnt', (rdU32At wmem' (tqOff + 4 * j)).toNat ≠ v) → mrk'[v]?.getD 0#8 = 0#8) →
      (∀ v, s.core.cur_vars ≤ v → v < c.max_vars → mrk'[v]? = s.core.mrk[v]?) →
      (FullM6HdrMem c ext { s with core := { s.core with mrk := mrk' } } ⋆
        wasmMemBytes memBase wmem' ⋆ R) m' →
      Js (parity8'.setWidth 32, BitVec.ofNat 64 tcnt', ()) m') :
    wp Γ Q X
      (.let_ (mkOp (.zext 32 64), (.var (BitVec.ofNat 32 src), ())) fun p_89 =>
       .let_ (mkOp (.sub i64), (.var p_89.fst, .var (BitVec.ofNat 64 nb), ())) fun p_90 =>
       .let_ (mkOp (.mul i64), (.var p_90.fst, .imm 4#64, ())) fun p_91 =>
       .let_ (mkOp (.add i64), (.var (memBase + BitVec.ofNat 64 soOff), .var p_91.fst, ()))
         fun p_92 =>
       .load i32 (.var p_92.fst) fun ld =>
       .let_ (mkOp (.zext 32 64), (.var ld, ())) fun p_93 =>
       .let_ (mkOp (.add i64), (.var memBase, .var p_93.fst, ())) fun p_94 =>
       .let_ (mkOp (.add i64), (.var p_94.fst, .imm 4#64, ())) fun p_95 =>
       .load i16 (.var p_95.fst) fun ld =>
       .let_ (mkOp (.zext 16 32), (.var ld, ())) fun p_96 =>
       .let_ (mkOp (.add i64), (.var p_93.fst, .imm 6#64, ())) fun p_97 =>
       .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
         (.var memBase, .var p_97.fst, ()) fun p_98 =>
       .let_ (mkOp (.add i64), (.var p_93.fst, .imm 7#64, ())) fun p_99 =>
       .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
         (.var memBase, .var p_99.fst, ()) fun p_100 =>
       .let_ (mkOp (.xor i32), (.var (parity8.setWidth 32), .var p_100.fst, ())) fun p_101 =>
       .let_ (mkOp (.add i64), (.var p_93.fst, .imm 12#64, ())) fun p_102 =>
       .let_ (mkOp (.zext 32 64), (.var p_96.fst, ())) fun p_103 =>
       .let_ (mkOp (.mul i64), (.var p_103.fst, .imm 4#64, ())) fun p_104 =>
       .let_ (mkOp (.add i64), (.var p_102.fst, .var p_104.fst, ())) fun p_105 =>
       vgDerivToggleLoopExpr false memBase (memBase + BitVec.ofNat 64 tqOff) c.pMark
         (BitVec.ofNat 64 tqCap) p_105.fst p_98.fst
         (fun p_tcnt => .jump Js (.var p_101.fst, .var p_tcnt, ()))
         (BitVec.ofNat 64 tcnt)) m := by
  dsimp only [DerivStepSound] at hDeriv
  rcases hDeriv with ⟨_, _, _, hrhsLe, hscEnd, _, hovsLt, hovsSnd⟩
  let sIdx := src - nb
  let sc := (rdU32At wmem (soOff + 4 * sIdx)).toNat
  let nSrcs_s := (rdU16At wmem (sc + 4)).toNat
  let outK_s := derivStepOutK wmem sc
  let rhs_s := derivStepRhs wmem sc
  have hwlen_lt64 : wmem.length < 2 ^ 64 := by omega
  have hsIdx_lt : sIdx < st := by omega
  have hso_fit : soOff + 4 * sIdx + 4 ≤ wmem.length := by omega
  have hsc_end : sc + 12 + 4 * (nSrcs_s + outK_s) ≤ outEnd := hscEnd
  have hsc_le_w : sc + 12 + 4 * (nSrcs_s + outK_s) ≤ wmem.length := by omega
  have hso_addr_eq : (memBase + BitVec.ofNat 64 soOff) +
      ((BitVec.ofNat 32 src).setWidth 64 - BitVec.ofNat 64 nb) * 4#64 =
      memBase + BitVec.ofNat 64 (soOff + 4 * sIdx) := by
    have hsrc_lt32 : src < 2 ^ 32 := by omega
    have hnb_lt64 : nb < 2 ^ 64 := by omega
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [sIdx, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hmul : (src - nb) * 4 = 4 * (src - nb) := Nat.mul_comm _ _
    omega
  have hld_so := load_bytes_u32_deriv (base := memBase) (wmem := wmem)
    (R := FullM6HdrMem c ext { s with core := { s.core with mrk := mrkCur } } ⋆ R)
    hso_fit (Nat.le_of_lt hwlen_lt64) (sep_cast hm (by ac_rfl))
  have hsc_bv64 : (rdU32At wmem (soOff + 4 * sIdx)).setWidth 64 = BitVec.ofNat 64 sc := by
    apply BitVec.eq_of_toNat_eq; simp [sc]
  c0_hfast_nogrp
  rw [hso_addr_eq]
  refine ⟨rdU32At wmem (soOff + 4 * sIdx), hld_so, ?_⟩
  c0_hfast_nogrp
  rw [hsc_bv64, bv64_add_base_eq]
  have hld_nsrcs := load_bytes_u16_deriv (base := memBase) (wmem := wmem) (off := sc + 4)
    (R := FullM6HdrMem c ext { s with core := { s.core with mrk := mrkCur } } ⋆ R)
    (by omega) (Nat.le_of_lt hwlen_lt64) (sep_cast hm (by ac_rfl))
  refine ⟨BitVec.truncate 16 (rdU16At wmem (sc + 4)), hld_nsrcs, ?_⟩
  c0_hfast_nogrp
  rw [bv64_add_nat_eq]
  refine wp_call_vg_rd8 hSpecs (wmem := wmem) (R := FullM6HdrMem c ext
      { s with core := { s.core with mrk := mrkCur } } ⋆ R)
    (by omega) hwlen_lt64 (sep_cast hm (by ac_rfl)) ?_
  c0_hfast_nogrp
  rw [bv64_add_nat_eq]
  refine wp_call_vg_rd8 hSpecs (wmem := wmem) (R := FullM6HdrMem c ext
      { s with core := { s.core with mrk := mrkCur } } ⋆ R)
    (by omega) hwlen_lt64 (sep_cast hm (by ac_rfl)) ?_
  c0_hfast_nogrp
  rw [rdU16At_trunc_zext]
  have hnsrcs_lt32 : (rdU16At wmem (sc + 4)).toNat < 2 ^ 32 :=
    Nat.lt_trans (rdU16At_lt16 wmem (sc + 4)) (by omega)
  have hovOff_eq : BitVec.ofNat 64 sc + 12#64 +
      (rdU16At wmem (sc + 4)).setWidth 64 * 4#64 =
      BitVec.ofNat 64 (sc + 12 + 4 * nSrcs_s) := by
    apply BitVec.eq_of_toNat_eq
    simp [nSrcs_s, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, Nat.mul_comm]
  rw [hovOff_eq]
  have houtK_nat : (BitVec.ofNat 32 (rdU8 wmem (sc + 6)).toNat).toNat = outK_s := by
    simp [outK_s, derivStepOutK, BitVec.toNat_ofNat]
  have hovOff_len : sc + 12 + 4 * nSrcs_s +
      4 * (BitVec.ofNat 32 (rdU8 wmem (sc + 6)).toNat).toNat ≤ wmem0.length := by
    rw [houtK_nat]; omega
  have hovOff_disj : sc + 12 + 4 * nSrcs_s +
      4 * (BitVec.ofNat 32 (rdU8 wmem (sc + 6)).toNat).toNat ≤ tqOff := by
    rw [houtK_nat]; omega
  have hovsLt_w : ∀ t < (BitVec.ofNat 32 (rdU8 wmem (sc + 6)).toNat).toNat,
      (rdU32At wmem (sc + 12 + 4 * nSrcs_s + 4 * t)).toNat < s.core.cur_vars := by
    intro t ht
    rw [houtK_nat] at ht
    exact hovsLt _ (by
      dsimp only [derivStepOutVars]
      exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
  have hrhs_8 : BitVec.ofNat 32 (rdU8 wmem (sc + 7)).toNat = rhs_s.setWidth 32 := by
    dsimp only [rhs_s, derivStepRhs]
    rw [bv32_ofNat_u8]
    congr 1; apply BitVec.eq_of_toNat_eq
    have h256 : (rdU8 wmem (sc + 7)).toNat < 256 := (rdU8 _ _).toBitVec.isLt
    simp only [UInt8.toNat_toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h256]
  have hxor_parity : (parity8.setWidth 32 ^^^ BitVec.ofNat 32 (rdU8 wmem (sc + 7)).toNat) =
      (parity8 ^^^ rhs_s).setWidth 32 := by
    rw [hrhs_8, bv8_zext32_xor]
  rw [hxor_parity]
  have hmv_ge : s.core.cur_vars ≤ mrkCur.length := by
    rw [hmrkLen]; exact hInv.sparseW.1.core_ok.cur_vars_le
  have htog := xorVarsSound_of_mrkToggle hrhsLe hovsSnd hovsLt mrkCur parity8 hpar8 hmv_ge
    hmrkDom hxorInit
  refine vg_deriv_toggle_loop_wp hSpecs false (srcVarsOff := sc + 12 + 4 * nSrcs_s)
    hInv hwlen hwlt hpres0 hroFit htqFit htcntLe hovOff_len hovOff_disj hovsLt_w
    hmrkLen hmrkDom hmrkZeroOut hmrkTail htqLt hm hFail ?_
  intro wmemEnd mEnd
  dsimp only
  intro hwEndLen htcntEndLe hwPresInit hwPres0 htqLtEnd hmrkEndLen
    hmrkEndZero hmrkEndTail hmEnd
  t_wp_unfold
  have hovs_eq : List.map (fun t => (rdU32At wmem (sc + 12 + 4 * nSrcs_s + 4 * t)).toNat)
      (List.range (BitVec.ofNat 32 (rdU8 wmem (sc + 6)).toNat).toNat) =
      derivStepOutVars wmem sc := by
    rw [houtK_nat]; rfl
  rw [hovs_eq] at hmEnd hmrkEndLen hmrkEndZero hmrkEndTail
  exact hCont (parity8 ^^^ rhs_s)
    (tcnt + (BitVec.ofNat 32 (rdU8 wmem (sc + 6)).toNat).toNat) _
    wmemEnd mEnd htog.2.1 htog.2.2.2 hwEndLen htcntEndLe hwPresInit hwPres0 htqLtEnd
    hmrkEndLen htog.2.2.1 hmrkEndZero hmrkEndTail hmEnd

private theorem vg_deriv_srcs_loop_wp {Γ : Env} (hSpecs : Γ.Sat xorGaussSpecs)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem0 wmemInit : List UInt8}
    {memBase : BitVec 64} {baseOff roOff soOff outEnd tqOff tqCap nb st scOff nSrcs : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    {afterLoop : Val i32 → Val i64 → Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hwlen : wmemInit.length = wmem0.length)
    (hwlt : wmem0.length < 2 ^ 32)
    (hpres0 : ∀ i < roOff + nb, wmemInit[i]? = wmem0[i]?)
    (hPool : XorRowPoolInv wmemInit baseOff roOff soOff outEnd s.core.cur_vars nb st F_cur)
    (hBaseRow : ∀ b < nb, (rdU8 wmem0 (roOff + b)).toNat = 1 →
      1 ≤ baseRecK wmem0 baseOff b ∧ baseRecK wmem0 baseOff b ≤ 5 ∧
      (baseRecRhs wmem0 baseOff b).toNat ≤ 1 ∧
      (∀ v ∈ baseRecVars wmem0 baseOff b, v < s.core.cur_vars) ∧
      XorVarsSound (cnfOfClauses F_cur) (baseRecVars wmem0 baseOff b)
        (baseRecRhs wmem0 baseOff b == 1#8))
    (hBaseOut : baseOff + 32 * nb ≤ outEnd)
    (houtRo : outEnd ≤ roOff)
    (hroSo : roOff + nb + st ≤ soOff)
    (hsoTq : soOff + 4 * st ≤ tqOff)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (hscSrcs : scOff + 12 + 4 * nSrcs ≤ outEnd)
    (hnSrcsLt : nSrcs < 2 ^ 16)
    (hOutId : nb + st < 2 ^ 32)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmemInit ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, ()) m')
    (hAfter : ∀ (parity8 : BitVec 8) (tcnt : Nat) (mrkEnd : List (BitVec 8))
      (wmemEnd : List UInt8) (mEnd : Mem 64),
      parity8.toNat ≤ 1 →
      (∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
        xorMrkSum mrkEnd α s.core.cur_vars = (parity8 == 1#8)) →
      wmemEnd.length = wmem0.length →
      tcnt ≤ tqCap →
      (∀ i < tqOff, wmemEnd[i]? = wmemInit[i]?) →
      (∀ i < roOff + nb, wmemEnd[i]? = wmem0[i]?) →
      (∀ j < tcnt, (rdU32At wmemEnd (tqOff + 4 * j)).toNat < s.core.cur_vars) →
      mrkEnd.length = c.max_vars →
      (∀ v < s.core.cur_vars,
        (∀ j < tcnt, (rdU32At wmemEnd (tqOff + 4 * j)).toNat ≠ v) → mrkEnd[v]?.getD 0#8 = 0#8) →
      (∀ v, s.core.cur_vars ≤ v → v < c.max_vars → mrkEnd[v]? = s.core.mrk[v]?) →
      (FullM6HdrMem c ext { s with core := { s.core with mrk := mrkEnd } } ⋆
        wasmMemBytes memBase wmemEnd ⋆ R) mEnd →
      wp Γ Q X (afterLoop (parity8.setWidth 32) (BitVec.ofNat 64 tcnt)) mEnd) :
    wp Γ Q X
      (vgDerivSrcsLoopExpr memBase (BitVec.ofNat 64 baseOff) (memBase + BitVec.ofNat 64 roOff)
        (memBase + BitVec.ofNat 64 soOff) (memBase + BitVec.ofNat 64 tqOff)
        (BitVec.ofNat 64 tqCap) c.pMark (BitVec.ofNat 64 nb) (BitVec.ofNat 64 scOff)
        (BitVec.ofNat 32 nSrcs) (BitVec.ofNat 32 (nb + st)) afterLoop) m := by
  have hcm := hInv.sparseW.1.core_ok.cur_vars_le
  have hmrk0_len : s.core.mrk.length = c.max_vars := hInv.sparseW.1.core_ok.mrk_len
  have hmrk0_zero : ∀ v < s.core.cur_vars, s.core.mrk[v]?.getD 0#8 = 0#8 := fun v hv =>
    hInv.sparseW.2.2.1.1 v (Nat.lt_of_lt_of_le hv hcm)
  let St : Type := { p : Nat × BitVec 8 × Nat × BitVec 32 × List (BitVec 8) × List UInt8 //
    p.1 ≤ nSrcs ∧ p.2.1.toNat ≤ 1 ∧ p.2.2.1 ≤ tqCap ∧ p.2.2.2.2.2.length = wmem0.length ∧
    (∀ i < tqOff, p.2.2.2.2.2[i]? = wmemInit[i]?) ∧
    (∀ i < roOff + nb, p.2.2.2.2.2[i]? = wmem0[i]?) ∧
    (∀ j < p.2.2.1, (rdU32At p.2.2.2.2.2 (tqOff + 4 * j)).toNat < s.core.cur_vars) ∧
    p.2.2.2.2.1.length = c.max_vars ∧
    (∀ v < s.core.cur_vars,
      p.2.2.2.2.1[v]?.getD 0#8 = 0#8 ∨ p.2.2.2.2.1[v]?.getD 0#8 = 1#8) ∧
    (∀ v < s.core.cur_vars,
      (∀ j < p.2.2.1, (rdU32At p.2.2.2.2.2 (tqOff + 4 * j)).toNat ≠ v) →
      p.2.2.2.2.1[v]?.getD 0#8 = 0#8) ∧
    (∀ v, s.core.cur_vars ≤ v → v < c.max_vars → p.2.2.2.2.1[v]? = s.core.mrk[v]?) ∧
    ∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
      xorMrkSum p.2.2.2.2.1 α s.core.cur_vars = (p.2.1 == 1#8) }
  unfold vgDerivSrcsLoopExpr
  refine wp_while_state (α := St)
    (fun st => (st.1.2.1.setWidth 32, BitVec.ofNat 64 st.1.2.2.1, st.1.2.2.2.1,
      BitVec.ofNat 32 st.1.1, ()))
    (fun st => nSrcs - st.1.1)
    (fun st m' => (FullM6HdrMem c ext { s with core := { s.core with mrk := st.1.2.2.2.2.1 } } ⋆
      wasmMemBytes memBase st.1.2.2.2.2.2 ⋆ R) m')
    ?_ ?_
  · intro J hJ
    t_wp_unfold
    have hs_eq : { s with core := { s.core with mrk := s.core.mrk } } = s := by
      cases s with | mk core scratch => cases core; rfl
    have hm_w : (FullM6HdrMem c ext { s with core := { s.core with mrk := s.core.mrk } } ⋆
        wasmMemBytes memBase wmemInit ⋆ R) m := by simpa [hs_eq] using hm
    exact hJ ⟨(0, 0#8, 0, 0#32, s.core.mrk, wmemInit), Nat.zero_le _, by simp, Nat.zero_le _,
      hwlen, fun _ _ => rfl, hpres0, fun j (hj : j < 0) => absurd hj (Nat.not_lt_zero _),
      hmrk0_len, fun v hv => Or.inl (hmrk0_zero v hv), fun v hv _ => hmrk0_zero v hv,
      fun _ _ _ => rfl, fun α _ => by simp [xorMrkSum_zero α hmrk0_zero]⟩ m hm_w
  · rintro J ⟨⟨si, parity8, tcnt, prevSrc, mrkCur, wmemCur⟩,
        hsiLe, hpar8, htcntLe, hwCurLen, hwPresTq, hwPres0, htqLt, hmrkLen, hmrkDom,
        hmrkZeroOut, hmrkTail, hxorCur⟩ m' hm' ih
    dsimp only at *
    have hsi_lt32 : si < 2 ^ 32 := by omega
    have hnSrcs_lt32 : nSrcs < 2 ^ 32 := by omega
    have hwCur_lt32 : wmemCur.length < 2 ^ 32 := by rw [hwCurLen]; exact hwlt
    have hwCur_lt64 : wmemCur.length < 2 ^ 64 := Nat.lt_trans hwCur_lt32 (by decide)
    t_wp_unfold
    refine ⟨fun hsi_bv => ?_, fun hsi_bv => ?_⟩
    · have hsi_lt : si < nSrcs := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hsi_lt32, Nat.mod_eq_of_lt hnSrcs_lt32] at hsi_bv
        exact hsi_bv
      have hsrcAddr_eq : BitVec.ofNat 64 scOff + 12#64 +
          (BitVec.ofNat 32 si).setWidth 64 * 4#64 =
          BitVec.ofNat 64 (scOff + 12 + 4 * si) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mul_comm]
      have hsrcAddr_fit : scOff + 12 + 4 * si + 4 ≤ wmemCur.length := by
        rw [hwCurLen]; omega
      c0_hfast_nogrp
      rw [hsrcAddr_eq]
      refine wp_call_vg_rd32 hSpecs (wmem := wmemCur) (R := FullM6HdrMem c ext
          { s with core := { s.core with mrk := mrkCur } } ⋆ R)
        hsrcAddr_fit hwCur_lt64 (sep_cast hm' (by ac_rfl)) ?_
      refine wp_join_group (fun _ m_ => m_ = m') ?_ fun JsFail hJsFail => ?_
      · rintro _ _ _ rfl
        have htc4 : 4 * tcnt ≤ 4 * tqCap := Nat.mul_le_mul_left 4 htcntLe
        have htq_w : tqOff + 4 * tcnt ≤ wmemCur.length := by rw [hwCurLen]; omega
        refine vg_clear_marks_deriv_step hSpecs hInv hwCurLen hwPres0 hwCur_lt32 htq_w
          hmrkLen hmrkZeroOut hmrkTail htqLt hm' fun wmem'' m'' hw'' hpres'' hm'' =>
          hFail wmem'' m'' hw'' hpres'' hm''
      · t_wp_unfold
        let srcBv := rdU32At wmemCur (scOff + 12 + 4 * si)
        let src := srcBv.toNat
        have hsrc_lt32 : src < 2 ^ 32 := srcBv.isLt
        refine ⟨fun hge => hJsFail () m' rfl, fun hlt_bv => ?_⟩
        have hsrc_lt_out : src < nb + st := by
          simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hOutId] at hlt_bv
          change ¬ (nb + st ≤ src) at hlt_bv
          omega
        refine wp_join_group (fun _ m_ => m_ = m') ?_ fun JsOrd hJsOrd => ?_
        · rintro _ _ m_ hmEq; subst m_
          c0_hfast_nogrp
          have hro_addr_eq : (memBase + BitVec.ofNat 64 roOff) + srcBv.setWidth 64 =
              memBase + BitVec.ofNat 64 (roOff + src) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            simp [src, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          have h64 : roOff + src < 2 ^ 64 := by omega
          have hro_in : (BitVec.ofNat 64 (roOff + src)).toNat < wmemCur.length := by
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
            rw [hwCurLen]; omega
          have hld_ro := loadVal_bytes_u8_bv (base := memBase) (bs := wmemCur)
            (R := FullM6HdrMem c ext { s with core := { s.core with mrk := mrkCur } } ⋆ R)
            hro_in (Nat.le_of_lt hwCur_lt64) (sep_cast hm' (by ac_rfl))
          rw [hro_addr_eq]
          refine ⟨(rdU8 wmemCur (BitVec.ofNat 64 (roOff + src)).toNat).toBitVec, hld_ro, ?_⟩
          c0_hfast_nogrp
          · exact hJsFail () m' rfl
          · have hnat := congrArg BitVec.toNat
              (by assumption : BitVec.setWidth 32
                (rdU8 wmemCur ((roOff + src) % 2 ^ 64)).toBitVec = 1#32)
            simp only [Nat.mod_eq_of_lt h64, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hnat
            have h32 : (rdU8 wmemCur (roOff + src)).toNat < 2 ^ 32 :=
              Nat.lt_trans (rdU8 _ _).toBitVec.isLt (by decide)
            have hro_eq1 : (rdU8 wmemCur (roOff + src)).toNat = 1 := by
              simpa [UInt8.toNat_toBitVec, Nat.mod_eq_of_lt h32] using hnat
            let InvNext : Tup Val [i32, i64] → Mem 64 → Prop := fun xs mNext =>
              ∃ (parity8' : BitVec 8) (tcnt' : Nat) (mrk' : List (BitVec 8)) (wmem' : List UInt8),
                xs = (parity8'.setWidth 32, BitVec.ofNat 64 tcnt', ()) ∧
                parity8'.toNat ≤ 1 ∧
                (∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
                  xorMrkSum mrk' α s.core.cur_vars = (parity8' == 1#8)) ∧
                wmem'.length = wmem0.length ∧ tcnt' ≤ tqCap ∧
                (∀ i < tqOff + 4 * tcnt, wmem'[i]? = wmemCur[i]?) ∧
                (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) ∧
                (∀ j < tcnt', (rdU32At wmem' (tqOff + 4 * j)).toNat < s.core.cur_vars) ∧
                mrk'.length = c.max_vars ∧
                (∀ v < s.core.cur_vars, mrk'[v]?.getD 0#8 = 0#8 ∨ mrk'[v]?.getD 0#8 = 1#8) ∧
                (∀ v < s.core.cur_vars,
                  (∀ j < tcnt', (rdU32At wmem' (tqOff + 4 * j)).toNat ≠ v) →
                  mrk'[v]?.getD 0#8 = 0#8) ∧
                (∀ v, s.core.cur_vars ≤ v → v < c.max_vars → mrk'[v]? = s.core.mrk[v]?) ∧
                (FullM6HdrMem c ext { s with core := { s.core with mrk := mrk' } } ⋆
                  wasmMemBytes memBase wmem' ⋆ R) mNext
            refine wp_join_group InvNext ?_ fun JsNext hJsNext => ?_
            · rintro _ xs mNext ⟨p8', tc', mrk', wmem', rfl, hp8', hxor', hwLen', htcLe',
                hwPresC', hwPres0', htqLt', hmLen', hmDom', hmZ', hmT', hmNext⟩
              c0_hfast_nogrp
              have hsi_succ : BitVec.ofNat 32 si + 1#32 = BitVec.ofNat 32 (si + 1) := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
              rw [hsi_succ]
              have hwPresTq' : ∀ i < tqOff, wmem'[i]? = wmemInit[i]? := fun i hi =>
                (hwPresC' i (by omega)).trans (hwPresTq i hi)
              let st' : St := ⟨(si + 1, p8', tc', srcBv, mrk', wmem'),
                by omega, hp8', htcLe', hwLen', hwPresTq', hwPres0', htqLt',
                hmLen', hmDom', hmZ', hmT', hxor'⟩
              exact ih st' mNext (by dsimp [st']; omega) hmNext
            · have hsrc_bv_eq : srcBv = BitVec.ofNat 32 src := by
                apply BitVec.eq_of_toNat_eq; simp [src]
              have hPoolCur : XorRowPoolInv wmemCur baseOff roOff soOff outEnd
                  s.core.cur_vars nb st F_cur :=
                xorRowPoolInv_congr hPool hBaseOut houtRo
                  (fun i hi => hwPresTq i (by omega))
                  (fun s' hs' k hk => hwPresTq _ (by omega))
              have hCont' : ∀ (p8' : BitVec 8) (tc' : Nat) (mrk' : List (BitVec 8))
                  (wmem' : List UInt8) (mNext : Mem 64),
                  p8'.toNat ≤ 1 →
                  (∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
                    xorMrkSum mrk' α s.core.cur_vars = (p8' == 1#8)) →
                  wmem'.length = wmem0.length → tc' ≤ tqCap →
                  (∀ i < tqOff + 4 * tcnt, wmem'[i]? = wmemCur[i]?) →
                  (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
                  (∀ j < tc', (rdU32At wmem' (tqOff + 4 * j)).toNat < s.core.cur_vars) →
                  mrk'.length = c.max_vars →
                  (∀ v < s.core.cur_vars, mrk'[v]?.getD 0#8 = 0#8 ∨ mrk'[v]?.getD 0#8 = 1#8) →
                  (∀ v < s.core.cur_vars,
                    (∀ j < tc', (rdU32At wmem' (tqOff + 4 * j)).toNat ≠ v) →
                    mrk'[v]?.getD 0#8 = 0#8) →
                  (∀ v, s.core.cur_vars ≤ v → v < c.max_vars → mrk'[v]? = s.core.mrk[v]?) →
                  (FullM6HdrMem c ext { s with core := { s.core with mrk := mrk' } } ⋆
                    wasmMemBytes memBase wmem' ⋆ R) mNext →
                  JsNext (p8'.setWidth 32, BitVec.ofNat 64 tc', ()) mNext :=
                fun p8' tc' mrk' wmem' mNext a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
                  hJsNext _ mNext ⟨p8', tc', mrk', wmem', rfl, a1, a2, a3, a4, a5, a6, a7,
                    a8, a9, a10, a11, a12⟩
              rw [wp]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, Ty.hasFloat, ite_false]
              refine ⟨by decide, ?_⟩
              rw [wp]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp]
              rw [wp]; dsimp only [Arg.val]
              refine ⟨fun hlt_nb => ?_, fun hge_nb => ?_⟩
              · have hsrc_bv' : rdU32At wmemCur (scOff + 12 + 4 * si) = BitVec.ofNat 32 src :=
                  hsrc_bv_eq
                have hsrc_lt_nb : src < nb := by
                  change (BitVec.setWidth 64
                    (rdU32At wmemCur (scOff + 12 + 4 * si))).ult
                      (BitVec.ofNat 64 nb) = true at hlt_nb
                  rw [hsrc_bv'] at hlt_nb
                  have hnb64 : nb < 2 ^ 64 := by omega
                  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth,
                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsrc_lt32,
                    Nat.mod_eq_of_lt hnb64] at hlt_nb
                  simpa [Nat.mod_eq_of_lt (by omega : src < 2 ^ 64)] using hlt_nb
                have hro_eq1_0 : (rdU8 wmem0 (roOff + src)).toNat = 1 := by
                  rw [← rdU8_congr (hwPres0 (roOff + src) (by omega))]; exact hro_eq1
                rw [hsrc_bv']
                exact vg_deriv_srcs_base_wp hSpecs hInv hwCurLen hwlt hwPres0
                  (by omega) (by omega) htqFit htcntLe hsrc_lt_nb
                  (hBaseRow src hsrc_lt_nb hro_eq1_0)
                  hpar8 hxorCur hmrkLen hmrkDom hmrkZeroOut hmrkTail htqLt hm' hFail hCont'
              · have hsrc_bv' : rdU32At wmemCur (scOff + 12 + 4 * si) = BitVec.ofNat 32 src :=
                  hsrc_bv_eq
                have hnb_le_src : nb ≤ src := by
                  change (BitVec.setWidth 64
                    (rdU32At wmemCur (scOff + 12 + 4 * si))).ult
                      (BitVec.ofNat 64 nb) = false at hge_nb
                  rw [hsrc_bv'] at hge_nb
                  have hnb64 : nb < 2 ^ 64 := by omega
                  simp only [BitVec.ult, decide_eq_false_iff_not,
                    BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt hsrc_lt32,
                    Nat.mod_eq_of_lt hnb64] at hge_nb
                  omega
                have hDeriv_s := (hPoolCur.2 (src - nb) (by omega)).2
                rw [hsrc_bv']
                exact vg_deriv_srcs_deriv_wp hSpecs hInv hwCurLen hwlt hwPres0 houtRo
                  (by omega) hsoTq htqFit htcntLe hnb_le_src hsrc_lt_out hDeriv_s
                  hpar8 hxorCur hmrkLen hmrkDom hmrkZeroOut hmrkTail htqLt hm' hFail hCont'
        · t_wp_unfold
          exact ⟨fun _ => ⟨fun _ => hJsFail () m' rfl, fun _ => hJsOrd () m' rfl⟩,
            fun _ => hJsOrd () m' rfl⟩
    · have hsi_ge : nSrcs ≤ si := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hsi_lt32, Nat.mod_eq_of_lt hnSrcs_lt32] at hsi_bv
        omega
      have hsi_eq : si = nSrcs := Nat.le_antisymm hsiLe hsi_ge
      subst hsi_eq
      exact hAfter parity8 tcnt mrkCur wmemCur m' hpar8 hxorCur hwCurLen htcntLe hwPresTq
        hwPres0 htqLt hmrkLen hmrkZeroOut hmrkTail hm'

private theorem vg_deriv_outer_tail_wp {Γ : Env} (hSpecs : Γ.Sat xorGaussSpecs)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem0 wmem1 : List UInt8}
    {memBase : BitVec 64} {baseOff roOff soOff outEnd tqOff tqCap nb ns st scOff : Nat}
    {nSrcs outK : Nat} {rhs8 : BitVec 8} {proven : BitVec 32}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    {Js : Cont [i32, i64, i64]} {Q : Post [i32]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hw1Len : wmem1.length = wmem0.length)
    (hwlt : wmem0.length < 2 ^ 32)
    (hpres0 : ∀ i < roOff + nb, wmem1[i]? = wmem0[i]?)
    (hPool1 : XorRowPoolInv wmem1 baseOff roOff soOff outEnd s.core.cur_vars nb st F_cur)
    (hsoSt : (rdU32At wmem1 (soOff + 4 * st)).toNat = scOff)
    (hBaseRow : ∀ b < nb, (rdU8 wmem0 (roOff + b)).toNat = 1 →
      1 ≤ baseRecK wmem0 baseOff b ∧ baseRecK wmem0 baseOff b ≤ 5 ∧
      (baseRecRhs wmem0 baseOff b).toNat ≤ 1 ∧
      (∀ v ∈ baseRecVars wmem0 baseOff b, v < s.core.cur_vars) ∧
      XorVarsSound (cnfOfClauses F_cur) (baseRecVars wmem0 baseOff b)
        (baseRecRhs wmem0 baseOff b == 1#8))
    (hBaseOut : baseOff + 32 * nb ≤ outEnd)
    (houtRo : outEnd ≤ roOff)
    (hroSo : roOff + nb + ns ≤ soOff)
    (hsoTq : soOff + 4 * ns ≤ tqOff)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (hstLt : st < ns)
    (hIdEq : (rdU32At wmem1 scOff).toNat = nb + st)
    (hnSrcs : 1 ≤ nSrcs) (hnSrcsEq : (rdU16At wmem1 (scOff + 4)).toNat = nSrcs)
    (houtKLe : outK ≤ 8) (houtKEq : derivStepOutK wmem1 scOff = outK)
    (hrhsLe : rhs8.toNat ≤ 1) (hrhsEq : derivStepRhs wmem1 scOff = rhs8)
    (hscEnd : scOff + 12 + 4 * (nSrcs + outK) ≤ outEnd)
    (hProv : proven = 0#32 ∨ proven = 1#32)
    (hProvU : proven = 1#32 → ∃ s0 < st,
      let sc0 := (rdU32At wmem1 (soOff + 4 * s0)).toNat
      derivStepOutK wmem1 sc0 = 0 ∧ derivStepRhs wmem1 sc0 = 1#8 ∧
        (cnfOfClauses F_cur).Unsat)
    (hm1 : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem1 ⋆ R) m1)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, ()) m')
    (hNext : ∀ (proven' : BitVec 32) (wmemNext : List UInt8) (mNext : Mem 64),
      proven' = 0#32 ∨ proven' = 1#32 →
      wmemNext.length = wmem0.length →
      (∀ i < roOff + nb, wmemNext[i]? = wmem0[i]?) →
      XorRowPoolInv wmemNext baseOff roOff soOff outEnd s.core.cur_vars nb (st + 1) F_cur →
      (proven' = 1#32 → ∃ s0 < st + 1,
        let sc0 := (rdU32At wmemNext (soOff + 4 * s0)).toNat
        derivStepOutK wmemNext sc0 = 0 ∧ derivStepRhs wmemNext sc0 = 1#8 ∧
          (cnfOfClauses F_cur).Unsat) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmemNext ⋆ R) mNext →
      Js (proven', BitVec.ofNat 64 (scOff + (12 + 4 * (nSrcs + outK))),
        BitVec.ofNat 64 (st + 1), ()) mNext) :
    wp Γ Q X
      (vgDerivSrcsLoopExpr memBase (BitVec.ofNat 64 baseOff) (memBase + BitVec.ofNat 64 roOff)
        (memBase + BitVec.ofNat 64 soOff) (memBase + BitVec.ofNat 64 tqOff)
        (BitVec.ofNat 64 tqCap) c.pMark (BitVec.ofNat 64 nb) (BitVec.ofNat 64 scOff)
        (BitVec.ofNat 32 nSrcs) (BitVec.ofNat 32 (nb + st))
        fun p_par p_tcnt =>
          .let_ (mkOp (.cmp .ne i32 .bool rfl), (.var p_par, .var (rhs8.setWidth 32), ()))
            fun p_74 =>
          .jnz (.var p_74.fst)
            (.call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
              (.var c.pMark, .var (memBase + BitVec.ofNat 64 tqOff), .var p_tcnt, ())
              fun (_ : Tup Val []) => .ret (.imm 0#32, ()))
            (.let_ (mkOp (.add i64), (.var (BitVec.ofNat 64 scOff), .imm 12#64, ())) fun p_75 =>
             .let_ (mkOp (.zext 32 64), (.var (BitVec.ofNat 32 nSrcs), ())) fun p_76 =>
             .let_ (mkOp (.mul i64), (.var p_76.fst, .imm 4#64, ())) fun p_77 =>
             .let_ (mkOp (.add i64), (.var p_75.fst, .var p_77.fst, ())) fun p_78 =>
             vgDerivOutLoopExpr memBase (memBase + BitVec.ofNat 64 tqOff) c.pMark p_tcnt
               p_78.fst (BitVec.ofNat 32 outK) c.pVals (BitVec.ofNat 64 s.core.cur_vars)
               (vgDerivCheckZeroLoopExpr (memBase + BitVec.ofNat 64 tqOff) c.pMark p_tcnt
                 (.let_ (mkOp (.zext 32 64), (.var (BitVec.ofNat 32 (nb + st)), ())) fun p =>
                  .let_ (mkOp (.add i64),
                      (.var (memBase + BitVec.ofNat 64 roOff), .var p.fst, ())) fun p =>
                  .let_ (mkOp (.trunc 32 8), (.imm 1#32, ())) fun p_82 =>
                  .store (t := i8) (.var p_82.fst) (.var p.fst)
                    (.group (fun _Js_4 =>
                       .cons (fun (p : Tup Val [i32]) =>
                         .let_ (mkOp (.add i64),
                             (.var (BitVec.ofNat 64 scOff),
                               .var (BitVec.ofNat 64 (12 + 4 * (nSrcs + outK))), ())) fun p_83 =>
                         .let_ (mkOp (.add i64),
                             (.var (BitVec.ofNat 64 st), .imm 1#64, ())) fun p_84 =>
                         .jump Js (.var p.fst, .var p_83.fst, .var p_84.fst, ())) .nil)
                     fun Js_4 =>
                     .let_ (mkOp (.cmp .eq i32 .bool rfl),
                         (.var (BitVec.ofNat 32 outK), .imm 0#32, ())) fun p =>
                     .jnz (.var p.fst)
                       (.let_ (mkOp (.cmp .eq i32 .bool rfl),
                           (.var (rhs8.setWidth 32), .imm 1#32, ())) fun p =>
                        .jnz (.var p.fst)
                          (.jump Js_4.fst (.imm 1#32, ()))
                          (.jump Js_4.fst (.var proven, ())))
                       (.jump Js_4.fst (.var proven, ()))))))) m1 := by
  have hnSrcsLt : nSrcs < 2 ^ 16 := by
    rw [← hnSrcsEq]; exact rdU16At_lt16 wmem1 (scOff + 4)
  have hOutId : nb + st < 2 ^ 32 := by omega
  have hw1_lt64 : wmem1.length < 2 ^ 64 := by omega
  refine vg_deriv_srcs_loop_wp hSpecs hInv hw1Len hwlt hpres0 hPool1 hBaseRow hBaseOut houtRo
    (by omega) (by omega) htqFit (by omega) hnSrcsLt hOutId hm1 hFail ?_
  intro parity8 tcnt mrkSrcs wmemS mS hpar8 hxorS hwSLen htcntLe hwPresTq hwPres0 htqLtS
    hmrkLenS hmrkZeroS hmrkTailS hmS
  have hPoolS : XorRowPoolInv wmemS baseOff roOff soOff outEnd s.core.cur_vars nb st F_cur :=
    xorRowPoolInv_congr hPool1 hBaseOut houtRo
      (fun i hi => hwPresTq i (by omega))
      (fun s0 hs0 k hk => hwPresTq _ (by omega))
  have hsoSt_S : (rdU32At wmemS (soOff + 4 * st)).toNat = scOff := by
    rw [rdU32At_congr fun k hk => hwPresTq _ (by omega)]; exact hsoSt
  have hProvU_S : proven = 1#32 → ∃ s0 < st,
      let sc0 := (rdU32At wmemS (soOff + 4 * s0)).toNat
      derivStepOutK wmemS sc0 = 0 ∧ derivStepRhs wmemS sc0 = 1#8 ∧
        (cnfOfClauses F_cur).Unsat := by
    intro hpr
    rcases hProvU hpr with ⟨s0, hs0, hok0, hrhs0, hunsat⟩
    have hso0 : (rdU32At wmemS (soOff + 4 * s0)).toNat =
        (rdU32At wmem1 (soOff + 4 * s0)).toNat := by
      rw [rdU32At_congr fun k hk => hwPresTq _ (by omega)]
    have hsc0_end : (rdU32At wmem1 (soOff + 4 * s0)).toNat + 12 +
        4 * ((rdU16At wmem1 ((rdU32At wmem1 (soOff + 4 * s0)).toNat + 4)).toNat +
          derivStepOutK wmem1 (rdU32At wmem1 (soOff + 4 * s0)).toNat) ≤ outEnd :=
      (hPool1.2 s0 hs0).2.2.2.2.2.1
    refine ⟨s0, hs0, ?_, ?_, hunsat⟩
    · dsimp only [derivStepOutK] at hok0 ⊢
      rw [hso0, rdU8_congr (hwPresTq _ (by omega))]; exact hok0
    · dsimp only [derivStepRhs] at hrhs0 ⊢
      rw [hso0, rdU8_congr (hwPresTq _ (by omega))]; exact hrhs0
  have hIdS : (rdU32At wmemS scOff).toNat = nb + st := by
    rw [rdU32At_congr fun k hk => hwPresTq _ (by omega)]; exact hIdEq
  have hnSrcsS : (rdU16At wmemS (scOff + 4)).toNat = nSrcs := by
    rw [rdU16At_congr fun k hk => hwPresTq _ (by omega)]; exact hnSrcsEq
  have houtKS : derivStepOutK wmemS scOff = outK := by
    dsimp only [derivStepOutK] at houtKEq ⊢
    rw [rdU8_congr (hwPresTq _ (by omega))]; exact houtKEq
  have hrhsS : derivStepRhs wmemS scOff = rhs8 := by
    dsimp only [derivStepRhs] at hrhsEq ⊢
    rw [rdU8_congr (hwPresTq _ (by omega))]; exact hrhsEq
  c0_hfast_nogrp
  · have htc_w : tqOff + 4 * tcnt ≤ wmemS.length := by
      rw [hwSLen]; have : 4 * tcnt ≤ 4 * tqCap := Nat.mul_le_mul_left 4 htcntLe; omega
    have hwSLt : wmemS.length < 2 ^ 32 := by rw [hwSLen]; exact hwlt
    exact vg_clear_marks_deriv_step hSpecs hInv hwSLen hwPres0 hwSLt htc_w hmrkLenS hmrkZeroS
      hmrkTailS htqLtS hmS fun wmem'' m'' hw'' hpres'' hm'' => hFail wmem'' m'' hw'' hpres'' hm''
  · have hpar_eq : parity8 = rhs8 := by
      have hne := (by assumption : parity8.setWidth 32 = rhs8.setWidth 32)
      apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat hne
      simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : parity8.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : rhs8.toNat < 2 ^ 32)] at h1
      exact h1
    subst parity8
    have hovOff_eq : BitVec.ofNat 64 scOff + 12#64 +
        (BitVec.ofNat 32 nSrcs).setWidth 64 * 4#64 =
        BitVec.ofNat 64 (scOff + 12 + 4 * nSrcs) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mul_comm]
    rw [hovOff_eq]
    have hovEnd : scOff + 12 + 4 * nSrcs + 4 * (BitVec.ofNat 32 outK).toNat ≤ wmem0.length := by
      simp [BitVec.toNat_ofNat]; omega
    have htqEndS : tqOff + 4 * tcnt ≤ wmem0.length := by
      have : 4 * tcnt ≤ 4 * tqCap := Nat.mul_le_mul_left 4 htcntLe; omega
    refine vg_deriv_out_loop_wp hSpecs hInv hwSLen hwlt hwPres0 htqEndS htqLtS hovEnd hrhsLe
      hmrkLenS hmrkZeroS hmrkTailS hxorS hmS hFail ?_
    intro mrkAfter mAfter
    dsimp only
    intro hpairOvs hovsLt hmrkAfterLen hmrkAfterZero hmrkAfterTail hxorAfter hmAfter
    refine vg_deriv_check_zero_loop_wp hSpecs hInv hwSLen hwlt hwPres0 htqEndS htqLtS
      hmrkAfterLen hmrkAfterZero hmrkAfterTail hmAfter hFail ?_
    intro mZero rfl hmrkZeroAll hmZero
    have hovsSnd : XorVarsSound (cnfOfClauses F_cur)
        (List.map (fun oi => (rdU32At wmemS (scOff + 12 + 4 * nSrcs + 4 * oi)).toNat)
          (List.range (BitVec.ofNat 32 outK).toNat)) (rhs8 == 1#8) :=
      xorVarsSound_of_mrkZero hmrkZeroAll hxorAfter
    have hok32 : outK < 2 ^ 32 := by omega
    have hok_bv : (BitVec.ofNat 32 outK).toNat = outK := by simp [BitVec.toNat_ofNat]
    rw [hok_bv] at hpairOvs hovsLt hovsSnd
    c0_hfast_nogrp
    have hro_addr_eq : memBase + BitVec.ofNat 64 roOff +
        (BitVec.ofNat 32 (nb + st)).setWidth 64 =
        memBase + BitVec.ofNat 64 (roOff + (nb + st)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hro_in : (BitVec.ofNat 64 (roOff + (nb + st))).toNat < wmemS.length := by
      have h64 : roOff + (nb + st) < 2 ^ 64 := by omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]; rw [hwSLen]; omega
    have hws_lt64 : wmemS.length ≤ 2 ^ 64 := by rw [hwSLen]; omega
    obtain ⟨hst_ok, hmSt⟩ := store_bytes_u8_bv (base := memBase)
      (off := BitVec.ofNat 64 (roOff + (nb + st))) (bs := wmemS)
      (R := FullM6HdrMem c ext s ⋆ R)
      (BitVec.truncate 8 1#32) hro_in hws_lt64 (sep_cast hmZero (by ac_rfl))
    rw [hro_addr_eq]
    refine ⟨hst_ok, ?_⟩
    have h64 : roOff + (nb + st) < 2 ^ 64 := by omega
    have hro_off_eq : (BitVec.ofNat 64 (roOff + (nb + st))).toNat = roOff + nb + st := by
      simp [BitVec.toNat_ofNat]; omega
    let wmemNext := wmemS.set (roOff + nb + st) { toBitVec := BitVec.truncate 8 1#32 }
    have hwNext_eq : wmemS.set (BitVec.ofNat 64 (roOff + (nb + st))).toNat
        { toBitVec := BitVec.truncate 8 1#32 } = wmemNext := by
      rw [hro_off_eq]
    rw [hwNext_eq] at hmSt
    let mNext := storeMem mZero i8 (memBase + BitVec.ofNat 64 (roOff + (nb + st)))
      (BitVec.truncate 8 1#32)
    have hwNextLen : wmemNext.length = wmem0.length := by
      simp [wmemNext, hwSLen]
    have hwNextSet : ∀ i, i ≠ roOff + nb + st → wmemNext[i]? = wmemS[i]? := fun i hi =>
      List.getElem?_set_ne hi.symm
    have hwNextPres0 : ∀ i < roOff + nb, wmemNext[i]? = wmem0[i]? := fun i hi => by
      rw [hwNextSet i (by omega)]; exact hwPres0 i hi
    have houtK_rd : (rdU8 wmemS (scOff + 6)).toNat = outK := houtKS
    have hDerivS : DerivStepSound wmemS outEnd s.core.cur_vars nb st scOff F_cur := by
      dsimp only [DerivStepSound, derivStepOutVars]
      rw [hnSrcsS, houtK_rd, houtKS, hrhsS]
      exact ⟨hIdS, hnSrcs, houtKLe, hrhsLe, hscEnd, hpairOvs, hovsLt, hovsSnd⟩
    have hDerivNext : DerivStepSound wmemNext outEnd s.core.cur_vars nb st scOff F_cur :=
      derivStepSound_congr hDerivS (fun i hi => hwNextSet i (by omega))
    have hPoolS_st :
        XorRowPoolInv wmemNext baseOff roOff soOff outEnd s.core.cur_vars nb st F_cur :=
      xorRowPoolInv_congr hPoolS hBaseOut houtRo
        (fun i hi => hwNextSet i (by omega))
        (fun s0 hs0 k hk => hwNextSet _ (by omega))
    have hroAt : (rdU8 wmemNext (roOff + nb + st)).toNat = 1 := by
      dsimp only [rdU8, wmemNext]
      rw [List.getElem?_set_self (by rw [hwSLen]; omega)]
      simp [UInt8.toNat]
    have hsoAt : (rdU32At wmemNext (soOff + 4 * st)).toNat = scOff := by
      rw [rdU32At_congr fun k hk => hwNextSet _ (by omega)]; exact hsoSt_S
    have hPoolNext : XorRowPoolInv wmemNext baseOff roOff soOff outEnd s.core.cur_vars
        nb (st + 1) F_cur := by
      refine ⟨hPoolS_st.1, fun s0 hs0 => ?_⟩
      by_cases hlt : s0 < st
      · exact hPoolS_st.2 s0 hlt
      · have hs0_eq : s0 = st := by omega
        subst hs0_eq
        rw [hsoAt]
        exact ⟨hroAt, hDerivNext⟩
    have hmNext : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmemNext ⋆ R) mNext := by
      dsimp only [mNext]
      exact sep_cast hmSt (by ac_rfl)
    refine wp_join_group (fun xs m_ => m_ = mNext ∧
        (xs.fst = 0#32 ∨ xs.fst = 1#32) ∧
        (xs.fst = 1#32 → ∃ s0 < st + 1,
          let sc0 := (rdU32At wmemNext (soOff + 4 * s0)).toNat
          derivStepOutK wmemNext sc0 = 0 ∧ derivStepRhs wmemNext sc0 = 1#8 ∧
            (cnfOfClauses F_cur).Unsat)) ?_ fun Js4 hJs4 => ?_
    · rintro _ xs m_ ⟨rfl, hpx, hpU⟩
      c0_hfast_nogrp
      rw [bv64_add_nat_eq, bv64_add_nat_eq]
      exact hNext xs.fst wmemNext mNext hpx hwNextLen hwNextPres0 hPoolNext hpU hmNext
    · have hpU_next : proven = 1#32 → ∃ s0 < st + 1,
          let sc0 := (rdU32At wmemNext (soOff + 4 * s0)).toNat
          derivStepOutK wmemNext sc0 = 0 ∧ derivStepRhs wmemNext sc0 = 1#8 ∧
            (cnfOfClauses F_cur).Unsat := by
        intro hpr
        rcases hProvU_S hpr with ⟨s0, hs0, hok0, hrhs0, hunsat⟩
        have hso0 : (rdU32At wmemNext (soOff + 4 * s0)).toNat =
            (rdU32At wmemS (soOff + 4 * s0)).toNat := by
          rw [rdU32At_congr fun k hk => hwNextSet _ (by omega)]
        have hsc0_end : (rdU32At wmemS (soOff + 4 * s0)).toNat + 12 +
            4 * ((rdU16At wmemS ((rdU32At wmemS (soOff + 4 * s0)).toNat + 4)).toNat +
              derivStepOutK wmemS (rdU32At wmemS (soOff + 4 * s0)).toNat) ≤ outEnd :=
          (hPoolS.2 s0 hs0).2.2.2.2.2.1
        refine ⟨s0, by omega, ?_, ?_, hunsat⟩
        · dsimp only [derivStepOutK] at hok0 ⊢
          rw [hso0, rdU8_congr (hwNextSet _ (by omega))]; exact hok0
        · dsimp only [derivStepRhs] at hrhs0 ⊢
          rw [hso0, rdU8_congr (hwNextSet _ (by omega))]; exact hrhs0
      c0_hfast_nogrp
      · have hok_z : outK = 0 := by
          have h1 := congrArg BitVec.toNat
            (by assumption : BitVec.ofNat 32 outK = 0#32)
          simpa [hok_bv] using h1
        have hrhs_1 : rhs8 = 1#8 := by
          have h1 := congrArg BitVec.toNat
            (by assumption : rhs8.setWidth 32 = 1#32)
          apply BitVec.eq_of_toNat_eq
          simpa [BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (by omega : rhs8.toNat < 2 ^ 32)] using h1
        refine hJs4 (1#32, ()) mNext ⟨rfl, Or.inr rfl, fun _ => ?_⟩
        refine ⟨st, by omega, ?_, ?_, ?_⟩
        · rw [hsoAt]
          dsimp only [derivStepOutK] at houtKS ⊢
          rw [rdU8_congr (hwNextSet _ (by omega)), houtKS]; exact hok_z
        · dsimp only [derivStepRhs] at hrhsS ⊢
          rw [hsoAt, rdU8_congr (hwNextSet _ (by omega)), hrhsS]; exact hrhs_1
        · rw [hok_z, hrhs_1] at hovsSnd
          exact unsat_of_xorVars_nil (by simpa using hovsSnd)
      · exact hJs4 (proven, ()) mNext ⟨rfl, hProv, hpU_next⟩
      · exact hJs4 (proven, ()) mNext ⟨rfl, hProv, hpU_next⟩

public theorem vg_check_deriv_steps_wp (Γ : Env) (_hDeps : Γ.Sat xorGaussDeps)
    (hSpecs : Γ.Sat xorGaussSpecs) (a : Tup Val [i64, i64, i64, i64]) (m : Mem 64)
    (Q : Post [i32]) (X : XPost) (hPre : vgCheckDerivStepsSpec a m Q X) :
    Func.wp Γ XorGaussWasm.Part2.vg_check_deriv_steps_body a m Q X := by
  rcases a with ⟨h, memBase, memBytes, outOff, ⟨⟩⟩
  rcases hPre with ⟨c, F0, F_cur, ext, s, wmem0, R, rfl, hInv, hLvl0, hwlt, hLay, hBaseRow, hm,
    hPost⟩
  let outLen := vxgOutLen wmem0 outOff.toNat
  let nb := vxgNBase wmem0 outOff.toNat
  let nc := vxgNCev wmem0 outOff.toNat
  let nbev := vxgNBev wmem0 outOff.toNat
  let ns := vxgNSteps wmem0 outOff.toNat
  let outEnd := outOff.toNat + outLen
  let baseOff := vxgBaseOff outOff.toNat
  let stepsOff := vxgStepsOff outOff.toNat nb nc nbev
  let scBase := vxgScBase outOff.toNat outLen
  let roSz := vxgRowOkSz nb ns
  let roOff := vxgRowOkOff outOff.toNat outLen nb
  let soOff := vxgStepOffOff outOff.toNat outLen nb ns
  let tqOff := vxgTqOff outOff.toNat outLen nb ns
  let tqCap := (memBytes.toNat - tqOff) / 4
  have hw0_len := hLay.wmem_len
  have hbytes_le := hLay.bytes_le_cap
  have hbytes_lt32 := hLay.bytes_lt32
  have houtLen_ge32 := hLay.outLen_ge32
  have hout_in := hLay.out_in_bytes
  have hhdr_le := hLay.hdr_le_out
  have hsc_in := hLay.sc_in_bytes
  have hw_lt64 : wmem0.length < 2 ^ 64 := by omega
  have hro_le_tq : roOff + roSz ≤ tqOff := by
    dsimp only [tqOff, vxgTqOff, soOff, vxgStepOffOff]; omega
  have hnb_ns_le : nb + ns ≤ roSz := by
    dsimp only [roSz, vxgRowOkSz]; omega
  have houtEnd_le_sc : outEnd ≤ scBase := by
    dsimp only [scBase, vxgScBase]; omega
  have houtRo : outEnd ≤ roOff := by
    dsimp only [roOff, vxgRowOkOff, scBase, vxgScBase]; omega
  have hout_le_so : outEnd ≤ soOff := by
    dsimp only [soOff, vxgStepOffOff, roOff, vxgRowOkOff, scBase, vxgScBase]; omega
  have hro_nb_le_so : roOff + nb ≤ soOff := by
    dsimp only [soOff, vxgStepOffOff, roSz, vxgRowOkSz]; omega
  have hBaseOut : baseOff + 32 * nb ≤ outEnd := by
    have : vxgBaseOff outOff.toNat + 32 * nb ≤ vxgStepsOff outOff.toNat nb nc nbev := by
      dsimp only [vxgBaseOff, vxgStepsOff]; omega
    exact Nat.le_trans this hhdr_le
  have htq_le : tqOff + 64 ≤ memBytes.toNat := hsc_in
  have htqFit : tqOff + 4 * tqCap ≤ wmem0.length := by
    dsimp only [tqCap]; omega
  have hout32_fit : outOff.toNat + 32 ≤ wmem0.length := by
    have h1 : outOff.toNat + 32 ≤ outOff.toNat + vxgOutLen wmem0 outOff.toNat :=
      Nat.add_le_add_left houtLen_ge32 _
    exact Nat.le_trans h1 (Nat.le_trans hout_in hbytes_le)
  have hfit (k : Nat) (hk : k + 4 ≤ 32) : outOff.toNat + k + 4 ≤ wmem0.length :=
    Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hk _) hout32_fit
  have hfail0 : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, ()) m' :=
    fun wmem' m' hw' hp' hm' =>
      hPost 0#32 wmem' m' hw' hp' (Or.inl rfl) (fun hne => absurd rfl hne) hm'
  dsimp only [Func.wp, XorGaussWasm.Part2.vg_check_deriv_steps_body]
  have houtOff_eq : outOff = BitVec.ofNat 64 outOff.toNat := BitVec.eq_of_toNat_eq (by simp)
  rw [houtOff_eq]
  c0_hfast_nogrp; rw [bv64_add_lit]
  refine wp_call_vg_rd32 hSpecs (wmem := wmem0) (R := FullM6HdrMem c ext s ⋆ R)
    (hfit 8 (by decide)) hw_lt64 (sep_cast hm (by ac_rfl)) ?_
  c0_hfast_nogrp; rw [bv64_add_lit]
  refine wp_call_vg_rd32 hSpecs (wmem := wmem0) (R := FullM6HdrMem c ext s ⋆ R)
    (hfit 12 (by decide)) hw_lt64 (sep_cast hm (by ac_rfl)) ?_
  c0_hfast_nogrp; rw [bv64_add_lit]
  refine wp_call_vg_rd32 hSpecs (wmem := wmem0) (R := FullM6HdrMem c ext s ⋆ R)
    (hfit 16 (by decide)) hw_lt64 (sep_cast hm (by ac_rfl)) ?_
  c0_hfast_nogrp; rw [bv64_add_lit]
  refine wp_call_vg_rd32 hSpecs (wmem := wmem0) (R := FullM6HdrMem c ext s ⋆ R)
    (hfit 20 (by decide)) hw_lt64 (sep_cast hm (by ac_rfl)) ?_
  c0_hfast_nogrp; rw [bv64_add_lit]
  refine wp_call_vg_rd32 hSpecs (wmem := wmem0) (R := FullM6HdrMem c ext s ⋆ R)
    (hfit 24 (by decide)) hw_lt64 (sep_cast hm (by ac_rfl)) ?_
  c0_hfast_nogrp; refine ⟨BitVec.ofNat 64 s.core.cur_vars,
    fullM6Hdr_load_cur_vars (R := wasmMemBytes memBase wmem0 ⋆ R) (sep_cast hm (by ac_rfl)), ?_⟩
  c0_hfast_nogrp; refine ⟨c.pVals,
    fullM6Hdr_load_pVals (R := wasmMemBytes memBase wmem0 ⋆ R) (sep_cast hm (by ac_rfl)), ?_⟩
  c0_hfast_nogrp; refine ⟨c.pMark,
    fullM6Hdr_load_pMark (R := wasmMemBytes memBase wmem0 ⋆ R) (sep_cast hm (by ac_rfl)), ?_⟩
  dsimp only
  have hz32 {off val : Nat} (hv : (rdU32At wmem0 (outOff.toNat + off)).toNat = val) :
      (rdU32At wmem0 (outOff.toNat + off)).setWidth 64 = BitVec.ofNat 64 val := by
    apply BitVec.eq_of_toNat_eq; simp [hv]
  rw [hz32 (rfl : _ = nb), hz32 (rfl : _ = nc), hz32 (rfl : _ = nbev),
    hz32 (rfl : _ = ns), hz32 (rfl : _ = outLen)]
  have hsteps_bv : BitVec.ofNat 64 outOff.toNat + 32 +
      BitVec.ofNat 64 nb * 32 + BitVec.ofNat 64 nc * 12 + BitVec.ofNat 64 nbev * 16 =
      BitVec.ofNat 64 stepsOff := by
    apply BitVec.eq_of_toNat_eq
    simp [stepsOff, vxgStepsOff,
      BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]
  have houtEnd_bv : BitVec.ofNat 64 outOff.toNat + BitVec.ofNat 64 outLen =
      BitVec.ofNat 64 outEnd := by
    apply BitVec.eq_of_toNat_eq
    simp [outEnd, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hsc_bv : BitVec.ofNat 64 outEnd + 15 &&& ~~~15 = BitVec.ofNat 64 scBase := by
    simpa [scBase, vxgScBase, outLen, outEnd] using
      bv64_align_up_pow2 (n := outEnd) (k := 4) (by decide) (by omega)
  have hroSz_bv : (BitVec.ofNat 64 nb + BitVec.ofNat 64 ns + 3) &&& ~~~3 =
      BitVec.ofNat 64 roSz := by
    rw [bv64_add_nat_eq]
    have hnb_lt : nb < 2 ^ 32 := (rdU32At _ _).isLt
    have hns_lt : ns < 2 ^ 32 := (rdU32At _ _).isLt
    simpa [roSz, vxgRowOkSz] using
      bv64_align_up_pow2 (n := nb + ns) (k := 2) (by decide) (by omega)
  have hroAddr_bv : memBase + BitVec.ofNat 64 scBase + BitVec.ofNat 64 nb * 4 =
      memBase + BitVec.ofNat 64 roOff := by
    rw [BitVec.add_assoc, bv64_mul4_lit, bv64_add_nat_eq]; rfl
  have hsoAddr_bv : memBase + BitVec.ofNat 64 roOff + BitVec.ofNat 64 roSz =
      memBase + BitVec.ofNat 64 soOff := by
    rw [bv64_add_base_eq]; rfl
  have htqAddr_bv : memBase + BitVec.ofNat 64 soOff + BitVec.ofNat 64 ns * 4 =
      memBase + BitVec.ofNat 64 tqOff := by
    rw [BitVec.add_assoc, bv64_mul4_lit, bv64_add_nat_eq]; rfl
  have hbaseOff_bv : BitVec.ofNat 64 outOff.toNat + (32 : BitVec 64) = BitVec.ofNat 64 baseOff :=
    bv64_add_lit _ 32
  have htqCap_bv : (memBase + memBytes - (memBase + BitVec.ofNat 64 tqOff)) >>> (2 : Nat) =
      BitVec.ofNat 64 tqCap :=
    bv64_sub_shr2_eq (by omega)
  rw [hsteps_bv, houtEnd_bv, hbaseOff_bv, hsc_bv, hroSz_bv, hroAddr_bv, hsoAddr_bv, htqAddr_bv,
    htqCap_bv]
  let St : Type := { p : Nat × BitVec 32 × Nat × List UInt8 //
    p.1 ≤ ns ∧ (p.2.1 = 0#32 ∨ p.2.1 = 1#32) ∧
    stepsOff ≤ p.2.2.1 ∧ p.2.2.1 ≤ outEnd ∧ p.2.2.2.length = wmem0.length ∧
    (∀ i < roOff + nb, p.2.2.2[i]? = wmem0[i]?) ∧
    XorRowPoolInv p.2.2.2 baseOff roOff soOff outEnd s.core.cur_vars nb p.1 F_cur ∧
    (p.2.1 = 1#32 → ∃ s0 < p.1,
      let sc0 := (rdU32At p.2.2.2 (soOff + 4 * s0)).toNat
      derivStepOutK p.2.2.2 sc0 = 0 ∧ derivStepRhs p.2.2.2 sc0 = 1#8 ∧
        (cnfOfClauses F_cur).Unsat) }
  refine wp_while_state (α := St)
    (fun st => (st.1.2.1, BitVec.ofNat 64 st.1.2.2.1, BitVec.ofNat 64 st.1.1, ()))
    (fun st => ns - st.1.1)
    (fun st m' => (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase st.1.2.2.2 ⋆ R) m') ?_ ?_
  · intro Js hJs
    t_wp_unfold
    have hPool0 : XorRowPoolInv wmem0 baseOff roOff soOff outEnd s.core.cur_vars nb 0 F_cur :=
      ⟨hBaseRow, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    exact hJs ⟨(0, 0#32, stepsOff, wmem0), Nat.zero_le _, Or.inl rfl, Nat.le_refl _,
      hhdr_le, rfl, fun _ _ => rfl, hPool0, fun h => by cases h⟩ m hm
  · rintro Js ⟨⟨st, proven, scOff, wmemCur⟩, hstLe, hProv, hscGe, hscLe, hwLen, hPres0,
        hPoolCur, hProvU⟩ m' hm' ih
    dsimp only at hstLe hProv hscGe hscLe hwLen hPres0 hPoolCur hProvU hm'
    have hst64 : st < 2 ^ 64 := by omega
    have hns64 : ns < 2 ^ 64 := by omega
    have hw_lt64' : wmemCur.length ≤ 2 ^ 64 := by omega
    t_wp_unfold
    refine ⟨fun hst_bv => ?_, fun hst_bv => ?_⟩
    · have hstLt : st < ns := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hst64, Nat.mod_eq_of_lt hns64] at hst_bv
        exact hst_bv
      c0_hfast_nogrp
      rw [bv64_add_lit]
      refine ⟨fun hgt12 => ?_, fun hle12 => ?_⟩
      · exact hPost 0#32 wmemCur m' hwLen hPres0 (Or.inl rfl) (fun hne => absurd rfl hne) hm'
      · have hsc12 : scOff + 12 ≤ outEnd := by
          have hsc12_64 : scOff + 12 < 2 ^ 64 := by omega
          have hout64 : outEnd < 2 ^ 64 := by omega
          simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hsc12_64, Nat.mod_eq_of_lt hout64] at hle12
          omega
        have hso_addr_eq : memBase + BitVec.ofNat 64 soOff + BitVec.ofNat 64 st * 4 =
            memBase + BitVec.ofNat 64 (soOff + 4 * st) := by
          rw [bv64_mul4_lit, bv64_add_base_eq]
        have hso_tq4 : soOff + 4 * st + 4 ≤ tqOff := by
          dsimp only [tqOff, vxgTqOff, soOff, vxgStepOffOff]; omega
        have hso_fit : soOff + 4 * st + 4 ≤ wmemCur.length := by rw [hwLen]; omega
        obtain ⟨hst_ok, hmSt, hw1Len, hw1Pre, hw1Post, hsoAt1⟩ :=
          store_bytes_u32_deriv (base := memBase) (bs := wmemCur) (off := soOff + 4 * st)
            (R := FullM6HdrMem c ext s ⋆ R)
            (BitVec.truncate 32 (BitVec.ofNat 64 scOff)) hso_fit hw_lt64'
            (sep_cast hm' (by ac_rfl))
        c0_hfast_nogrp
        rw [hso_addr_eq]
        refine ⟨hst_ok, ?_⟩
        let wmem1 := List.take (soOff + 4 * st) wmemCur ++
          [UInt8.ofNat ((BitVec.truncate 32 (BitVec.ofNat 64 scOff)).toNat % 256),
           UInt8.ofNat ((BitVec.truncate 32 (BitVec.ofNat 64 scOff)).toNat >>> 8 % 256),
           UInt8.ofNat ((BitVec.truncate 32 (BitVec.ofNat 64 scOff)).toNat >>> 16 % 256),
           UInt8.ofNat ((BitVec.truncate 32 (BitVec.ofNat 64 scOff)).toNat >>> 24 % 256)] ++
          List.drop (soOff + 4 * st + 4) wmemCur
        let m1 := storeMem m' i32 (memBase + BitVec.ofNat 64 (soOff + 4 * st))
          (BitVec.truncate 32 (BitVec.ofNat 64 scOff))
        have hw1Len0 : wmem1.length = wmem0.length := hw1Len.trans hwLen
        have hw1_lt64 : wmem1.length ≤ 2 ^ 64 := by omega
        have hsc12_wmem : scOff + 12 ≤ wmem1.length := by
          rw [hw1Len0, ← hwLen]; exact Nat.le_trans hsc12 (Nat.le_trans hout_le_so (by omega))
        have hw1Pres0 : ∀ i < roOff + nb, wmem1[i]? = wmem0[i]? := fun i hi =>
          (hw1Pre i (by omega)).trans (hPres0 i hi)
        have hsoAt1_nat : (rdU32At wmem1 (soOff + 4 * st)).toNat = scOff := by
          rw [hsoAt1]; simp [BitVec.toNat_ofNat]
        have hPool1 : XorRowPoolInv wmem1 baseOff roOff soOff outEnd s.core.cur_vars
            nb st F_cur :=
          xorRowPoolInv_congr hPoolCur hBaseOut houtRo
            (fun i hi => hw1Pre i (by omega))
            (fun s0 hs0 k hk => hw1Pre _ (by omega))
        have hProvU1 : proven = 1#32 → ∃ s0 < st,
            let sc0 := (rdU32At wmem1 (soOff + 4 * s0)).toNat
            derivStepOutK wmem1 sc0 = 0 ∧ derivStepRhs wmem1 sc0 = 1#8 ∧
              (cnfOfClauses F_cur).Unsat := by
          intro hpr
          rcases hProvU hpr with ⟨s0, hs0, hok0, hrhs0, hunsat⟩
          have hso0 : (rdU32At wmem1 (soOff + 4 * s0)).toNat =
              (rdU32At wmemCur (soOff + 4 * s0)).toNat := by
            rw [rdU32At_congr fun k hk => hw1Pre _ (by omega)]
          have hsc0_end : (rdU32At wmemCur (soOff + 4 * s0)).toNat + 12 +
              4 * ((rdU16At wmemCur ((rdU32At wmemCur (soOff + 4 * s0)).toNat + 4)).toNat +
                derivStepOutK wmemCur (rdU32At wmemCur (soOff + 4 * s0)).toNat) ≤ outEnd :=
            (hPoolCur.2 s0 hs0).2.2.2.2.2.1
          refine ⟨s0, hs0, ?_, ?_, hunsat⟩
          · dsimp only [derivStepOutK] at hok0 ⊢
            rw [hso0, rdU8_congr (hw1Pre _ (by omega))]; exact hok0
          · dsimp only [derivStepRhs] at hrhs0 ⊢
            rw [hso0, rdU8_congr (hw1Pre _ (by omega))]; exact hrhs0
        have hm1 : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem1 ⋆ R) m1 :=
          sep_cast hmSt (by dsimp only [wmem1]; ac_rfl)
        have hfail1 := hfail0
        c0_hfast_nogrp
        refine wp_call_vg_rd32 hSpecs (wmem := wmem1) (R := FullM6HdrMem c ext s ⋆ R)
          (by omega) (by omega) (sep_cast hm1 (by ac_rfl)) ?_
        c0_hfast_nogrp
        rw [bv64_add_base_lit]
        have hld_nsrcs := load_bytes_u16_deriv (base := memBase) (wmem := wmem1)
          (off := scOff + 4) (R := FullM6HdrMem c ext s ⋆ R) (by omega) hw1_lt64
          (sep_cast hm1 (by ac_rfl))
        refine ⟨BitVec.truncate 16 (rdU16At wmem1 (scOff + 4)), hld_nsrcs, ?_⟩
        c0_hfast_nogrp; rw [bv64_add_lit]
        refine wp_call_vg_rd8 hSpecs (wmem := wmem1) (off := scOff + 6)
          (R := FullM6HdrMem c ext s ⋆ R) (by omega) (by omega) (sep_cast hm1 (by ac_rfl)) ?_
        c0_hfast_nogrp; rw [bv64_add_lit]
        refine wp_call_vg_rd8 hSpecs (wmem := wmem1) (off := scOff + 7)
          (R := FullM6HdrMem c ext s ⋆ R) (by omega) (by omega) (sep_cast hm1 (by ac_rfl)) ?_
        c0_hfast_nogrp
        iterate 5 exact hfail1 wmem1 m1 hw1Len0 hw1Pres0 hm1
        rw [rdU16At_trunc_zext]
        have hIdEq : (rdU32At wmem1 scOff).toNat = nb + st := by
          have hid32 : (rdU32At wmem1 scOff).setWidth 64 = BitVec.ofNat 64 (nb + st) := by
            rw [← bv64_add_nat_eq]; exact (by assumption)
          simpa [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : nb + st < 2 ^ 64)] using congrArg BitVec.toNat hid32
        let nSrcs := (rdU16At wmem1 (scOff + 4)).toNat
        have hnSrcs1 : 1 ≤ nSrcs := by
          have hn16 := rdU16At_lt16 wmem1 (scOff + 4)
          have hne : ¬BitVec.setWidth 32 (BitVec.truncate 16 (rdU16At wmem1 (scOff + 4))) =
              0#32 := by assumption
          rw [rdU16At_trunc_zext] at hne
          exact Nat.pos_of_ne_zero fun hz =>
            hne (BitVec.eq_of_toNat_eq (by simpa [nSrcs] using hz))
        let outK := derivStepOutK wmem1 scOff
        have hok8 : (rdU8 wmem1 (scOff + 6)).toNat < 256 := (rdU8 _ _).toBitVec.isLt
        have houtKLe : outK ≤ 8 := by
          have hle : ¬BitVec.toNat 8#32 < (rdU8 wmem1 (scOff + 6)).toNat % 2 ^ 32 := by assumption
          dsimp only [outK, derivStepOutK]; simp only [BitVec.toNat_ofNat] at hle; omega
        let rhs8 := derivStepRhs wmem1 scOff
        have hrhsLe : rhs8.toNat ≤ 1 := by
          have hle : ¬BitVec.toNat 1#32 < (rdU8 wmem1 (scOff + 7)).toNat % 2 ^ 32 := by assumption
          have hr8 : (rdU8 wmem1 (scOff + 7)).toNat < 256 := (rdU8 _ _).toBitVec.isLt
          dsimp only [rhs8, derivStepRhs]
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr8] at hle ⊢; omega
        have hok32 : (rdU8 wmem1 (scOff + 6)).toNat < 2 ^ 32 := Nat.lt_trans hok8 (by decide)
        have hnSrcs16 := rdU16At_lt16 wmem1 (scOff + 4)
        have hscEnd : scOff + 12 + 4 * (nSrcs + outK) ≤ outEnd := by
          have hsc_le : ¬outEnd % 2 ^ 64 < (scOff + (BitVec.toNat 12#64 +
              ((rdU16At wmem1 (scOff + 4)).toNat % 2 ^ 16 +
                (rdU8 wmem1 (scOff + 6)).toNat % 2 ^ 32) % 2 ^ 64 * BitVec.toNat 4#64)) %
              2 ^ 64 := by assumption
          simp only [BitVec.toNat_ofNat] at hsc_le
          have hm1 : nSrcs + outK < 2 ^ 64 := by dsimp only [nSrcs, outK, derivStepOutK]; omega
          have hsum64 : scOff + (12 + 4 * (nSrcs + outK)) < 2 ^ 64 := by
            dsimp only [nSrcs, outK, derivStepOutK]; omega
          have hout64 : outEnd < 2 ^ 64 := by omega
          dsimp only [nSrcs, outK, derivStepOutK] at hm1 hsum64 ⊢
          rw [Nat.mod_eq_of_lt hnSrcs16, Nat.mod_eq_of_lt hok32, Nat.mod_eq_of_lt hm1,
            Nat.mod_eq_of_lt hout64] at hsc_le
          omega
        have hstepSz_eq : (12 : BitVec 64) + ((BitVec.ofNat 32 nSrcs).setWidth 64 +
            (BitVec.ofNat 32 outK).setWidth 64) * (4 : BitVec 64) =
            BitVec.ofNat 64 (12 + 4 * (nSrcs + outK)) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mul_comm]
        have hId_bv : rdU32At wmem1 scOff = BitVec.ofNat 32 (nb + st) :=
          BitVec.eq_of_toNat_eq (by simp [hIdEq])
        have hnSrcs_bv : rdU16At wmem1 (scOff + 4) = BitVec.ofNat 32 nSrcs :=
          BitVec.eq_of_toNat_eq (by simp [nSrcs])
        have houtK_bv : BitVec.ofNat 32 (rdU8 wmem1 (scOff + 6)).toNat = BitVec.ofNat 32 outK :=
          rfl
        have hrhs_bv : BitVec.ofNat 32 (rdU8 wmem1 (scOff + 7)).toNat = rhs8.setWidth 32 := by
          dsimp only [rhs8, derivStepRhs]
          rw [bv32_ofNat_u8]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [UInt8.toNat_toBitVec]
        rw [hId_bv, hnSrcs_bv, houtK_bv, hrhs_bv, hstepSz_eq]
        have hBaseOut_ro : baseOff + 32 * nb ≤ outEnd := hBaseOut
        exact vg_deriv_outer_tail_wp hSpecs hInv hw1Len0 hwlt hw1Pres0 hPool1 hsoAt1_nat
          hBaseRow hBaseOut_ro houtRo
          (by dsimp only [soOff, vxgStepOffOff, roSz, vxgRowOkSz]; omega)
          (by dsimp only [tqOff, vxgTqOff]; omega) htqFit hstLt hIdEq
          hnSrcs1 rfl houtKLe rfl hrhsLe rfl hscEnd hProv hProvU1 hm1 hfail1
          (fun proven' wmemNext mNext hpx hwNextLen hwNextPres0 hPoolNext hpU hmNext =>
            ih ⟨(st + 1, proven', scOff + (12 + 4 * (nSrcs + outK)), wmemNext),
              by omega, hpx, Nat.le_trans hscGe (Nat.le_add_right _ _),
              by rw [← Nat.add_assoc]; exact hscEnd,
              hwNextLen, hwNextPres0, hPoolNext, hpU⟩
              mNext (by dsimp only; omega) hmNext)
    · have hstGe : ns ≤ st := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hst64, Nat.mod_eq_of_lt hns64] at hst_bv
        omega
      have hstEq : st = ns := Nat.le_antisymm hstLe hstGe
      subst hstEq
      c0_hfast_nogrp
      refine ⟨fun hne => hPost 0#32 wmemCur m' hwLen hPres0 (Or.inl rfl)
        (fun hne0 => absurd rfl hne0) hm', fun hscEq => ?_⟩
      refine wp_join_group (fun xs m_ => m_ = m' ∧ (xs.fst = 1#32 ∨ xs.fst = 2#32) ∧
          (xs.fst = 2#32 → proven ≠ 0#32)) ?_ fun JsRet hJsRet => ?_
      · rintro _ xs m_ ⟨hmEq, h12, h2⟩
        subst m_
        c0_hfast_nogrp
        have hne0 : xs.fst ≠ 0#32 := by rcases h12 with h | h <;> simp [h]
        have hres : xs.fst = 0#32 ∨ xs.fst = 1#32 ∨ xs.fst = 2#32 := by
          rcases h12 with h | h <;> simp [h]
        refine hPost xs.fst wmemCur m' hwLen hPres0 hres ?_ hm'
        intro _
        refine ⟨hPoolCur, fun h2eq => ?_⟩
        have hprNe : proven ≠ 0#32 := h2 h2eq
        have hpr1 : proven = 1#32 := by
          rcases hProv with h0 | h1
          · exact absurd h0 hprNe
          · exact h1
        exact hProvU hpr1
      · c0_hfast_nogrp
        · exact hJsRet (2#32, ()) m' ⟨rfl, Or.inr rfl, fun _ => by assumption⟩
        · exact hJsRet (1#32, ()) m' ⟨rfl, Or.inl rfl, fun h => by cases h⟩

end LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp5