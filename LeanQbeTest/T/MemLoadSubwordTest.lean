module

import LeanQbe.T.MemLoadLemmas
import LeanQbe.T.OptFlatMemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Native.Std3Guard
meta import Kraken.Mem
meta import LeanQbe.T.CopyWiden

/-!
# Tests of `M3-MEM`: Subword Store-to-Load Forwarding & Single-Predecessor Memory Cache

Covers:
1. Same-width subword store-to-load forwarding (`bits 8`, `bits 16`, `i32`) with `Func.memLoad_wf`
   and `Func.memLoad_spec`.
2. Wide `.imm` store (`i64`) -> narrow `load`:
   - `t_kernel_rfl` on PHOAS `Func.memLoad` (`0x0508#64` -> `bits 8` at +0/+1, `bits 16` at +0).
   - `OptFlatMem.memLoadFlat` on full 64-bit `0x0102030405060708#64` (`bits 8` at +0/+1,
     `bits 16` at +2, `i32` at +4) bridged via `OptFlatMem.memLoadFlat_eq`.
3. Extended `LowView` (`zext`, `sext`, `copy`) wide store -> offset-0 narrow `load` (both
   sound positive forwarding and negative guard when `lw < target.bits`).
4. Partial-overlap aliasing invalidation (overlapping `bits 8` store at `base + 1` invalidates
   `i64` at `base + 0` while preserving disjoint `i64` at `base + 8`).
5. `.group` Case A entry-only propagation across a `.call`-clobbering sibling arm via
   `ReachTarget.imm`, Case B single-predecessor chain `k -> b0 -> b1` propagation (including
   intra-group `rt_{b0 -> b1}.imm` + preserved disjoint outer cache), and Case C multi-predecessor
   join safety, with `Func.memLoad_wf` and `Func.memLoad_spec`.
6. Axiom audit confirming only `[propext, Classical.choice, Quot.sound]` (`<= std3`).
-/

set_option autoImplicit false

section

namespace LeanQbe.T.MemLoadSubwordTest

open LeanQbe.T Std.ExtHashMap

/-! ## 1. Same-width subword store-to-load forwarding (`u8` / `u16` / `u32`) -/

def sameWidthSubwordProg : Func [i64, .bits 8, .bits 16, i32] [.bits 8, .bits 16, i32] :=
  fun _ _ p =>
  let base := p.1
  let v8 := p.2.1
  let v16 := p.2.2.1
  let v32 := p.2.2.2.1
  .let_ (op2 (.add i64) (.var base) (.imm 2)) fun p2 =>
  .let_ (op2 (.add i64) (.var base) (.imm 4)) fun p4 =>
  .store (.var v8) (.var base)
    (.store (.var v16) (.var p2.1)
      (.store (.var v32) (.var p4.1)
        (.load (.bits 8) (.var base) fun r8 =>
         .load (.bits 16) (.var p2.1) fun r16 =>
         .load i32 (.var p4.1) fun r32 =>
         .ret (.var r8, .var r16, .var r32, ()))))

theorem sameWidthSubword_out : Func.memLoad sameWidthSubwordProg = fun _ _ p =>
    let base := p.1
    let v8 := p.2.1
    let v16 := p.2.2.1
    let v32 := p.2.2.2.1
    .let_ (op2 (.add i64) (.var base) (.imm 2)) fun p2 =>
    .let_ (op2 (.add i64) (.var base) (.imm 4)) fun p4 =>
    .store (.var v8) (.var base)
      (.store (.var v16) (.var p2.1)
        (.store (.var v32) (.var p4.1)
          (.ret (.var v8, .var v16, .var v32, ())))) := by
  t_kernel_rfl

theorem sameWidthSubword_wf : sameWidthSubwordProg.Wf := by t_wf_reify
theorem sameWidthSubword_opt_wf : (Func.memLoad sameWidthSubwordProg).Wf :=
  Func.memLoad_wf sameWidthSubword_wf
theorem sameWidthSubword_flat : Func.checkTFlat (Func.memLoad sameWidthSubwordProg) = true := by
  t_kernel_rfl

theorem sameWidthSubword_spec (Γ : Env) (base : BitVec 64)
    (v8 o8 : BitVec 8) (v16 o16 : BitVec 16) (v32 o32 : BitVec 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell (t := .bits 8) base o8 ⋆ (cell (t := .bits 16) (base + 2#64) o16 ⋆
      (cell (t := i32) (base + 4#64) o32 ⋆ R))) m) :
    Func.spec Γ (Func.memLoad sameWidthSubwordProg) (base, v8, v16, v32, ()) m
      (fun (r8, r16, r32, ()) m' =>
        r8 = v8 ∧ r16 = v16 ∧ r32 = v32 ∧
        (cell (t := .bits 8) base v8 ⋆ (cell (t := .bits 16) (base + 2#64) v16 ⋆
          (cell (t := i32) (base + 4#64) v32 ⋆ R))) m')
      (fun _ _ _ _ => False) := by
  apply Func.memLoad_spec sameWidthSubword_wf
  dsimp only [Func.spec, Func.wp, sameWidthSubwordProg]
  wp_unfold
  have h2 : (2 : BitVec 64) = 2#64 := rfl
  have h4 : (4 : BitVec 64) = 4#64 := rfl
  rw [h2, h4]
  obtain ⟨hok0, hm1⟩ := store_cell (t := .bits 8) v8 (by decide) hm
  refine ⟨hok0, ?_⟩
  rw [sep_comm] at hm1; simp only [sep_assoc] at hm1
  obtain ⟨hok1, hm2⟩ := store_cell (t := .bits 16) v16 (by decide) hm1
  refine ⟨hok1, ?_⟩
  rw [sep_comm] at hm2; simp only [sep_assoc] at hm2
  obtain ⟨hok2, hm3⟩ := store_cell (t := i32) v32 (by decide) hm2
  refine ⟨hok2, ?_⟩
  rw [sep_comm] at hm3; simp only [sep_assoc] at hm3
  rw [sep_comm] at hm3; simp only [sep_assoc] at hm3
  have hl8 : loadVal _ (.bits 8) base = some v8 := loadVal_cell (by decide) hm3
  have hm3_1 := hm3
  rw [sep_comm] at hm3_1; simp only [sep_assoc] at hm3_1
  have hl16 : loadVal _ (.bits 16) (base + 2#64) = some v16 := loadVal_cell (by decide) hm3_1
  have hm3_2 := hm3_1
  rw [sep_comm] at hm3_2; simp only [sep_assoc] at hm3_2
  have hl32 : loadVal _ i32 (base + 4#64) = some v32 := loadVal_cell (by decide) hm3_2
  refine ⟨v8, hl8, v16, hl16, v32, hl32, rfl, rfl, rfl, hm3⟩

/-! ## 2. Wide `.imm` store (`i64`) -> narrow little-endian byte/halfword/word slices -/

def subwordImmSmallProg : Func [i64] [.bits 8, .bits 8, .bits 16] := fun _ _ p =>
  let base := p.1
  .let_ (op2 (.add i64) (.var base) (.imm 1)) fun p1 =>
  .store (t := i64) (.imm 0x0508#64) (.var base)
    (.load (.bits 8) (.var base) fun b0 =>
     .load (.bits 8) (.var p1.1) fun b1 =>
     .load (.bits 16) (.var base) fun h0 =>
     .ret (.var b0, .var b1, .var h0, ()))

theorem subwordImmSmall_out : Func.memLoad subwordImmSmallProg = fun _ _ p =>
    let base := p.1
    .let_ (op2 (.add i64) (.var base) (.imm 1)) fun _p1 =>
    .store (t := i64) (.imm 0x0508#64) (.var base)
      (.ret (.imm 0x08#8, .imm 0x05#8, .imm 0x0508#16, ())) := by
  t_kernel_rfl

theorem subwordImmSmall_wf : (Func.memLoad subwordImmSmallProg).Wf :=
  Func.memLoad_wf (by t_wf_reify)

def subwordImm64Prog : Func [i64] [.bits 8, .bits 8, .bits 16, i32] := fun _ _ p =>
  let base := p.1
  .let_ (op2 (.add i64) (.var base) (.imm 1)) fun p1 =>
  .let_ (op2 (.add i64) (.var base) (.imm 2)) fun p2 =>
  .let_ (op2 (.add i64) (.var base) (.imm 4)) fun p4 =>
  .store (t := i64) (.imm 0x0102030405060708#64) (.var base)
    (.load (.bits 8) (.var base) fun b0 =>
     .load (.bits 8) (.var p1.1) fun b1 =>
     .load (.bits 16) (.var p2.1) fun h2 =>
     .load i32 (.var p4.1) fun w4 =>
     .ret (.var b0, .var b1, .var h2, .var w4, ()))

def subwordImm64Expected : Func [i64] [.bits 8, .bits 8, .bits 16, i32] := fun _ _ p =>
  let base := p.1
  .let_ (op2 (.add i64) (.var base) (.imm 1)) fun _p1 =>
  .let_ (op2 (.add i64) (.var base) (.imm 2)) fun _p2 =>
  .let_ (op2 (.add i64) (.var base) (.imm 4)) fun _p4 =>
  .store (t := i64) (.imm 0x0102030405060708#64) (.var base)
    (.ret (.imm 0x08#8, .imm 0x07#8, .imm 0x0506#16, .imm 0x01020304#32, ()))

theorem subwordImm64_flat_out :
    OptFlatMem.memLoadFlat [i64] (reifyFunc subwordImm64Prog) =
      reifyFunc subwordImm64Expected := by
  rfl

theorem subwordImm64_reify_out :
    reifyFunc (Func.memLoad (denoteFunc (as := [i64]) (reifyFunc subwordImm64Prog))) =
      reifyFunc subwordImm64Expected := by
  rw [← OptFlatMem.memLoadFlat_eq _ (by decide)]
  exact subwordImm64_flat_out

theorem subwordImm64_wf : subwordImm64Prog.Wf := by t_wf_reify
theorem subwordImm64_opt_wf : (Func.memLoad subwordImm64Prog).Wf := Func.memLoad_wf subwordImm64_wf
theorem subwordImm64_flat : Func.checkTFlat (Func.memLoad subwordImm64Prog) = true := by
  t_kernel_rfl

/-! ## 3. `LowView` (`zext` / `sext` / `copy`) wide store -> offset-0 narrow `load` -/

def subwordLowViewProg : Func [i64, .bits 8, .bits 16, i64] [.bits 8, .bits 16, .bits 16] :=
  fun _ _ p =>
  let base := p.1
  let x8 := p.2.1
  let x16 := p.2.2.1
  let base2 := p.2.2.2.1
  .let_ (op1 (.zext 8 32) (.var x8)) fun z32 =>
  .let_ (op1 (.copy i32) (.var z32.1)) fun c32 =>
  .let_ (op1 (.sext 32 64) (.var c32.1)) fun s64 =>
  .store (.var s64.1) (.var base)
    (.load (.bits 8) (.var base) fun r8 =>
     .load (.bits 16) (.var base) fun bad16 =>
     .let_ (op1 (.sext 16 64) (.var x16)) fun s16_64 =>
     .store (.var s16_64.1) (.var base2)
       (.load (.bits 16) (.var base2) fun r16 =>
        .ret (.var r8, .var bad16, .var r16, ())))

theorem subwordLowView_out : Func.memLoad subwordLowViewProg = fun _ _ p =>
    let base := p.1
    let x8 := p.2.1
    let x16 := p.2.2.1
    let base2 := p.2.2.2.1
    .let_ (op1 (.zext 8 32) (.var x8)) fun z32 =>
    .let_ (op1 (.copy i32) (.var z32.1)) fun c32 =>
    .let_ (op1 (.sext 32 64) (.var c32.1)) fun s64 =>
    .store (.var s64.1) (.var base)
      (.load (.bits 16) (.var base) fun bad16 =>
       .let_ (op1 (.sext 16 64) (.var x16)) fun s16_64 =>
       .store (.var s16_64.1) (.var base2)
         (.ret (.var x8, .var bad16, .var x16, ()))) := by
  t_kernel_rfl

theorem subwordLowView_wf : (Func.memLoad subwordLowViewProg).Wf :=
  Func.memLoad_wf (by t_wf_reify)

/-! ## 4. Partial-overlap aliasing invalidation vs disjoint preservation -/

def subwordAliasProg : Func [i64, .bits 8, i64] [.bits 8, .bits 8, i64] := fun _ _ p =>
  let base := p.1
  let v8 := p.2.1
  let vhi := p.2.2.1
  .let_ (op2 (.add i64) (.var base) (.imm 1)) fun p1 =>
  .let_ (op2 (.add i64) (.var base) (.imm 8)) fun p8 =>
  .store (t := i64) (.imm 0x1122334455667788#64) (.var base)
    (.store (.var vhi) (.var p8.1)
      (.store (.var v8) (.var p1.1)
        (.load (.bits 8) (.var p1.1) fun r1 =>
         .load (.bits 8) (.var base) fun r0 =>
         .load i64 (.var p8.1) fun rhi =>
         .ret (.var r1, .var r0, .var rhi, ()))))

theorem subwordAlias_out : Func.memLoad subwordAliasProg = fun _ _ p =>
    let base := p.1
    let v8 := p.2.1
    let vhi := p.2.2.1
    .let_ (op2 (.add i64) (.var base) (.imm 1)) fun p1 =>
    .let_ (op2 (.add i64) (.var base) (.imm 8)) fun p8 =>
    .store (t := i64) (.imm 0x1122334455667788#64) (.var base)
      (.store (.var vhi) (.var p8.1)
        (.store (.var v8) (.var p1.1)
          (.load (.bits 8) (.var base) fun r0 =>
           .ret (.var v8, .var r0, .var vhi, ())))) := by
  t_kernel_rfl

theorem subwordAlias_wf : (Func.memLoad subwordAliasProg).Wf :=
  Func.memLoad_wf (by t_wf_reify)

/-! ## 5. Single-predecessor `.group` cache propagation (`Case A` `.imm` + `Case B` chain) -/

def singlePredChainProg : Func [i64, i32, i32, .bool] [i32, .bits 16, i32] := fun _ _ p =>
  let base := p.1
  let v0 := p.2.1
  let w4 := p.2.2.1
  let cond := p.2.2.2.1
  .let_ (op2 (.add i64) (.var base) (.imm 4)) fun p4 =>
  .let_ (op2 (.add i64) (.var base) (.imm 8)) fun p8 =>
  .store (.var v0) (.var base)
    (.store (.var w4) (.var p4.1)
      (.group (sig := [[], []])
        (fun (_b0, b1, ()) =>
          .cons (fun () =>
            .load (.bits 16) (.var p8.1) fun _ =>
            .store (.var w4) (.var p4.1)
              (.store (t := .bits 16) (.imm 77#16) (.var p8.1)
                (.jump b1 ())))
            (.cons (fun () =>
              .load i32 (.var base) fun x0 =>
              .load (.bits 16) (.var p8.1) fun x8 =>
              .load i32 (.var p4.1) fun x4 =>
              .ret (.var x0, .var x8, .var x4, ()))
              .nil))
        (fun (b0, _b1, ()) =>
          .jnz (.var cond)
            (.call "ext" (as := []) (bs := []) () fun _ =>
              .ret (.imm 0#32, .imm 0#16, .imm 0#32, ()))
            (.store (t := .bits 16) (.imm 42#16) (.var p8.1)
              (.jump b0 ())))))

theorem singlePredChain_out : Func.memLoad singlePredChainProg = fun _ _ p =>
    let base := p.1
    let v0 := p.2.1
    let w4 := p.2.2.1
    let cond := p.2.2.2.1
    .let_ (op2 (.add i64) (.var base) (.imm 4)) fun p4 =>
    .let_ (op2 (.add i64) (.var base) (.imm 8)) fun p8 =>
    .store (.var v0) (.var base)
      (.store (.var w4) (.var p4.1)
        (.group (sig := [[], []])
          (fun (_b0, b1, ()) =>
            .cons (fun () =>
              .store (.var w4) (.var p4.1)
                (.store (t := .bits 16) (.imm 77#16) (.var p8.1)
                  (.jump b1 ())))
              (.cons (fun () =>
                .load i32 (.var p4.1) fun x4 =>
                .ret (.var v0, .imm 77#16, .var x4, ()))
                .nil))
          (fun (b0, _b1, ()) =>
            .jnz (.var cond)
              (.call "ext" (as := []) (bs := []) () fun _ =>
                .ret (.imm 0#32, .imm 0#16, .imm 0#32, ()))
              (.store (t := .bits 16) (.imm 42#16) (.var p8.1)
                (.jump b0 ()))))) := by
  t_kernel_rfl

theorem singlePredChain_wf : singlePredChainProg.Wf := by t_wf_reify
theorem singlePredChain_opt_wf : (Func.memLoad singlePredChainProg).Wf :=
  Func.memLoad_wf singlePredChain_wf
theorem singlePredChain_flat : Func.checkTFlat (Func.memLoad singlePredChainProg) = true := by
  t_kernel_rfl

/-- Negative test: when BOTH `k` and `b0` jump to `b1`, `b1` is a join target (`Case C`)
so `77#16` from `b0` must NOT be forwarded into `b1`. -/
def multiPredJoinProg : Func [i64, .bool] [.bits 16] := fun _ _ p =>
  let base := p.1
  let cond := p.2.1
  .group (sig := [[], []])
    (fun (_b0, b1, ()) =>
      .cons (fun () =>
        .store (t := .bits 16) (.imm 77#16) (.var base)
          (.jump b1 ()))
        (.cons (fun () =>
          .load (.bits 16) (.var base) fun r =>
          .ret (.var r, ()))
          .nil))
    (fun (b0, b1, ()) =>
      .jnz (.var cond) (.jump b0 ()) (.jump b1 ()))

theorem multiPredJoin_out : Func.memLoad multiPredJoinProg = fun _ _ p =>
    let base := p.1
    let cond := p.2.1
    .group (sig := [[], []])
      (fun (_b0, b1, ()) =>
        .cons (fun () =>
          .store (t := .bits 16) (.imm 77#16) (.var base)
            (.jump b1 ()))
          (.cons (fun () =>
            .load (.bits 16) (.var base) fun r =>
            .ret (.var r, ()))
            .nil))
      (fun (b0, b1, ()) =>
        .jnz (.var cond) (.jump b0 ()) (.jump b1 ())) := by
  t_kernel_rfl

theorem multiPredJoin_wf : (Func.memLoad multiPredJoinProg).Wf := Func.memLoad_wf (by t_wf_reify)

/-- Semantic WP test for `Case A` + `Case B` chain when `cond = false`
(takes the `b0 -> b1` path). -/
theorem singlePredChain_spec (Γ : Env) (base : BitVec 64) (v0 w4 o0 o4 : BitVec 32)
    (o8 : BitVec 16) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell (t := i32) base o0 ⋆ (cell (t := i32) (base + 4#64) o4 ⋆
      (cell (t := .bits 16) (base + 8#64) o8 ⋆ R))) m) :
    Func.spec Γ (Func.memLoad singlePredChainProg) (base, v0, w4, false, ()) m
      (fun (r0, r8, r4, ()) m' =>
        r0 = v0 ∧ r8 = 77#16 ∧ r4 = w4 ∧
        (cell (t := i32) base v0 ⋆ (cell (t := i32) (base + 4#64) w4 ⋆
          (cell (t := .bits 16) (base + 8#64) 77#16 ⋆ R))) m')
      (fun _ _ _ _ => False) := by
  apply Func.memLoad_spec singlePredChain_wf
  dsimp only [Func.spec, Func.wp, singlePredChainProg]
  wp_unfold
  have hb32 : i32.bytes ≤ 2 ^ 64 := by decide
  have hb16 : (Ty.bits 16).bytes ≤ 2 ^ 64 := by decide
  have h4 : (4 : BitVec 64) = 4#64 := rfl
  have h8 : (8 : BitVec 64) = 8#64 := rfl
  rw [h4, h8]
  obtain ⟨hok0, hm1⟩ := store_cell (t := i32) v0 hb32 hm
  refine ⟨hok0, ?_⟩
  rw [sep_comm] at hm1; simp only [sep_assoc] at hm1
  obtain ⟨hok1, hm2⟩ := store_cell (t := i32) w4 hb32 hm1
  refine ⟨hok1, ?_⟩
  rw [sep_comm] at hm2; simp only [sep_assoc] at hm2
  dsimp only [wp]
  intro Js hc
  rcases Js with ⟨J0, J1, ⟨⟩⟩
  dsimp only [Arg.val]
  refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
  obtain ⟨hok42, hm3⟩ := store_cell (t := .bits 16) 42#16 hb16 hm2
  refine ⟨hok42, hc.1 () _ ?_⟩
  have hl42 : loadVal _ (.bits 16) (base + 8#64) = some 42#16 := loadVal_cell hb16 hm3
  refine ⟨42#16, hl42, ?_⟩
  rw [sep_comm] at hm3; simp only [sep_assoc] at hm3
  rw [sep_comm] at hm3; simp only [sep_assoc] at hm3
  rw [sep_comm] at hm3; simp only [sep_assoc] at hm3
  obtain ⟨hok4, hm4⟩ := store_cell (t := i32) w4 hb32 hm3
  refine ⟨hok4, ?_⟩
  rw [sep_comm] at hm4; simp only [sep_assoc] at hm4
  obtain ⟨hok77, hm5⟩ := store_cell (t := .bits 16) 77#16 hb16 hm4
  refine ⟨hok77, hc.2.1 () _ ?_⟩
  have hl8 : loadVal _ (.bits 16) (base + 8#64) = some 77#16 := loadVal_cell hb16 hm5
  rw [sep_comm] at hm5; simp only [sep_assoc] at hm5
  rw [sep_comm] at hm5; simp only [sep_assoc] at hm5
  have hl0 : loadVal _ i32 base = some v0 := loadVal_cell hb32 hm5
  have hm5_4 := hm5
  rw [sep_comm] at hm5_4; simp only [sep_assoc] at hm5_4
  have hl4 : loadVal _ i32 (base + 4#64) = some w4 := loadVal_cell hb32 hm5_4
  exact ⟨v0, hl0, 77#16, hl8, w4, hl4, rfl, rfl, rfl, hm5⟩

/-! ## 6. Flat pass parity (`OptFlatMem.memLoadFlat_eq`) and axiom audit (`<= std3`) -/

theorem flatSubword_parity :
    OptFlatMem.memLoadFlat [i64, i32, i32, .bool] (reifyFunc singlePredChainProg) =
      reifyFunc (Func.memLoad
        (denoteFunc (as := [i64, i32, i32, .bool]) (reifyFunc singlePredChainProg))) := by
  exact OptFlatMem.memLoadFlat_eq (reifyFunc singlePredChainProg) (by rfl)

#assert_std3 LeanQbe.T.Func.memLoad_wf
#assert_std3 LeanQbe.T.Func.memLoad_spec
#assert_std3 LeanQbe.T.OptFlatMem.memLoadFlat_eq
#assert_std3 LeanQbe.T.MemLoadSubwordTest.sameWidthSubword_out
#assert_std3 LeanQbe.T.MemLoadSubwordTest.sameWidthSubword_spec
#assert_std3 LeanQbe.T.MemLoadSubwordTest.subwordImmSmall_out
#assert_std3 LeanQbe.T.MemLoadSubwordTest.subwordImm64_flat_out
#assert_std3 LeanQbe.T.MemLoadSubwordTest.subwordImm64_reify_out
#assert_std3 LeanQbe.T.MemLoadSubwordTest.subwordLowView_out
#assert_std3 LeanQbe.T.MemLoadSubwordTest.subwordAlias_out
#assert_std3 LeanQbe.T.MemLoadSubwordTest.singlePredChain_out
#assert_std3 LeanQbe.T.MemLoadSubwordTest.singlePredChain_spec
#assert_std3 LeanQbe.T.MemLoadSubwordTest.flatSubword_parity

end LeanQbe.T.MemLoadSubwordTest

end
