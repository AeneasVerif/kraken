/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Module
public import LeanQbe.T.Native.Portable
import LeanQbe.T.Wf
import LeanQbe.T.WfLemmas
import LeanQbe.T.WP
import LeanQbe.T.WPLemmas
import LeanQbe.T.Flat
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Cell
import LeanQbe.T.Logic.FrameCalc.Std.Bytes

/-!
# Shared Arch-Free SA-1 `Expr.stackalloc` Test Module & `FrameCalc` WP Proofs

Defines `saLoopSumFn` (inner `.group` loop inside a `16B @ align 16` `Expr.stackalloc` body),
`saNestedFn` (nested `8B @ align 8` + `16B @ align 16` + sequential `8B @ align 8`), `saMod`,
`FrameCalc` WP proofs (`head_wp_stackalloc` + `reclaim_stackalloc_of_framed`), `saUnit : QbeUnit`,
and `NativeProc` specs (`<= std3`, `0` ISA imports).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.StackAllocContCommon

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open FC.Head

@[expose] public section

/-- `sa_loop_sum(x : i64) -> i64`: allocates a 16-byte 16-byte-aligned stack buffer
`[cur : i64, acc : i64]`, initializes `cur := x, acc := 0`, runs a 4-iteration inner `.group`
loop computing `acc += cur; cur += 1`, loads `acc` and jumps to `done(acc)`, then returns
`acc = 4 * x + 6`. -/
def saLoopSumFn : Fn where
  name := "sa_loop_sum"
  as := [i64]
  rs := [i64]
  body _ _ := fun (x, ()) =>
    .stackalloc 16 16 (ts := [i64])
      (fun p done =>
        .let_ ⟨.add i64, (.var p, .imm 8#64, ())⟩ fun (pAcc, ()) =>
        .store (t := i64) (.var x) (.var p)
        (.store (t := i64) (.imm 0#64) (.var pAcc)
          (.group (sig := [[i64]])
            (fun (lp, ()) =>
              .cons (ts := [i64])
                (fun (i, ()) =>
                  .let_ ⟨.cmp .ult i64 .bool rfl, (.var i, .imm 4#64, ())⟩ fun (cond, ()) =>
                  .jnz (.var cond)
                    (.load i64 (.var p) fun cur =>
                     .load i64 (.var pAcc) fun acc =>
                     .let_ ⟨.add i64, (.var acc, .var cur, ())⟩ fun (acc1, ()) =>
                     .let_ ⟨.add i64, (.var cur, .imm 1#64, ())⟩ fun (cur1, ()) =>
                     .let_ ⟨.add i64, (.var i, .imm 1#64, ())⟩ fun (i1, ()) =>
                     .store (t := i64) (.var cur1) (.var p)
                     (.store (t := i64) (.var acc1) (.var pAcc)
                       (.jump lp (.var i1, ()))))
                    (.load i64 (.var pAcc) fun res =>
                     .jump done (.var res, ())))
                .nil)
            (fun (lp, ()) => .jump lp (.imm 0#64, ())))))
      (fun (res, ()) => .ret (.var res, ()))

/-- `sa_nested(x : i64) -> i64`: exercises nested `stackalloc` (`8B @ align 8` enclosing
`16B @ align 16`) followed by a sequential `8B @ align 8` allocation in the outer continuation,
computing `x + 30`. -/
def saNestedFn : Fn where
  name := "sa_nested"
  as := [i64]
  rs := [i64]
  body _ _ := fun (x, ()) =>
    .stackalloc 8 8 (ts := [i64])
      (fun pOuter doneOuter =>
        .store (t := i64) (.var x) (.var pOuter)
        (.stackalloc 16 16 (ts := [i64])
          (fun pInner doneInner =>
            .let_ ⟨.add i64, (.var pInner, .imm 8#64, ())⟩ fun (pIn8, ()) =>
            .store (t := i64) (.imm 10#64) (.var pInner)
            (.store (t := i64) (.imm 20#64) (.var pIn8)
              (.load i64 (.var pInner) fun a =>
               .load i64 (.var pIn8) fun b =>
               .let_ ⟨.add i64, (.var a, .var b, ())⟩ fun (s, ()) =>
               .jump doneInner (.var s, ()))))
          (fun (s, ()) =>
            .load i64 (.var pOuter) fun x0 =>
            .let_ ⟨.add i64, (.var x0, .var s, ())⟩ fun (tot, ()) =>
            .jump doneOuter (.var tot, ()))))
      (fun (tot, ()) =>
        .stackalloc 8 8 (ts := [i64])
          (fun pSeq doneSeq =>
            .store (t := i64) (.var tot) (.var pSeq)
            (.load i64 (.var pSeq) fun out =>
             .jump doneSeq (.var out, ())))
          (fun (out, ()) => .ret (.var out, ())))

def saMod : Module := ⟨[saLoopSumFn, saNestedFn], [], [], []⟩

def saEnv : Env
  | "sa_loop_sum", [.bits 64], [.bits 64] => fun (x, ()) m Q _ => Q (4#64 * x + 6#64, ()) m
  | "sa_nested", [.bits 64], [.bits 64] => fun (x, ()) m Q _ => Q (x + 30#64, ()) m
  | _, _, _ => fun _ _ _ _ => False

def saAbi (x : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm x]

def saDom (x : UInt64) : NativeDom :=
  nativeArenaDom (saAbi x)

def saLoopSumPost (x : UInt64) : NativePost :=
  fun _ obs => obs.rc = 4#64 * x.toBitVec + 6#64 ∧ obs.outs = #[]

def saNestedPost (x : UInt64) : NativePost :=
  fun _ obs => obs.rc = x.toBitVec + 30#64 ∧ obs.outs = #[]

abbrev saExports : List Sym := ["sa_loop_sum", "sa_nested"]

end

public theorem saDom_empty (x : UInt64) : saDom x #[] = true := rfl
public theorem saLoopSum_wf : saLoopSumFn.Wf := by t_wf_reify
public theorem saNested_wf : saNestedFn.Wf := by t_wf_reify
public theorem saMod_acyclic : saMod.checkAcyclic = true := by t_kernel_rfl

private theorem bytes_to_two_cells {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hlen : bs.length = 16) (hm : (R ⋆ bytes p bs) m) :
    (cell64 p (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))) ⋆
      (cell64 (p + 8#64) (BitVec.ofInt 64 (Int.ofBytes (bs.drop 8))) ⋆ R)) m := by
  have ht : (bs.take 8).length = 8 := by simp [hlen]
  have hd : (bs.drop 8).length = 8 := by simp [hlen]
  have h1 : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
  have hsp : (R ⋆ (bytes p (bs.take 8) ⋆ bytes (p + 8#64) (bs.drop 8))) m := by
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hb => ?_) hm
    rw [h1] at hb
    have hsplit := LeanQbe.T.FC.bytes_append_split p (bs.take 8) (bs.drop 8) 8 ht
      (by simp [hlen])
    rwa [hsplit] at hb
  have hcells : (R ⋆ (cell64 p (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))) ⋆
      cell64 (p + 8#64) (BitVec.ofInt 64 (Int.ofBytes (bs.drop 8))))) m :=
    Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ => Std.ExtHashMap.sep_mono
        (fun _ hb => LeanQbe.T.FC.cell64_of_bytes p (bs.take 8) ht _ hb)
        (fun _ hb => LeanQbe.T.FC.cell64_of_bytes (p + 8#64) (bs.drop 8) hd _ hb)) hsp
  exact sep_cast hcells (by ac_rfl)

private theorem two_cells_to_bytes_sep {p v0 v1 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v0 ⋆ (cell64 (p + 8#64) v1 ⋆ R)) m) :
    (bytes p (Int.toBytes 8 v0.toInt ++ Int.toBytes 8 v1.toInt) ⋆ R) m := by
  have hm1 : ((bytes p (Int.toBytes 8 v0.toInt) ⋆
      bytes (p + 8#64) (Int.toBytes 8 v1.toInt)) ⋆ R) m :=
    sep_cast hm (by unfold cell64; ac_rfl)
  refine Std.ExtHashMap.sep_mono (fun m' hb => ?_) (fun _ h => h) hm1
  have hlen0 : (Int.toBytes 8 v0.toInt).length = 8 := Int.toBytes_length 8 v0.toInt
  have hlen1 : (Int.toBytes 8 v1.toInt).length = 8 := Int.toBytes_length 8 v1.toInt
  have hsplit := LeanQbe.T.FC.bytes_append_split p (Int.toBytes 8 v0.toInt)
    (Int.toBytes 8 v1.toInt) 8 hlen0 (by simp [hlen0, hlen1])
  rwa [hsplit]

private theorem bytes_to_one_cell {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hlen : bs.length = 8) (hm : (R ⋆ bytes p bs) m) :
    (cell64 p (BitVec.ofInt 64 (Int.ofBytes bs)) ⋆ R) m := by
  have h1 : (R ⋆ cell64 p (BitVec.ofInt 64 (Int.ofBytes bs))) m :=
    Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ hb => LeanQbe.T.FC.cell64_of_bytes p bs hlen _ hb) hm
  exact sep_cast h1 (by ac_rfl)

public theorem saLoopSum_wp (Γ : Env) (x : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hQ : Q (4#64 * x + 6#64, ()) m) :
    Func.wp Γ saLoopSumFn.body (x, ()) m Q X := by
  dsimp only [Func.wp, saLoopSumFn]
  refine head_wp_stackalloc (H := Eq m) rfl (checkStackAllocOk_iff.mp rfl) ?_
  intro p bs _ hlen m_all hm_all done hdone
  have hm0 := bytes_to_two_cells hlen hm_all
  refine head_wp_add rfl rfl ?_
  refine head_wp_store rfl rfl (store_cell64 x hm0) fun m1 hm1 => ?_
  have hm1' : (cell64 (p + 8#64) (BitVec.ofInt 64 (Int.ofBytes (bs.drop 8))) ⋆
      (cell64 p x ⋆ Eq m)) m1 := sep_cast hm1 (by ac_rfl)
  refine head_wp_store rfl rfl (store_cell64 0#64 hm1') fun m2 hm2 => ?_
  let inv : Nat → Tup Val [i64] → Mem 64 → Prop := fun rem (i, ()) m_lp =>
    rem = 4 - i.toNat ∧ i.toNat ≤ 4 ∧
    ∃ cur acc : BitVec 64,
      cur = x + i ∧
      acc = (match i.toNat with
             | 0 => 0#64
             | 1 => x
             | 2 => 2#64 * x + 1#64
             | 3 => 3#64 * x + 3#64
             | _ => 4#64 * x + 6#64) ∧
      (cell64 p cur ⋆ (cell64 (p + 8#64) acc ⋆ Eq m)) m_lp
  refine wp_loop_group inv ?_
    (fun J hJ => hJ 4 (0#64, ()) m2 ⟨rfl, by decide, x, 0#64, by simp, rfl, by
      dsimp only [Arg.val] at hm2; exact sep_cast hm2 (by ac_rfl)⟩)
  intro J k ⟨i, ⟨⟩⟩ m_lp hJ ⟨hrem, hle, cur, acc, hcur, hacc, hm_lp⟩
  dsimp only [Blocks.get_here]
  refine head_wp_cmp_ult rfl rfl ?_
  refine head_wp_jnz rfl (fun hlt => ?_) (fun hge => ?_)
  · have hltNat : i.toNat < 4 := by
      simpa using BitVec.ult_iff_toNat_lt.mp hlt
    refine head_wp_load rfl (loadVal_cell64 hm_lp) ?_
    have hm_acc : (cell64 (p + 8#64) acc ⋆ (cell64 p cur ⋆ Eq m)) m_lp :=
      sep_cast hm_lp (by ac_rfl)
    refine head_wp_load rfl (loadVal_cell64 hm_acc) ?_
    refine head_wp_add rfl rfl ?_
    refine head_wp_add rfl rfl ?_
    refine head_wp_add rfl rfl ?_
    refine head_wp_store rfl rfl (store_cell64 (cur + 1#64) hm_lp) fun m_s1 hm_s1 => ?_
    have hm_s1' : (cell64 (p + 8#64) acc ⋆ (cell64 p (cur + 1#64) ⋆ Eq m)) m_s1 := by
      dsimp only [Arg.val] at hm_s1; exact sep_cast hm_s1 (by ac_rfl)
    refine head_wp_store rfl rfl (store_cell64 (acc + cur) hm_s1') fun m_s2 hm_s2 => ?_
    have hi1_nat : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add]; simp; omega
    refine hJ (4 - (i.toNat + 1)) (i + 1#64, ()) m_s2 (by omega) ⟨by rw [hi1_nat], by omega,
      cur + 1#64, acc + cur, by rw [hcur, BitVec.add_assoc], ?_, by
        dsimp only [Arg.val] at hm_s2; exact sep_cast hm_s2 (by ac_rfl)⟩
    rw [hi1_nat, hacc, hcur]
    have hi_eq : i = BitVec.ofNat 64 i.toNat := by simp
    match hi : i.toNat with
    | 0 => rw [hi] at hi_eq; subst hi_eq; grind
    | 1 => rw [hi] at hi_eq; subst hi_eq; grind
    | 2 => rw [hi] at hi_eq; subst hi_eq; grind
    | 3 => rw [hi] at hi_eq; subst hi_eq; grind
    | n + 4 => omega
  · have hi4 : i.toNat = 4 := by
      have hnot : ¬ (i.toNat < 4) := by
        intro h
        have ht : i.ult 4#64 = true := BitVec.ult_iff_toNat_lt.mpr (by simpa using h)
        dsimp only [Arg.val] at hge; rw [ht] at hge; cases hge
      omega
    have hm_acc : (cell64 (p + 8#64) acc ⋆ (cell64 p cur ⋆ Eq m)) m_lp :=
      sep_cast hm_lp (by ac_rfl)
    refine head_wp_load rfl (loadVal_cell64 hm_acc) ?_
    refine hdone (acc, ()) m_lp ?_
    have hmemB := two_cells_to_bytes_sep hm_lp
    refine reclaim_stackalloc_of_framed hmemB
      (by simp [Int.toBytes_length]) ?_
    intro m' hm'
    subst hm'
    rw [hacc, hi4]
    exact hQ

public theorem saNested_wp (Γ : Env) (x : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hQ : Q (x + 30#64, ()) m) :
    Func.wp Γ saNestedFn.body (x, ()) m Q X := by
  dsimp only [Func.wp, saNestedFn]
  refine head_wp_stackalloc (H := Eq m) rfl (checkStackAllocOk_iff.mp rfl) ?_
  intro pO bsO _ hlenO mO hmO doneO hdoneO
  have hmO0 := bytes_to_one_cell hlenO hmO
  refine head_wp_store rfl rfl (store_cell64 x hmO0) fun mO1 hmO1 => ?_
  refine head_wp_stackalloc (H := Eq mO1) rfl (checkStackAllocOk_iff.mp rfl) ?_
  intro pI bsI _ hlenI mI hmI doneI hdoneI
  have hmI0 := bytes_to_two_cells hlenI hmI
  refine head_wp_add rfl rfl ?_
  refine head_wp_store rfl rfl (store_cell64 10#64 hmI0) fun mI1 hmI1 => ?_
  have hmI1' : (cell64 (pI + 8#64) (BitVec.ofInt 64 (Int.ofBytes (bsI.drop 8))) ⋆
      (cell64 pI 10#64 ⋆ Eq mO1)) mI1 := sep_cast hmI1 (by ac_rfl)
  refine head_wp_store rfl rfl (store_cell64 20#64 hmI1') fun mI2 hmI2 => ?_
  have hmI2a : (cell64 pI 10#64 ⋆ (cell64 (pI + 8#64) 20#64 ⋆ Eq mO1)) mI2 := by
    dsimp only [Arg.val] at hmI2; exact sep_cast hmI2 (by ac_rfl)
  refine head_wp_load rfl (loadVal_cell64 hmI2a) ?_
  have hmI2b : (cell64 (pI + 8#64) 20#64 ⋆ (cell64 pI 10#64 ⋆ Eq mO1)) mI2 :=
    sep_cast hmI2a (by ac_rfl)
  refine head_wp_load rfl (loadVal_cell64 hmI2b) ?_
  refine head_wp_add rfl rfl ?_
  refine hdoneI (10#64 + 20#64, ()) mI2 ?_
  refine reclaim_stackalloc_of_framed (two_cells_to_bytes_sep hmI2a)
    (by simp [Int.toBytes_length]) ?_
  intro mMid hmMid; subst hmMid
  refine head_wp_load rfl (loadVal_cell64 hmO1) ?_
  refine head_wp_add rfl rfl ?_
  refine hdoneO (x + (10#64 + 20#64), ()) mO1 ?_
  have hmemO : (bytes pO (Int.toBytes 8 x.toInt) ⋆ Eq m) mO1 := hmO1
  refine reclaim_stackalloc_of_framed hmemO (Int.toBytes_length 8 x.toInt) ?_
  intro mMid2 hmMid2; subst hmMid2
  refine head_wp_stackalloc (H := Eq m) rfl (checkStackAllocOk_iff.mp rfl) ?_
  intro pS bsS _ hlenS mS hmS doneS hdoneS
  have hmS0 := bytes_to_one_cell hlenS hmS
  refine head_wp_store rfl rfl (store_cell64 (x + (10#64 + 20#64)) hmS0) fun mS1 hmS1 => ?_
  refine head_wp_load rfl (loadVal_cell64 hmS1) ?_
  refine hdoneS (x + (10#64 + 20#64), ()) mS1 ?_
  have hmemS : (bytes pS (Int.toBytes 8 (x + (10#64 + 20#64)).toInt) ⋆ Eq m) mS1 := hmS1
  refine reclaim_stackalloc_of_framed hmemS (Int.toBytes_length 8 _) ?_
  intro mEnd hmEnd; subst hmEnd
  simpa [show (10#64 : BitVec 64) + 20#64 = 30#64 by decide] using hQ

public theorem saMod_moduleOk : ModuleOk saEnv saMod := by
  refine Module.moduleOk_of_checkAcyclic saMod_acyclic ?_ ?_
  · intro fn hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact saLoopSum_wf
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact saNested_wf
      · nomatch hmem
  · intro fn hmem xs m Q X hspec
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rcases xs with ⟨x, ⟨⟩⟩
      exact saLoopSum_wp saEnv x m Q X hspec
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · rcases xs with ⟨x, ⟨⟩⟩
        exact saNested_wp saEnv x m Q X hspec
      · nomatch hmem

@[expose] public def saUnit : QbeUnit where
  mod := saMod
  env := saEnv
  modOk := saMod_moduleOk

public theorem saLoopSum_callSpec (x : UInt64) :
    QbeCallSpec saUnit "sa_loop_sum" (saAbi x) (saDom x) (saLoopSumPost x) := by
  refine ⟨saLoopSumFn.body, List.mem_cons_self, rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  refine saLoopSum_wp saEnv x.toBitVec m _ _ ?_
  exact ⟨#[], ArenaReadsOuts.empty, rfl, rfl⟩

public theorem saNested_callSpec (x : UInt64) :
    QbeCallSpec saUnit "sa_nested" (saAbi x) (saDom x) (saNestedPost x) := by
  refine ⟨saNestedFn.body, List.mem_cons_of_mem _ List.mem_cons_self, rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  refine saNested_wp saEnv x.toBitVec m _ _ ?_
  exact ⟨#[], ArenaReadsOuts.empty, rfl, rfl⟩

@[expose] public def saLoopSumProc (x : UInt64) : NativeProc :=
  ⟨saUnit, "sa_loop_sum", saAbi x, saDom x, saLoopSumPost x, saLoopSum_callSpec x⟩

@[expose] public def saNestedProc (x : UInt64) : NativeProc :=
  ⟨saUnit, "sa_nested", saAbi x, saDom x, saNestedPost x, saNested_callSpec x⟩

end LeanQbeTest.T.Common.StackAllocContCommon
