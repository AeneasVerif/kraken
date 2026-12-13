/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.Proofs.ExecKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# Shared Container Dispatch & Driver WP Kit (`Std/Containers/Proofs/ExecDispatchKit.lean`)

Kernel-checked (`set_option framecalc.check true`, `<= std3`) QBE AST combinators and weakest
precondition lemmas shared across `Proofs/{BitSet,RingBuf,BinaryHeap}`:
- Post-dispatch call/temp-cell helpers (`opCall1`, `opCall2`, `opVoidCall1Const`,
  `opTmpCall2`, `opTmpCall3`) and their WP rules (`wp_opCall*`, `wp_opTmpCall*`)
- Equality-chain switch combinator (`opCaseEq`, `opSwitch`, `wp_opSwitch`)
- Shared `c0_*_exec` preamble, loop, exit, and `slot64ExecDriverExpr` harnesses
- Shared `c0_*_fi6` AST/WP combinator and `Spec6At` table helper (`containerFi6Expr`,
  `wp_containerFi6`, `containerFi6Spec6_ofTable`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Std.Containers.Proofs.ExecDispatchKit

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.Std.Containers.Spec.ExecCommon
local macro "u64ToLeBytes" : term => `(LeanQbe.T.Std.Containers.Spec.ExecCommon.u64ToLeBytes)
open LeanQbe.T.Std.Containers.Proofs.ExecKit
open scoped LeanQbe.T.FC

private theorem edk_swap12 (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem edk_rot2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by
  rw [sep_assoc, edk_swap12 A B] at h; exact h

private theorem edk_unrot2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by
  rw [edk_swap12 B A, ← sep_assoc] at h; exact h

private theorem edk_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by
  rwa [sep_assoc] at h

private theorem edk_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := by
  rwa [← sep_assoc] at h

/-! ## 1. Address, Arithmetic, Branch, & Post-Dispatch Call Combinators -/

@[expose] public noncomputable def addrWord64 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (base : V i64) (idx : BitVec 32) (k : V i64 → Expr V L rs) : Expr V L rs :=
  .let_ ⟨OpCode.sext 32 64, (Arg.imm idx, ())⟩ fun p0 =>
    .let_ ⟨OpCode.mul i64, (Arg.var p0.fst, Arg.imm 8, ())⟩ fun p1 =>
      .let_ ⟨OpCode.add i64, (Arg.var base, Arg.var p1.fst, ())⟩ fun p2 => k p2.fst

@[expose] public noncomputable def storeWord64 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (base : V i64) (idx : BitVec 32) (val : Arg V i64) (next : Expr V L rs) : Expr V L rs :=
  addrWord64 base idx fun pa => .store val (Arg.var pa) next

@[expose] public noncomputable def tmpPostExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (pTmp : V i64) (mult : BitVec 64) (ok : Tup V [i64]) (J : L [i64]) : Expr V L rs :=
  .load i64 (Arg.var pTmp) fun tv =>
    .let_ ⟨OpCode.mul i64, (Arg.var tv, Arg.imm mult, ())⟩ fun pm =>
      .let_ ⟨OpCode.xor i64, (Arg.var ok.fst, Arg.var pm.fst, ())⟩ fun px =>
        .jump J (Arg.var px.fst, ())

private theorem wp_op_shl64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} :
    wp Γ Q X (.let_ ⟨OpCode.shl i64, (a, b, ())⟩ k) m =
      wp Γ Q X (k (a.val <<< (b.val.toNat % 64), ())) m := by
  rw [wp_let_shl_eq]; rfl

private theorem wp_op_lshr64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} :
    wp Γ Q X (.let_ ⟨OpCode.lshr i64, (a, b, ())⟩ k) m =
      wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m := by
  rw [wp_let_lshr_eq]; rfl

private theorem wp_op_mul64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} :
    wp Γ Q X (.let_ ⟨OpCode.mul i64, (a, b, ())⟩ k) m =
      wp Γ Q X (k (a.val * b.val, ())) m := by
  rw [wp_let_mul_eq]; rfl

private theorem wp_op_add64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} :
    wp Γ Q X (.let_ ⟨OpCode.add i64, (a, b, ())⟩ k) m =
      wp Γ Q X (k (a.val + b.val, ())) m := by
  rw [wp_let_add_eq]; rfl

private theorem wp_op_xor64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} :
    wp Γ Q X (.let_ ⟨OpCode.xor i64, (a, b, ())⟩ k) m =
      wp Γ Q X (k (a.val ^^^ b.val, ())) m := by
  rw [wp_let_xor_eq]; rfl

private theorem wp_op_sext32_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs} :
    wp Γ Q X (.let_ ⟨OpCode.sext 32 64, (a, ())⟩ k) m =
      wp Γ Q X (k (a.val.signExtend 64, ())) m := by
  rw [wp_let_sext_eq]

private theorem wp_addrWord64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {idx : BitVec 32} {k : BitVec 64 → Expr Val Cont rs} :
    wp Γ Q X (addrWord64 base idx k) m =
      wp Γ Q X (k (base + idx.signExtend 64 * 8#64)) m := by
  dsimp only [addrWord64]; rw [wp_op_sext32_64, wp_op_mul64, wp_op_add64]; rfl

private theorem wp_storeWord64_arr2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {workPtr : BitVec 64} {idx : BitVec 32} {iNat : Nat} (hi : iNat < 2)
    (hEq : idx.signExtend 64 * 8#64 = BitVec.ofNat 64 (8 * iNat))
    {xs : List (BitVec 64)} (hLen : xs.length = 2) {val : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {next : Expr Val Cont rs}
    (hm : (array (t := i64) workPtr xs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) workPtr (xs.set iNat val.val) ⋆ R) m' → wp Γ Q X next m') :
    wp Γ Q X (storeWord64 workPtr idx val next) m := by
  dsimp only [storeWord64]; rw [← array64_eq_array] at hm; rw [wp_addrWord64]
  exact wp_store_array64 (base := workPtr) (xs := xs) (i := iNat) (R := R)
    (by dsimp only [Arg.val_var]; rw [hEq]) (hLen ▸ hi) hm fun m' hm' =>
    hk m' (by rw [array64_eq_array] at hm'; exact hm')

private theorem wp_cmp_eq_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {code k : BitVec 64} (t e : Expr Val Cont rs)
    (ht : code = k → wp Γ Q X t m) (hf : code ≠ k → wp Γ Q X e m) :
    wp Γ Q X (.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
      (Arg.var code, Arg.imm k, ())⟩ fun p => .jnz (Arg.var p.fst) t e) m := by
  rw [show (⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm k, ())⟩ :
      Op Val [Ty.bool]) = Op.mk (.cmp .eq i64 .bool rfl) (Arg.var code, Arg.imm k, ()) from rfl,
    wp_let_cmp_eq, wp_jnz]
  dsimp only [cast_eq, liftCmp, OpCode.eq, Arg.val_var, Arg.val_imm, evalBits_eq_beq]
  exact ⟨fun h => ht (beq_iff_eq.mp h), fun h => hf (mt beq_iff_eq.mpr (Bool.eq_false_iff.mp h))⟩

private theorem wp_cmp_ult_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {b : Arg Val i64} (t e : Expr Val Cont rs)
    (ht : a.toNat < b.val.toNat → wp Γ Q X t m)
    (hf : b.val.toNat ≤ a.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool (by simp),
      (Arg.var a, b, ())⟩ fun p => .jnz (Arg.var p.fst) t e) m := by
  rw [show (⟨OpCode.cmp CmpOp.ult i64 Ty.bool (by simp), (Arg.var a, b, ())⟩ :
      Op Val [Ty.bool]) = Op.mk (.cmp .ult i64 .bool rfl) (Arg.var a, b, ()) from rfl,
    wp_let_cmp_eq, wp_jnz]
  dsimp only [cast_eq, liftCmp, OpCode.ult, Arg.val_var, evalBits_ult_eq, BitVec.ult]
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => hf (Nat.le_of_not_lt (of_decide_eq_false h))⟩

/-- One-argument call forwarding its `i64` result directly to join continuation `J`. -/
@[expose] public noncomputable def opCall1 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (fn : Sym) (a0 : V i64) (J : L [i64]) : Expr V L rs :=
  .call fn (as := [i64]) (bs := [i64]) (Arg.var a0, ()) fun r => .jump J (Arg.var r.fst, ())

/-- Two-argument call forwarding its `i64` result directly to join continuation `J`. -/
@[expose] public noncomputable def opCall2 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (fn : Sym) (a0 a1 : V i64) (J : L [i64]) : Expr V L rs :=
  .call fn (as := [i64, i64]) (bs := [i64]) (Arg.var a0, Arg.var a1, ()) fun r =>
    .jump J (Arg.var r.fst, ())

/-- One-argument void call jumping to `J` with constant `retVal`. -/
@[expose] public noncomputable def opVoidCall1Const
    {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (fn : Sym) (a0 : V i64) (retVal : BitVec 64) (J : L [i64]) : Expr V L rs :=
  .call fn (as := [i64]) (bs := []) (Arg.var a0, ()) fun _ => .jump J (Arg.imm retVal, ())

/-- Zeroes `pTmp`, calls `fn(a0, pTmp)`, and jumps to `J` with `ok ^^^ ((*pTmp) * mult)`. -/
@[expose] public noncomputable def opTmpCall2 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (fn : Sym) (a0 pTmp : V i64) (mult : BitVec 64) (J : L [i64]) : Expr V L rs :=
  .store (Arg.imm (t := i64) 0) (Arg.var pTmp)
    (.call fn (as := [i64, i64]) (bs := [i64]) (Arg.var a0, Arg.var pTmp, ()) fun ok =>
      tmpPostExpr pTmp mult ok J)

/-- Zeroes `pTmp`, calls `fn(a0, a1, pTmp)`, and jumps to `J` with `ok ^^^ ((*pTmp) * mult)`. -/
@[expose] public noncomputable def opTmpCall3 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (fn : Sym) (a0 a1 pTmp : V i64) (mult : BitVec 64) (J : L [i64]) : Expr V L rs :=
  .store (Arg.imm (t := i64) 0) (Arg.var pTmp)
    (.call fn (as := [i64, i64, i64]) (bs := [i64]) (Arg.var a0, Arg.var a1, Arg.var pTmp, ())
      fun ok => tmpPostExpr pTmp mult ok J)

public theorem wp_opCall1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fn : Sym} {spec : Spec [i64] [i64]} {a0 : BitVec 64} {J : Cont [i64]} {m : Mem 64}
    (hCall : Γ.Has fn spec) (hSpec : spec (a0, ()) m (fun r m' => J (r.fst, ()) m') X) :
    wp Γ Q X (opCall1 fn a0 J) m := by
  dsimp only [opCall1]; apply wp_call_of_spec; apply hCall; exact hSpec

public theorem wp_opCall2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fn : Sym} {spec : Spec [i64, i64] [i64]} {a0 a1 : BitVec 64} {J : Cont [i64]} {m : Mem 64}
    (hCall : Γ.Has fn spec) (hSpec : spec (a0, a1, ()) m (fun r m' => J (r.fst, ()) m') X) :
    wp Γ Q X (opCall2 fn a0 a1 J) m := by
  dsimp only [opCall2]; apply wp_call_of_spec; apply hCall; exact hSpec

public theorem wp_opVoidCall1Const {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fn : Sym} {spec : Spec [i64] []} {a0 retVal : BitVec 64} {J : Cont [i64]} {m : Mem 64}
    (hCall : Γ.Has fn spec) (hSpec : spec (a0, ()) m (fun _ m' => J (retVal, ()) m') X) :
    wp Γ Q X (opVoidCall1Const fn a0 retVal J) m := by
  dsimp only [opVoidCall1Const]; apply wp_call_of_spec; apply hCall; exact hSpec

private theorem wp_tmpPostExpr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pTmp mult tv : BitVec 64} {ok : Tup Val [i64]} {J : Cont [i64]}
    {R2 : Mem 64 → Prop} {m2 : Mem 64}
    (hm2 : (cell64 pTmp tv ⋆ R2) m2) (hJ : J (ok.fst ^^^ (tv * mult), ()) m2) :
    wp Γ Q X (tmpPostExpr pTmp mult ok J) m2 := by
  dsimp only [tmpPostExpr]
  refine wp_load_cell64 hm2 ?_
  rw [wp_op_mul64, wp_op_xor64, wp_jump]; exact hJ

public theorem wp_opTmpCall2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fn : Sym} {spec : Spec [i64, i64] [i64]} {a0 pTmp tmpVal mult : BitVec 64}
    {J : Cont [i64]} {Rc : Mem 64 → Prop} {m : Mem 64}
    (hCall : Γ.Has fn spec) (hm : (cell64 pTmp tmpVal ⋆ Rc) m)
    (hSpec : ∀ (P : Post [i64]),
      (∀ ok m2 (tv : BitVec 64) (R2 : Mem 64 → Prop),
        (cell64 pTmp tv ⋆ R2) m2 → J (ok.fst ^^^ (tv * mult), ()) m2 → P ok m2) →
      ∀ m1, (cell64 pTmp 0#64 ⋆ Rc) m1 → spec (a0, pTmp, ()) m1 P X) :
    wp Γ Q X (opTmpCall2 fn a0 pTmp mult J) m := by
  dsimp only [opTmpCall2]
  refine wp_store_cell64 (v0 := tmpVal) hm fun m1 hm1 => ?_
  apply wp_call_of_spec; apply hCall
  exact hSpec _ (fun _ _ _ _ hm2 hJ => wp_tmpPostExpr hm2 hJ) m1 hm1

public theorem wp_opTmpCall3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fn : Sym} {spec : Spec [i64, i64, i64] [i64]} {a0 a1 pTmp tmpVal mult : BitVec 64}
    {J : Cont [i64]} {Rc : Mem 64 → Prop} {m : Mem 64}
    (hCall : Γ.Has fn spec) (hm : (cell64 pTmp tmpVal ⋆ Rc) m)
    (hSpec : ∀ (P : Post [i64]),
      (∀ ok m2 (tv : BitVec 64) (R2 : Mem 64 → Prop),
        (cell64 pTmp tv ⋆ R2) m2 → J (ok.fst ^^^ (tv * mult), ()) m2 → P ok m2) →
      ∀ m1, (cell64 pTmp 0#64 ⋆ Rc) m1 → spec (a0, a1, pTmp, ()) m1 P X) :
    wp Γ Q X (opTmpCall3 fn a0 a1 pTmp mult J) m := by
  dsimp only [opTmpCall3]
  refine wp_store_cell64 (v0 := tmpVal) hm fun m1 hm1 => ?_
  apply wp_call_of_spec; apply hCall
  exact hSpec _ (fun _ _ _ _ hm2 hJ => wp_tmpPostExpr hm2 hJ) m1 hm1

/-- One-line helper closing postconditions of `opTmpCall2`/`opTmpCall3` branches. -/
public theorem opTmpPost_done {pTmp mult ret okRes tv : BitVec 64} {J J' : Cont [i64]}
    {P : Post [i64]} {St R : Mem 64 → Prop} {m2 : Mem 64}
    (hP : ∀ ok mx (tv' : BitVec 64) (R2 : Mem 64 → Prop),
      (cell64 pTmp tv' ⋆ R2) mx → J' (ok.fst ^^^ (tv' * mult), ()) mx → P ok mx)
    (hJ' : ∀ v mx, J (v, ()) mx → J' (v, ()) mx)
    (hrc : ret ^^^ (tv * mult) = okRes)
    (hQ : ∀ mx tx, (St ⋆ cell64 pTmp tx ⋆ R) mx → J (okRes, ()) mx)
    (hm2 : (St ⋆ cell64 pTmp tv ⋆ R) m2) : P (ret, ()) m2 :=
  hP (ret, ()) m2 tv (St ⋆ R) (edk_rot2 hm2) (hJ' _ _ (hrc ▸ hQ m2 tv hm2))

/-! ## 2. Equality-Chain Opcode Switch Combinator -/

/-- One `if (code == k) thenE else { elseK Js }` branch emitted by `tqbe` for opcode chains. -/
@[expose] public noncomputable def opCaseEq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (code : V i64) (k : BitVec 64) (J : L [i64])
    (thenE : Expr V L rs) (elseK : L [i64] → Expr V L rs) : Expr V L rs :=
  .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm k, ())⟩ fun p =>
    .jnz (Arg.var p.fst) thenE
      (.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun (p : Tup V [i64]) => .jump J (Arg.var p.fst, ())) Blocks.nil)
        fun Js => elseK Js.fst)

/-- Opcode dispatch chain matching `if (code == k_0) ... else if (code == k_n) ... else dflt`.
The final singleton branch omits the redundant join `.group`, matching `tqbe` output verbatim. -/
@[expose] public noncomputable def opSwitch {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (code : V i64) (J : L [i64]) :
    List (BitVec 64 × (L [i64] → Expr V L rs)) → (L [i64] → Expr V L rs) → Expr V L rs
  | [], dflt => dflt J
  | [(k, br)], dflt =>
    .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm k, ())⟩ fun p =>
      .jnz (Arg.var p.fst) (br J) (dflt J)
  | (k, br) :: rest, dflt => opCaseEq code k J (br J) (fun J' => opSwitch code J' rest dflt)

/-- Generic WP rule for `opSwitch`, threading continuation implication `J → J'` through join
blocks so callers dispatch each branch directly with a uniform continuation `J'`. -/
public theorem wp_opSwitch {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {code : BitVec 64} {m : Mem 64} :
    ∀ {J : Cont [i64]}
      (branches : List (BitVec 64 × (Cont [i64] → Expr Val Cont rs)))
      (dflt : Cont [i64] → Expr Val Cont rs),
      (∀ c br, (c, br) ∈ branches → code = c →
        ∀ J' : Cont [i64], (∀ v mx, J (v, ()) mx → J' (v, ()) mx) → wp Γ Q X (br J') m) →
      ((∀ c br, (c, br) ∈ branches → code ≠ c) →
        ∀ J' : Cont [i64], (∀ v mx, J (v, ()) mx → J' (v, ()) mx) → wp Γ Q X (dflt J') m) →
      wp Γ Q X (opSwitch code J branches dflt) m
  | J, [], dflt, _, hDflt => hDflt (fun _ _ h => nomatch h) J (fun _ _ h => h)
  | J, [(k, br)], dflt, hBr, hDflt =>
    wp_cmp_eq_jnz (br J) (dflt J)
      (fun hk => hBr k br List.mem_cons_self hk J fun _ _ h => h) fun hk =>
      hDflt (fun c br' hmem => by
        rcases List.mem_singleton.mp hmem with ⟨rfl, _⟩; exact hk) J fun _ _ h => h
  | J, (k, br) :: b2 :: rest, dflt, hBr, hDflt =>
    wp_cmp_eq_jnz (br J) _
      (fun hk => hBr k br List.mem_cons_self hk J fun _ _ h => h) fun hk =>
      wp_join_group J (fun _ xs mx hx => by rcases xs with ⟨v, ⟨⟩⟩; exact hx) fun J' hJ' =>
        wp_opSwitch (J := J') (b2 :: rest) dflt
          (fun c br' hm hc J'' hJ'' =>
            hBr c br' (.tail _ hm) hc J'' fun v mx hv => hJ'' v mx (hJ' (v, ()) mx hv))
          fun hne J'' hJ'' =>
            hDflt (fun c br' hm => by
              rcases List.mem_cons.mp hm with ⟨rfl, _⟩ | h2
              · exact hk
              · exact hne c br' h2) J'' fun v mx hv => hJ'' v mx (hJ' (v, ()) mx hv)

/-! ## 3. Shared `c0_*_exec` Preamble, Loop, Exit, & `slot64ExecDriver` -/

/-- Guard `if (workLen < minCap) { if (workPtr != 0 && workLen >= 16) { ... } return 0; }`. -/
@[expose] public noncomputable def containerExecPreambleExpr {V : Ty → Type} {L : List Ty → Type}
    (minCap : BitVec 64) (workPtr workLen : V i64) (cont : Expr V L [i64]) :
    Expr V L [i64] :=
  .let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool (by simp), (Arg.var workLen, Arg.imm minCap, ())⟩
    fun p_1 =>
    .jnz (Arg.var p_1.fst)
      (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .ret (Arg.imm (t := i64) 0, ()))
          Blocks.nil)
        fun Js =>
        .let_ ⟨OpCode.cmp CmpOp.ne i64 Ty.bool (by simp), (Arg.var workPtr, Arg.imm 0, ())⟩
          fun p_2 =>
          .jnz (Arg.var p_2.fst)
            (.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool (by simp),
                (Arg.var workLen, Arg.imm 16, ())⟩ fun p_3 =>
              .jnz (Arg.var p_3.fst)
                (storeWord64 workPtr 0 (Arg.imm 0)
                  (storeWord64 workPtr 1 (Arg.imm 0) (.jump Js.fst ())))
                (.jump Js.fst ()))
            (.jump Js.fst ()))
      cont

/-- Discharges `containerExecPreambleExpr` immediately when `minCap.toNat ≤ workLen.toNat`. -/
public theorem wp_containerExecPreamble {Γ : Env} {Q : Post [i64]} {X : XPost}
    {minCap workPtr workLen : BitVec 64} (cont : Expr Val Cont [i64]) {m : Mem 64}
    (hGe : minCap.toNat ≤ workLen.toNat) (hCont : wp Γ Q X cont m) :
    wp Γ Q X (containerExecPreambleExpr minCap workPtr workLen cont) m :=
  wp_cmp_ult_jnz _ cont (fun hlt => False.elim (Nat.not_lt_of_ge hGe hlt)) (fun _ => hCont)

/-- Main `while (oi < (opsLen >>> 4))` accumulator loop shared across container drivers. -/
@[expose] public noncomputable def containerWhileExpr {V : Ty → Type} {L : List Ty → Type}
    (opsPtr opsLen : V i64)
    (stepE : V i64 → V i64 → L [i64] → Expr V L [i64])
    (exitE : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨OpCode.lshr i64, (Arg.var opsLen, Arg.imm 4, ())⟩ fun pn =>
    .group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun (lp : Tup V [i64, i64]) =>
      .let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool (by simp),
          (Arg.var lp.snd.fst, Arg.var pn.fst, ())⟩ fun pc =>
        .jnz (Arg.var pc.fst)
          (.let_ ⟨OpCode.shl i64, (Arg.var lp.snd.fst, Arg.imm 1, ())⟩ fun pb =>
            .let_ ⟨OpCode.mul i64, (Arg.var pb.fst, Arg.imm 8, ())⟩ fun po0 =>
              .let_ ⟨OpCode.add i64, (Arg.var opsPtr, Arg.var po0.fst, ())⟩ fun pa0 =>
                .load i64 (Arg.var pa0.fst) fun code =>
                  .let_ ⟨OpCode.add i64, (Arg.var pb.fst, Arg.imm 1, ())⟩ fun pb1 =>
                    .let_ ⟨OpCode.mul i64, (Arg.var pb1.fst, Arg.imm 8, ())⟩ fun po1 =>
                      .let_ ⟨OpCode.add i64, (Arg.var opsPtr, Arg.var po1.fst, ())⟩ fun pa1 =>
                        .load i64 (Arg.var pa1.fst) fun arg =>
                          .group (sig := [[i64]]) (fun _ => Blocks.cons (fun (p : Tup V [i64]) =>
                            .let_ ⟨OpCode.mul i64, (Arg.var lp.fst, Arg.imm 1315423911, ())⟩
                              fun pm1 =>
                              .let_ ⟨OpCode.mul i64, (Arg.var lp.snd.fst, Arg.imm 17, ())⟩
                                fun pm2 =>
                                .let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.var pm2.fst, ())⟩
                                  fun pa =>
                                  .let_ ⟨OpCode.add i64, (Arg.var pa.fst, Arg.imm 1, ())⟩
                                    fun pa1' =>
                                    .let_ ⟨OpCode.xor i64, (Arg.var pm1.fst, Arg.var pa1'.fst, ())⟩
                                      fun pacc =>
                                      .let_ ⟨OpCode.add i64, (Arg.var lp.snd.fst, Arg.imm 1, ())⟩
                                        fun poi' =>
                                        .jump Js.fst (Arg.var pacc.fst, Arg.var poi'.fst, ()))
                              Blocks.nil)
                            fun Js2 => stepE code arg Js2.fst)
          (exitE lp.fst)) Blocks.nil)
      fun Js => .jump Js.fst (Arg.imm 0, Arg.imm 0, ())

private theorem bv64_shl1_ofNat {oi : Nat} (hoi : oi < 2 ^ 60) :
    BitVec.ofNat 64 oi <<< ((1#64 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (2 * oi) := by
  rw [show (1#64 : BitVec 64).toNat % 64 = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_pairWord_addr (opsPtr z z0 : BitVec 64) {k : Nat} (hk : k < 2 ^ 61)
    (hz : z = BitVec.ofNat 64 k) (hz0 : z = z0) :
    Arg.val (Arg.var (t := i64) (opsPtr + z * 8#64)) =
      opsPtr + BitVec.ofNat 64 (8 * ((z0 * 8#64).toNat / 8)) := by
  dsimp only [Arg.val_var]; rw [← hz0, hz, u64_ofNat_mul8_div8 hk, bv64_mul8_ofNat_eq (by omega)]

/-- Generic WP proof for `containerWhileExpr` over state invariant `P` and heap predicate
`StatePred`, handling `execPrefixGen` induction, op-pair loading, accumulator step, and
loop-bound arithmetic once for all container drivers. -/
public theorem wp_containerWhile {Γ : Env} {Q : Post [i64]} {X : XPost} {S : Type}
    (s0 : S) (step : S → BitVec 64 → BitVec 64 → S × BitVec 64)
    (P : S → Prop) (hP0 : P s0) (hPStep : ∀ s c a, P s → P (step s c a).1)
    (StatePred : S → Mem 64 → Prop)
    {opsPtr opsLen : BitVec 64} {opWords : List (BitVec 64)}
    {ops : List (BitVec 64 × BitVec 64)} {Rloop : Mem 64 → Prop} {m : Mem 64}
    (hnops : (opsLen >>> 4).toNat = ops.length) (hfit : ops.length < 2 ^ 60)
    (hopPair : ∀ (oi : Nat) (hoi : oi < ops.length),
      ∃ (h0 : (BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8 < opWords.length)
        (h1 : ((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8 < opWords.length),
        opWords[(BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8]'h0 = (ops[oi]'hoi).1 ∧
        opWords[((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8]'h1 = (ops[oi]'hoi).2)
    (hm : (StatePred s0 ⋆ array (t := i64) opsPtr opWords ⋆ Rloop) m)
    (stepE : BitVec 64 → BitVec 64 → Cont [i64] → Expr Val Cont [i64])
    (exitE : BitVec 64 → Expr Val Cont [i64])
    (hStep : ∀ s code arg (Rstep : Mem 64 → Prop) ms (J : Cont [i64]),
      P s → (StatePred s ⋆ Rstep) ms →
      (∀ ms', let r := step s code arg; (StatePred r.1 ⋆ Rstep) ms' → J (r.2, ()) ms') →
      wp Γ Q X (stepE code arg J) ms)
    (hExit : ∀ sFinal acc ms, P sFinal →
      (acc, sFinal) = execPrefixGen s0 step ops ops.length →
      (StatePred sFinal ⋆ array (t := i64) opsPtr opWords ⋆ Rloop) ms →
      wp Γ Q X (exitE acc) ms) :
    wp Γ Q X (containerWhileExpr opsPtr opsLen stepE exitE) m := by
  dsimp only [containerWhileExpr]; rw [wp_op_lshr64]
  refine wp_while_record_mem (ts := [i64, i64]) (α := Nat)
    (fun oi => ((execPrefixGen s0 step ops oi).1, BitVec.ofNat 64 oi, ()))
    (fun oi => ops.length - oi)
    (fun oi ml => oi ≤ ops.length ∧
      (StatePred (execPrefixGen s0 step ops oi).2 ⋆ array (t := i64) opsPtr opWords ⋆ Rloop) ml)
    (fun _J hJ => by
      simp only [wp_jump, vals_cons, vals_nil, Arg.val_imm]; exact hJ 0 m ⟨by omega, hm⟩)
    fun _J oi ml ⟨hoi, hml⟩ ih => by
      dsimp only [Blocks.get_here]
      have hoi_to : (BitVec.ofNat 64 oi).toNat = oi := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : oi < 2 ^ 64)]
      have hrem : (opsLen >>> (BitVec.toNat (4 : BitVec 64) % 64)).toNat = ops.length := by
        rw [show BitVec.toNat (4 : BitVec 64) % 64 = 4 from rfl]; exact hnops
      by_cases hdone : ops.length ≤ oi
      · have heq : oi = ops.length := by omega
        subst heq
        refine wp_cmp_ult_jnz _ (exitE _)
          (fun hc => by dsimp only [Arg.val_var, Arg.val_imm] at hc; rw [hoi_to, hrem] at hc; omega)
          (fun _ => hExit _ _ ml (execPrefixGen_inv P s0 step hP0 hPStep ops ops.length) rfl hml)
      · have hoi_lt : oi < ops.length := by omega
        have hinv := execPrefixGen_inv P s0 step hP0 hPStep ops oi
        obtain ⟨h0, h1, hc_eq, ha_eq⟩ := hopPair oi hoi_lt
        have hm_step :
            (array64 opsPtr opWords ⋆ (StatePred (execPrefixGen s0 step ops oi).2 ⋆ Rloop)) ml := by
          rw [array64_eq_array]; exact edk_rot2 hml
        refine wp_cmp_ult_jnz _ (exitE _) (fun _ => ?_) (fun hc => by
          dsimp only [Arg.val_var, Arg.val_imm] at hc; rw [hoi_to, hrem] at hc; omega)
        rw [wp_op_shl64, wp_op_mul64, wp_op_add64]; dsimp only [Arg.val_var, Arg.val_imm]
        have hshl := bv64_shl1_ofNat (Nat.lt_trans hoi_lt hfit)
        refine wp_load_array64
          (bv64_pairWord_addr opsPtr _ (BitVec.ofNat 64 oi <<< 1) (k := 2 * oi) (by omega) hshl rfl)
          h0 hm_step ?_
        rw [hc_eq, wp_op_add64, wp_op_mul64, wp_op_add64]; dsimp only [Arg.val_var, Arg.val_imm]
        refine wp_load_array64
          (bv64_pairWord_addr opsPtr _ (BitVec.ofNat 64 oi <<< 1 + 1#64) (k := 2 * oi + 1)
            (by omega) (by
              change BitVec.ofNat 64 oi <<< ((1#64 : BitVec 64).toNat % 64) + 1#64 = _
              rw [hshl, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                bv64_add_ofNat_eq (by omega)]) rfl) h1 hm_step ?_
        rw [ha_eq]
        let stNext := step (execPrefixGen s0 step ops oi).2 (ops[oi]'hoi_lt).1 (ops[oi]'hoi_lt).2
        refine wp_join_group (fun r ms => (StatePred stNext.1 ⋆
            array (t := i64) opsPtr opWords ⋆ Rloop) ms ∧ r.fst = stNext.2)
          (fun _ xs mx ⟨hm', hres⟩ => ?_) (fun J2 hJ2 => ?_)
        · dsimp only [Blocks.get_here]
          rw [wp_op_mul64, wp_op_mul64, wp_op_add64, wp_op_add64, wp_op_xor64, wp_op_add64, wp_jump]
          dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
          have hsucc := execPrefixGen_succ_of_lt s0 step ops hoi_lt
          rw [bv64_succ_of_lt60 hoi_lt hfit]
          have hacc : (execPrefixGen s0 step ops (oi + 1)).1 =
              (execPrefixGen s0 step ops oi).1 * 1315423911 ^^^
                (xs.fst + BitVec.ofNat 64 oi * 17 + 1) := by rw [hsucc, hres]; rfl
          rw [← hacc]; refine ih (oi + 1) mx (by omega) ⟨by omega, by rw [hsucc]; exact hm'⟩
        · refine hStep _ _ _ (array (t := i64) opsPtr opWords ⋆ Rloop) ml J2 hinv
            (by rw [array64_eq_array] at hm_step; exact edk_rot2 (edk_assoc_l hm_step))
            fun ms' hms' => hJ2 (stNext.2, ()) ms' ⟨edk_assoc_l hms', rfl⟩

/-- Exit sequence calling `countFn(hPtr)` before storing `[acc, res]` into `workPtr[0, 1]`. -/
@[expose] public noncomputable def containerExitBeforeExpr {V : Ty → Type} {L : List Ty → Type}
    (countFn : Sym) (workPtr hPtr acc : V i64) : Expr V L [i64] :=
  .call countFn (as := [i64]) (bs := [i64]) (Arg.var hPtr, ()) fun pc =>
    storeWord64 workPtr 0 (Arg.var acc)
      (storeWord64 workPtr 1 (Arg.var pc.fst) (.ret (Arg.var acc, ())))

/-- Discharges `containerExitBeforeExpr`, invoking `hDone` with updated header `[acc, cnt]` and
remaining memory separated cleanly. -/
public theorem wp_containerExitBefore {Γ : Env} {Q : Post [i64]} {X : XPost}
    {countFn : Sym} {spec : Spec [i64] [i64]}
    {workPtr hPtr acc ow0 ow1 cnt : BitVec 64} {Rwork Rrest : Mem 64 → Prop} {m : Mem 64}
    (hCall : Γ.Has countFn spec)
    (hSpec : ∀ (P : Post [i64]),
      (∀ r m', r.fst = cnt → (array (t := i64) workPtr [ow0, ow1] ⋆ Rwork ⋆ Rrest) m' →
        P r m') → spec (hPtr, ()) m P X)
    (hDone : ∀ ms, (Rwork ⋆ array (t := i64) workPtr [acc, cnt] ⋆ Rrest) ms → Q (acc, ()) ms) :
    wp Γ Q X (containerExitBeforeExpr countFn workPtr hPtr acc) m := by
  dsimp only [containerExitBeforeExpr]; apply wp_call_of_spec; apply hCall
  refine hSpec _ fun r m' hr hm' => ?_; subst hr
  refine wp_storeWord64_arr2 (iNat := 0) (by decide) rfl (xs := [ow0, ow1])
    (R := Rwork ⋆ Rrest) rfl (edk_assoc_r hm') fun m1 hm1 => ?_
  refine wp_storeWord64_arr2 (iNat := 1) (by decide) rfl (xs := [acc, ow1])
    (R := Rwork ⋆ Rrest) (by simp) hm1 fun ms hms => ?_
  rw [wp_ret]; exact hDone ms (by simpa [List.set] using edk_unrot2 hms)

/-- Exit sequence storing `acc` at `workPtr[0]`, calling `lenFn(hPtr)`, and storing the result
at `workPtr[1]`. -/
@[expose] public noncomputable def containerExitAfterExpr {V : Ty → Type} {L : List Ty → Type}
    (lenFn : Sym) (workPtr hPtr acc : V i64) : Expr V L [i64] :=
  storeWord64 workPtr 0 (Arg.var acc)
    (addrWord64 workPtr 1 fun p5 =>
      .call lenFn (as := [i64]) (bs := [i64]) (Arg.var hPtr, ()) fun pl =>
        .store (Arg.var pl.fst) (Arg.var p5) (.ret (Arg.var acc, ())))

/-- Discharges `containerExitAfterExpr`, invoking `lenFn` after storing `acc` into `workPtr[0]`
and passing the post-store memory to `hDone`. -/
private theorem wp_containerExitAfter {Γ : Env} {Q : Post [i64]} {X : XPost}
    {lenFn : Sym} {spec : Spec [i64] [i64]}
    {workPtr hPtr acc ow0 ow1 lenVal : BitVec 64}
    {RState Rrest : Mem 64 → Prop} {m : Mem 64}
    (hCall : Γ.Has lenFn spec)
    (hm : (array (t := i64) workPtr [ow0, ow1] ⋆ RState ⋆ Rrest) m)
    (hSpec : ∀ m1 (P : Post [i64]),
      (RState ⋆ array (t := i64) workPtr [acc, ow1] ⋆ Rrest) m1 →
      (∀ r m2, r.fst = lenVal → (array (t := i64) workPtr [acc, ow1] ⋆ RState ⋆ Rrest) m2 →
        P r m2) → spec (hPtr, ()) m1 P X)
    (hDone : ∀ ms, (RState ⋆ array (t := i64) workPtr [acc, lenVal] ⋆ Rrest) ms →
      Q (acc, ()) ms) :
    wp Γ Q X (containerExitAfterExpr lenFn workPtr hPtr acc) m := by
  dsimp only [containerExitAfterExpr]
  refine wp_storeWord64_arr2 (iNat := 0) (by decide) rfl (xs := [ow0, ow1])
    (R := RState ⋆ Rrest) rfl (edk_assoc_r hm) fun m1 hm1 => ?_
  dsimp only [Arg.val_var, List.set] at hm1; rw [wp_addrWord64]; apply wp_call_of_spec; apply hCall
  refine hSpec m1 _ (edk_unrot2 hm1) fun r m2 hr hm2 => ?_; subst hr
  rw [← array64_eq_array] at hm2
  refine wp_store_array64 (base := workPtr) (xs := [acc, ow1]) (i := 1) (R := RState ⋆ Rrest)
    rfl (by simp) (edk_assoc_r hm2) fun ms hms => ?_
  dsimp only [Arg.val_var, List.set] at hms; rw [array64_eq_array] at hms; rw [wp_ret]
  exact hDone ms (edk_unrot2 hms)

/-- Exact QBE AST of single-container + `u64 tmp` drivers (`c0_ring_exec`, `c0_bheap_exec`). -/
@[expose] public noncomputable def slot64ExecDriverExpr {V : Ty → Type} {L : List Ty → Type}
    (minCap offTmp offData : BitVec 64) (initFn lenFn : Sym)
    (opsPtr opsLen workPtr workLen : V i64)
    (stepE : V i64 → V i64 → V i64 → V i64 → V i64 → L [i64] → Expr V L [i64]) :
    Expr V L [i64] :=
  containerExecPreambleExpr minCap workPtr workLen
    (.let_ ⟨OpCode.add i64, (Arg.var workPtr, Arg.imm 16, ())⟩ fun h =>
      .let_ ⟨OpCode.add i64, (Arg.var workPtr, Arg.imm offTmp, ())⟩ fun tmp =>
        .let_ ⟨OpCode.add i64, (Arg.var workPtr, Arg.imm offData, ())⟩ fun d =>
          .store (Arg.imm (t := i64) 0) (Arg.var tmp.fst)
            (.call initFn (as := [i64, i64, i64]) (bs := [])
              (Arg.var h.fst, Arg.var d.fst, Arg.imm 64, ()) fun _ =>
              containerWhileExpr opsPtr opsLen
                (stepE h.fst tmp.fst d.fst)
                (containerExitAfterExpr lenFn workPtr h.fst)))

private def slot64State {S : Type} (AtPred : BitVec 64 → BitVec 64 → S → Mem 64 → Prop)
    (pH pD pTmp : BitVec 64) (s : S) : Mem 64 → Prop :=
  fun ml => ∃ tv, (AtPred pH pD s ⋆ cell64 pTmp tv) ml

private theorem slot64State_pack {S : Type} {AtPred : BitVec 64 → BitVec 64 → S → Mem 64 → Prop}
    {pH pD pTmp : BitVec 64} {s : S} {R : Mem 64 → Prop} {m : Mem 64} (tv : BitVec 64)
    (h : (AtPred pH pD s ⋆ cell64 pTmp tv ⋆ R) m) :
    (slot64State AtPred pH pD pTmp s ⋆ R) m :=
  sep_cast ((@LeanQbe.T.sep_ex_l (BitVec 64) (fun x => AtPred pH pD s ⋆ cell64 pTmp x) R m).mpr
    ⟨tv, sep_cast h (by ac_rfl)⟩) (by rfl)

private theorem slot64State_unpack {S : Type} {AtPred : BitVec 64 → BitVec 64 → S → Mem 64 → Prop}
    {pH pD pTmp : BitVec 64} {s : S} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (slot64State AtPred pH pD pTmp s ⋆ R) m) :
    ∃ tv, (AtPred pH pD s ⋆ cell64 pTmp tv ⋆ R) m :=
  let ⟨tv, h1⟩ :=
    (@LeanQbe.T.sep_ex_l (BitVec 64) (fun x => AtPred pH pD s ⋆ cell64 pTmp x) R m).mp h
  ⟨tv, sep_cast h1 (by ac_rfl)⟩

/-- Unified `c0_*_exec_wp` harness for `slot64` container drivers (`RingBuf` and `BinaryHeap`). -/
public theorem wp_slot64ExecDriver {Γ : Env} {Q : Post [i64]} {X : XPost} {S : Type}
    (minCap hdrSz : Nat) (h16 : 16 ≤ minCap) (hCap61 : minCap < 2 ^ 61)
    (hSub : minCap - 16 = hdrSz + 520) (hFit : hdrSz + 520 < 2 ^ 60)
    (offTmp offData : BitVec 64)
    (hTmp : (16#64 : BitVec 64) + BitVec.ofNat 64 hdrSz = offTmp)
    (hData : offTmp + 8#64 = offData)
    (initFn lenFn : Sym)
    (initSpec : Spec [i64, i64, i64] []) (lenSpec : Spec [i64] [i64])
    (hInit : Γ.Has initFn initSpec) (hLen : Γ.Has lenFn lenSpec)
    (model : List UInt8 → BitVec 64 × BitVec 64)
    (s0 : S) (step : S → BitVec 64 → BitVec 64 → S × BitVec 64)
    (loopFn : List (BitVec 64 × BitVec 64) → Nat → BitVec 64 → S → BitVec 64 × S)
    (hLoopNil : ∀ oi acc s, loopFn [] oi acc s = (acc, s))
    (hLoopCons : ∀ c a rest oi acc s,
      loopFn ((c, a) :: rest) oi acc s =
        let r := step s c a; loopFn rest (oi + 1) (execAccStep acc r.2 oi) r.1)
    (lenNat : S → Nat)
    (hModel : ∀ opsBytes sFinal acc,
      (acc, sFinal) = loopFn (decodeOpPairs opsBytes) 0 0#64 s0 →
      model opsBytes = (acc, BitVec.ofNat 64 (lenNat sFinal)))
    (P : S → Prop) (hP0 : P s0) (hPStep : ∀ s c a, P s → P (step s c a).1)
    (AtPred : BitVec 64 → BitVec 64 → S → Mem 64 → Prop)
    (stepExpr : ∀ {V : Ty → Type} {L : List Ty → Type},
      V i64 → V i64 → V i64 → V i64 → V i64 → L [i64] → Expr V L [i64])
    (hInitPost : ∀ (P0 : Post []) pH pD hdr0 initSlots Rrest m0,
      hdr0.length = hdrSz → initSlots.length = 64 →
      (bytes pH hdr0 ⋆ array (t := i64) pD initSlots ⋆ Rrest) m0 →
      (∀ m1, (AtPred pH pD s0 ⋆ Rrest) m1 → P0 () m1) →
      initSpec (pH, pD, 64#64, ()) m0 P0 X)
    (hStep : ∀ pH pTmp pD tv s code arg Rstep ms (J : Cont [i64]),
      P s → (AtPred pH pD s ⋆ cell64 pTmp tv ⋆ Rstep) ms →
      (∀ ms' tv', let r := step s code arg
        (AtPred pH pD r.1 ⋆ cell64 pTmp tv' ⋆ Rstep) ms' → J (r.2, ()) ms') →
      wp Γ Q X (stepExpr pH pTmp pD code arg J) ms)
    (hLenPost : ∀ (P1 : Post [i64]) pH pD s Rrest m1,
      P s → (AtPred pH pD s ⋆ Rrest) m1 →
      (∀ m2, (AtPred pH pD s ⋆ Rrest) m2 → P1 (BitVec.ofNat 64 (lenNat s), ()) m2) →
      lenSpec (pH, ()) m1 P1 X)
    (hDealloc : ∀ pH pD s Rrest ms, P s → (AtPred pH pD s ⋆ Rrest) ms →
      ∃ hdrFin slotsFin, hdrFin.length = hdrSz ∧ slotsFin.length = 64 ∧
        (bytes pH hdrFin ⋆ array (t := i64) pD slotsFin ⋆ Rrest) ms)
    (execBody : Func [i64, i64, i64, i64] [i64])
    (hBody : execBody = fun _ _ p => slot64ExecDriverExpr (BitVec.ofNat 64 minCap) offTmp offData
      initFn lenFn p.fst p.snd.fst p.snd.snd.fst p.snd.snd.snd.fst stepExpr)
    {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64}
    (hSpec : c0ContainerExecSpec minCap model xs m Q X) :
    Func.wp Γ execBody xs m Q X := by
  subst hBody
  rcases xs with ⟨opsPtr, opsLen, workPtr, workLen, ⟨⟩⟩
  obtain ⟨hMin, opsBytes, opWords, ow0, ow1, Rframe, hnops_bv, hopsLt60, _, hopPair,
    hm_pre, hFinish⟩ := exec_preamble_carve h16 hCap61 hSpec
  let ops := decodeOpPairs opsBytes
  let Rbase : Mem 64 → Prop := array (t := i64) opsPtr opWords ⋆ Rframe
  let Rtail : Mem 64 → Prop := array (t := i64) workPtr [ow0, ow1] ⋆ Rbase
  rw [hSub] at hm_pre
  obtain ⟨hdr0, tv0, initSlots, hhdr0, hInitLen, hm_init⟩ :=
    exec_slot64_carve (workPtr := workPtr) hFit hTmp hData (Rrest := Rtail)
      (sep_cast hm_pre (by dsimp only [Rtail, Rbase]; ac_rfl))
  unfold Func.wp
  dsimp only [slot64ExecDriverExpr]
  refine wp_containerExecPreamble _ (by rw [bv64_toNat_of_lt61 hCap61]; exact hMin) ?_
  rw [wp_op_add64, wp_op_add64, wp_op_add64]
  dsimp only [Arg.val_var, Arg.val_imm]
  refine wp_store_cell64 (v0 := tv0) (R := bytes (workPtr + 16#64) hdr0 ⋆
      array (t := i64) (workPtr + offData) initSlots ⋆ Rtail)
    (sep_cast hm_init (by ac_rfl)) fun m0 hm0 => ?_
  apply wp_call_of_spec; apply hInit
  refine hInitPost _ (workPtr + 16#64) (workPtr + offData) hdr0 initSlots
    (cell64 (workPtr + offTmp) 0#64 ⋆ Rtail) m0 hhdr0 hInitLen (sep_cast hm0 (by ac_rfl))
    fun m1 hm1 => ?_
  have hm1' : (AtPred (workPtr + 16#64) (workPtr + offData) s0 ⋆ cell64 (workPtr + offTmp) 0#64 ⋆
      (array (t := i64) opsPtr opWords ⋆ (array (t := i64) workPtr [ow0, ow1] ⋆ Rframe))) m1 := by
    dsimp only [Rtail, Rbase] at hm1; exact sep_cast hm1 (by ac_rfl)
  have hm1_sp : (slot64State AtPred (workPtr + 16#64) (workPtr + offData) (workPtr + offTmp) s0 ⋆
      array (t := i64) opsPtr opWords ⋆ (array (t := i64) workPtr [ow0, ow1] ⋆ Rframe)) m1 :=
    sep_cast (slot64State_pack 0#64 hm1') (by ac_rfl)
  refine wp_containerWhile s0 step P hP0 hPStep
    (slot64State AtPred (workPtr + 16#64) (workPtr + offData) (workPtr + offTmp))
    hnops_bv hopsLt60 hopPair (Rloop := array (t := i64) workPtr [ow0, ow1] ⋆ Rframe)
    hm1_sp _ _ ?_ ?_
  · rintro s code arg Rstep ms J hs hms_ex hJ
    obtain ⟨tv, hms⟩ := slot64State_unpack (m := ms) hms_ex
    exact hStep _ _ _ tv s code arg Rstep ms J hs hms fun ms' tv' hms' =>
      hJ ms' (slot64State_pack tv' hms')
  · rintro sFinal acc ms hs hpf hms_ex
    obtain ⟨tv, hms⟩ := slot64State_unpack (m := ms)
      (R := array (t := i64) opsPtr opWords ⋆ (array (t := i64) workPtr [ow0, ow1] ⋆ Rframe))
      (sep_cast hms_ex (by ac_rfl))
    refine wp_containerExitAfter hLen (lenVal := BitVec.ofNat 64 (lenNat sFinal))
      (sep_cast hms (by ac_rfl))
      (RState := AtPred (workPtr + 16#64) (workPtr + offData) sFinal ⋆
        cell64 (workPtr + offTmp) tv)
      (Rrest := array (t := i64) opsPtr opWords ⋆ Rframe) ?_ ?_
    · intro m1 P1 hm1' hP1
      exact hLenPost P1 _ _ sFinal
        (cell64 (workPtr + offTmp) tv ⋆ array (t := i64) workPtr [acc, ow1] ⋆
          array (t := i64) opsPtr opWords ⋆ Rframe) m1 hs
        (sep_cast hm1' (by ac_rfl)) fun m2 hm2 =>
          hP1 (BitVec.ofNat 64 (lenNat sFinal), ()) m2 rfl (sep_cast hm2 (by ac_rfl))
    · intro msFin hmsFin
      obtain ⟨hdrFin, slotsFin, hhdrF, hslotsF, hm_raw⟩ := hDealloc _ _ sFinal
        (cell64 (workPtr + offTmp) tv ⋆
          array (t := i64) workPtr [acc, BitVec.ofNat 64 (lenNat sFinal)] ⋆
          array (t := i64) opsPtr opWords ⋆ Rframe) msFin hs (sep_cast hmsFin (by ac_rfl))
      have hm_reg := exec_slot64_epilogue (workPtr := workPtr) hFit hTmp hData hhdrF hslotsF
        (tv := tv)
        (Rrest := array (t := i64) workPtr [acc, BitVec.ofNat 64 (lenNat sFinal)] ⋆
          array (t := i64) opsPtr opWords ⋆ Rframe)
        (sep_cast hm_raw (by ac_rfl))
      rw [← hSub] at hm_reg
      have hmod := hModel opsBytes sFinal acc
        (by rw [hpf, execLoopGen_eq_prefix s0 step loopFn hLoopNil hLoopCons])
      have hfin := hFinish msFin
      rw [hmod] at hfin; exact hfin (sep_cast hm_reg (by ac_rfl))

/-! ## 4. Shared `c0_*_fi6` AST/WP Combinator & `Spec6At` Helper -/

/-- Exact QBE AST shared by `c0_bitset_fi6`, `c0_ring_fi6`, and `c0_bheap_fi6`. -/
@[expose] public noncomputable def containerFi6Expr {V : Ty → Type} {L : List Ty → Type}
    (execFn : Sym) (p1 l1 p2 l2 po outlen : V i64) : Expr V L [i64] :=
  .call execFn (as := [i64, i64, i64, i64]) (bs := [i64])
    (Arg.var p1, Arg.var l1, Arg.var p2, Arg.var l2, ()) fun p_1 =>
    .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .ret (Arg.var p_1.fst, ())) Blocks.nil)
      fun Js =>
      .let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool (by simp), (Arg.var outlen, Arg.imm 16, ())⟩
        fun p_2 =>
        .jnz (Arg.var p_2.fst)
          (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Js.fst ()) Blocks.nil)
            fun Js =>
            .let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool (by simp), (Arg.var l2, Arg.imm 16, ())⟩
              fun p_3 =>
              .jnz (Arg.var p_3.fst)
                (addrWord64 po 0 fun p6 =>
                  addrWord64 p2 0 fun p9 =>
                    .load i64 (Arg.var p9) fun ld =>
                      .store (Arg.var ld) (Arg.var p6)
                        (addrWord64 po 1 fun p12 =>
                          addrWord64 p2 1 fun p15 =>
                            .load i64 (Arg.var p15) fun ld1 =>
                              .store (Arg.var ld1) (Arg.var p12) (.jump Js.fst ())))
                (storeWord64 po 0 (Arg.imm 0)
                  (storeWord64 po 1 (Arg.imm 0) (.jump Js.fst ()))))
          (.jump Js.fst ())

/-- Shared WP proof for every `c0_*_fi6` driver entrypoint. -/
public theorem wp_containerFi6 (minCap : Nat) (h16Min : 16 ≤ minCap) (execFn : Sym)
    (model : List UInt8 → BitVec 64 × BitVec 64)
    {Γ : Env} (hExec : Γ.Has execFn (c0ContainerExecSpec minCap model))
    (fi6Body : Func [i64, i64, i64, i64, i64, i64] [i64])
    (hBody : fi6Body = fun _ _ p => containerFi6Expr execFn p.fst p.snd.fst p.snd.snd.fst
      p.snd.snd.snd.fst p.snd.snd.snd.snd.fst p.snd.snd.snd.snd.snd.fst) :
    ∀ (xs : Tup Val [i64, i64, i64, i64, i64, i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      c0ContainerFi6Spec minCap model xs m Q X → Func.wp Γ fi6Body xs m Q X := by
  subst hBody
  rintro ⟨p1, l1, p2, l2, po, outlen, ⟨⟩⟩ m Q X
    ⟨hMin, hl2, h16, _, opsBytes, workRem, outTail, R, hl1, hopsLt, hwRem, _, hm, hQ⟩
  unfold Func.wp
  dsimp only [containerFi6Expr, storeWord64, addrWord64]
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hExec
      dsimp only [vals, Arg.val, c0ContainerExecSpec]
      refine ⟨hMin, hl2, opsBytes, workRem, region po 16 ⋆ region (po + 16#64) outTail ⋆ R,
        hl1, hopsLt, hwRem, sep_cast hm (by ac_rfl), fun m1 hm1 => ?_⟩
      obtain ⟨ow0, ow1, Rf, hm_go, hOut⟩ := fi6_copy_carve (res := model opsBytes) hm1
      sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; omega)
          | (rename_i hm_fin; exact hOut _ (sep_cast hm_fin (by ac_rfl)))

/-- Convenience wrapper for `containerFi6Spec6_of` from a module's spec-table `Nodup` and
`exec` signature membership. -/
public theorem containerFi6Spec6_ofTable (minCap : Nat) (h16Cap : 16 ≤ minCap)
    (model : List UInt8 → BitVec 64 × BitVec 64)
    {specs : List SpecEntry} {mod : LeanQbe.T.Module}
    (execFnName : Sym) (fi6Fn : Fn)
    (hNodup : (specs.map SpecEntry.name).Nodup)
    (hExecIn : (execFnName, [i64, i64, i64, i64], [i64]) ∈ mod.sigs)
    (hHas : ∀ {Γ : Env}, Γ.Sat specs → Γ.Has execFnName (c0ContainerExecSpec minCap model))
    (hAs : fi6Fn.as = [i64, i64, i64, i64, i64, i64]) (hRs : fi6Fn.rs = [i64])
    (pre : List UInt8 → List UInt8 → Nat → Prop)
    (hpre : ∀ bs1 bs2 n, pre bs1 bs2 n → minCap ≤ bs2.length ∧ 16 ≤ n)
    (post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop)
    (hpost : ∀ bs1 bs2 n rc m',
      (let res := model bs1
       rc = res.1 ∧
         m'.loadBytes (FastInterp.po bs1.length bs2.length) 16 =
           some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2)) →
      post bs1 bs2 n rc m')
    (hFi6Wp : ∀ (Γ : Env), Γ.Has execFnName (c0ContainerExecSpec minCap model) →
      ∀ (xs : Tup Val fi6Fn.as) (m : Mem 64) (Q : Post fi6Fn.rs) (X : XPost),
        c0ContainerFi6Spec minCap model (hAs ▸ xs) m (hRs ▸ Q) X →
        Func.wp Γ fi6Fn.body xs m Q X) :
    FastInterp.Spec6At (Env.ofTable specs) mod fi6Fn pre post :=
  containerFi6Spec6_of minCap h16Cap model fi6Fn hAs hRs pre hpre post hpost
    (hFi6Wp _ (fun xs mx Qx Xx hsp =>
      ⟨hExecIn, hHas (Env.Sat.ofTable hNodup (fun _ h => h)) xs mx Qx Xx hsp⟩))

public theorem containerExecCallSpec_ofUnit (minCap : Nat) (h16 : 16 ≤ minCap)
    (hCap : minCap < 2 ^ 61) (model : List UInt8 → BitVec 64 × BitVec 64)
    (U : Native.QbeUnit) (execFnName : Sym) (execFn : Fn) (hMem : execFn ∈ U.mod.fns)
    (hName : execFn.name = execFnName) (hAs : execFn.as = [i64, i64, i64, i64])
    (hRs : execFn.rs = [i64])
    {abi : Native.NativeAbi}
    (habi : abi = Native.NativeAbi.ofArgs
      #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[minCap] #[(0, 16)])
    {dom : Native.NativeDom}
    (hdomDef : ∀ ins, dom ins =
      (decide (ins.size = 1) && Native.nativeArenaDom abi Native.maxNativeArenaBytes ins))
    {post : Native.NativePost}
    (hpostDef : ∀ ins obs, post ins obs ↔
      (let res := model (ins.getD 0 [])
       obs.rc = res.1 ∧ obs.outs = #[u64ToLeBytes res.1 ++ u64ToLeBytes res.2]))
    (hExec : U.env.Has execFnName (c0ContainerExecSpec minCap model)) :
    Native.QbeCallSpec U execFnName abi dom post := by
  subst hName
  exact containerExecCallSpec minCap h16 hCap model U execFn hMem hAs hRs habi hdomDef hpostDef
    hExec

end LeanQbe.T.Std.Containers.Proofs.ExecDispatchKit
