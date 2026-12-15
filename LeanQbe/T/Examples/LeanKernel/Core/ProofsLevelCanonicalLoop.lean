/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalStep
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Inner `while (oom == 0u)` Expansion-Loop Dispatch & Full-Loop WP Proof
(`Core/ProofsLevelCanonicalLoop.lean`)

Completes the modular `Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry`,
`framecalc.check true` WP proof of the inner `while (oom == 0u)` expansion loop in
`Core/Level.lean:lk_level_is_geq` (`Core/Level.lean:1504-1762`):
1. Interleaved `lk_ctor_get` / `fk + 1` stack-word store primitives.
2. `lkCanDispatchF0_wp` (`fkind == 0`, `LkCanonFrame.lvl`).
3. `lkCanDispatchF1_wp` (`fkind == 1`, `LkCanonFrame.imax`).
4. `lkCanInnerLoop_wp` (full `while (oom == 0u)` loop soundness).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalLoop

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalDom
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonical
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalStep
open scoped LeanQbe.T.FC

public section

/-! ## 1. Interleaved Stack-Word Store Primitives (`stk[pb + j] = lk_ctor_get(...)` / `fk + 1`) -/

/-- Exact C0 lowering of `base[idx] = lk_ctor_get(obj, fld);` (LHS addr before RHS call). -/
abbrev nStIdx8Get (base idx obj : Arg Val i64) (fld : BitVec 32)
    {rs : List Ty} (k : Expr Val Cont rs) : Expr Val Cont rs :=
  nBin64 (OpCode.mul i64) idx (Arg.imm 8) fun off =>
  nBin64 (OpCode.add i64) base (Arg.var off) fun ad =>
  Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (obj, Arg.imm fld, ()) fun v =>
  Expr.store (t := i64) (Arg.var v.1) (Arg.var ad) k

/-- Exact C0 lowering of `base[idx] = fk + 1ULL;` (LHS addr before RHS add). -/
abbrev nStIdx8Add1 (base idx fk : Arg Val i64)
    {rs : List Ty} (k : Expr Val Cont rs) : Expr Val Cont rs :=
  nBin64 (OpCode.mul i64) idx (Arg.imm 8) fun off =>
  nBin64 (OpCode.add i64) base (Arg.var off) fun ad =>
  nBin64 (OpCode.add i64) fk (Arg.imm 1) fun fk1 =>
  Expr.store (t := i64) (Arg.var fk1) (Arg.var ad) k

section StkPushHelpers
variable {Γ : Env} {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
  {s : σ} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}

private theorem bv64_shl2_add_n {x : BitVec 64} {j : Nat} (hx : x.toNat ≤ 0x01000002)
    (hj : j ≤ 7) :
    ((x <<< (2 : Nat)) + BitVec.ofNat 64 j).toNat = 4 * x.toNat + j := by
  have hsh : (x <<< (2 : Nat)).toNat = 4 * x.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_add, hsh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem push1Word {base idx : BitVec 64} {w : Arg Val i64}
    {ws : List (BitVec 64)} {tail : List UInt8} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i32]}
    (hlen : ws.length = idx.toNat) (h8 : 8 ≤ tail.length)
    (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes base (bytes64 ws ++ tail) ⋆ R) m)
    (hk : ∀ m', (bytes base (bytes64 (ws ++ [w.val]) ++ tail.drop 8) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (nStIdx8 (Arg.var base) (Arg.var idx) w k) m := by
  apply FC.Head.head_wp_op2_mul rfl rfl
  apply FC.Head.head_wp_op2_add rfl rfl
  obtain ⟨hok, hst⟩ := lkU64Push1 (stk := base) (top := idx) (w := w.val) hlen h8 hfit hm
    (Q := fun m' => (bytes base (bytes64 (ws ++ [w.val]) ++ tail.drop 8) ⋆ R) m') (fun _ h => h)
  exact ⟨by simpa [Arg.val] using hok, hk _ (by simpa [Arg.val] using hst)⟩

private theorem push1Add1 {base idx fk : BitVec 64}
    {ws : List (BitVec 64)} {tail : List UInt8} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i32]}
    (hlen : ws.length = idx.toNat) (h8 : 8 ≤ tail.length)
    (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes base (bytes64 ws ++ tail) ⋆ R) m)
    (hk : ∀ m', (bytes base (bytes64 (ws ++ [fk + 1#64]) ++ tail.drop 8) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (nStIdx8Add1 (Arg.var base) (Arg.var idx) (Arg.var fk) k) m := by
  apply FC.Head.head_wp_op2_mul rfl rfl
  apply FC.Head.head_wp_op2_add rfl rfl
  apply FC.Head.head_wp_op2_add rfl rfl
  obtain ⟨hok, hst⟩ := lkU64Push1 (stk := base) (top := idx) (w := fk + 1#64) hlen h8 hfit hm
    (Q := fun m' => (bytes base (bytes64 (ws ++ [fk + 1#64]) ++ tail.drop 8) ⋆ R) m') (fun _ h => h)
  exact ⟨by simpa [Arg.val] using hok, hk _ (by simpa [Arg.val] using hst)⟩

private theorem push1Get (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    {base idx obj : BitVec 64} {fld : BitVec 32} {P : BitVec 64 → Prop}
    {ws : List (BitVec 64)} {tail : List UInt8} {ext4 : AllocMap} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i32]}
    (hlen : ws.length = idx.toNat) (h8 : 8 ≤ tail.length)
    (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes base (bytes64 ws ++ tail) ⋆ (W.Inv s ext4 ⋆ R)) m)
    (hcall : ∀ (Q' : Post [i64]), (∀ v, P v → Q' (v, ()) m) →
      lkCtorGetSpec (obj, fld, ()) m Q' X)
    (hk : ∀ v m', P v →
      (bytes base (bytes64 (ws ++ [v]) ++ tail.drop 8) ⋆ (W.Inv s ext4 ⋆ R)) m' →
      wp Γ Q X k m') :
    wp Γ Q X (nStIdx8Get (Arg.var base) (Arg.var idx) (Arg.var obj) fld k) m := by
  apply FC.Head.head_wp_op2_mul rfl rfl
  apply FC.Head.head_wp_op2_add rfl rfl
  refine wpCall hGet <| hcall _ fun v hv => ?_
  obtain ⟨hok, hst⟩ := lkU64Push1 (stk := base) (top := idx) (w := v) hlen h8 hfit hm
    (Q := fun m' => (bytes base (bytes64 (ws ++ [v]) ++ tail.drop 8) ⋆ (W.Inv s ext4 ⋆ R)) m')
    (fun _ h => h)
  exact ⟨by simpa [Arg.val] using hok, hk v _ hv (by simpa [Arg.val] using hst)⟩

private theorem stkMem_unpack {b : LkCanBufSt} (hm : b.Mem W s ext F m) :
    (bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
      (W.Inv s (b.ext4 ext) ⋆
        (bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F))) m := by
  unfold LkCanBufSt.Mem at hm; fperm hm

private theorem stkMem_repack1 {b : LkCanBufSt} {fr : LkCanonFrame} {rest : List LkCanonFrame}
    {w0 w1 w2 w3 : BitVec 64} {m' : Mem 64}
    (hRaw : b.RawInv ext) (hws : b.stkWords = lkCanonFramesWords rest)
    (hcap : rest.length + 1 ≤ b.stkCap.toNat) (hfw : fr.words = [w0, w1, w2, w3])
    (hm' : (bytes b.stkPtr (bytes64 ((((b.stkWords ++ [w0]) ++ [w1]) ++ [w2]) ++ [w3]) ++
      (((b.stkTail.drop 8).drop 8).drop 8).drop 8) ⋆
      (W.Inv s (b.ext4 ext) ⋆
        (bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F))) m') :
    let b' : LkCanBufSt :=
      { b with
        stkWords := lkCanonFramesWords (fr :: rest)
        stkTail := b.stkTail.drop 32 }
    b'.RawInv ext ∧ b'.Mem W s ext F m' := by
  rcases hRaw with ⟨hf4, hmod, hleS, hcpS, hclS, hrgS, hrlS, htotS, hrest⟩
  have hcons : (((b.stkWords ++ [w0]) ++ [w1]) ++ [w2]) ++ [w3] =
      lkCanonFramesWords (fr :: rest) := by
    rw [lkCanonFramesWords_cons, hws, hfw]; simp [List.append_assoc]
  have hlen0 : b.stkWords.length = 4 * rest.length := by rw [hws, lkCanonFramesWords_length]
  have hlen1 : (lkCanonFramesWords (fr :: rest)).length = 4 * (rest.length + 1) := by
    rw [lkCanonFramesWords_length, List.length_cons]
  rw [hcons, List.drop_drop, List.drop_drop, List.drop_drop] at hm'
  refine ⟨⟨hf4, by dsimp; rw [hlen1]; omega, by dsimp; rw [hlen1]; omega, hcpS, hclS, hrgS, hrlS,
    by dsimp; rw [hlen1, List.length_drop]; omega, hrest⟩, ?_⟩
  unfold LkCanBufSt.Mem LkCanBufSt.ext4; dsimp only
  unfold LkCanBufSt.ext4 at hm'; fperm hm'

private theorem stkMem_repack2 {b : LkCanBufSt} {f1 f2 : LkCanonFrame} {rest : List LkCanonFrame}
    {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {m' : Mem 64}
    (hRaw : b.RawInv ext) (hws : b.stkWords = lkCanonFramesWords rest)
    (hcap : rest.length + 2 ≤ b.stkCap.toNat)
    (hf1 : f1.words = [a0, a1, a2, a3]) (hf2 : f2.words = [b0, b1, b2, b3])
    (hm' : (bytes b.stkPtr (bytes64 ((((((((b.stkWords ++ [a0]) ++ [a1]) ++ [a2]) ++ [a3]) ++
        [b0]) ++ [b1]) ++ [b2]) ++ [b3]) ++
      (((((((b.stkTail.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) ⋆
      (W.Inv s (b.ext4 ext) ⋆
        (bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F))) m') :
    let b' : LkCanBufSt :=
      { b with
        stkWords := lkCanonFramesWords (f2 :: f1 :: rest)
        stkTail := b.stkTail.drop 64 }
    b'.RawInv ext ∧ b'.Mem W s ext F m' := by
  rcases hRaw with ⟨hf4, hmod, hleS, hcpS, hclS, hrgS, hrlS, htotS, hrest⟩
  have hcons : (((((((b.stkWords ++ [a0]) ++ [a1]) ++ [a2]) ++ [a3]) ++
      [b0]) ++ [b1]) ++ [b2]) ++ [b3] = lkCanonFramesWords (f2 :: f1 :: rest) := by
    rw [lkCanonFramesWords_cons, lkCanonFramesWords_cons, hws, hf1, hf2]
    simp [List.append_assoc]
  have hlen0 : b.stkWords.length = 4 * rest.length := by rw [hws, lkCanonFramesWords_length]
  have hlen2 : (lkCanonFramesWords (f2 :: f1 :: rest)).length = 4 * (rest.length + 2) := by
    rw [lkCanonFramesWords_length, List.length_cons, List.length_cons]
  simp only [List.drop_drop] at hm'
  rw [hcons] at hm'
  refine ⟨⟨hf4, by dsimp; rw [hlen2]; omega, by dsimp; rw [hlen2]; omega, hcpS, hclS, hrgS, hrlS,
    by dsimp; rw [hlen2, List.length_drop]; omega, hrest⟩, ?_⟩
  unfold LkCanBufSt.Mem LkCanBufSt.ext4; dsimp only
  unfold LkCanBufSt.ext4 at hm'; fperm hm'

private theorem wInv_of_stk {b : LkCanBufSt} {ws : List (BitVec 64)} {tl : List UInt8}
    {m1 : Mem 64}
    (hm1 : (bytes b.stkPtr (bytes64 ws ++ tl) ⋆
      (W.Inv s (b.ext4 ext) ⋆
        (bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F))) m1) :
    (W.Inv s (b.ext4 ext) ⋆
      (bytes b.stkPtr (bytes64 ws ++ tl) ⋆
        (bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F))) m1 := by
  fperm hm1

end StkPushHelpers

/-! ## 2. `fkind == 0` Dispatch (`Core/Level.lean:1538-1573`) -/

section DispatchF0
variable {Γ : Env} {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
  {s : σ} {ext : AllocMap} {F : Mem 64 → Prop} {b : LkCanBufSt} {m : Mem 64}
  {Q : Post [i32]} {X : XPost}

/-- Exact C0 lowering of `fkind == 0ULL` branch (`Core/Level.lean:1538-1573`). -/
abbrev eCanDispatchF0 (L : Cont lkCanInnerTs) (Jdisp : Cont [i64, i32, i64, i32])
    (stkCap pathCap atomCap nameCap stkPtr pathPtr atomPtr namePtr atomLen nameLen
     pathLen top1 fu fk : BitVec 64) (oom : BitVec 32) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i32, i64]]) (fun _J0 =>
    Blocks.cons (fun p => Expr.jump Jdisp (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1,
      Arg.imm 0, ())) Blocks.nil) fun J0 =>
  nBin64 (OpCode.and i64) (Arg.var fu) (Arg.imm 1) fun mask =>
  nCmp64 CmpOp.ne (Arg.var mask) (Arg.imm 0) fun csc =>
  Expr.jnz (Arg.var csc)
    (Expr.jump J0.1 (Arg.var top1, Arg.imm 1, Arg.imm 0, ()))
    (Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var fu, ()) fun tu =>
     nCmp32 CmpOp.eq (Arg.var tu.1) (Arg.imm 1) fun c1 =>
     Expr.jnz (Arg.var c1)
       (nBin64 (OpCode.shl i64) (Arg.var top1) (Arg.imm 2) fun pb =>
        nStIdx8 (Arg.var stkPtr) (Arg.var pb) (Arg.imm 0)
         (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 1) fun pb1 =>
          nStIdx8Get (Arg.var stkPtr) (Arg.var pb1) (Arg.var fu) 0#32
           (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 2) fun pb2 =>
            nStIdx8 (Arg.var stkPtr) (Arg.var pb2) (Arg.imm 0)
             (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 3) fun pb3 =>
              nStIdx8Add1 (Arg.var stkPtr) (Arg.var pb3) (Arg.var fk)
               (nBin64 (OpCode.add i64) (Arg.var top1) (Arg.imm 1) fun tn =>
                Expr.jump L (Arg.var stkCap, Arg.var pathCap, Arg.var atomCap, Arg.var nameCap,
                  Arg.var stkPtr, Arg.var pathPtr, Arg.var atomPtr, Arg.var namePtr,
                  Arg.var atomLen, Arg.var nameLen, Arg.var oom, Arg.var pathLen,
                  Arg.var tn, ()))))))
       (nCmp32 CmpOp.eq (Arg.var tu.1) (Arg.imm 2) fun c2 =>
        Expr.jnz (Arg.var c2)
          (nBin64 (OpCode.shl i64) (Arg.var top1) (Arg.imm 2) fun pb =>
           nStIdx8 (Arg.var stkPtr) (Arg.var pb) (Arg.imm 0)
            (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 1) fun pb1 =>
             nStIdx8Get (Arg.var stkPtr) (Arg.var pb1) (Arg.var fu) 1#32
              (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 2) fun pb2 =>
               nStIdx8 (Arg.var stkPtr) (Arg.var pb2) (Arg.imm 0)
                (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 3) fun pb3 =>
                 nStIdx8 (Arg.var stkPtr) (Arg.var pb3) (Arg.var fk)
                  (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 4) fun pb4 =>
                   nStIdx8 (Arg.var stkPtr) (Arg.var pb4) (Arg.imm 0)
                    (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 5) fun pb5 =>
                     nStIdx8Get (Arg.var stkPtr) (Arg.var pb5) (Arg.var fu) 0#32
                      (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 6) fun pb6 =>
                       nStIdx8 (Arg.var stkPtr) (Arg.var pb6) (Arg.imm 0)
                        (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 7) fun pb7 =>
                         nStIdx8 (Arg.var stkPtr) (Arg.var pb7) (Arg.var fk)
                          (nBin64 (OpCode.add i64) (Arg.var top1) (Arg.imm 2) fun tn =>
                           Expr.jump L (Arg.var stkCap, Arg.var pathCap, Arg.var atomCap,
                             Arg.var nameCap, Arg.var stkPtr, Arg.var pathPtr, Arg.var atomPtr,
                             Arg.var namePtr, Arg.var atomLen, Arg.var nameLen, Arg.var oom,
                             Arg.var pathLen, Arg.var tn, ()))))))))))
          (nCmp32 CmpOp.eq (Arg.var tu.1) (Arg.imm 3) fun c3 =>
           Expr.jnz (Arg.var c3)
             (nBin64 (OpCode.shl i64) (Arg.var top1) (Arg.imm 2) fun pb =>
              nStIdx8 (Arg.var stkPtr) (Arg.var pb) (Arg.imm 1)
               (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 1) fun pb1 =>
                nStIdx8Get (Arg.var stkPtr) (Arg.var pb1) (Arg.var fu) 0#32
                 (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 2) fun pb2 =>
                  nStIdx8Get (Arg.var stkPtr) (Arg.var pb2) (Arg.var fu) 1#32
                   (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 3) fun pb3 =>
                    nStIdx8 (Arg.var stkPtr) (Arg.var pb3) (Arg.var fk)
                     (nBin64 (OpCode.add i64) (Arg.var top1) (Arg.imm 1) fun tn =>
                      Expr.jump L (Arg.var stkCap, Arg.var pathCap, Arg.var atomCap,
                        Arg.var nameCap, Arg.var stkPtr, Arg.var pathPtr, Arg.var atomPtr,
                        Arg.var namePtr, Arg.var atomLen, Arg.var nameLen, Arg.var oom,
                        Arg.var pathLen, Arg.var tn, ()))))))
             (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                (Arg.var fu, Arg.imm 0, ()) fun ev =>
              Expr.jump J0.1 (Arg.var top1, Arg.imm 0, Arg.var ev.1, ())))))

theorem lkCanDispatchF0_wp (ops : LkLevelWorldOps W) (cops : LkLevelCanonOps W)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    {L : Cont lkCanInnerTs} {Jdisp : Cont [i64, i32, i64, i32]}
    {baseAtoms : List LkCanAtomRec} {rootL l : LkLevel} {rest : List LkCanonFrame}
    {al nl pl top1 fu fk : BitVec 64}
    (hRaw : b.RawInv ext) (hNWf : LkCanBufSt.NamesWf W s b)
    (hws : b.stkWords = lkCanonFramesWords rest) (htop : top1.toNat = rest.length)
    (hsCap : top1.toNat + 2 ≤ b.stkCap.toNat)
    (hal : al.toNat = b.atomRecs.length) (hnl : nl.toNat = b.nameRecs.length)
    (hpl : pl.toNat = b.pathRecs.length)
    (hlR : W.RealL s l fu) (hfkD : fk.toNat + l.structDepth < 2 ^ 63)
    (hrestWf : ∀ f ∈ rest, f.Wf W s)
    (hbase : b.atomRecs.take baseAtoms.length = baseAtoms)
    (heval : lkCanonEvalFrames (.lvl l fu fk :: rest) (b.pathRecs.map Prod.fst)
        (b.atomRecs.map LkCanAtomRec.atom) =
      baseAtoms.map LkCanAtomRec.atom ++ lkCanonExpand rootL [] 0 [])
    (hm : b.Mem W s ext F m)
    (ih : ∀ (st' : LkCanLoopSt) m',
      st'.meas < 1 + (lkCanonLevelWork l + lkCanonStackWork rest) →
      st'.Inv W s ext baseAtoms rootL → st'.b.Mem W s ext F m' → L st'.proj m')
    (hLeaf : ∀ (emitC : BitVec 32) (emitV : BitVec 64) (emitNm? : Option LkName),
      lkCanLeafPre W s (.lvl l fu fk) fu fk emitV emitC 0#32 emitNm? none →
      Jdisp (top1, emitC, emitV, 0#32, ()) m) :
    wp Γ Q X (eCanDispatchF0 L Jdisp b.stkCap b.pathCap b.atomCap b.nameCap b.stkPtr b.pathPtr
      b.atomPtr b.namePtr al nl pl top1 fu fk 0#32) m := by
  have hS := hRaw.2
  have hwlen : b.stkWords.length = 4 * top1.toNat := by rw [hws, lkCanonFramesWords_length, htop]
  have hsh : (top1 <<< (2 : Nat)).toNat = 4 * top1.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have h1 := bv64_shl2_add_n (x := top1) (j := 1) (by omega) (by decide)
  have h2 := bv64_shl2_add_n (x := top1) (j := 2) (by omega) (by decide)
  have h3 := bv64_shl2_add_n (x := top1) (j := 3) (by omega) (by decide)
  have h4 := bv64_shl2_add_n (x := top1) (j := 4) (by omega) (by decide)
  have h5 := bv64_shl2_add_n (x := top1) (j := 5) (by omega) (by decide)
  have h6 := bv64_shl2_add_n (x := top1) (j := 6) (by omega) (by decide)
  have h7 := bv64_shl2_add_n (x := top1) (j := 7) (by omega) (by decide)
  have htop1 : (top1 + 1#64).toNat = top1.toNat + 1 := by
    change (top1 + (1 : BitVec 64)).toNat = _; exact bv64_add1 (by omega)
  have htop2 : (top1 + 2#64).toNat = top1.toNat + 2 := by
    change (top1 + (2 : BitVec 64)).toNat = _; exact bv64_add2 (by omega)
  refine wp_join_state (ts := [i64, i32, i64]) (α := BitVec 32 × BitVec 64 × Option LkName)
    (fun st => (top1, st.1, st.2.1, ()))
    (fun ⟨ec, ev, enm⟩ m1 => m1 = m ∧ lkCanLeafPre W s (.lvl l fu fk) fu fk ev ec 0#32 enm none)
    (fun _ ⟨ec, ev, enm⟩ m1 ⟨hm1, hpre⟩ => by
      subst hm1; simp only [Blocks.get_here]
      apply FC.Head.head_wp_jump rfl rfl; exact hLeaf ec ev enm hpre)
    fun J0 hJ0 => ?_
  apply FC.Head.head_wp_op2_and rfl rfl
  apply FC.Head.head_wp_cmp_ne rfl rfl
  have hmS := stkMem_unpack hm
  have hscIff := (ops.level_zero_iff hlR).2
  cases l with
  | zero =>
    have hsc : isTaggedScalar fu = true := hscIff.mpr rfl
    refine jnz_t (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    apply FC.Head.head_wp_jump rfl rfl
    exact hJ0 (1#32, 0#64, none) m ⟨rfl, rfl, rfl, rfl, rfl, Or.inl ⟨.zero, rfl, rfl⟩⟩
  | succ u =>
    have hsc : isTaggedScalar fu = false := by
      cases h : isTaggedScalar fu
      · rfl
      · cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| ops.level_tag_ok hlR (wInv_of_stk hmS) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_t (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_op2_shl_imm (c := 2) rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; omega) (by omega) (by omega) hmS
      fun m1 hm1 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm1
      (fun Q' hQ' => ops.level_succ_arg_ok hlR (wInv_of_stk hm1) hQ')
      fun up m2 huR hm2 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm2 fun m3 hm3 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Add1 (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm3 fun m4 hm4 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    apply FC.Head.head_wp_jump rfl rfl
    have hfk1 : (fk + 1#64).toNat = fk.toNat + 1 := by
      change (fk + (1 : BitVec 64)).toNat = _; exact bv64_add1 (by omega)
    obtain ⟨hR', hm'⟩ := stkMem_repack1 hRaw hws (by omega)
      (fr := .lvl u up (fk + 1#64)) rfl (by simpa [Arg.val] using hm4)
    let b' : LkCanBufSt :=
      { b with
        stkWords := lkCanonFramesWords (.lvl u up (fk + 1#64) :: rest)
        stkTail := b.stkTail.drop 32 }
    have hih := ih ⟨b', .lvl u up (fk + 1#64) :: rest, al, nl, pl, top1 + 1#64, 0#32⟩ m4
      (by simp only [LkCanLoopSt.meas, lkCanonStackWork, LkCanonFrame.work, lkCanonLevelWork,
        ↓reduceIte]; omega)
      ⟨hR', hNWf, hal, hnl, hpl, by rw [htop1, htop]; rfl, rfl, Or.inl rfl, fun _ =>
        ⟨fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · exact ⟨huR, by simp [LkLevel.structDepth] at hfkD; rw [hfk1]; omega⟩
          · exact hrestWf f h,
         hbase, by
          simp only [lkCanonEvalFrames, hfk1]
          simpa [lkCanonEvalFrames, lkCanonExpand] using heval⟩⟩ hm'
    simpa [LkCanLoopSt.proj, b', Arg.val] using hih
  | max u1 u2 =>
    have hsc : isTaggedScalar fu = false := by
      cases h : isTaggedScalar fu
      · rfl
      · cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| ops.level_tag_ok hlR (wInv_of_stk hmS) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_t (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_op2_shl_imm (c := 2) rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; omega) (by omega) (by omega) hmS
      fun m1 hm1 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm1
      (fun Q' hQ' => ops.level_max_rhs_ok hlR (wInv_of_stk hm1) hQ')
      fun vp2 m2 hv2R hm2 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm2 fun m3 hm3 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm3 fun m4 hm4 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm4 fun m5 hm5 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm5
      (fun Q' hQ' => ops.level_max_lhs_ok hlR (wInv_of_stk hm5) hQ')
      fun vp1 m6 hv1R hm6 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm6 fun m7 hm7 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm7 fun m8 hm8 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    apply FC.Head.head_wp_jump rfl rfl
    obtain ⟨hR', hm'⟩ := stkMem_repack2 hRaw hws (by omega)
      (f1 := .lvl u2 vp2 fk) (f2 := .lvl u1 vp1 fk) rfl rfl (by simpa [Arg.val] using hm8)
    let b' : LkCanBufSt :=
      { b with
        stkWords := lkCanonFramesWords (.lvl u1 vp1 fk :: .lvl u2 vp2 fk :: rest)
        stkTail := b.stkTail.drop 64 }
    have hih := ih ⟨b', .lvl u1 vp1 fk :: .lvl u2 vp2 fk :: rest, al, nl, pl, top1 + 2#64,
      0#32⟩ m8
      (by simp only [LkCanLoopSt.meas, lkCanonStackWork, LkCanonFrame.work, lkCanonLevelWork,
        ↓reduceIte]; omega)
      ⟨hR', hNWf, hal, hnl, hpl, by rw [htop2, htop]; rfl, rfl, Or.inl rfl, fun _ =>
        ⟨fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h1
          · exact ⟨hv1R, by
              simp [LkLevel.structDepth, Nat.max_def] at hfkD; split at hfkD <;> omega⟩
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact ⟨hv2R, by
                simp [LkLevel.structDepth, Nat.max_def] at hfkD; split at hfkD <;> omega⟩
            · exact hrestWf f h2,
         hbase, by simpa [lkCanonEvalFrames, lkCanonExpand] using heval⟩⟩ hm'
    simpa [LkCanLoopSt.proj, b', Arg.val] using hih
  | imax u1 u2 =>
    have hsc : isTaggedScalar fu = false := by
      cases h : isTaggedScalar fu
      · rfl
      · cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| ops.level_tag_ok hlR (wInv_of_stk hmS) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_t (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_op2_shl_imm (c := 2) rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; omega) (by omega) (by omega) hmS
      fun m1 hm1 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm1
      (fun Q' hQ' => ops.level_imax_lhs_ok hlR (wInv_of_stk hm1) hQ')
      fun vp1 m2 hv1R hm2 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm2
      (fun Q' hQ' => ops.level_imax_rhs_ok hlR (wInv_of_stk hm2) hQ')
      fun vp2 m3 hv2R hm3 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm3 fun m4 hm4 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    apply FC.Head.head_wp_jump rfl rfl
    obtain ⟨hR', hm'⟩ := stkMem_repack1 hRaw hws (by omega)
      (fr := .imax u1 u2 vp1 vp2 fk) rfl (by simpa [Arg.val] using hm4)
    let b' : LkCanBufSt :=
      { b with
        stkWords := lkCanonFramesWords (.imax u1 u2 vp1 vp2 fk :: rest)
        stkTail := b.stkTail.drop 32 }
    have hih := ih ⟨b', .imax u1 u2 vp1 vp2 fk :: rest, al, nl, pl, top1 + 1#64, 0#32⟩ m4
      (by simp only [LkCanLoopSt.meas, lkCanonStackWork, LkCanonFrame.work, lkCanonLevelWork,
        ↓reduceIte]; omega)
      ⟨hR', hNWf, hal, hnl, hpl, by rw [htop1, htop]; rfl, rfl, Or.inl rfl, fun _ =>
        ⟨fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · exact ⟨hv1R, hv2R, by simp [LkLevel.structDepth] at hfkD; omega⟩
          · exact hrestWf f h,
         hbase, by simpa [lkCanonEvalFrames, lkCanonExpand] using heval⟩⟩ hm'
    simpa [LkCanLoopSt.proj, b', Arg.val] using hih
  | param nm =>
    have hsc : isTaggedScalar fu = false := by
      cases h : isTaggedScalar fu
      · rfl
      · cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| ops.level_tag_ok hlR (wInv_of_stk hmS) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    refine wpCall hGet <| ops.level_param_name_ok hlR (wInv_of_stk hmS) fun np hnpR => ?_
    apply FC.Head.head_wp_jump rfl rfl
    exact hJ0 (0#32, np, some nm) m ⟨rfl, hnpR, rfl, rfl, .param nm, rfl, Or.inl rfl⟩
  | mvar nm =>
    have hsc : isTaggedScalar fu = false := by
      cases h : isTaggedScalar fu
      · rfl
      · cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| ops.level_tag_ok hlR (wInv_of_stk hmS) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    refine wpCall hGet <| cops.level_mvar_name_ok hlR (wInv_of_stk hmS) fun np hnpR => ?_
    apply FC.Head.head_wp_jump rfl rfl
    exact hJ0 (0#32, np, some nm) m ⟨rfl, hnpR, rfl, rfl, .mvar nm, rfl, Or.inr rfl⟩

end DispatchF0

/-! ## 3. `fkind == 1` Dispatch (`Core/Level.lean:1575-1619`) -/

section DispatchF1
variable {Γ : Env} {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
  {s : σ} {ext : AllocMap} {F : Mem 64 → Prop} {b : LkCanBufSt} {m : Mem 64}
  {Q : Post [i32]} {X : XPost}

/-- Exact C0 lowering of `fkind != 0ULL` (`imax`) branch (`Core/Level.lean:1575-1619`). -/
abbrev eCanDispatchF1 (L : Cont lkCanInnerTs) (Jdisp : Cont [i64, i32, i64, i32])
    (stkCap pathCap atomCap nameCap stkPtr pathPtr atomPtr namePtr atomLen nameLen
     pathLen top1 fu fv fk : BitVec 64) (oom : BitVec 32) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i32, i64, i32]]) (fun _J1 =>
    Blocks.cons (fun p => Expr.jump Jdisp (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1,
      Arg.var p.2.2.2.1, ())) Blocks.nil) fun J1 =>
  nBin64 (OpCode.and i64) (Arg.var fv) (Arg.imm 1) fun mask =>
  nCmp64 CmpOp.ne (Arg.var mask) (Arg.imm 0) fun csc =>
  Expr.jnz (Arg.var csc)
    (Expr.jump J1.1 (Arg.var top1, Arg.imm 1, Arg.imm 0, Arg.imm 0, ()))
    (Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var fv, ()) fun tv =>
     nCmp32 CmpOp.eq (Arg.var tv.1) (Arg.imm 1) fun c1 =>
     Expr.jnz (Arg.var c1)
       (nBin64 (OpCode.shl i64) (Arg.var top1) (Arg.imm 2) fun pb =>
        nStIdx8 (Arg.var stkPtr) (Arg.var pb) (Arg.imm 0)
         (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 1) fun pb1 =>
          nStIdx8Get (Arg.var stkPtr) (Arg.var pb1) (Arg.var fv) 0#32
           (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 2) fun pb2 =>
            nStIdx8 (Arg.var stkPtr) (Arg.var pb2) (Arg.imm 0)
             (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 3) fun pb3 =>
              nStIdx8Add1 (Arg.var stkPtr) (Arg.var pb3) (Arg.var fk)
               (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 4) fun pb4 =>
                nStIdx8 (Arg.var stkPtr) (Arg.var pb4) (Arg.imm 0)
                 (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 5) fun pb5 =>
                  nStIdx8 (Arg.var stkPtr) (Arg.var pb5) (Arg.var fu)
                   (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 6) fun pb6 =>
                    nStIdx8 (Arg.var stkPtr) (Arg.var pb6) (Arg.imm 0)
                     (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 7) fun pb7 =>
                      nStIdx8 (Arg.var stkPtr) (Arg.var pb7) (Arg.var fk)
                       (nBin64 (OpCode.add i64) (Arg.var top1) (Arg.imm 2) fun tn =>
                        Expr.jump L (Arg.var stkCap, Arg.var pathCap, Arg.var atomCap,
                          Arg.var nameCap, Arg.var stkPtr, Arg.var pathPtr, Arg.var atomPtr,
                          Arg.var namePtr, Arg.var atomLen, Arg.var nameLen, Arg.var oom,
                          Arg.var pathLen, Arg.var tn, ()))))))))))
       (nCmp32 CmpOp.eq (Arg.var tv.1) (Arg.imm 2) fun c2 =>
        Expr.jnz (Arg.var c2)
          (nBin64 (OpCode.shl i64) (Arg.var top1) (Arg.imm 2) fun pb =>
           nStIdx8 (Arg.var stkPtr) (Arg.var pb) (Arg.imm 1)
            (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 1) fun pb1 =>
             nStIdx8 (Arg.var stkPtr) (Arg.var pb1) (Arg.var fu)
              (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 2) fun pb2 =>
               nStIdx8Get (Arg.var stkPtr) (Arg.var pb2) (Arg.var fv) 1#32
                (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 3) fun pb3 =>
                 nStIdx8 (Arg.var stkPtr) (Arg.var pb3) (Arg.var fk)
                  (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 4) fun pb4 =>
                   nStIdx8 (Arg.var stkPtr) (Arg.var pb4) (Arg.imm 1)
                    (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 5) fun pb5 =>
                     nStIdx8 (Arg.var stkPtr) (Arg.var pb5) (Arg.var fu)
                      (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 6) fun pb6 =>
                       nStIdx8Get (Arg.var stkPtr) (Arg.var pb6) (Arg.var fv) 0#32
                        (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 7) fun pb7 =>
                         nStIdx8 (Arg.var stkPtr) (Arg.var pb7) (Arg.var fk)
                          (nBin64 (OpCode.add i64) (Arg.var top1) (Arg.imm 2) fun tn =>
                           Expr.jump L (Arg.var stkCap, Arg.var pathCap, Arg.var atomCap,
                             Arg.var nameCap, Arg.var stkPtr, Arg.var pathPtr, Arg.var atomPtr,
                             Arg.var namePtr, Arg.var atomLen, Arg.var nameLen, Arg.var oom,
                             Arg.var pathLen, Arg.var tn, ()))))))))))
          (nCmp32 CmpOp.eq (Arg.var tv.1) (Arg.imm 3) fun c3 =>
           Expr.jnz (Arg.var c3)
             (nBin64 (OpCode.shl i64) (Arg.var top1) (Arg.imm 2) fun pb =>
              nStIdx8 (Arg.var stkPtr) (Arg.var pb) (Arg.imm 1)
               (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 1) fun pb1 =>
                nStIdx8Get (Arg.var stkPtr) (Arg.var pb1) (Arg.var fv) 0#32
                 (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 2) fun pb2 =>
                  nStIdx8Get (Arg.var stkPtr) (Arg.var pb2) (Arg.var fv) 1#32
                   (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 3) fun pb3 =>
                    nStIdx8 (Arg.var stkPtr) (Arg.var pb3) (Arg.var fk)
                     (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 4) fun pb4 =>
                      nStIdx8 (Arg.var stkPtr) (Arg.var pb4) (Arg.imm 1)
                       (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 5) fun pb5 =>
                        nStIdx8 (Arg.var stkPtr) (Arg.var pb5) (Arg.var fu)
                         (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 6) fun pb6 =>
                          nStIdx8Get (Arg.var stkPtr) (Arg.var pb6) (Arg.var fv) 1#32
                           (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 7) fun pb7 =>
                            nStIdx8 (Arg.var stkPtr) (Arg.var pb7) (Arg.var fk)
                             (nBin64 (OpCode.add i64) (Arg.var top1) (Arg.imm 2) fun tn =>
                              Expr.jump L (Arg.var stkCap, Arg.var pathCap, Arg.var atomCap,
                                Arg.var nameCap, Arg.var stkPtr, Arg.var pathPtr, Arg.var atomPtr,
                                Arg.var namePtr, Arg.var atomLen, Arg.var nameLen, Arg.var oom,
                                Arg.var pathLen, Arg.var tn, ()))))))))))
             (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                (Arg.var fv, Arg.imm 0, ()) fun ev =>
              Expr.jump J1.1 (Arg.var top1, Arg.imm 0, Arg.var ev.1, Arg.imm 1, ())))))

theorem lkCanDispatchF1_wp (ops : LkLevelWorldOps W) (cops : LkLevelCanonOps W)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    {L : Cont lkCanInnerTs} {Jdisp : Cont [i64, i32, i64, i32]}
    {baseAtoms : List LkCanAtomRec} {rootL u v : LkLevel} {rest : List LkCanonFrame}
    {al nl pl top1 fu fv fk : BitVec 64}
    (hRaw : b.RawInv ext) (hNWf : LkCanBufSt.NamesWf W s b)
    (hws : b.stkWords = lkCanonFramesWords rest) (htop : top1.toNat = rest.length)
    (hsCap : top1.toNat + 2 ≤ b.stkCap.toNat)
    (hal : al.toNat = b.atomRecs.length) (hnl : nl.toNat = b.nameRecs.length)
    (hpl : pl.toNat = b.pathRecs.length)
    (huR : W.RealL s u fu) (hvR : W.RealL s v fv)
    (hfkD : fk.toNat + Nat.max u.structDepth v.structDepth < 2 ^ 63)
    (hrestWf : ∀ f ∈ rest, f.Wf W s)
    (hbase : b.atomRecs.take baseAtoms.length = baseAtoms)
    (heval : lkCanonEvalFrames (.imax u v fu fv fk :: rest) (b.pathRecs.map Prod.fst)
        (b.atomRecs.map LkCanAtomRec.atom) =
      baseAtoms.map LkCanAtomRec.atom ++ lkCanonExpand rootL [] 0 [])
    (hm : b.Mem W s ext F m)
    (ih : ∀ (st' : LkCanLoopSt) m',
      st'.meas < 1 + (lkCanonIMaxWork u v + lkCanonStackWork rest) →
      st'.Inv W s ext baseAtoms rootL → st'.b.Mem W s ext F m' → L st'.proj m')
    (hLeaf : ∀ (emitC isIMaxV : BitVec 32) (emitV : BitVec 64)
        (emitNm? : Option LkName) (imaxU? : Option LkLevel),
      lkCanLeafPre W s (.imax u v fu fv fk) fu fk emitV emitC isIMaxV emitNm? imaxU? →
      Jdisp (top1, emitC, emitV, isIMaxV, ()) m) :
    wp Γ Q X (eCanDispatchF1 L Jdisp b.stkCap b.pathCap b.atomCap b.nameCap b.stkPtr b.pathPtr
      b.atomPtr b.namePtr al nl pl top1 fu fv fk 0#32) m := by
  have hS := hRaw.2
  have hwlen : b.stkWords.length = 4 * top1.toNat := by rw [hws, lkCanonFramesWords_length, htop]
  have hsh : (top1 <<< (2 : Nat)).toNat = 4 * top1.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have h1 := bv64_shl2_add_n (x := top1) (j := 1) (by omega) (by decide)
  have h2 := bv64_shl2_add_n (x := top1) (j := 2) (by omega) (by decide)
  have h3 := bv64_shl2_add_n (x := top1) (j := 3) (by omega) (by decide)
  have h4 := bv64_shl2_add_n (x := top1) (j := 4) (by omega) (by decide)
  have h5 := bv64_shl2_add_n (x := top1) (j := 5) (by omega) (by decide)
  have h6 := bv64_shl2_add_n (x := top1) (j := 6) (by omega) (by decide)
  have h7 := bv64_shl2_add_n (x := top1) (j := 7) (by omega) (by decide)
  have htop2 : (top1 + 2#64).toNat = top1.toNat + 2 := by
    change (top1 + (2 : BitVec 64)).toNat = _; exact bv64_add2 (by omega)
  have huD : fk.toNat + u.structDepth < 2 ^ 63 := by
    simp only [Nat.max_def] at hfkD; split at hfkD <;> omega
  have hvD : fk.toNat + v.structDepth < 2 ^ 63 := by
    simp only [Nat.max_def] at hfkD; split at hfkD <;> omega
  refine wp_join_state (ts := [i64, i32, i64, i32])
    (α := BitVec 32 × BitVec 32 × BitVec 64 × Option LkName × Option LkLevel)
    (fun st => (top1, st.1, st.2.2.1, st.2.1, ()))
    (fun ⟨ec, im, ev, enm, imu⟩ m1 =>
      m1 = m ∧ lkCanLeafPre W s (.imax u v fu fv fk) fu fk ev ec im enm imu)
    (fun _ ⟨ec, im, ev, enm, imu⟩ m1 ⟨hm1, hpre⟩ => by
      subst hm1; simp only [Blocks.get_here]
      apply FC.Head.head_wp_jump rfl rfl; exact hLeaf ec im ev enm imu hpre)
    fun J1 hJ1 => ?_
  apply FC.Head.head_wp_op2_and rfl rfl
  apply FC.Head.head_wp_cmp_ne rfl rfl
  have hmS := stkMem_unpack hm
  have hscIff := (ops.level_zero_iff hvR).2
  cases v with
  | zero =>
    have hsc : isTaggedScalar fv = true := hscIff.mpr rfl
    refine jnz_t (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    apply FC.Head.head_wp_jump rfl rfl
    exact hJ1 (1#32, 0#32, 0#64, none, none) m
      ⟨rfl, rfl, rfl, rfl, rfl, Or.inr ⟨u, .zero, fv, rfl, rfl⟩⟩
  | succ v' =>
    have hsc : isTaggedScalar fv = false := by
      cases h : isTaggedScalar fv
      · rfl
      · cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| ops.level_tag_ok hvR (wInv_of_stk hmS) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_t (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_op2_shl_imm (c := 2) rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; omega) (by omega) (by omega) hmS
      fun m1 hm1 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm1
      (fun Q' hQ' => ops.level_succ_arg_ok hvR (wInv_of_stk hm1) hQ')
      fun vp' m2 hv'R hm2 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm2 fun m3 hm3 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Add1 (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm3 fun m4 hm4 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm4 fun m5 hm5 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm5 fun m6 hm6 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm6 fun m7 hm7 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm7 fun m8 hm8 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    apply FC.Head.head_wp_jump rfl rfl
    have hfk1 : (fk + 1#64).toNat = fk.toNat + 1 := by
      change (fk + (1 : BitVec 64)).toNat = _; exact bv64_add1 (by omega)
    obtain ⟨hR', hm'⟩ := stkMem_repack2 hRaw hws (by omega)
      (f1 := .lvl v' vp' (fk + 1#64)) (f2 := .lvl u fu fk) rfl rfl (by simpa [Arg.val] using hm8)
    let b' : LkCanBufSt :=
      { b with
        stkWords := lkCanonFramesWords (.lvl u fu fk :: .lvl v' vp' (fk + 1#64) :: rest)
        stkTail := b.stkTail.drop 64 }
    have hih := ih ⟨b', .lvl u fu fk :: .lvl v' vp' (fk + 1#64) :: rest, al, nl, pl,
      top1 + 2#64, 0#32⟩ m8
      (by simp only [LkCanLoopSt.meas, lkCanonStackWork, LkCanonFrame.work, lkCanonIMaxWork,
        ↓reduceIte]; omega)
      ⟨hR', hNWf, hal, hnl, hpl, by rw [htop2, htop]; rfl, rfl, Or.inl rfl, fun _ =>
        ⟨fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h1
          · exact ⟨huR, huD⟩
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact ⟨hv'R, by simp [LkLevel.structDepth] at hvD; rw [hfk1]; omega⟩
            · exact hrestWf f h2,
         hbase, by
          simp only [lkCanonEvalFrames, hfk1]
          simpa [lkCanonEvalFrames, lkCanonExpandIMax] using heval⟩⟩ hm'
    simpa [LkCanLoopSt.proj, b', Arg.val] using hih
  | max v1 v2 =>
    have hsc : isTaggedScalar fv = false := by
      cases h : isTaggedScalar fv
      · rfl
      · cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| ops.level_tag_ok hvR (wInv_of_stk hmS) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_t (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_op2_shl_imm (c := 2) rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; omega) (by omega) (by omega) hmS
      fun m1 hm1 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm1 fun m2 hm2 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm2
      (fun Q' hQ' => ops.level_max_rhs_ok hvR (wInv_of_stk hm2) hQ')
      fun vp2 m3 hv2R hm3 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm3 fun m4 hm4 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm4 fun m5 hm5 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm5 fun m6 hm6 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm6
      (fun Q' hQ' => ops.level_max_lhs_ok hvR (wInv_of_stk hm6) hQ')
      fun vp1 m7 hv1R hm7 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm7 fun m8 hm8 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    apply FC.Head.head_wp_jump rfl rfl
    obtain ⟨hR', hm'⟩ := stkMem_repack2 hRaw hws (by omega)
      (f1 := .imax u v2 fu vp2 fk) (f2 := .imax u v1 fu vp1 fk) rfl rfl
      (by simpa [Arg.val] using hm8)
    let b' : LkCanBufSt :=
      { b with
        stkWords := lkCanonFramesWords (.imax u v1 fu vp1 fk :: .imax u v2 fu vp2 fk :: rest)
        stkTail := b.stkTail.drop 64 }
    have hih := ih ⟨b', .imax u v1 fu vp1 fk :: .imax u v2 fu vp2 fk :: rest, al, nl, pl,
      top1 + 2#64, 0#32⟩ m8
      (by simp only [LkCanLoopSt.meas, lkCanonStackWork, LkCanonFrame.work, lkCanonIMaxWork,
        ↓reduceIte]; omega)
      ⟨hR', hNWf, hal, hnl, hpl, by rw [htop2, htop]; rfl, rfl, Or.inl rfl, fun _ =>
        ⟨fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h1
          · exact ⟨huR, hv1R, by
              simp [LkLevel.structDepth, Nat.max_def] at hvD ⊢
              split at hvD <;> split <;> omega⟩
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact ⟨huR, hv2R, by
                simp [LkLevel.structDepth, Nat.max_def] at hvD ⊢
                split at hvD <;> split <;> omega⟩
            · exact hrestWf f h2,
         hbase, by simpa [lkCanonEvalFrames, lkCanonExpandIMax] using heval⟩⟩ hm'
    simpa [LkCanLoopSt.proj, b', Arg.val] using hih
  | imax v1 v2 =>
    have hsc : isTaggedScalar fv = false := by
      cases h : isTaggedScalar fv
      · rfl
      · cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| ops.level_tag_ok hvR (wInv_of_stk hmS) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_t (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_op2_shl_imm (c := 2) rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; omega) (by omega) (by omega) hmS
      fun m1 hm1 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm1
      (fun Q' hQ' => ops.level_imax_lhs_ok hvR (wInv_of_stk hm1) hQ')
      fun vp1 m2 hv1R hm2 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm2
      (fun Q' hQ' => ops.level_imax_rhs_ok hvR (wInv_of_stk hm2) hQ')
      fun vp2a m3 hv2aR hm3 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm3 fun m4 hm4 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm4 fun m5 hm5 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm5 fun m6 hm6 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm6
      (fun Q' hQ' => ops.level_imax_rhs_ok hvR (wInv_of_stk hm6) hQ')
      fun vp2b m7 hv2bR hm7 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm7 fun m8 hm8 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    apply FC.Head.head_wp_jump rfl rfl
    obtain ⟨hR', hm'⟩ := stkMem_repack2 hRaw hws (by omega)
      (f1 := .imax v1 v2 vp1 vp2a fk) (f2 := .imax u v2 fu vp2b fk) rfl rfl
      (by simpa [Arg.val] using hm8)
    let b' : LkCanBufSt :=
      { b with
        stkWords := lkCanonFramesWords (.imax u v2 fu vp2b fk :: .imax v1 v2 vp1 vp2a fk :: rest)
        stkTail := b.stkTail.drop 64 }
    have hih := ih ⟨b', .imax u v2 fu vp2b fk :: .imax v1 v2 vp1 vp2a fk :: rest, al, nl, pl,
      top1 + 2#64, 0#32⟩ m8
      (by simp only [LkCanLoopSt.meas, lkCanonStackWork, LkCanonFrame.work, lkCanonIMaxWork,
        ↓reduceIte]; omega)
      ⟨hR', hNWf, hal, hnl, hpl, by rw [htop2, htop]; rfl, rfl, Or.inl rfl, fun _ =>
        ⟨fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h1
          · exact ⟨huR, hv2bR, by
              simp [LkLevel.structDepth, Nat.max_def] at hvD ⊢
              split at hvD <;> split <;> omega⟩
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact ⟨hv1R, hv2aR, by simp [LkLevel.structDepth] at hvD; omega⟩
            · exact hrestWf f h2,
         hbase, by simpa [lkCanonEvalFrames, lkCanonExpandIMax] using heval⟩⟩ hm'
    simpa [LkCanLoopSt.proj, b', Arg.val] using hih
  | param nm =>
    have hsc : isTaggedScalar fv = false := by
      cases h : isTaggedScalar fv
      · rfl
      · cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| ops.level_tag_ok hvR (wInv_of_stk hmS) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    refine wpCall hGet <| ops.level_param_name_ok hvR (wInv_of_stk hmS) fun np hnpR => ?_
    apply FC.Head.head_wp_jump rfl rfl
    exact hJ1 (0#32, 1#32, np, some nm, some u) m
      ⟨rfl, hnpR, rfl, rfl, huR, huD, .param nm, fv, rfl, Or.inl rfl⟩
  | mvar nm =>
    have hsc : isTaggedScalar fv = false := by
      cases h : isTaggedScalar fv
      · rfl
      · cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| ops.level_tag_ok hvR (wInv_of_stk hmS) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    refine wpCall hGet <| cops.level_mvar_name_ok hvR (wInv_of_stk hmS) fun np hnpR => ?_
    apply FC.Head.head_wp_jump rfl rfl
    exact hJ1 (0#32, 1#32, np, some nm, some u) m
      ⟨rfl, hnpR, rfl, rfl, huR, huD, .mvar nm, fv, rfl, Or.inr rfl⟩

end DispatchF1

/-! ## 4. Full Inner `while (oom == 0u)` Expansion Loop (`Core/Level.lean:1504-1762`) -/

section InnerLoop
variable {Γ : Env} {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
  {s : σ} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}

/-- Exact C0 lowering of `while (oom == 0u) { ... }` (`Core/Level.lean:1504-1762`). -/
abbrev eCanInnerLoop (rt pool : BitVec 64)
    (init : Tup (Arg Val) lkCanInnerTs)
    (onBreak : Tup Val lkCanInnerTs → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [lkCanInnerTs]) (fun _B => Blocks.cons onBreak Blocks.nil) fun B =>
  Expr.group (sig := [lkCanInnerTs]) (fun L =>
    Blocks.cons (fun p =>
      let stkCap := p.1
      let pathCap := p.2.1
      let atomCap := p.2.2.1
      let nameCap := p.2.2.2.1
      let stkPtr := p.2.2.2.2.1
      let pathPtr := p.2.2.2.2.2.1
      let atomPtr := p.2.2.2.2.2.2.1
      let namePtr := p.2.2.2.2.2.2.2.1
      let atomLen := p.2.2.2.2.2.2.2.2.1
      let nameLen := p.2.2.2.2.2.2.2.2.2.1
      let oom := p.2.2.2.2.2.2.2.2.2.2.1
      let pathLen := p.2.2.2.2.2.2.2.2.2.2.2.1
      let stkTop := p.2.2.2.2.2.2.2.2.2.2.2.2.1
      nCmp32 CmpOp.eq (Arg.var oom) (Arg.imm 0) fun coom =>
      Expr.jnz (Arg.var coom)
        (nCmp64 CmpOp.eq (Arg.var stkTop) (Arg.imm 0) fun ctop =>
         Expr.jnz (Arg.var ctop)
           (Expr.jump B.1 (Arg.var stkCap, Arg.var pathCap, Arg.var atomCap, Arg.var nameCap,
             Arg.var stkPtr, Arg.var pathPtr, Arg.var atomPtr, Arg.var namePtr,
             Arg.var atomLen, Arg.var nameLen, Arg.var oom, Arg.var pathLen, Arg.var stkTop, ()))
           (nBin64 (OpCode.sub i64) (Arg.var stkTop) (Arg.imm 1) fun top1 =>
            nBin64 (OpCode.shl i64) (Arg.var top1) (Arg.imm 2) fun sb =>
            nLdIdx8 (Arg.var stkPtr) (Arg.var sb) fun fkind =>
            nBin64 (OpCode.add i64) (Arg.var sb) (Arg.imm 1) fun sb1 =>
            nLdIdx8 (Arg.var stkPtr) (Arg.var sb1) fun fu =>
            nBin64 (OpCode.add i64) (Arg.var sb) (Arg.imm 2) fun sb2 =>
            nLdIdx8 (Arg.var stkPtr) (Arg.var sb2) fun fv =>
            nBin64 (OpCode.add i64) (Arg.var sb) (Arg.imm 3) fun sb3 =>
            nLdIdx8 (Arg.var stkPtr) (Arg.var sb3) fun fk =>
            nCmp64 CmpOp.eq (Arg.var fkind) (Arg.imm 2) fun cpop =>
            Expr.jnz (Arg.var cpop)
              (Expr.group (sig := [[i64]]) (fun _Jp =>
                 Blocks.cons (fun pp =>
                   Expr.jump L.1 (Arg.var stkCap, Arg.var pathCap, Arg.var atomCap, Arg.var nameCap,
                     Arg.var stkPtr, Arg.var pathPtr, Arg.var atomPtr, Arg.var namePtr,
                     Arg.var atomLen, Arg.var nameLen, Arg.var oom, Arg.var pp.1,
                     Arg.var top1, ())) Blocks.nil) fun Jp =>
               nCmp64 CmpOp.ugt (Arg.var pathLen) (Arg.imm 0) fun cpl =>
               Expr.jnz (Arg.var cpl)
                 (nBin64 (OpCode.sub i64) (Arg.var pathLen) (Arg.imm 1) fun pl1 =>
                  Expr.jump Jp.1 (Arg.var pl1, ()))
                 (Expr.jump Jp.1 (Arg.var pathLen, ())))
              (Expr.group (sig := [[i64, i64, i32]]) (fun _Jstk =>
                 Blocks.cons (fun pstk =>
                   Expr.group (sig := [[i64, i32, i64, i32]]) (fun _Jdisp =>
                     Blocks.cons (fun pdisp =>
                       eCanLeafBody rt pool L.1 pstk.1 pathCap atomCap nameCap pstk.2.1 pathPtr
                         atomPtr namePtr atomLen nameLen pathLen pdisp.1 fu fk pdisp.2.2.1
                         pstk.2.2.1 pdisp.2.1 pdisp.2.2.2.1) Blocks.nil) fun Jdisp =>
                   nCmp64 CmpOp.eq (Arg.var fkind) (Arg.imm 0) fun cf0 =>
                   Expr.jnz (Arg.var cf0)
                     (eCanDispatchF0 L.1 Jdisp.1 pstk.1 pathCap atomCap nameCap pstk.2.1 pathPtr
                       atomPtr namePtr atomLen nameLen pathLen top1 fu fk pstk.2.2.1)
                     (eCanDispatchF1 L.1 Jdisp.1 pstk.1 pathCap atomCap nameCap pstk.2.1 pathPtr
                       atomPtr namePtr atomLen nameLen pathLen top1 fu fv fk pstk.2.2.1))
                   Blocks.nil) fun Jstk =>
               nBin64 (OpCode.add i64) (Arg.var top1) (Arg.imm 2) fun need =>
               nCmp64 CmpOp.ugt (Arg.var need) (Arg.var stkCap) fun cgt =>
               Expr.jnz (Arg.var cgt)
                 (nBin64 (OpCode.shl i64) (Arg.var stkCap) (Arg.imm 1) fun sh =>
                  nBin64 (OpCode.add i64) (Arg.var sh) (Arg.imm 2) fun nc =>
                  nCmp64 CmpOp.ule (Arg.var nc) (Arg.var stkCap) fun cov =>
                  Expr.jnz (Arg.var cov)
                    (Expr.jump L.1 (Arg.var stkCap, Arg.var pathCap, Arg.var atomCap,
                      Arg.var nameCap, Arg.var stkPtr, Arg.var pathPtr, Arg.var atomPtr,
                      Arg.var namePtr, Arg.var atomLen, Arg.var nameLen, Arg.imm 1,
                      Arg.var pathLen, Arg.var top1, ()))
                    (nCmp64 CmpOp.ugt (Arg.var nc) (Arg.imm 16777216) fun cbg =>
                     Expr.jnz (Arg.var cbg)
                       (Expr.jump L.1 (Arg.var stkCap, Arg.var pathCap, Arg.var atomCap,
                         Arg.var nameCap, Arg.var stkPtr, Arg.var pathPtr, Arg.var atomPtr,
                         Arg.var namePtr, Arg.var atomLen, Arg.var nameLen, Arg.imm 1,
                         Arg.var pathLen, Arg.var top1, ()))
                       (nBin64 (OpCode.shl i64) (Arg.var nc) (Arg.imm 5) fun sz =>
                        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
                          (Arg.var rt, Arg.var stkPtr, Arg.var sz, ()) fun np =>
                        nCmp64 CmpOp.eq (Arg.var np.1) (Arg.imm 0) fun cz =>
                        Expr.jnz (Arg.var cz)
                          (Expr.jump L.1 (Arg.var stkCap, Arg.var pathCap, Arg.var atomCap,
                            Arg.var nameCap, Arg.var stkPtr, Arg.var pathPtr, Arg.var atomPtr,
                            Arg.var namePtr, Arg.var atomLen, Arg.var nameLen, Arg.imm 1,
                            Arg.var pathLen, Arg.var top1, ()))
                          (Expr.jump Jstk.1 (Arg.var nc, Arg.var np.1, Arg.var oom, ())))))
                 (Expr.jump Jstk.1 (Arg.var stkCap, Arg.var stkPtr, Arg.var oom, ())))))
        (Expr.jump B.1 (Arg.var stkCap, Arg.var pathCap, Arg.var atomCap, Arg.var nameCap,
          Arg.var stkPtr, Arg.var pathPtr, Arg.var atomPtr, Arg.var namePtr,
          Arg.var atomLen, Arg.var nameLen, Arg.var oom, Arg.var pathLen, Arg.var stkTop, ())))
      Blocks.nil) fun L =>
  Expr.jump L.1 init

theorem lkCanInnerLoop_wp (ops : LkLevelWorldOps W) (cops : LkLevelCanonOps W)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    {st0 : LkCanLoopSt} {init : Tup (Arg Val) lkCanInnerTs}
    {baseAtoms : List LkCanAtomRec} {rootL : LkLevel}
    {onBreak : Tup Val lkCanInnerTs → Expr Val Cont [i32]}
    (hinit : vals init = st0.proj)
    (hinv0 : st0.Inv W s ext baseAtoms rootL)
    (hm0 : st0.b.Mem W s ext F m)
    (hBreak : ∀ (st : LkCanLoopSt) m',
      st.Inv W s ext baseAtoms rootL →
      (st.oom ≠ 0#32 ∨ (st.oom = 0#32 ∧ st.frames = [])) →
      st.b.Mem W s ext F m' → wp Γ Q X (onBreak st.proj) m') :
    wp Γ Q X (eCanInnerLoop rt pool init onBreak) m := by
  refine wp_while_record_break (brkTs := lkCanInnerTs) (lpTs := lkCanInnerTs)
    LkCanLoopSt.proj
    (fun st => st.Inv W s ext baseAtoms rootL ∧ (st.oom ≠ 0#32 ∨ (st.oom = 0#32 ∧ st.frames = [])))
    (fun st => st.b.Mem W s ext F)
    LkCanLoopSt.proj LkCanLoopSt.meas
    (fun st => st.Inv W s ext baseAtoms rootL)
    (fun st => st.b.Mem W s ext F) emp
    (fun _B st ml ⟨hinv, hdone⟩ hml => by
      rw [sep_emp] at hml; simp only [Blocks.get_here]
      exact hBreak st ml hinv hdone hml)
    (fun B L st ml hB ih hinv hml => by
      rw [sep_emp] at hml; simp only [Blocks.get_here]
      rcases st with ⟨b, frs, al, nl, pl, top, oom⟩
      dsimp only [LkCanLoopSt.proj]
      rcases hinv with ⟨hRaw, hNWf, hal, hnl, hpl, htop, hws, hoomC, hSem⟩
      apply FC.Head.head_wp_cmp_eq rfl rfl
      rcases hoomC with rfl | rfl
      · refine jnz_t (by dsimp only [Arg.val]; decide) ?_
        obtain ⟨hfrsWf, hbase, heval⟩ := hSem rfl
        apply FC.Head.head_wp_cmp_eq rfl rfl
        cases frs with
        | nil =>
          have htop0 : top = 0#64 := BitVec.eq_of_toNat_eq (by simpa using htop)
          refine jnz_t (by dsimp only [Arg.val]; rw [htop0]; decide) ?_
          apply FC.Head.head_wp_jump rfl rfl
          exact hB ⟨b, [], al, nl, pl, top, 0#32⟩ ml
            ⟨⟨hRaw, hNWf, hal, hnl, hpl, htop, hws, Or.inl rfl, hSem⟩, Or.inr ⟨rfl, rfl⟩⟩
            (by rw [sep_emp]; exact hml)
        | cons fr rest =>
          have htopNe : top ≠ 0#64 := fun h => by
            have := congrArg BitVec.toNat h; simp [htop] at this
          refine jnz_f (by dsimp only [Arg.val]; exact beq_false_of_ne htopNe) ?_
          apply FC.Head.head_wp_op2_sub rfl rfl
          apply FC.Head.head_wp_op2_shl_imm (c := 2) rfl rfl
          obtain ⟨hfrWf, hrestWf⟩ : fr.Wf W s ∧ ∀ f ∈ rest, f.Wf W s :=
            ⟨hfrsWf fr List.mem_cons_self, fun f hf => hfrsWf f (List.mem_cons_of_mem _ hf)⟩
          have hpopStep := fun (w0 w1 w2 w3 : BitVec 64) (hfw : fr.words = [w0, w1, w2, w3]) =>
            lkCanBuf_popStk (b := b) (top := top) (fr := fr) (rest := rest)
              hRaw hws htop hfw hml
          -- Split on `fr` to get exact words `[w0, w1, w2, w3]`
          cases fr with
          | pop =>
            obtain ⟨htop', hRaw', hm', hld0, hld1, hld2, hld3⟩ := hpopStep 2#64 0#64 0#64 0#64 rfl
            apply FC.Head.head_wp_op2_mul rfl rfl; apply FC.Head.head_wp_op2_add rfl rfl
            refine FC.Head.head_wp_load rfl hld0 ?_
            apply FC.Head.head_wp_op2_add rfl rfl; apply FC.Head.head_wp_op2_mul rfl rfl
            apply FC.Head.head_wp_op2_add rfl rfl; refine FC.Head.head_wp_load rfl hld1 ?_
            apply FC.Head.head_wp_op2_add rfl rfl; apply FC.Head.head_wp_op2_mul rfl rfl
            apply FC.Head.head_wp_op2_add rfl rfl; refine FC.Head.head_wp_load rfl hld2 ?_
            apply FC.Head.head_wp_op2_add rfl rfl; apply FC.Head.head_wp_op2_mul rfl rfl
            apply FC.Head.head_wp_op2_add rfl rfl; refine FC.Head.head_wp_load rfl hld3 ?_
            apply FC.Head.head_wp_cmp_eq rfl rfl
            refine jnz_t (by dsimp only [Arg.val]; decide) ?_
            let b1 : LkCanBufSt :=
              { b with
                stkWords := lkCanonFramesWords rest
                stkTail := bytes64 LkCanonFrame.pop.words ++ b.stkTail }
            obtain ⟨hR2, hN2, hm2, hp2Eq⟩ := lkCanBuf_popPath (b := b1) hRaw' hNWf hm'
            let b2 : LkCanBufSt :=
              { b1 with
                pathRecs := b1.pathRecs.dropLast
                pathTail := bytes64 ((b1.pathRecs.drop (b1.pathRecs.length - 1)).map Prod.snd) ++
                  b1.pathTail }
            refine wp_join_state1 (t := i64) (α := BitVec 64) id
              (fun pl' m' => m' = ml ∧ pl'.toNat = b2.pathRecs.length)
              (fun _ pl' m' ⟨hmEq, hpl'⟩ => by
                subst hmEq; simp only [Blocks.get_here, id]
                apply FC.Head.head_wp_jump rfl rfl
                have hih := ih ⟨b2, rest, al, nl, pl', top - 1#64, 0#32⟩ m'
                  (by simp only [LkCanLoopSt.meas, lkCanonStackWork, LkCanonFrame.work, ↓reduceIte]
                      omega)
                  ⟨hR2, hN2, hal, hnl, hpl', htop', rfl, Or.inl rfl, fun _ =>
                    ⟨hrestWf, hbase, by
                      rw [hp2Eq]; simpa [lkCanonEvalFrames] using heval⟩⟩
                  (by rw [sep_emp]; exact hm2)
                simpa [LkCanLoopSt.proj, b2, b1] using hih)
              fun Jp hJp => ?_
            apply FC.Head.head_wp_cmp_ugt rfl rfl
            by_cases hplPos : 0 < pl.toNat
            · refine jnz_t (by dsimp only [Arg.val]; exact bv64_ult_t hplPos) ?_
              apply FC.Head.head_wp_op2_sub rfl rfl; apply FC.Head.head_wp_jump rfl rfl
              have hpl1 : (pl - 1#64).toNat = pl.toNat - 1 := by
                change (pl - (1 : BitVec 64)).toNat = _; exact bv64_sub1 hplPos
              exact hJp (pl - 1#64) ml ⟨rfl,
                by dsimp only [b2, b1]; rw [List.length_dropLast, hpl1, hpl]⟩
            · refine jnz_f (by dsimp only [Arg.val]; exact bv64_ult_f hplPos) ?_
              apply FC.Head.head_wp_jump rfl rfl
              exact hJp pl ml ⟨rfl, by
                dsimp only [b2, b1]; rw [List.length_dropLast]; dsimp only at hpl; omega⟩
          | lvl l fu fk =>
            obtain ⟨htop', hRaw', hm', hld0, hld1, hld2, hld3⟩ := hpopStep 0#64 fu 0#64 fk rfl
            let b1 : LkCanBufSt :=
              { b with
                stkWords := lkCanonFramesWords rest
                stkTail := bytes64 (LkCanonFrame.lvl l fu fk).words ++ b.stkTail }
            apply FC.Head.head_wp_op2_mul rfl rfl; apply FC.Head.head_wp_op2_add rfl rfl
            refine FC.Head.head_wp_load rfl hld0 ?_
            apply FC.Head.head_wp_op2_add rfl rfl; apply FC.Head.head_wp_op2_mul rfl rfl
            apply FC.Head.head_wp_op2_add rfl rfl; refine FC.Head.head_wp_load rfl hld1 ?_
            apply FC.Head.head_wp_op2_add rfl rfl; apply FC.Head.head_wp_op2_mul rfl rfl
            apply FC.Head.head_wp_op2_add rfl rfl; refine FC.Head.head_wp_load rfl hld2 ?_
            apply FC.Head.head_wp_op2_add rfl rfl; apply FC.Head.head_wp_op2_mul rfl rfl
            apply FC.Head.head_wp_op2_add rfl rfl; refine FC.Head.head_wp_load rfl hld3 ?_
            apply FC.Head.head_wp_cmp_eq rfl rfl
            refine jnz_f (by dsimp only [Arg.val]; decide) ?_
            refine wp_join_state (ts := [i64, i64, i32]) (α := LkCanBufSt)
              (fun bs => (bs.stkCap, bs.stkPtr, 0#32, ()))
              (fun bs ms => bs.RawInv ext ∧ LkCanBufSt.NamesWf W s bs ∧ bs.Mem W s ext F ms ∧
                bs.stkWords = lkCanonFramesWords rest ∧
                bs.pathCap = b.pathCap ∧ bs.pathPtr = b.pathPtr ∧ bs.pathRecs = b.pathRecs ∧
                bs.atomCap = b.atomCap ∧ bs.atomPtr = b.atomPtr ∧ bs.atomRecs = b.atomRecs ∧
                bs.nameCap = b.nameCap ∧ bs.namePtr = b.namePtr ∧ bs.nameRecs = b.nameRecs ∧
                (top - 1#64).toNat + 2 ≤ bs.stkCap.toNat)
              (fun _ bs ms ⟨hRs, hNs, hms, hsws, hpcs, hpps, hprs, hacs, haps, hars, hncs, hnps,
                  hnrs, hsCap⟩ => by
                simp only [Blocks.get_here]
                refine wp_join_state (ts := [i64, i32, i64, i32])
                  (α := BitVec 32 × BitVec 64 × BitVec 32 × Option LkName × Option LkLevel)
                  (fun st => (top - 1#64, st.1, st.2.1, st.2.2.1, ()))
                  (fun ⟨ec, ev, im, enm, imu⟩ m1 => m1 = ms ∧
                    lkCanLeafPre W s (.lvl l fu fk) fu fk ev ec im enm imu)
                  (fun _ ⟨ec, ev, im, enm, imu⟩ m1 ⟨hm1, hpre⟩ => by
                    subst hm1; simp only [Blocks.get_here]
                    rw [← hpcs, ← hacs, ← hncs, ← hpps, ← haps, ← hnps]
                    exact lkCanLeafFull_wp (b := bs) cops hRealloc hNEq hRs hNs hsws htop' hsCap
                      (by rw [hars, hal]) (by rw [hnrs, hnl]) (by rw [hprs, hpl])
                      (by have := hfrWf.2; omega) hrestWf (by rw [hars]; exact hbase)
                      (by rw [hprs, hars]; exact heval) hpre hms fun st' m' hms' hinv' hm' =>
                      ih st' m' hms' hinv' (by rw [sep_emp]; exact hm'))
                  fun Jdisp hJdisp => ?_
                apply FC.Head.head_wp_cmp_eq rfl rfl
                refine jnz_t (by dsimp only [Arg.val]; decide) ?_
                rw [← hpcs, ← hacs, ← hncs, ← hpps, ← haps, ← hnps]
                exact lkCanDispatchF0_wp (b := bs) ops cops hTag hGet hRs hNs hsws htop' hsCap
                  (by rw [hars, hal]) (by rw [hnrs, hnl]) (by rw [hprs, hpl]) hfrWf.1 hfrWf.2
                  hrestWf (by rw [hars]; exact hbase) (by rw [hprs, hars]; exact heval) hms
                  (fun st' m' hms' hinv' hm' => ih st' m' hms' hinv' (by rw [sep_emp]; exact hm'))
                  fun ec ev enm hpre => hJdisp (ec, ev, 0#32, enm, none) ms ⟨rfl, hpre⟩)
              fun Jstk hJstk => ?_
            exact lkCanGrowStk_wp (b := b1) hRealloc (stkTop := top - 1#64)
              (onOom := Expr.jump L (Arg.var b.stkCap, Arg.var b.pathCap, Arg.var b.atomCap,
                Arg.var b.nameCap, Arg.var b.stkPtr, Arg.var b.pathPtr, Arg.var b.atomPtr,
                Arg.var b.namePtr, Arg.var al, Arg.var nl, Arg.imm 1, Arg.var pl,
                Arg.var (top - 1#64), ()))
              (onOk := fun sc sp => Expr.jump Jstk (Arg.var sc, Arg.var sp, Arg.var 0#32, ()))
              hRaw' (by dsimp only [b1]; rw [lkCanonFramesWords_length, htop']) hm'
              (fun m' hm'' => by
                apply FC.Head.head_wp_jump rfl rfl
                exact ih ⟨b1, rest, al, nl, pl, top - 1#64, 1#32⟩ m'
                  (by simp only [LkCanLoopSt.meas, lkCanonStackWork, LkCanonFrame.work, ↓reduceIte,
                    show (1#32 : BitVec 32) ≠ 0#32 by decide]; omega)
                  ⟨hRaw', hNWf, hal, hnl, hpl, htop', rfl, Or.inr rfl, fun h => by cases h⟩
                  (by rw [sep_emp]; exact hm''))
              (fun bs ms hRs hsws hpcs hpps _ hprs _ hacs haps _ hars _ hncs hnps _ hnrs _ hsCap _
                  hms => by
                apply FC.Head.head_wp_jump rfl rfl
                exact hJstk bs ms ⟨hRs, by rwa [LkCanBufSt.NamesWf, hprs, hnrs, hars], hms, hsws,
                  hpcs, hpps, hprs, hacs, haps, hars, hncs, hnps, hnrs, hsCap⟩)
          | imax u v fu fv fk =>
            obtain ⟨htop', hRaw', hm', hld0, hld1, hld2, hld3⟩ := hpopStep 1#64 fu fv fk rfl
            let b1 : LkCanBufSt :=
              { b with
                stkWords := lkCanonFramesWords rest
                stkTail := bytes64 (LkCanonFrame.imax u v fu fv fk).words ++ b.stkTail }
            apply FC.Head.head_wp_op2_mul rfl rfl; apply FC.Head.head_wp_op2_add rfl rfl
            refine FC.Head.head_wp_load rfl hld0 ?_
            apply FC.Head.head_wp_op2_add rfl rfl; apply FC.Head.head_wp_op2_mul rfl rfl
            apply FC.Head.head_wp_op2_add rfl rfl; refine FC.Head.head_wp_load rfl hld1 ?_
            apply FC.Head.head_wp_op2_add rfl rfl; apply FC.Head.head_wp_op2_mul rfl rfl
            apply FC.Head.head_wp_op2_add rfl rfl; refine FC.Head.head_wp_load rfl hld2 ?_
            apply FC.Head.head_wp_op2_add rfl rfl; apply FC.Head.head_wp_op2_mul rfl rfl
            apply FC.Head.head_wp_op2_add rfl rfl; refine FC.Head.head_wp_load rfl hld3 ?_
            apply FC.Head.head_wp_cmp_eq rfl rfl
            refine jnz_f (by dsimp only [Arg.val]; decide) ?_
            refine wp_join_state (ts := [i64, i64, i32]) (α := LkCanBufSt)
              (fun bs => (bs.stkCap, bs.stkPtr, 0#32, ()))
              (fun bs ms => bs.RawInv ext ∧ LkCanBufSt.NamesWf W s bs ∧ bs.Mem W s ext F ms ∧
                bs.stkWords = lkCanonFramesWords rest ∧
                bs.pathCap = b.pathCap ∧ bs.pathPtr = b.pathPtr ∧ bs.pathRecs = b.pathRecs ∧
                bs.atomCap = b.atomCap ∧ bs.atomPtr = b.atomPtr ∧ bs.atomRecs = b.atomRecs ∧
                bs.nameCap = b.nameCap ∧ bs.namePtr = b.namePtr ∧ bs.nameRecs = b.nameRecs ∧
                (top - 1#64).toNat + 2 ≤ bs.stkCap.toNat)
              (fun _ bs ms ⟨hRs, hNs, hms, hsws, hpcs, hpps, hprs, hacs, haps, hars, hncs, hnps,
                  hnrs, hsCap⟩ => by
                simp only [Blocks.get_here]
                refine wp_join_state (ts := [i64, i32, i64, i32])
                  (α := BitVec 32 × BitVec 64 × BitVec 32 × Option LkName × Option LkLevel)
                  (fun st => (top - 1#64, st.1, st.2.1, st.2.2.1, ()))
                  (fun ⟨ec, ev, im, enm, imu⟩ m1 => m1 = ms ∧
                    lkCanLeafPre W s (.imax u v fu fv fk) fu fk ev ec im enm imu)
                  (fun _ ⟨ec, ev, im, enm, imu⟩ m1 ⟨hm1, hpre⟩ => by
                    subst hm1; simp only [Blocks.get_here]
                    rw [← hpcs, ← hacs, ← hncs, ← hpps, ← haps, ← hnps]
                    exact lkCanLeafFull_wp (b := bs) cops hRealloc hNEq hRs hNs hsws htop' hsCap
                      (by rw [hars, hal]) (by rw [hnrs, hnl]) (by rw [hprs, hpl])
                      (by have := hfrWf.2.2; omega) hrestWf (by rw [hars]; exact hbase)
                      (by rw [hprs, hars]; exact heval) hpre hms fun st' m' hms' hinv' hm' =>
                      ih st' m' hms' hinv' (by rw [sep_emp]; exact hm'))
                  fun Jdisp hJdisp => ?_
                apply FC.Head.head_wp_cmp_eq rfl rfl
                refine jnz_f (by dsimp only [Arg.val]; decide) ?_
                rw [← hpcs, ← hacs, ← hncs, ← hpps, ← haps, ← hnps]
                exact lkCanDispatchF1_wp (b := bs) ops cops hTag hGet hRs hNs hsws htop' hsCap
                  (by rw [hars, hal]) (by rw [hnrs, hnl]) (by rw [hprs, hpl]) hfrWf.1 hfrWf.2.1
                  hfrWf.2.2 hrestWf (by rw [hars]; exact hbase) (by rw [hprs, hars]; exact heval)
                  hms
                  (fun st' m' hms' hinv' hm' => ih st' m' hms' hinv' (by rw [sep_emp]; exact hm'))
                  fun ec im ev enm imu hpre => hJdisp (ec, ev, im, enm, imu) ms ⟨rfl, hpre⟩)
              fun Jstk hJstk => ?_
            exact lkCanGrowStk_wp (b := b1) hRealloc (stkTop := top - 1#64)
              (onOom := Expr.jump L (Arg.var b.stkCap, Arg.var b.pathCap, Arg.var b.atomCap,
                Arg.var b.nameCap, Arg.var b.stkPtr, Arg.var b.pathPtr, Arg.var b.atomPtr,
                Arg.var b.namePtr, Arg.var al, Arg.var nl, Arg.imm 1, Arg.var pl,
                Arg.var (top - 1#64), ()))
              (onOk := fun sc sp => Expr.jump Jstk (Arg.var sc, Arg.var sp, Arg.var 0#32, ()))
              hRaw' (by dsimp only [b1]; rw [lkCanonFramesWords_length, htop']) hm'
              (fun m' hm'' => by
                apply FC.Head.head_wp_jump rfl rfl
                exact ih ⟨b1, rest, al, nl, pl, top - 1#64, 1#32⟩ m'
                  (by simp only [LkCanLoopSt.meas, lkCanonStackWork, LkCanonFrame.work, ↓reduceIte,
                    show (1#32 : BitVec 32) ≠ 0#32 by decide]; omega)
                  ⟨hRaw', hNWf, hal, hnl, hpl, htop', rfl, Or.inr rfl, fun h => by cases h⟩
                  (by rw [sep_emp]; exact hm''))
              (fun bs ms hRs hsws hpcs hpps _ hprs _ hacs haps _ hars _ hncs hnps _ hnrs _ hsCap _
                  hms => by
                apply FC.Head.head_wp_jump rfl rfl
                exact hJstk bs ms ⟨hRs, by rwa [LkCanBufSt.NamesWf, hprs, hnrs, hars], hms, hsws,
                  hpcs, hpps, hprs, hacs, haps, hars, hncs, hnps, hnrs, hsCap⟩)
      · refine jnz_f (by dsimp only [Arg.val]; decide) ?_
        apply FC.Head.head_wp_jump rfl rfl
        exact hB ⟨b, frs, al, nl, pl, top, 1#32⟩ ml
          ⟨⟨hRaw, hNWf, hal, hnl, hpl, htop, hws, Or.inr rfl, hSem⟩, Or.inl (by dsimp; decide)⟩
          (by rw [sep_emp]; exact hml))
    (fun _B _L _hB hL => by
      apply FC.Head.head_wp_jump rfl rfl
      rw [hinit]; exact hL st0 m hinv0 (by rw [sep_emp]; exact hm0))

end InnerLoop

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalLoop
