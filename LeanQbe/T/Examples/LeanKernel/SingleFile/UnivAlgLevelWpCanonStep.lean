/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpCanonDom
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
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 `Level.Canonical` Buffer Ops & Leaf Pipeline on `LkTwoZoneExtInv`
  (`UnivAlgLevelWpCanonStep`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) real compiled C0 WP proofs for
`Level.Canonical`'s buffer push/pop/reset helpers and full leaf emission pipeline on
`LkTwoZoneExtInv` (ZERO `LkBaseWorld`!):

1. **Buffer Ops:**
  `lkCanBuf_{pushStk1,pushStk2,pushAtom,pushName,pushPath,popStk,popPath,resetPass}_tz_wp`
   and `lkCanGrowNamesInner_tz_wp`.
2. **Two-Zone Loop Invariant:** `lkCanFrameWfTz`, `lkCanLoopInvTz`.
3. **Leaf Pipeline:** `lkCanEmitC_tz_wp`, `lkCanEmitV_tz_wp`, `lkCanLeafFull_tz_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpCanonStep

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalDom
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpGeqCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpCanonDom
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLevelWpCanonStep leaked arch imports: {arch.toList}"

local fc_simp_set! wpCS := [
  op1_eq_mk, op2_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq,
  wp_let_and_eq, wp_let_or_eq, wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_select_eq,
  wp_let_zext_eq, wp_let_trunc_eq, wp_let_ofBool_eq, wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge, vals_nil, vals_cons,
  Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there, evalBits_eq_beq, evalBits_ne_bne,
  evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq, evalBits_uge_eq, lift1, lift2, liftCmp,
  shl_three, cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true,
  beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true, BitVec.reduceToNat, Nat.reduceMod,
  Nat.reduceLeDiff]

public section

/-! ## 1. Two-Zone Frame & Loop Invariants + Buffer Push / Pop / Reset WPs -/

@[expose] def lkCanFrameWfTz (f : LkCanonFrame) (H : LkHeapMap) : Prop :=
  match f with
  | .pop => True
  | .lvl l lp k => LiveLevelIn H lp l ∧ k.toNat + l.structDepth < 2 ^ 63
  | .imax u v up vp k =>
      LiveLevelIn H up u ∧ LiveLevelIn H vp v ∧
      k.toNat + Nat.max u.structDepth v.structDepth < 2 ^ 63

@[expose] def lkCanLoopInvTz (st : LkCanLoopSt) (H : LkHeapMap) (ext : AllocMap)
    (baseAtoms : List LkCanAtomRec) (rootL : LkLevel) : Prop :=
  st.b.RawInv ext ∧ lkCanNamesWfTz st.b H ∧
  st.al.toNat = st.b.atomRecs.length ∧ st.nl.toNat = st.b.nameRecs.length ∧
  st.pl.toNat = st.b.pathRecs.length ∧ st.top.toNat = st.frames.length ∧
  st.b.stkWords = lkCanonFramesWords st.frames ∧
  (st.oom = 0#32 ∨ st.oom = 1#32) ∧
  (st.oom = 0#32 →
    (∀ fr ∈ st.frames, lkCanFrameWfTz fr H) ∧
    st.b.atomRecs.take baseAtoms.length = baseAtoms ∧
    lkCanonEvalFrames st.frames (st.b.pathRecs.map Prod.fst)
        (st.b.atomRecs.map LkCanAtomRec.atom) =
      baseAtoms.map LkCanAtomRec.atom ++ lkCanonExpand rootL [] 0 [])

section BufOpsTz
variable {Γ : Env} {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
  {F : Mem 64 → Prop} {b : LkCanBufSt} {m : Mem 64} {Q : Post [i32]} {X : XPost}

private theorem bv64_shl2_add_cs {x : BitVec 64} {j : Nat} (hx : x.toNat ≤ 0x01000002)
    (hj : j ≤ 7) : ((x <<< (2 : Nat)) + BitVec.ofNat 64 j).toNat = 4 * x.toNat + j := by
  have hsh : (x <<< (2 : Nat)).toNat = 4 * x.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_add, hsh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem lkCanBuf_push1_arg_cs {base idx : BitVec 64} {w : Arg Val i64}
    {ws : List (BitVec 64)} {tail : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i32]}
    (hlen : ws.length = idx.toNat) (h8 : 8 ≤ tail.length)
    (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes base (bytes64 ws ++ tail) ⋆ R) m)
    (hk : ∀ m', (bytes base (bytes64 (ws ++ [w.val]) ++ tail.drop 8) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (nStIdx8 (Arg.var base) (Arg.var idx) w k) m := by
  apply FC.Head.head_wp_op2_mul rfl rfl
  apply FC.Head.head_wp_op2_add rfl rfl
  obtain ⟨hok, hst⟩ := lkU64Push1 (stk := base) (top := idx) (w := w.val) hlen h8 hfit hm
    (Q := fun m' => (bytes base (bytes64 (ws ++ [w.val]) ++ tail.drop 8) ⋆ R) m') (fun _ h => h)
  exact ⟨by simpa [Arg.val] using hok, hk _ (by simpa [Arg.val] using hst)⟩

private theorem lkCanBuf_push1_imm_step_cs {base : BitVec 64} (idx : BitVec 64) {w : Arg Val i64}
    {ws : List (BitVec 64)} {tail : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i32]}
    (hlen : ws.length = idx.toNat) (h8 : 8 ≤ tail.length)
    (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes base (bytes64 ws ++ tail) ⋆ R) m)
    (hk : ∀ m', (bytes base (bytes64 (ws ++ [w.val]) ++ tail.drop 8) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (nStIdx8 (Arg.var base) (Arg.imm idx) w k) m := by
  apply FC.Head.head_wp_op2_mul rfl rfl
  apply FC.Head.head_wp_op2_add rfl rfl
  obtain ⟨hok, hst⟩ := lkU64Push1 (stk := base) (top := idx) (w := w.val) hlen h8 hfit hm
    (Q := fun m' => (bytes base (bytes64 (ws ++ [w.val]) ++ tail.drop 8) ⋆ R) m') (fun _ h => h)
  exact ⟨by simpa [Arg.val] using hok, hk _ (by simpa [Arg.val] using hst)⟩

private theorem lkCanBuf_push4_raw_cs {base idx : BitVec 64} {w0 w1 w2 w3 : Arg Val i64}
    {ws : List (BitVec 64)} {tail : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont [i32]}
    (hlen : ws.length = 4 * idx.toNat) (hx : idx.toNat ≤ 0x01000000)
    (h32 : 32 ≤ tail.length) (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes base (bytes64 ws ++ tail) ⋆ R) m)
    (hk : ∀ m', (bytes base (bytes64 (ws ++ [w0.val, w1.val, w2.val, w3.val]) ++
      tail.drop 32) ⋆ R) m' → wp Γ Q X (k (idx <<< (2 : Nat))) m') :
    wp Γ Q X
      (nBin64 (OpCode.shl i64) (Arg.var idx) (Arg.imm 2) fun pb =>
       nStIdx8 (Arg.var base) (Arg.var pb) w0
        (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 1) fun pb1 =>
         nStIdx8 (Arg.var base) (Arg.var pb1) w1
          (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 2) fun pb2 =>
           nStIdx8 (Arg.var base) (Arg.var pb2) w2
            (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 3) fun pb3 =>
             nStIdx8 (Arg.var base) (Arg.var pb3) w3 (k pb))))) m := by
  have hsh : (idx <<< (2 : Nat)).toNat = 4 * idx.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have h1 := bv64_shl2_add_cs (x := idx) (j := 1) (by omega) (by decide)
  have h2 := bv64_shl2_add_cs (x := idx) (j := 2) (by omega) (by decide)
  have h3 := bv64_shl2_add_cs (x := idx) (j := 3) (by omega) (by decide)
  apply FC.Head.head_wp_op2_shl_imm (c := 2) rfl rfl
  refine lkCanBuf_push1_arg_cs (by dsimp only [Arg.val, Prod.fst]; omega)
    (by omega) hfit hm fun m1 hm1 => ?_
  apply FC.Head.head_wp_op2_add rfl rfl
  refine lkCanBuf_push1_arg_cs (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
    (by simp [List.length_drop]; omega)
    (by simp [List.length_append, List.length_drop]; omega) hm1 fun m2 hm2 => ?_
  apply FC.Head.head_wp_op2_add rfl rfl
  refine lkCanBuf_push1_arg_cs (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
    (by simp [List.length_drop]; omega)
    (by simp [List.length_append, List.length_drop]; omega) hm2 fun m3 hm3 => ?_
  apply FC.Head.head_wp_op2_add rfl rfl
  refine lkCanBuf_push1_arg_cs (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
    (by simp [List.length_drop]; omega)
    (by simp [List.length_append, List.length_drop]; omega) hm3 fun m4 hm4 => ?_
  exact hk m4 (by simpa [List.append_assoc, List.drop_drop] using hm4)

theorem lkCanBuf_pushStk1_tz_wp {top : BitVec 64} {w0 w1 w2 w3 : Arg Val i64} {fr : LkCanonFrame}
    {rest : List LkCanonFrame} {k : Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hws : b.stkWords = lkCanonFramesWords rest)
    (htop : top.toNat = rest.length) (hcap : top.toNat + 1 ≤ b.stkCap.toNat)
    (hfw : fr.words = [w0.val, w1.val, w2.val, w3.val]) (hm : lkCanMemTz b rt H ext F m)
    (hk : ∀ m',
      let b' : LkCanBufSt :=
        { b with stkWords := lkCanonFramesWords (fr :: rest), stkTail := b.stkTail.drop 32 }
      b'.RawInv ext → lkCanMemTz b' rt H ext F m' → wp Γ Q X k m') :
    wp Γ Q X
      (nBin64 (OpCode.shl i64) (Arg.var top) (Arg.imm 2) fun pb =>
       nStIdx8 (Arg.var b.stkPtr) (Arg.var pb) w0
        (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 1) fun pb1 =>
         nStIdx8 (Arg.var b.stkPtr) (Arg.var pb1) w1
          (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 2) fun pb2 =>
           nStIdx8 (Arg.var b.stkPtr) (Arg.var pb2) w2
            (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 3) fun pb3 =>
             nStIdx8 (Arg.var b.stkPtr) (Arg.var pb3) w3 k)))) m := by
  rcases hRaw with ⟨hf4, hmod, hleS, hcpS, hclS, hrgS, hrlS, htotS, hrest⟩
  have hwlen : b.stkWords.length = 4 * top.toNat := by rw [hws, lkCanonFramesWords_length, htop]
  have hmS : (bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
       bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
       bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
       bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
    unfold lkCanMemTz at hm; fperm hm
  refine lkCanBuf_push4_raw_cs (k := fun _ => k) hwlen (by omega) (by omega) (by omega) hmS
    fun m' hm' => ?_
  have hcons : b.stkWords ++ [w0.val, w1.val, w2.val, w3.val] =
      lkCanonFramesWords (fr :: rest) := by rw [hws, ← hfw, lkCanonFramesWords_cons]
  rw [hcons] at hm'
  let b' : LkCanBufSt :=
    { b with stkWords := lkCanonFramesWords (fr :: rest), stkTail := b.stkTail.drop 32 }
  have hlen' : (lkCanonFramesWords (fr :: rest)).length = 4 * (rest.length + 1) := by
    rw [lkCanonFramesWords_length, List.length_cons]
  refine hk m' ⟨hf4, by dsimp [b']; rw [hlen']; omega, by dsimp [b']; rw [hlen']; omega,
    hcpS, hclS, hrgS, hrlS, by dsimp [b']; rw [hlen', List.length_drop]; omega, hrest⟩ ?_
  unfold lkCanMemTz LkCanBufSt.ext4; dsimp only [b']
  unfold LkCanBufSt.ext4 at hm'; fperm hm'

theorem lkCanBuf_pushStk2_tz_wp {top : BitVec 64} {a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i64}
    {f1 f2 : LkCanonFrame} {rest : List LkCanonFrame} {k : Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hws : b.stkWords = lkCanonFramesWords rest)
    (htop : top.toNat = rest.length) (hcap : top.toNat + 2 ≤ b.stkCap.toNat)
    (hf1 : f1.words = [a0.val, a1.val, a2.val, a3.val])
    (hf2 : f2.words = [b0.val, b1.val, b2.val, b3.val])
    (hm : lkCanMemTz b rt H ext F m)
    (hk : ∀ m',
      let b' : LkCanBufSt :=
        { b with stkWords := lkCanonFramesWords (f2 :: f1 :: rest), stkTail := b.stkTail.drop 64 }
      b'.RawInv ext → lkCanMemTz b' rt H ext F m' → wp Γ Q X k m') :
    wp Γ Q X
      (nBin64 (OpCode.shl i64) (Arg.var top) (Arg.imm 2) fun pb =>
       nStIdx8 (Arg.var b.stkPtr) (Arg.var pb) a0
        (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 1) fun pb1 =>
         nStIdx8 (Arg.var b.stkPtr) (Arg.var pb1) a1
          (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 2) fun pb2 =>
           nStIdx8 (Arg.var b.stkPtr) (Arg.var pb2) a2
            (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 3) fun pb3 =>
             nStIdx8 (Arg.var b.stkPtr) (Arg.var pb3) a3
              (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 4) fun pb4 =>
               nStIdx8 (Arg.var b.stkPtr) (Arg.var pb4) b0
                (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 5) fun pb5 =>
                 nStIdx8 (Arg.var b.stkPtr) (Arg.var pb5) b1
                  (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 6) fun pb6 =>
                   nStIdx8 (Arg.var b.stkPtr) (Arg.var pb6) b2
                    (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 7) fun pb7 =>
                     nStIdx8 (Arg.var b.stkPtr) (Arg.var pb7) b3 k)))))))) m := by
  rcases hRaw with ⟨hf4, hmod, hleS, hcpS, hclS, hrgS, hrlS, htotS, hrest⟩
  have hwlen : b.stkWords.length = 4 * top.toNat := by rw [hws, lkCanonFramesWords_length, htop]
  have hmS : (bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
       bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
       bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
       bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
    unfold lkCanMemTz at hm; fperm hm
  have h4 := bv64_shl2_add_cs (x := top) (j := 4) (by omega) (by decide)
  have h5 := bv64_shl2_add_cs (x := top) (j := 5) (by omega) (by decide)
  have h6 := bv64_shl2_add_cs (x := top) (j := 6) (by omega) (by decide)
  have h7 := bv64_shl2_add_cs (x := top) (j := 7) (by omega) (by decide)
  refine lkCanBuf_push4_raw_cs
    (k := fun pb =>
      nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 4) fun pb4 =>
      nStIdx8 (Arg.var b.stkPtr) (Arg.var pb4) b0
        (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 5) fun pb5 =>
         nStIdx8 (Arg.var b.stkPtr) (Arg.var pb5) b1
          (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 6) fun pb6 =>
           nStIdx8 (Arg.var b.stkPtr) (Arg.var pb6) b2
            (nBin64 (OpCode.add i64) (Arg.var pb) (Arg.imm 7) fun pb7 =>
             nStIdx8 (Arg.var b.stkPtr) (Arg.var pb7) b3 k))))
    hwlen (by omega) (by omega) (by omega) hmS fun m4 hm4 => ?_
  apply FC.Head.head_wp_op2_add rfl rfl
  refine lkCanBuf_push1_arg_cs (by simp [List.length_append]; omega)
    (by simp [List.length_drop]; omega)
    (by simp [List.length_append, List.length_drop]; omega) hm4 fun m5 hm5 => ?_
  apply FC.Head.head_wp_op2_add rfl rfl
  refine lkCanBuf_push1_arg_cs (by simp [List.length_append]; omega)
    (by simp [List.length_drop]; omega)
    (by simp [List.length_append, List.length_drop]; omega) hm5 fun m6 hm6 => ?_
  apply FC.Head.head_wp_op2_add rfl rfl
  refine lkCanBuf_push1_arg_cs (by simp [List.length_append]; omega)
    (by simp [List.length_drop]; omega)
    (by simp [List.length_append, List.length_drop]; omega) hm6 fun m7 hm7 => ?_
  apply FC.Head.head_wp_op2_add rfl rfl
  refine lkCanBuf_push1_arg_cs (by simp [List.length_append]; omega)
    (by simp [List.length_drop]; omega)
    (by simp [List.length_append, List.length_drop]; omega) hm7 fun m8 hm8 => ?_
  have hcons : ((((b.stkWords ++ [a0.val, a1.val, a2.val, a3.val]) ++ [b0.val]) ++ [b1.val]) ++
      [b2.val]) ++ [b3.val] = lkCanonFramesWords (f2 :: f1 :: rest) := by
    rw [lkCanonFramesWords_cons, lkCanonFramesWords_cons, hws, hf1, hf2]
    simp [List.append_assoc]
  rw [hcons] at hm8; simp only [List.drop_drop] at hm8
  let b' : LkCanBufSt :=
    { b with stkWords := lkCanonFramesWords (f2 :: f1 :: rest), stkTail := b.stkTail.drop 64 }
  have hlen' : (lkCanonFramesWords (f2 :: f1 :: rest)).length = 4 * (rest.length + 2) := by
    rw [lkCanonFramesWords_length, List.length_cons, List.length_cons]
  refine hk m8 ⟨hf4, by dsimp [b']; rw [hlen']; omega, by dsimp [b']; rw [hlen']; omega,
    hcpS, hclS, hrgS, hrlS, by dsimp [b']; rw [hlen', List.length_drop]; omega, hrest⟩ ?_
  unfold lkCanMemTz LkCanBufSt.ext4; dsimp only [b']
  unfold LkCanBufSt.ext4 at hm8; fperm hm8

theorem lkCanBuf_pushAtom_tz_wp {al : BitVec 64} {varArg : Arg Val i64} {rec : LkCanAtomRec}
    {k : Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H)
    (hal : al.toNat = b.atomRecs.length) (hcap : al.toNat + 1 ≤ b.atomCap.toNat)
    (hvar : varArg.val = rec.varPtr)
    (hrecWf : lkCanAtomWfTz rec H b.nameRecs) (hm : lkCanMemTz b rt H ext F m)
    (hk : ∀ m',
      let b' : LkCanBufSt :=
        { b with atomRecs := b.atomRecs ++ [rec], atomTail := b.atomTail.drop 32 }
      b'.RawInv ext → lkCanNamesWfTz b' H → lkCanMemTz b' rt H ext F m' → wp Γ Q X k m') :
    wp Γ Q X
      (nBin64 (OpCode.shl i64) (Arg.var al) (Arg.imm 2) fun ab =>
       nStIdx8 (Arg.var b.atomPtr) (Arg.var ab) varArg
        (nBin64 (OpCode.add i64) (Arg.var ab) (Arg.imm 1) fun ab1 =>
         nStIdx8 (Arg.var b.atomPtr) (Arg.var ab1) (Arg.var (BitVec.ofNat 64 rec.atom.k))
          (nBin64 (OpCode.add i64) (Arg.var ab) (Arg.imm 2) fun ab2 =>
           nStIdx8 (Arg.var b.atomPtr) (Arg.var ab2) (Arg.var rec.noff)
            (nBin64 (OpCode.add i64) (Arg.var ab) (Arg.imm 3) fun ab3 =>
             nStIdx8 (Arg.var b.atomPtr) (Arg.var ab3) (Arg.var rec.nlen) k)))) m := by
  rcases hRaw with ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
    hleA, hcpA, hclA, hrgA, hrlA, htotA, hN⟩
  have hwlen : (lkCanAtomWords b.atomRecs).length = 4 * al.toNat := by
    rw [lkCanAtomWords_length, hal]
  have hmA : (bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
       bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
       bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
       bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
    unfold lkCanMemTz at hm; fperm hm
  refine lkCanBuf_push4_raw_cs (k := fun _ => k) hwlen (by omega) (by omega) (by omega) hmA
    fun m' hm' => ?_
  simp only [Arg.val_var] at hm'
  have happ : lkCanAtomWords b.atomRecs ++ [varArg.val, BitVec.ofNat 64 rec.atom.k, rec.noff,
      rec.nlen] = lkCanAtomWords (b.atomRecs ++ [rec]) := by
    rw [hvar, lkCanAtomWords_append]; rfl
  rw [happ] at hm'
  let b' : LkCanBufSt :=
    { b with atomRecs := b.atomRecs ++ [rec], atomTail := b.atomTail.drop 32 }
  have hRaw' : b'.RawInv ext :=
    ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
     by simp [b', List.length_append]; omega, hcpA, hclA, hrgA, hrlA,
     by simp [b', List.length_append, List.length_drop]; omega, hN⟩
  have hNWf' : lkCanNamesWfTz b' H :=
    ⟨hNWf.1, hNWf.2.1, fun ar har => by
      rcases List.mem_append.mp har with h1 | h2
      · exact hNWf.2.2 ar h1
      · simp at h2; subst h2; exact hrecWf⟩
  refine hk m' hRaw' hNWf' ?_
  unfold lkCanMemTz LkCanBufSt.ext4; dsimp only [b']
  unfold LkCanBufSt.ext4 at hm'; fperm hm'

theorem lkCanBuf_pushName_tz_wp {nl nmPtr : BitVec 64} {nm : LkName} {k : Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H)
    (hnl : nl.toNat = b.nameRecs.length) (hcap : nl.toNat + 1 ≤ b.nameCap.toNat)
    (hnmR : LiveNameIn H nmPtr nm) (hm : lkCanMemTz b rt H ext F m)
    (hk : ∀ m',
      let b' : LkCanBufSt :=
        { b with nameRecs := b.nameRecs ++ [(nm, nmPtr)], nameTail := b.nameTail.drop 8 }
      b'.RawInv ext → lkCanNamesWfTz b' H → lkCanMemTz b' rt H ext F m' → wp Γ Q X k m') :
    wp Γ Q X (nStIdx8 (Arg.var b.namePtr) (Arg.var nl) (Arg.var nmPtr) k) m := by
  rcases hRaw with ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
    hA1, hA2, hA3, hA4, hA5, hA6, hleN, hcpN, hclN, hrgN, hrlN, htotN⟩
  have hmN : (bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
       bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
       bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
       bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆ F)) m := by
    unfold lkCanMemTz at hm; fperm hm
  fsimp [wpCS]
  refine lkU64Push1 (by rw [List.length_map, hnl]) (by omega) (by rw [List.length_map]; omega)
    hmN fun m' hm' => ?_
  let b' : LkCanBufSt :=
    { b with nameRecs := b.nameRecs ++ [(nm, nmPtr)], nameTail := b.nameTail.drop 8 }
  have hRaw' : b'.RawInv ext :=
    ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
     hA1, hA2, hA3, hA4, hA5, hA6, by simp [b', List.length_append]; omega,
     hcpN, hclN, hrgN, hrlN, by simp [b', List.length_append, List.length_drop]; omega⟩
  have hNWf' : lkCanNamesWfTz b' H :=
    ⟨hNWf.1, fun nr hnr => by
      rcases List.mem_append.mp hnr with h1 | h2
      · exact hNWf.2.1 nr h1
      · simp at h2; subst h2; exact hnmR,
     fun ar har => lkCanAtomWfTz_append_names (hNWf.2.2 ar har)⟩
  refine hk m' hRaw' hNWf' ?_
  unfold lkCanMemTz LkCanBufSt.ext4; dsimp only [b']
  unfold LkCanBufSt.ext4 at hm'
  rw [List.map_append]; simpa [List.map_cons, List.map_nil] using (by fperm hm' :
    (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap4Can ext b.stkPtr b.stkRaw b.pathPtr b.pathRaw
      b.atomPtr b.atomRaw b.namePtr b.nameRaw) ⋆
     bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
     bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
     bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
     bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd ++ [nmPtr]) ++ b.nameTail.drop 8) ⋆ F) m')

theorem lkCanBuf_pushPath_tz_wp {pl nmPtr : BitVec 64} {nm : LkName} {k : Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H)
    (hpl : pl.toNat = b.pathRecs.length) (hcap : pl.toNat + 1 ≤ b.pathCap.toNat)
    (hnmR : LiveNameIn H nmPtr nm) (hm : lkCanMemTz b rt H ext F m)
    (hk : ∀ m',
      let b' : LkCanBufSt :=
        { b with pathRecs := b.pathRecs ++ [(nm, nmPtr)], pathTail := b.pathTail.drop 8 }
      b'.RawInv ext → lkCanNamesWfTz b' H → lkCanMemTz b' rt H ext F m' → wp Γ Q X k m') :
    wp Γ Q X (nStIdx8 (Arg.var b.pathPtr) (Arg.var pl) (Arg.var nmPtr) k) m := by
  rcases hRaw with ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hleP, hcpP, hclP, hrgP, hrlP, htotP,
    hAN⟩
  have hmP : (bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
       bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
       bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
       bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
    unfold lkCanMemTz at hm; fperm hm
  fsimp [wpCS]
  refine lkU64Push1 (by rw [List.length_map, hpl]) (by omega) (by rw [List.length_map]; omega)
    hmP fun m' hm' => ?_
  let b' : LkCanBufSt :=
    { b with pathRecs := b.pathRecs ++ [(nm, nmPtr)], pathTail := b.pathTail.drop 8 }
  have hRaw' : b'.RawInv ext :=
    ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, by simp [b', List.length_append]; omega,
     hcpP, hclP, hrgP, hrlP, by simp [b', List.length_append, List.length_drop]; omega, hAN⟩
  have hNWf' : lkCanNamesWfTz b' H :=
    ⟨fun nr hnr => by
      rcases List.mem_append.mp hnr with h1 | h2
      · exact hNWf.1 nr h1
      · simp at h2; subst h2; exact hnmR,
     hNWf.2.1, hNWf.2.2⟩
  refine hk m' hRaw' hNWf' ?_
  unfold lkCanMemTz LkCanBufSt.ext4; dsimp only [b']
  unfold LkCanBufSt.ext4 at hm'
  rw [List.map_append]; simpa [List.map_cons, List.map_nil] using (by fperm hm' :
    (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap4Can ext b.stkPtr b.stkRaw b.pathPtr b.pathRaw
      b.atomPtr b.atomRaw b.namePtr b.nameRaw) ⋆
     bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
     bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd ++ [nmPtr]) ++ b.pathTail.drop 8) ⋆
     bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
     bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F) m')

theorem lkCanBuf_popStk_tz {top : BitVec 64} {fr : LkCanonFrame} {rest : List LkCanonFrame}
    {w0 w1 w2 w3 : BitVec 64}
    (hRaw : b.RawInv ext) (hws : b.stkWords = lkCanonFramesWords (fr :: rest))
    (htop : top.toNat = (fr :: rest).length) (hfw : fr.words = [w0, w1, w2, w3])
    (hm : lkCanMemTz b rt H ext F m) :
    let top' := top - 1#64
    let sb := top' <<< (2 : Nat)
    let b' : LkCanBufSt :=
      { b with stkWords := lkCanonFramesWords rest, stkTail := bytes64 fr.words ++ b.stkTail }
    top'.toNat = rest.length ∧ b'.RawInv ext ∧ lkCanMemTz b' rt H ext F m ∧
    loadVal m i64 (b.stkPtr + sb * 8#64) = some w0 ∧
    loadVal m i64 (b.stkPtr + (sb + 1#64) * 8#64) = some w1 ∧
    loadVal m i64 (b.stkPtr + (sb + 2#64) * 8#64) = some w2 ∧
    loadVal m i64 (b.stkPtr + (sb + 3#64) * 8#64) = some w3 := by
  rcases hRaw with ⟨hf4, hmod, hleS, hcpS, hclS, hrgS, hrlS, htotS, hrest⟩
  have htopPos : 0 < top.toNat := by simp [htop]
  have htop' : (top - 1#64).toNat = rest.length := by
    change (top - (1 : BitVec 64)).toNat = rest.length; rw [bv64_sub1 htopPos]; simp [htop]
  have hwsLen : b.stkWords.length = 4 * (rest.length + 1) := by
    rw [hws, lkCanonFramesWords_length, List.length_cons]
  have hrLen : (lkCanonFramesWords rest).length = 4 * rest.length :=
    lkCanonFramesWords_length rest
  have hfwLen : fr.words.length = 4 := by rw [hfw]; rfl
  have hmS : (bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
       bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
       bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
       bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
    unfold lkCanMemTz at hm; fperm hm
  have hld : ∀ (off : BitVec 64) (j : Nat) (hj : j < 4)
      (heq : off.toNat = 4 * rest.length + j),
      loadVal m i64 (b.stkPtr + off * 8#64) = some (fr.words[j]' (by omega)) := by
    intro off j hj heq
    have hlt : off.toNat < b.stkWords.length := by omega
    obtain ⟨v, hv, hveq⟩ := lkU64LoadAt (base := b.stkPtr) (idx := off) hlt (by omega) hmS
      (P := fun v => v = b.stkWords[off.toNat]'hlt) rfl
    rw [hv, hveq]; congr 1
    have hcat : b.stkWords = lkCanonFramesWords rest ++ fr.words := by
      rw [hws, lkCanonFramesWords_cons]
    have hidx : b.stkWords[off.toNat]'hlt =
        (lkCanonFramesWords rest ++ fr.words)[4 * rest.length + j]'(by rw [← hcat]; omega) := by
      simp [hcat, heq]
    rw [hidx, List.getElem_append_right (by omega)]; congr 1; omega
  have hsh : ((top - 1#64) <<< (2 : Nat)).toNat = 4 * rest.length := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, htop', Nat.mod_eq_of_lt (by omega)]; omega
  have h1 := bv64_shl2_add_cs (x := top - 1#64) (j := 1) (by omega) (by decide)
  have h2 := bv64_shl2_add_cs (x := top - 1#64) (j := 2) (by omega) (by decide)
  have h3 := bv64_shl2_add_cs (x := top - 1#64) (j := 3) (by omega) (by decide)
  rw [htop'] at h1 h2 h3
  let b' : LkCanBufSt :=
    { b with stkWords := lkCanonFramesWords rest, stkTail := bytes64 fr.words ++ b.stkTail }
  have hMem' : lkCanMemTz b' rt H ext F m := by
    unfold lkCanMemTz LkCanBufSt.ext4 at hm ⊢; dsimp only [b']
    rw [hws, lkCanonFramesWords_cons, bytes64, List.flatMap_append, List.append_assoc] at hm
    exact hm
  have hRaw' : b'.RawInv ext :=
    ⟨hf4, by dsimp [b']; omega, by dsimp [b']; omega, hcpS, hclS, hrgS, hrlS,
     by dsimp [b']; rw [List.length_append, bytes64_length, hfwLen]; omega, hrest⟩
  refine ⟨htop', hRaw', hMem', ?_, ?_, ?_, ?_⟩
  · simpa [hfw] using hld _ 0 (by decide) hsh
  · simpa [hfw] using hld _ 1 (by decide) h1
  · simpa [hfw] using hld _ 2 (by decide) h2
  · simpa [hfw] using hld _ 3 (by decide) h3

theorem lkCanBuf_popPath_tz (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H)
    (hm : lkCanMemTz b rt H ext F m) :
    let b' : LkCanBufSt :=
      { b with
        pathRecs := b.pathRecs.dropLast,
        pathTail := bytes64 ((b.pathRecs.drop (b.pathRecs.length - 1)).map Prod.snd) ++ b.pathTail }
    b'.RawInv ext ∧ lkCanNamesWfTz b' H ∧ lkCanMemTz b' rt H ext F m ∧
    b'.pathRecs.map Prod.fst = (b.pathRecs.map Prod.fst).dropLast := by
  rcases hRaw with ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hleP, hcpP, hclP, hrgP, hrlP, htotP,
    hAN⟩
  have hsplit : b.pathRecs.dropLast ++ b.pathRecs.drop (b.pathRecs.length - 1) = b.pathRecs := by
    rw [List.dropLast_eq_take, List.take_append_drop]
  have hlenSum : b.pathRecs.dropLast.length +
      (b.pathRecs.drop (b.pathRecs.length - 1)).length = b.pathRecs.length := by
    have := congrArg List.length hsplit; rwa [List.length_append] at this
  let b' : LkCanBufSt :=
    { b with
      pathRecs := b.pathRecs.dropLast,
      pathTail := bytes64 ((b.pathRecs.drop (b.pathRecs.length - 1)).map Prod.snd) ++ b.pathTail }
  have hRaw' : b'.RawInv ext :=
    ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, by dsimp [b']; omega, hcpP, hclP, hrgP, hrlP,
     by dsimp [b']; rw [List.length_append, bytes64_length, List.length_map]; omega, hAN⟩
  have hNWf' : lkCanNamesWfTz b' H :=
    ⟨fun nr hnr => hNWf.1 nr (by rw [← hsplit]; exact List.mem_append_left _ hnr),
     hNWf.2.1, hNWf.2.2⟩
  have hMem' : lkCanMemTz b' rt H ext F m := by
    unfold lkCanMemTz LkCanBufSt.ext4 at hm ⊢; dsimp only [b']
    have hba : bytes64 (List.map Prod.snd b.pathRecs.dropLast) ++
        bytes64 (List.map Prod.snd (b.pathRecs.drop (b.pathRecs.length - 1))) =
        bytes64 (List.map Prod.snd b.pathRecs) := by
      unfold bytes64; rw [← List.flatMap_append, ← List.map_append, hsplit]
    rw [← List.append_assoc, hba]; exact hm
  refine ⟨hRaw', hNWf', hMem', ?_⟩
  rw [List.dropLast_eq_take, List.dropLast_eq_take, List.map_take, List.length_map]

theorem lkCanBuf_resetPass_tz_wp {root : BitVec 64} {rootL : LkLevel} {k : Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H) (hstkNil : b.stkWords = [])
    (hm : lkCanMemTz b rt H ext F m)
    (hk : ∀ m',
      let b' : LkCanBufSt :=
        { b with
          stkWords := lkCanonFramesWords [.lvl rootL root 0#64],
          stkTail := b.stkTail.drop 32, pathRecs := [],
          pathTail := bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail }
      b'.RawInv ext → lkCanNamesWfTz b' H → lkCanMemTz b' rt H ext F m' → wp Γ Q X k m') :
    wp Γ Q X
      (nStIdx8 (Arg.var b.stkPtr) (Arg.imm 0) (Arg.imm 0)
        (nStIdx8 (Arg.var b.stkPtr) (Arg.imm 1) (Arg.var root)
          (nStIdx8 (Arg.var b.stkPtr) (Arg.imm 2) (Arg.imm 0)
            (nStIdx8 (Arg.var b.stkPtr) (Arg.imm 3) (Arg.imm 0) k)))) m := by
  rcases hRaw with ⟨hf4, hmod, hleS, hcpS, hclS, hrgS, hrlS, htotS, hleP, hcpP, hclP, hrgP, hrlP,
    htotP, hAN⟩
  have hmS : (bytes b.stkPtr (bytes64 [] ++ b.stkTail) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
       bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
       bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
       bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
    unfold lkCanMemTz at hm; rw [hstkNil] at hm; fperm hm
  have hstLen : b.stkTail.length = b.stkRaw := by rw [hstkNil] at htotS; simpa using htotS
  refine lkCanBuf_push1_imm_step_cs 0#64 (w := Arg.imm 0) rfl (by omega) (by simp; omega) hmS
    fun m1 hm1 => ?_
  refine lkCanBuf_push1_imm_step_cs 1#64 (w := Arg.var root) rfl (by simp [List.length_drop]; omega)
    (by simp [List.length_drop]; omega) hm1 fun m2 hm2 => ?_
  refine lkCanBuf_push1_imm_step_cs 2#64 (w := Arg.imm 0) rfl (by simp [List.length_drop]; omega)
    (by simp [List.length_drop]; omega) hm2 fun m3 hm3 => ?_
  refine lkCanBuf_push1_imm_step_cs 3#64 (w := Arg.imm 0) rfl (by simp [List.length_drop]; omega)
    (by simp [List.length_drop]; omega) hm3 fun m4 hm4 => ?_
  let b' : LkCanBufSt :=
    { b with
      stkWords := lkCanonFramesWords [.lvl rootL root 0#64], stkTail := b.stkTail.drop 32,
      pathRecs := [], pathTail := bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail }
  have hlen1 : (lkCanonFramesWords [.lvl rootL root 0#64]).length = 4 := by
    rw [lkCanonFramesWords_length]; rfl
  have hRaw' : b'.RawInv ext :=
    ⟨hf4, by dsimp [b']; rw [hlen1], by dsimp [b']; rw [hlen1]; omega,
     hcpS, hclS, hrgS, hrlS, by dsimp [b']; rw [hlen1, List.length_drop]; omega,
     by simp [b'], hcpP, hclP, hrgP, hrlP,
     by dsimp [b']; rw [List.length_append, bytes64_length, List.length_map]; omega, hAN⟩
  have hNWf' : lkCanNamesWfTz b' H := ⟨fun _ h => by simp [b'] at h, hNWf.2.1, hNWf.2.2⟩
  refine hk m4 hRaw' hNWf' ?_
  unfold lkCanMemTz LkCanBufSt.ext4; dsimp only [b', lkCanonFramesWords, LkCanonFrame.words,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_nil, bytes64]
  unfold LkCanBufSt.ext4 at hm4
  simp only [List.nil_append, List.drop_drop, List.append_assoc] at hm4 ⊢; fperm hm4

theorem lkCanGrowNamesInner_tz_wp (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {pathLen nameLen needN : BitVec 64} {onOom : Expr Val Cont [i32]}
    {onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hplenEq : b.pathRecs.length = pathLen.toNat)
    (hnlenEq : b.nameRecs.length = nameLen.toNat)
    (hneedEq : needN.toNat = nameLen.toNat + (2 * pathLen.toNat + 1))
    (hlimOk : nameLen.toNat + (2 * pathLen.toNat + 1) ≤ 0x04000000)
    (hm : lkCanMemTz b rt H ext F m)
    (hOom : ∀ m', lkCanMemTz b rt H ext F m' → wp Γ Q X onOom m')
    (hOk : ∀ (b' : LkCanBufSt) m', b'.RawInv ext →
      b'.stkCap = b.stkCap → b'.stkPtr = b.stkPtr → b'.stkRaw = b.stkRaw →
      b'.stkWords = b.stkWords → b'.stkTail = b.stkTail →
      b'.pathCap = b.pathCap → b'.pathPtr = b.pathPtr → b'.pathRaw = b.pathRaw →
      b'.pathRecs = b.pathRecs → b'.pathTail = b.pathTail →
      b'.atomCap = b.atomCap → b'.atomPtr = b.atomPtr → b'.atomRaw = b.atomRaw →
      b'.atomRecs = b.atomRecs → b'.atomTail = b.atomTail →
      b'.nameRecs = b.nameRecs →
      nameLen.toNat + (2 * pathLen.toNat + 1) ≤ b'.nameCap.toNat →
      8 * (2 * pathLen.toNat + 1) ≤ b'.nameTail.length →
      lkCanMemTz b' rt H ext F m' → wp Γ Q X (onOk b'.nameCap b'.namePtr) m') :
    wp Γ Q X
      (nCmp64 CmpOp.ugt (Arg.var needN) (Arg.var b.nameCap) fun cgt =>
       Expr.jnz (Arg.var cgt)
         (nBin64 (OpCode.shl i64) (Arg.var b.nameCap) (Arg.imm 1) fun nc0 =>
          Expr.group (sig := [[i64]]) (fun _Jn1 =>
            Blocks.cons (fun pn1 =>
              Expr.group (sig := [[i64]]) (fun _Jn2 =>
                Blocks.cons (fun pn2 =>
                  nBin64 (OpCode.shl i64) (Arg.var pn2.1) (Arg.imm 3) fun sz =>
                  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
                    (Arg.var rt, Arg.var b.namePtr, Arg.var sz, ()) fun np =>
                  nCmp64 CmpOp.eq (Arg.var np.1) (Arg.imm 0) fun cz =>
                  Expr.jnz (Arg.var cz) onOom (onOk pn2.1 np.1)) Blocks.nil) fun Jn2 =>
              nCmp64 CmpOp.ugt (Arg.var pn1.1) (Arg.imm 67108864) fun ccl =>
              Expr.jnz (Arg.var ccl) (Expr.jump Jn2.1 (Arg.imm 67108864, ()))
                (Expr.jump Jn2.1 (Arg.var pn1.1, ()))) Blocks.nil) fun Jn1 =>
          nCmp64 CmpOp.ult (Arg.var nc0) (Arg.var needN) fun clt =>
          Expr.jnz (Arg.var clt) (Expr.jump Jn1.1 (Arg.var needN, ()))
            (Expr.jump Jn1.1 (Arg.var nc0, ())))
         (onOk b.nameCap b.namePtr)) m := by
  have hRawFull := hRaw
  rcases hRaw with ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
    hA1, hA2, hA3, hA4, hA5, hA6, hleN, hcpN, hclN, hrgN, hrlN, htotN⟩
  fsimp [wpCS]
  by_cases hgt : b.nameCap.toNat < nameLen.toNat + (2 * pathLen.toNat + 1)
  · refine jnz_t (bv64_ult_t (by rw [hneedEq]; exact hgt)) ?_
    have hnc0 : (b.nameCap <<< (1 : Nat)).toNat = 2 * b.nameCap.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    refine wp_join_state1 (t := i64) (α := BitVec 64) id
      (fun nc1 m1 => m1 = m ∧ nameLen.toNat + (2 * pathLen.toNat + 1) ≤ nc1.toNat ∧
        nc1.toNat ≤ 2 * 67108864)
      (fun _ nc1 m1 ⟨hm1, hge1, hle1⟩ => by
        subst hm1; dsimp only [id]; fsimp [wpCS]
        refine wp_join_state1 (t := i64) (α := BitVec 64) id
          (fun nc2 m2 => m2 = m1 ∧ nameLen.toNat + (2 * pathLen.toNat + 1) ≤ nc2.toNat ∧
            0 < nc2.toNat ∧ nc2.toNat ≤ 67108864)
          (fun _ nc2 m2 ⟨hm2, hge2, hpos2, hle2⟩ => by
            subst hm2; dsimp only [id]; fsimp [wpCS]
            have hlk := (allocMap4Can_lookup (c1 := b.stkRaw) (c2 := b.pathRaw)
              (c3 := b.atomRaw) (c4 := b.nameRaw) hf4).2.2.2
            have hsz : (BitVec.ofNat 64 (8 * nc2.toNat)).toNat = 8 * nc2.toNat := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            refine lkTwoZoneExt_grow_realloc32_wp (stride := 8) (rawCap := b.nameRaw)
              (ws := b.nameRecs.map Prod.snd) (tail := b.nameTail) (ext := b.ext4 ext)
              hRealloc hf4.2.2.2.1 (by omega) hlk (by rw [List.length_map]; omega)
              (by rw [List.length_map]; exact htotN) hsz (by rw [hsz]; omega)
              (by unfold lkCanMemTz at hm; fperm hm)
              (fun m' hm' => hOom m' (by unfold lkCanMemTz; fperm hm'))
              (fun np newCap tail' m' hnp0 hnone' hnewGe hnewLt htot' hm' => ?_)
            obtain ⟨hf4', hext'⟩ := allocMap4Can_realloc_4 hf4 hnp0 hnone' (nc := newCap)
            let b' : LkCanBufSt :=
              { b with nameCap := nc2, namePtr := np, nameRaw := newCap, nameTail := tail' }
            have hRaw' : b'.RawInv ext :=
              ⟨hf4', hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
               hA1, hA2, hA3, hA4, hA5, hA6, by dsimp [b']; omega, hpos2, hle2,
               hnewGe, hnewLt, by dsimp [b']; rw [List.length_map] at htot'; exact htot'⟩
            refine hOk b' m' hRaw' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              hge2 (by dsimp [b']; rw [List.length_map] at htot'; omega) ?_
            unfold lkCanMemTz LkCanBufSt.ext4; dsimp only [b']
            unfold LkCanBufSt.ext4 at hm'; rw [← hext']; fperm hm')
          fun Jn2 hJn2 => by
            by_cases hcl : 67108864 < nc1.toNat
            · exact jnz_t (bv64_ult_t hcl) (hJn2 67108864#64 m1 ⟨rfl,
                by change nameLen.toNat + (2 * pathLen.toNat + 1) ≤ (67108864#64 : BitVec 64).toNat
                   rw [show (67108864#64 : BitVec 64).toNat = 67108864 from rfl]; omega,
                by decide, by decide⟩)
            · exact jnz_f (bv64_ult_f hcl) (hJn2 nc1 m1 ⟨rfl, hge1, by omega, by omega⟩))
      fun Jn1 hJn1 => by
        by_cases hlt1 : (b.nameCap <<< (1 : Nat)).toNat < needN.toNat
        · exact jnz_t (bv64_ult_t hlt1) (hJn1 needN m ⟨rfl, by omega, by omega⟩)
        · exact jnz_f (bv64_ult_f hlt1)
            (hJn1 (b.nameCap <<< (1 : Nat)) m ⟨rfl, by omega, by rw [hnc0]; omega⟩)
  · refine jnz_f (bv64_ult_f (by rw [hneedEq]; exact hgt)) ?_
    exact hOk b m hRawFull rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by omega) (by omega) hm

end BufOpsTz

/-! ## 2. Leaf Emission Steps (`emit_c`, `emit_v`, `FullLeaf`) on `LkTwoZoneExtInv` -/

@[expose] def lkCanEmitVRealTz (H : LkHeapMap) (emitV : BitVec 64) : Option LkName → Prop
  | none => emitV = 0#64
  | some nm => LiveNameIn H emitV nm

@[expose] def lkCanEmitVIMaxTz (H : LkHeapMap) (fu fk : BitVec 64) (isIMaxV : BitVec 32)
    (emitNm? : Option LkName) : Option LkLevel → Prop
  | none => isIMaxV = 0#32
  | some u => isIMaxV = 1#32 ∧ emitNm?.isSome ∧ LiveLevelIn H fu u ∧
    fk.toNat + u.structDepth < 2 ^ 63

@[expose] def lkCanLeafPreTz (H : LkHeapMap) (fr : LkCanonFrame) (fu fk emitV : BitVec 64)
    (emitC isIMaxV : BitVec 32) : Option LkName → Option LkLevel → Prop
  | none, imaxU? =>
    emitV = 0#64 ∧ emitC = 1#32 ∧ isIMaxV = 0#32 ∧ imaxU? = none ∧
    ((∃ l, fr = .lvl l fu fk ∧ l = .zero) ∨ (∃ u v vp, fr = .imax u v fu vp fk ∧ v = .zero))
  | some nm, none =>
    LiveNameIn H emitV nm ∧ emitC = 0#32 ∧ isIMaxV = 0#32 ∧
    (∃ l, fr = .lvl l fu fk ∧ (l = .param nm ∨ l = .mvar nm))
  | some nm, some u =>
    LiveNameIn H emitV nm ∧ emitC = 0#32 ∧ isIMaxV = 1#32 ∧ LiveLevelIn H fu u ∧
    fk.toNat + u.structDepth < 2 ^ 63 ∧
    (∃ v vp, fr = .imax u v fu vp fk ∧ (v = .param nm ∨ v = .mvar nm))

section LeafStepsTz
variable {Γ : Env} {rt pool : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
  {F : Mem 64 → Prop} {b : LkCanBufSt} {m : Mem 64} {Q : Post [i32]} {X : XPost}

theorem lkCanEmitC_tz_wp {fk pathLen atomLen nameLen : BitVec 64} {emitC : BitVec 32}
    {onDone : BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H)
    (hfkLt : fk.toNat < 2 ^ 63) (hpl : b.pathRecs.length = pathLen.toNat)
    (hal : b.atomRecs.length = atomLen.toNat) (hnl : b.nameRecs.length = nameLen.toNat)
    (haCap : atomLen.toNat + 2 ≤ b.atomCap.toNat)
    (hnCap : nameLen.toNat + (2 * pathLen.toNat + 1) ≤ b.nameCap.toNat)
    (hm : lkCanMemTz b rt H ext F m)
    (hDone : ∀ (b' : LkCanBufSt) al' nl' m',
      b'.RawInv ext → lkCanNamesWfTz b' H → lkCanMemTz b' rt H ext F m' →
      b'.stkCap = b.stkCap → b'.stkPtr = b.stkPtr → b'.stkRaw = b.stkRaw →
      b'.stkWords = b.stkWords → b'.stkTail = b.stkTail →
      b'.pathCap = b.pathCap → b'.pathPtr = b.pathPtr → b'.pathRaw = b.pathRaw →
      b'.pathRecs = b.pathRecs → b'.pathTail = b.pathTail →
      b'.atomCap = b.atomCap → b'.atomPtr = b.atomPtr → b'.atomRaw = b.atomRaw →
      b'.nameCap = b.nameCap → b'.namePtr = b.namePtr → b'.nameRaw = b.nameRaw →
      al'.toNat = b'.atomRecs.length → nl'.toNat = b'.nameRecs.length →
      al'.toNat + 1 ≤ b'.atomCap.toNat →
      nl'.toNat + (pathLen.toNat + 1) ≤ b'.nameCap.toNat →
      b'.atomRecs.take b.atomRecs.length = b.atomRecs →
      b'.atomRecs.map LkCanAtomRec.atom =
        (if emitC != 0#32 then lkCanonAddConst fk.toNat (b.pathRecs.map Prod.fst)
          (b.atomRecs.map LkCanAtomRec.atom)
         else b.atomRecs.map LkCanAtomRec.atom) →
      wp Γ Q X (onDone al' nl') m') :
    wp Γ Q X (eCanEmitC b.pathPtr b.atomPtr b.namePtr fk pathLen atomLen nameLen emitC onDone)
      m := by
  have hkeepIff : (decide (1 < fk.toNat) ||
        (decide (fk.toNat = 1) && decide (pathLen.toNat = 0))) =
      !(decide (fk.toNat = 0) ||
        (decide (fk.toNat = 1) && !(b.pathRecs.map Prod.fst).isEmpty)) := by
    have hempty : (b.pathRecs.map Prod.fst).isEmpty = decide (pathLen.toNat = 0) := by
      cases hp : b.pathRecs with
      | nil => simp [hp] at hpl; simp [hpl]
      | cons _ _ => simp [hp] at hpl; simp [show pathLen.toNat ≠ 0 by omega]
    rw [hempty]
    by_cases h0 : fk.toNat = 0 <;> by_cases h1 : fk.toNat = 1 <;>
      by_cases hp0 : pathLen.toNat = 0 <;> simp [h0, h1, hp0, show ¬(1 < 0) by omega,
        show ¬(1 < 1) by omega] <;> omega
  let wantAtoms : List LkCanonAtom :=
    if emitC != 0#32 then lkCanonAddConst fk.toNat (b.pathRecs.map Prod.fst)
      (b.atomRecs.map LkCanAtomRec.atom)
    else b.atomRecs.map LkCanAtomRec.atom
  refine wp_join_state (ts := [i64, i64]) (α := LkCanBufSt × BitVec 64 × BitVec 64)
    (fun st => (st.2.1, st.2.2, ()))
    (fun ⟨b', al', nl'⟩ m' =>
      b'.RawInv ext ∧ lkCanNamesWfTz b' H ∧ lkCanMemTz b' rt H ext F m' ∧
      b'.stkCap = b.stkCap ∧ b'.stkPtr = b.stkPtr ∧ b'.stkRaw = b.stkRaw ∧
      b'.stkWords = b.stkWords ∧ b'.stkTail = b.stkTail ∧
      b'.pathCap = b.pathCap ∧ b'.pathPtr = b.pathPtr ∧ b'.pathRaw = b.pathRaw ∧
      b'.pathRecs = b.pathRecs ∧ b'.pathTail = b.pathTail ∧
      b'.atomCap = b.atomCap ∧ b'.atomPtr = b.atomPtr ∧ b'.atomRaw = b.atomRaw ∧
      b'.nameCap = b.nameCap ∧ b'.namePtr = b.namePtr ∧ b'.nameRaw = b.nameRaw ∧
      al'.toNat = b'.atomRecs.length ∧ nl'.toNat = b'.nameRecs.length ∧
      al'.toNat + 1 ≤ b'.atomCap.toNat ∧ nl'.toNat + (pathLen.toNat + 1) ≤ b'.nameCap.toNat ∧
      b'.atomRecs.take b.atomRecs.length = b.atomRecs ∧
      b'.atomRecs.map LkCanAtomRec.atom = wantAtoms)
    (fun _ ⟨b', al', nl'⟩ m' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
        h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩ =>
      hDone b' al' nl' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
        h20 h21 h22 h23 h24 h25)
    fun Jc hJc => ?_
  have hNoop : wantAtoms = b.atomRecs.map LkCanAtomRec.atom →
      Jc (atomLen, nameLen, ()) m := fun hw =>
    hJc (b, atomLen, nameLen) m ⟨hRaw, hNWf, hm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, hal.symm, hnl.symm, by omega, by omega, by simp, hw.symm⟩
  fsimp [wpCS]
  by_cases hec : emitC = 0#32
  · refine jnz_ne_f hec (hNoop (by simp [wantAtoms, hec]))
  · refine jnz_ne_t hec ?_
    have hecB : (emitC != 0#32) = true := by simp [hec]
    let keepB : Bool := decide (1 < fk.toNat) ||
      (decide (fk.toNat = 1) && decide (pathLen.toNat = 0))
    refine wp_join_state1 (t := i32) (α := Unit) (fun _ => if keepB then 1#32 else 0#32)
      (fun _ m1 => m1 = m)
      (fun _ _ m1 hm1 => by
        subst hm1
        refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
          (fun p => (p.1, p.2, ())) (fun p m2 => Jc (p.1, p.2, ()) m2)
          (fun _ ⟨a, n⟩ m2 hj => by fsimp [wpCS]; exact hj)
          fun Jkc hJkc => ?_
        cases hkb : keepB with
        | false =>
          have hadd : lkCanonAddConst fk.toNat (b.pathRecs.map Prod.fst)
              (b.atomRecs.map LkCanAtomRec.atom) = b.atomRecs.map LkCanAtomRec.atom := by
            unfold lkCanonAddConst; dsimp only [keepB] at hkb
            rw [hkeepIff] at hkb; simp only [Bool.not_eq_false'] at hkb
            rw [ite_eq_left (by simpa using hkb)]
          fsimp [wpCS]
          exact jnz_ne_f rfl (hJkc (atomLen, nameLen) m1
            (hNoop (by simp [wantAtoms, hecB, hadd])))
        | true =>
          have hadd : lkCanonAddConst fk.toNat (b.pathRecs.map Prod.fst)
              (b.atomRecs.map LkCanAtomRec.atom) =
              b.atomRecs.map LkCanAtomRec.atom ++ [⟨none, fk.toNat, b.pathRecs.map Prod.fst⟩] := by
            unfold lkCanonAddConst; dsimp only [keepB] at hkb
            rw [hkeepIff] at hkb; simp only [Bool.not_eq_true'] at hkb
            rw [ite_eq_right (by simpa using hkb)]
          fsimp [wpCS]; refine jnz_ne_t (by decide) ?_
          refine lkCanCopyPath_tz_wp (onDone := fun nl1 =>
            nBin64 (OpCode.shl i64) (Arg.var atomLen) (Arg.imm 2) fun ab =>
            nStIdx8 (Arg.var b.atomPtr) (Arg.var ab) (Arg.imm 0)
              (nBin64 (OpCode.add i64) (Arg.var ab) (Arg.imm 1) fun ab1 =>
               nStIdx8 (Arg.var b.atomPtr) (Arg.var ab1) (Arg.var fk)
                (nBin64 (OpCode.add i64) (Arg.var ab) (Arg.imm 2) fun ab2 =>
                 nStIdx8 (Arg.var b.atomPtr) (Arg.var ab2) (Arg.var nameLen)
                  (nBin64 (OpCode.add i64) (Arg.var ab) (Arg.imm 3) fun ab3 =>
                   nStIdx8 (Arg.var b.atomPtr) (Arg.var ab3) (Arg.var pathLen)
                    (nBin64 (OpCode.add i64) (Arg.var atomLen) (Arg.imm 1) fun aln =>
                     Expr.jump Jkc (Arg.var aln, Arg.var nl1, ()))))))
            hRaw hNWf hpl hnl (by omega) hm fun m2 hRaw2 hNWf2 hm2 => ?_
          let b2 : LkCanBufSt :=
            { b with
              nameRecs := b.nameRecs ++ b.pathRecs,
              nameTail := b.nameTail.drop (8 * pathLen.toNat) }
          let arec : LkCanAtomRec :=
            { atom := ⟨none, fk.toNat, b.pathRecs.map Prod.fst⟩, varPtr := 0#64,
              noff := nameLen, nlen := pathLen }
          have hrecWf : lkCanAtomWfTz arec H b2.nameRecs := by
            refine ⟨hfkLt, rfl, by dsimp [b2, arec]; rw [List.length_append, hnl, hpl]; omega, ?_⟩
            dsimp only [b2, arec]; rw [← hnl, List.drop_left, ← hpl, List.take_length]
          have hfkEq : BitVec.ofNat 64 arec.atom.k = fk := by simp [arec]
          have hal2 : atomLen.toNat = b2.atomRecs.length := hal.symm
          rw [← hfkEq]
          refine lkCanBuf_pushAtom_tz_wp (b := b2) (varArg := Arg.imm 0) (rec := arec)
            (al := atomLen) hRaw2 hNWf2 hal2 (by dsimp [b2]; omega) rfl hrecWf hm2
            (k := nBin64 (OpCode.add i64) (Arg.var atomLen) (Arg.imm 1) fun aln =>
              Expr.jump Jkc (Arg.var aln, Arg.var (nameLen + pathLen), ()))
            fun m3 hRaw3 hNWf3 hm3 => ?_
          fsimp [wpCS]
          have haln : (atomLen + 1#64).toNat = atomLen.toNat + 1 := by
            change (atomLen + (1 : BitVec 64)).toNat = atomLen.toNat + 1
            exact bv64_add1 (by have := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
          have hnl2 : (nameLen + pathLen).toNat = nameLen.toNat + pathLen.toNat := by
            have := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          let b3 : LkCanBufSt :=
            { b2 with atomRecs := b2.atomRecs ++ [arec], atomTail := b2.atomTail.drop 32 }
          refine hJkc (atomLen + 1#64, nameLen + pathLen) m3
            (hJc (b3, atomLen + 1#64, nameLen + pathLen) m3
              ⟨hRaw3, hNWf3, hm3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               rfl, rfl, rfl,
               by dsimp only [b3, b2]; rw [List.length_append, List.length_singleton, haln, hal],
               by dsimp only [b3, b2]; rw [List.length_append, hnl2, hnl, hpl],
               by dsimp only [b3, b2]; rw [haln]; omega,
               by dsimp only [b3, b2]; rw [hnl2]; omega,
               by dsimp only [b3, b2]; rw [List.take_left],
               by dsimp only [b3, b2, wantAtoms]; rw [hecB, hadd, List.map_append]; rfl⟩))
      fun Jk hJk => ?_
    fsimp [wpCS]
    by_cases hgt1 : 1 < fk.toNat
    · refine jnz_t (bv64_ult_t hgt1) ?_
      have hkb : keepB = true := by simp [keepB, hgt1]
      simpa [hkb] using hJk () m rfl
    · refine jnz_f (bv64_ult_f hgt1) ?_
      refine wp_join_group Jk (fun _ ⟨x, ⟨⟩⟩ ml hx => by simpa [wp, Blocks.get, vals] using hx)
        fun Jk2 hJk2 => ?_
      fsimp [wpCS]
      by_cases heq1 : fk = 1#64
      · refine jnz_p heq1 ?_
        have hfk1 : fk.toNat = 1 := by rw [heq1]; rfl
        refine wp_join_group Jk2 (fun _ ⟨x, ⟨⟩⟩ ml hx => by simpa [wp, Blocks.get, vals] using hx)
          fun Jp hJp => ?_
        fsimp [wpCS]
        by_cases hp0 : pathLen = 0#64
        · refine jnz_p hp0 ?_
          have hp0n : pathLen.toNat = 0 := by rw [hp0]; rfl
          have hkb : keepB = true := by simp [keepB, hfk1, hp0n]
          exact hJp _ _ (hJk2 _ _ (by simpa [hkb] using hJk () m rfl))
        · refine jnz_np hp0 ?_
          have hp0n : pathLen.toNat ≠ 0 := fun h => hp0 (BitVec.eq_of_toNat_eq h)
          have hkb : keepB = false := by simp [keepB, hfk1, hp0n]
          exact hJp _ _ (hJk2 _ _ (by simpa [hkb] using hJk () m rfl))
      · refine jnz_np heq1 ?_
        have hfkNe1 : fk.toNat ≠ 1 := fun h => heq1 (BitVec.eq_of_toNat_eq h)
        have hkb : keepB = false := by simp [keepB, hgt1, hfkNe1]
        exact hJk2 _ _ (by simpa [hkb] using hJk () m rfl)

theorem lkCanEmitV_tz_wp
    {fu fk emitV pathLen stkTop atomLen nameLen : BitVec 64} {inPath isIMaxV : BitVec 32}
    {rest : List LkCanonFrame} {emitNm? : Option LkName} {imaxU? : Option LkLevel}
    {onDone : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H)
    (hws : b.stkWords = lkCanonFramesWords rest) (htop : stkTop.toNat = rest.length)
    (hfkLt : fk.toNat < 2 ^ 63) (hpl : b.pathRecs.length = pathLen.toNat)
    (hal : b.atomRecs.length = atomLen.toNat) (hnl : b.nameRecs.length = nameLen.toNat)
    (hsCap : stkTop.toNat + 2 ≤ b.stkCap.toNat) (hpCap : pathLen.toNat + 1 ≤ b.pathCap.toNat)
    (haCap : atomLen.toNat + 1 ≤ b.atomCap.toNat)
    (hnCap : nameLen.toNat + (pathLen.toNat + 1) ≤ b.nameCap.toNat)
    (hemV : lkCanEmitVRealTz H emitV emitNm?)
    (hinP : lkCanEmitVInPath (b.pathRecs.map Prod.fst) inPath emitNm?)
    (himU : lkCanEmitVIMaxTz H fu fk isIMaxV emitNm? imaxU?)
    (hm : lkCanMemTz b rt H ext F m)
    (hDone : ∀ (b' : LkCanBufSt) (frs' : List LkCanonFrame) al' nl' pl' top' m',
      b'.RawInv ext → lkCanNamesWfTz b' H → lkCanMemTz b' rt H ext F m' →
      lkCanBufCapsEq b' b →
      al'.toNat = b'.atomRecs.length → nl'.toNat = b'.nameRecs.length →
      pl'.toNat = b'.pathRecs.length → top'.toNat = frs'.length →
      b'.stkWords = lkCanonFramesWords frs' →
      (∀ fr ∈ frs', fr ∈ rest ∨ lkCanFrameWfTz fr H) →
      b'.atomRecs.take b.atomRecs.length = b.atomRecs →
      lkCanEmitVRes b b' fu fk rest frs' emitNm? imaxU? →
      wp Γ Q X (onDone al' nl' pl' top') m') :
    wp Γ Q X (eCanEmitV b.stkPtr b.pathPtr b.atomPtr b.namePtr fu fk emitV pathLen stkTop
      atomLen nameLen inPath isIMaxV onDone) m := by
  let PostSpec (b' : LkCanBufSt) (frs' : List LkCanonFrame) (al' nl' pl' top' : BitVec 64)
      (m' : Mem 64) : Prop :=
    b'.RawInv ext ∧ lkCanNamesWfTz b' H ∧ lkCanMemTz b' rt H ext F m' ∧ lkCanBufCapsEq b' b ∧
    al'.toNat = b'.atomRecs.length ∧ nl'.toNat = b'.nameRecs.length ∧
    pl'.toNat = b'.pathRecs.length ∧ top'.toNat = frs'.length ∧
    b'.stkWords = lkCanonFramesWords frs' ∧
    (∀ fr ∈ frs', fr ∈ rest ∨ lkCanFrameWfTz fr H) ∧
    b'.atomRecs.take b.atomRecs.length = b.atomRecs ∧
    lkCanEmitVRes b b' fu fk rest frs' emitNm? imaxU?
  refine wp_join_state (ts := [i64, i64, i64, i64])
    (α := LkCanBufSt × List LkCanonFrame × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
    (fun st => (st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2, ()))
    (fun ⟨b', frs', al', nl', pl', top'⟩ m' => PostSpec b' frs' al' nl' pl' top' m')
    (fun _ ⟨b', frs', al', nl', pl', top'⟩ m' hp =>
      hDone b' frs' al' nl' pl' top' m' hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
        hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1
        hp.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2)
    fun Jv hJv => ?_
  fsimp [wpCS]
  cases emitNm? with
  | none =>
    dsimp only [lkCanEmitVRealTz] at hemV
    refine jnz_ne_f hemV (hJv (b, rest, atomLen, nameLen, pathLen, stkTop) m
      ⟨hRaw, hNWf, hm, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
       hal.symm, hnl.symm, hpl.symm, htop, hws, fun _ h => Or.inl h, by simp, ⟨rfl, rfl, rfl⟩⟩)
  | some nm =>
    dsimp only [lkCanEmitVRealTz] at hemV; dsimp only [lkCanEmitVInPath] at hinP
    have hneV : emitV ≠ 0#64 := liveNameIn_ne_zero_tz hemV
    refine jnz_ne_t hneV ?_
    let path := b.pathRecs.map Prod.fst
    let wantA : List LkCanonAtom :=
      if path.contains nm then
        if fk.toNat = 0 then b.atomRecs.map LkCanAtomRec.atom
        else b.atomRecs.map LkCanAtomRec.atom ++ [⟨some nm, fk.toNat, path⟩]
      else b.atomRecs.map LkCanAtomRec.atom ++ [⟨some nm, fk.toNat, path ++ [nm]⟩]
    let keepVB : Bool := !(path.contains nm) || decide (fk.toNat ≠ 0)
    refine wp_join_state1 (t := i32) (α := Unit) (fun _ => if keepVB then 1#32 else 0#32)
      (fun _ m1 => m1 = m)
      (fun _ _ m1 hm1 => by
        subst hm1
        refine wp_join_state (ts := [i64, i64]) (α := LkCanBufSt × BitVec 64 × BitVec 64)
          (fun st => (st.2.1, st.2.2, ()))
          (fun ⟨b1, al1, nl1⟩ m2 =>
            b1.RawInv ext ∧ lkCanNamesWfTz b1 H ∧ lkCanMemTz b1 rt H ext F m2 ∧ lkCanBufCapsEq b1 b
            ∧
            b1.stkWords = lkCanonFramesWords rest ∧ b1.pathRecs = b.pathRecs ∧
            al1.toNat = b1.atomRecs.length ∧ nl1.toNat = b1.nameRecs.length ∧
            b1.atomRecs.take b.atomRecs.length = b.atomRecs ∧
            b1.atomRecs.map LkCanAtomRec.atom = wantA)
          (fun _ ⟨b1, al1, nl1⟩ m2 ⟨hR1, hN1, hm2, hC1, hsw1, hpr1,
              hal1, hnl1, htk1, hwa1⟩ => by
            refine wp_join_state (ts := [i64, i64])
              (α := LkCanBufSt × List LkCanonFrame × BitVec 64 × BitVec 64)
              (fun st => (st.2.2.1, st.2.2.2, ()))
              (fun ⟨b2, frs2, pl2, top2⟩ m3 => PostSpec b2 frs2 al1 nl1 pl2 top2 m3)
              (fun _ ⟨b2, frs2, pl2, top2⟩ m3 hp2 => by
                fsimp [wpCS]; exact hJv (b2, frs2, al1, nl1, pl2, top2) m3 hp2)
              fun Jim hJim => ?_
            fsimp [wpCS]
            cases imaxU? with
            | none =>
              dsimp only [lkCanEmitVIMaxTz] at himU
              exact jnz_ne_f himU (hJim (b1, rest, pathLen, stkTop) m2
                ⟨hR1, hN1, hm2, hC1, hal1, hnl1, by rw [hpr1, hpl], htop, hsw1,
                 fun _ h => Or.inl h, htk1, by simp [lkCanEmitVRes, hpr1, hwa1, wantA, path]⟩)
            | some u =>
              dsimp only [lkCanEmitVIMaxTz] at himU
              rcases himU with ⟨his1, _, huR, huD⟩
              refine jnz_ne_t (by rw [his1]; decide) ?_
              refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
                (fun p => (p.1, p.2, ())) (fun p m3 => Jim (p.1, p.2, ()) m3)
                (fun _ ⟨p1, p2⟩ m3 hj => by fsimp [wpCS]; exact hj) fun Jim2 hJim2 => ?_
              apply FC.Head.head_wp_cmp_eq rfl rfl
              cases hct : path.contains nm with
              | false =>
                rw [hct] at hinP; simp only [Bool.false_eq_true, ↓reduceIte] at hinP
                refine jnz_t (by dsimp only [Arg.val]; rw [hinP]; decide) ?_
                have hpl1 : pathLen.toNat = b1.pathRecs.length := by rw [hpr1, hpl]
                rw [← hC1.2.2.2.1]
                refine lkCanBuf_pushPath_tz_wp (b := b1) (pl := pathLen) (nm := nm)
                  (nmPtr := emitV) hR1 hN1 hpl1 (by rw [hC1.2.2.1]; exact hpCap) hemV hm2
                  fun m3 hR2 hN2 hm3 => ?_
                let b2 : LkCanBufSt :=
                  { b1 with
                    pathRecs := b1.pathRecs ++ [(nm, emitV)],
                    pathTail := b1.pathTail.drop 8 }
                have hpln : (pathLen + 1#64).toNat = pathLen.toNat + 1 := by
                  change (pathLen + (1 : BitVec 64)).toNat = pathLen.toNat + 1
                  exact bv64_add1 (by have := hRaw.2.2.2.2.2.2.2.2.2.2.1; omega)
                have htop2 : (stkTop + 2#64).toNat = stkTop.toNat + 2 := by
                  change (stkTop + (2 : BitVec 64)).toNat = stkTop.toNat + 2
                  exact bv64_add2 (by have := hRaw.2.2.2.2.1; omega)
                apply FC.Head.head_wp_op2_add rfl rfl
                rw [show b.stkPtr = b2.stkPtr from hC1.2.1.symm]
                refine lkCanBuf_pushStk2_tz_wp (b := b2) (top := stkTop)
                  (a0 := Arg.imm 2) (a1 := Arg.imm 0) (a2 := Arg.imm 0) (a3 := Arg.imm 0)
                  (b0 := Arg.imm 0) (b1 := Arg.var fu) (b2 := Arg.imm 0) (b3 := Arg.var fk)
                  (f1 := .pop) (f2 := .lvl u fu fk) (rest := rest)
                  hR2 hsw1 htop (by dsimp [b2]; rw [hC1.1]; exact hsCap) rfl rfl hm3
                  fun m4 hR3 hm4 => ?_
                fsimp [wpCS]
                let b3 : LkCanBufSt :=
                  { b2 with
                    stkWords := lkCanonFramesWords (.lvl u fu fk :: .pop :: rest),
                    stkTail := b2.stkTail.drop 64 }
                have hN3 : lkCanNamesWfTz b3 H := hN2
                refine hJim2 (pathLen + 1#64, stkTop + 2#64) m4
                  (hJim (b3, .lvl u fu fk :: .pop :: rest, pathLen + 1#64, stkTop + 2#64) m4
                    ⟨hR3, hN3, hm4, hC1, hal1, hnl1,
                     by dsimp only [b3, b2]
                        rw [List.length_append, List.length_singleton, hpln, hpl1],
                     by rw [htop2, htop]; rfl, rfl,
                     fun fr hfr => by
                       rcases List.mem_cons.mp hfr with rfl | h1
                       · exact Or.inr ⟨huR, huD⟩
                       · rcases List.mem_cons.mp h1 with rfl | h2
                         · exact Or.inr trivial
                         · exact Or.inl h2,
                     htk1, by
                       dsimp only [lkCanEmitVRes]
                       rw [show List.map Prod.fst b.pathRecs = path from rfl, hct]
                       refine ⟨?_, by simp [b3, b2, hpr1, path]⟩
                       rw [show b3.atomRecs = b1.atomRecs from rfl, hwa1]
                       dsimp only [wantA]; rw [hct]⟩)
              | true =>
                rw [hct] at hinP; simp only [↓reduceIte] at hinP
                refine jnz_f (by dsimp only [Arg.val]; rw [hinP]; decide) ?_
                have htop1 : (stkTop + 1#64).toNat = stkTop.toNat + 1 := by
                  change (stkTop + (1 : BitVec 64)).toNat = stkTop.toNat + 1
                  exact bv64_add1 (by have := hRaw.2.2.2.2.1; omega)
                rw [← hC1.2.1]
                refine lkCanBuf_pushStk1_tz_wp (b := b1) (top := stkTop)
                  (w0 := Arg.imm 0) (w1 := Arg.var fu) (w2 := Arg.imm 0) (w3 := Arg.var fk)
                  (fr := .lvl u fu fk) (rest := rest)
                  hR1 hsw1 htop (by rw [hC1.1]; omega) rfl hm2 fun m3 hR2 hm3 => ?_
                fsimp [wpCS]
                let b2 : LkCanBufSt :=
                  { b1 with
                    stkWords := lkCanonFramesWords (.lvl u fu fk :: rest),
                    stkTail := b1.stkTail.drop 32 }
                refine hJim2 (pathLen, stkTop + 1#64) m3
                  (hJim (b2, .lvl u fu fk :: rest, pathLen, stkTop + 1#64) m3
                    ⟨hR2, hN1, hm3, hC1, hal1, hnl1, by dsimp only [b2]; rw [hpr1, hpl],
                     by rw [htop1, htop]; rfl, rfl,
                     fun fr hfr => by
                       rcases List.mem_cons.mp hfr with rfl | h1
                       · exact Or.inr ⟨huR, huD⟩
                       · exact Or.inl h1,
                     htk1, by
                       dsimp only [lkCanEmitVRes]
                       rw [show List.map Prod.fst b.pathRecs = path from rfl, hct]
                       refine ⟨?_, by simp [b2, hpr1, path]⟩
                       rw [show b2.atomRecs = b1.atomRecs from rfl, hwa1]
                       dsimp only [wantA]; rw [hct]⟩))
          fun Jva hJva => ?_
        cases hkv : keepVB with
        | false =>
          have hct : path.contains nm = true ∧ fk.toNat = 0 := by
            dsimp only [keepVB] at hkv
            cases hc : path.contains nm with
            | false => rw [hc] at hkv; cases hkv
            | true =>
              rw [hc, Bool.not_true, Bool.false_or, decide_eq_false_iff_not] at hkv
              exact ⟨rfl, by omega⟩
          fsimp [wpCS]
          refine jnz_ne_f rfl (hJva (b, atomLen, nameLen) m1
            ⟨hRaw, hNWf, hm, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hws, rfl,
             hal.symm, hnl.symm, by simp,
             by dsimp only [wantA]; rw [hct.1, ite_eq_left rfl, ite_eq_left hct.2]⟩)
        | true =>
          fsimp [wpCS]; refine jnz_ne_t (by decide) ?_
          refine lkCanCopyPath_tz_wp (onDone := fun nl1 =>
            Expr.group (sig := [[i64, i64]]) (fun _Jvp =>
              Blocks.cons (fun pvp =>
                nBin64 (OpCode.shl i64) (Arg.var atomLen) (Arg.imm 2) fun ab =>
                nStIdx8 (Arg.var b.atomPtr) (Arg.var ab) (Arg.var emitV)
                 (nBin64 (OpCode.add i64) (Arg.var ab) (Arg.imm 1) fun ab1 =>
                  nStIdx8 (Arg.var b.atomPtr) (Arg.var ab1) (Arg.var fk)
                   (nBin64 (OpCode.add i64) (Arg.var ab) (Arg.imm 2) fun ab2 =>
                    nStIdx8 (Arg.var b.atomPtr) (Arg.var ab2) (Arg.var nameLen)
                     (nBin64 (OpCode.add i64) (Arg.var ab) (Arg.imm 3) fun ab3 =>
                      nStIdx8 (Arg.var b.atomPtr) (Arg.var ab3) (Arg.var pvp.2.1)
                       (nBin64 (OpCode.add i64) (Arg.var atomLen) (Arg.imm 1) fun aln =>
                        Expr.jump Jva (Arg.var aln, Arg.var pvp.1, ())))))) Blocks.nil)
              fun Jvp =>
            nCmp32 CmpOp.eq (Arg.var inPath) (Arg.imm 0) fun cip =>
            Expr.jnz (Arg.var cip)
              (nStIdx8 (Arg.var b.namePtr) (Arg.var nl1) (Arg.var emitV)
               (nBin64 (OpCode.add i64) (Arg.var nl1) (Arg.imm 1) fun nn =>
                nBin64 (OpCode.add i64) (Arg.var pathLen) (Arg.imm 1) fun vpn =>
                Expr.jump Jvp.1 (Arg.var nn, Arg.var vpn, ())))
              (Expr.jump Jvp.1 (Arg.var nl1, Arg.var pathLen, ())))
            hRaw hNWf hpl hnl (by omega) hm fun m2 hR2 hN2 hm2 => ?_
          let b2 : LkCanBufSt :=
            { b with
              nameRecs := b.nameRecs ++ b.pathRecs,
              nameTail := b.nameTail.drop (8 * pathLen.toNat) }
          have hnl2 : (nameLen + pathLen).toNat = nameLen.toNat + pathLen.toNat := by
            have := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          let vPath : List LkName := if path.contains nm then path else path ++ [nm]
          refine wp_join_state (ts := [i64, i64]) (α := LkCanBufSt × BitVec 64 × BitVec 64)
            (fun st => (st.2.1, st.2.2, ()))
            (fun ⟨b3, nl3, vpl⟩ m3 =>
              b3.RawInv ext ∧ lkCanNamesWfTz b3 H ∧ lkCanMemTz b3 rt H ext F m3 ∧ lkCanBufCapsEq b3
              b ∧
              b3.stkWords = lkCanonFramesWords rest ∧ b3.pathRecs = b.pathRecs ∧
              b3.atomRecs = b.atomRecs ∧ nl3.toNat = b3.nameRecs.length ∧
              nameLen.toNat + vpl.toNat ≤ b3.nameRecs.length ∧
              ((b3.nameRecs.drop nameLen.toNat).take vpl.toNat).map Prod.fst = vPath)
            (fun _ ⟨b3, nl3, vpl⟩ m3 ⟨hR3, hN3, hm3, hC3, hsw3, hpr3,
                har3, hnl3, hnoff3, hvpath3⟩ => by
              let arec : LkCanAtomRec :=
                { atom := ⟨some nm, fk.toNat, vPath⟩, varPtr := emitV, noff := nameLen,
                  nlen := vpl }
              have hrecWf : lkCanAtomWfTz arec H b3.nameRecs := ⟨hfkLt, hemV, hnoff3, hvpath3⟩
              have hfkEq : BitVec.ofNat 64 arec.atom.k = fk := by simp [arec]
              have hal3 : atomLen.toNat = b3.atomRecs.length := by rw [har3, hal]
              rw [← hC3.2.2.2.2.2.1, ← hfkEq]
              refine lkCanBuf_pushAtom_tz_wp (b := b3) (varArg := Arg.var emitV)
                (al := atomLen) (rec := arec)
                hR3 hN3 hal3 (by rw [hC3.2.2.2.2.1]; exact haCap) rfl hrecWf hm3
                (k := nBin64 (OpCode.add i64) (Arg.var atomLen) (Arg.imm 1) fun aln =>
                  Expr.jump Jva (Arg.var aln, Arg.var nl3, ())) fun m4 hR4 hN4 hm4 => ?_
              fsimp [wpCS]
              have haln : (atomLen + 1#64).toNat = atomLen.toNat + 1 := by
                change (atomLen + (1 : BitVec 64)).toNat = atomLen.toNat + 1
                exact bv64_add1 (by have := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
              have hwaEq : (b3.atomRecs ++ [arec]).map LkCanAtomRec.atom = wantA := by
                rw [har3, List.map_append]; dsimp only [arec, wantA, vPath]
                cases hct : path.contains nm
                · simp
                · have hfkNe0 : fk.toNat ≠ 0 := by
                    dsimp only [keepVB] at hkv; rw [hct] at hkv; simpa using hkv
                  simp [hfkNe0]
              let b4 : LkCanBufSt :=
                { b3 with atomRecs := b3.atomRecs ++ [arec], atomTail := b3.atomTail.drop 32 }
              exact hJva (b4, atomLen + 1#64, nl3) m4
                ⟨hR4, hN4, hm4, hC3, hsw3, hpr3,
                 by dsimp only [b4]; rw [List.length_append, List.length_singleton, haln, hal3],
                 hnl3, by dsimp only [b4]; rw [har3, List.take_left], hwaEq⟩)
            fun Jvp hJvp => ?_
          apply FC.Head.head_wp_cmp_eq rfl rfl
          cases hct : path.contains nm with
          | false =>
            rw [hct] at hinP; simp only [Bool.false_eq_true, ↓reduceIte] at hinP
            refine jnz_t (by dsimp only [Arg.val]; rw [hinP]; decide) ?_
            have hnl2Eq : (nameLen + pathLen).toNat = b2.nameRecs.length := by
              simp [b2, List.length_append, hnl2, hnl, hpl]
            refine lkCanBuf_pushName_tz_wp (b := b2) (nl := nameLen + pathLen)
              (nm := nm) (nmPtr := emitV) hR2 hN2 hnl2Eq
              (by dsimp only [b2]; rw [hnl2]; omega) hemV hm2 fun m3 hR3 hN3 hm3 => ?_
            fsimp [wpCS]
            have hnl3 : ((nameLen + pathLen) + 1#64).toNat =
                nameLen.toNat + pathLen.toNat + 1 := by
              have := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              change ((nameLen + pathLen) + (1 : BitVec 64)).toNat = _
              rw [bv64_add1 (by rw [hnl2]; omega), hnl2]
            have hvpl : (pathLen + 1#64).toNat = pathLen.toNat + 1 := by
              change (pathLen + (1 : BitVec 64)).toNat = _
              exact bv64_add1 (by have := hRaw.2.2.2.2.2.2.2.2.2.2.1; omega)
            let b3 : LkCanBufSt :=
              { b2 with
                nameRecs := b2.nameRecs ++ [(nm, emitV)],
                nameTail := b2.nameTail.drop 8 }
            refine hJvp (b3, nameLen + pathLen + 1#64, pathLen + 1#64) m3
              ⟨hR3, hN3, hm3, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hws, rfl, rfl,
               by dsimp only [b3, b2]; rw [List.length_append, List.length_append,
                 List.length_singleton, hnl3, hnl, hpl],
               by dsimp only [b3, b2]; rw [List.length_append, List.length_append,
                 List.length_singleton, hvpl, hnl, hpl]; omega, ?_⟩
            dsimp only [b3, b2, vPath, path]
            rw [hct, ite_eq_right (by decide), List.append_assoc, ← hnl,
              List.drop_left, hvpl, ← hpl]
            rw [show b.pathRecs.length + 1 = (b.pathRecs ++ [(nm, emitV)]).length by simp,
              List.take_length, List.map_append]; rfl
          | true =>
            rw [hct] at hinP; simp only [↓reduceIte] at hinP
            refine jnz_f (by dsimp only [Arg.val]; rw [hinP]; decide) ?_
            apply FC.Head.head_wp_jump rfl rfl
            refine hJvp (b2, nameLen + pathLen, pathLen) m2
              ⟨hR2, hN2, hm2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hws, rfl, rfl,
               by simp [b2, List.length_append, hnl2, hnl, hpl],
               by simp [b2, List.length_append, hnl, hpl], ?_⟩
            dsimp only [b2, vPath, path]
            rw [hct]; simp only [↓reduceIte, ← hnl, List.drop_left, ← hpl, List.take_length])
      fun Jkv hJkv => ?_
    fsimp [wpCS]
    cases hct : path.contains nm with
    | false =>
      rw [hct] at hinP; simp only [Bool.false_eq_true, ↓reduceIte] at hinP
      have hkt : keepVB = true := by dsimp only [keepVB]; rw [hct]; rfl
      refine jnz_p hinP (by simpa [hkt] using hJkv () m rfl)
    | true =>
      rw [hct] at hinP; simp only [↓reduceIte] at hinP
      refine jnz_np (by rw [hinP]; decide) ?_
      refine wp_join_group Jkv (fun _ ⟨x, ⟨⟩⟩ ml hx => by simpa [wp, Blocks.get, vals] using hx)
        fun Jkv2 hJkv2 => ?_
      fsimp [wpCS]
      by_cases hfk0 : fk = 0#64
      · refine jnz_ne_f hfk0 ?_
        have hfk0n : fk.toNat = 0 := by rw [hfk0]; rfl
        have hkf : keepVB = false := by dsimp only [keepVB]; rw [hct, hfk0n]; rfl
        exact hJkv2 _ _ (by simpa [hkf] using hJkv () m rfl)
      · refine jnz_ne_t hfk0 ?_
        have hfkNe : fk.toNat ≠ 0 := fun h => hfk0 (BitVec.eq_of_toNat_eq h)
        have hkt : keepVB = true := by
          dsimp only [keepVB]; rw [hct, decide_eq_true hfkNe]; rfl
        exact hJkv2 _ _ (by simpa [hkt] using hJkv () m rfl)

theorem lkCanLeafFull_tz_wp
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec) (hmpzB : LkHeapMpzBounded H)
    {L : Cont lkCanInnerTs} {baseAtoms : List LkCanAtomRec} {rootL : LkLevel}
    {fr : LkCanonFrame} {rest : List LkCanonFrame}
    {al nl pl top fu fk emitV : BitVec 64} {emitC isIMaxV : BitVec 32}
    {emitNm? : Option LkName} {imaxU? : Option LkLevel}
    (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H)
    (hws : b.stkWords = lkCanonFramesWords rest) (htop : top.toNat = rest.length)
    (hsCap : top.toNat + 2 ≤ b.stkCap.toNat)
    (hal : al.toNat = b.atomRecs.length) (hnl : nl.toNat = b.nameRecs.length)
    (hpl : pl.toNat = b.pathRecs.length) (hfkLt : fk.toNat < 2 ^ 63)
    (hrestWf : ∀ f ∈ rest, lkCanFrameWfTz f H)
    (hbase : b.atomRecs.take baseAtoms.length = baseAtoms)
    (heval : lkCanonEvalFrames (fr :: rest) (b.pathRecs.map Prod.fst)
        (b.atomRecs.map LkCanAtomRec.atom) =
      baseAtoms.map LkCanAtomRec.atom ++ lkCanonExpand rootL [] 0 [])
    (hemV : lkCanLeafPreTz H fr fu fk emitV emitC isIMaxV emitNm? imaxU?)
    (hm : lkCanMemTz b rt H ext F m)
    (ih : ∀ (st' : LkCanLoopSt) m',
      st'.meas < 1 + (fr.work + lkCanonStackWork rest) →
      lkCanLoopInvTz st' H ext baseAtoms rootL → lkCanMemTz st'.b rt H ext F m' → L st'.proj m') :
    wp Γ Q X (eCanLeafBody rt pool L b.stkCap b.pathCap b.atomCap b.nameCap b.stkPtr b.pathPtr
      b.atomPtr b.namePtr al nl pl top fu fk emitV 0#32 emitC isIMaxV) m := by
  have hplLe : pl.toNat ≤ 0x01000000 := by
    have h1 := hRaw.2.2.2.2.2.2.2.2.1; have h2 := hRaw.2.2.2.2.2.2.2.2.2.2.1; omega
  have hOomStep : ∀ (b1 : LkCanBufSt) m1, b1.RawInv ext → lkCanNamesWfTz b1 H →
      b1.stkWords = lkCanonFramesWords rest → b1.atomRecs.length = al.toNat →
      b1.nameRecs.length = nl.toNat → b1.pathRecs.length = pl.toNat →
      lkCanMemTz b1 rt H ext F m1 →
      L (b1.stkCap, b1.pathCap, b1.atomCap, b1.nameCap, b1.stkPtr, b1.pathPtr, b1.atomPtr,
        b1.namePtr, al, nl, 1#32, pl, top, ()) m1 := fun b1 m1 hR1 hN1 hsw1 ha1 hn1 hp1 hm1 =>
    ih ⟨b1, rest, al, nl, pl, top, 1#32⟩ m1
      (by simp only [LkCanLoopSt.meas, show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]; omega)
      ⟨hR1, hN1, ha1.symm, hn1.symm, hp1.symm, htop, hsw1, Or.inr rfl, fun h => by cases h⟩ hm1
  let inPathVal : BitVec 32 := lkCanInPathVal (b.pathRecs.map Prod.fst) emitNm?
  let emitCVal : BitVec 32 := lkCanEmitCVal (b.pathRecs.map Prod.fst) emitNm?
  refine wp_join_state (ts := [i32, i32]) (α := Unit) (fun _ => (emitCVal, inPathVal, ()))
    (fun _ m1 => m1 = m)
    (fun _ _ m1 hm1 => by
      subst hm1
      refine wp_join_state (ts := [i64, i64, i32]) (α := LkCanBufSt)
        (fun ba => (ba.atomCap, ba.atomPtr, 0#32, ()))
        (fun ba ma => ba.RawInv ext ∧ lkCanNamesWfTz ba H ∧ lkCanMemTz ba rt H ext F ma ∧
          ba.stkCap = b.stkCap ∧ ba.stkPtr = b.stkPtr ∧ ba.stkWords = b.stkWords ∧
          ba.pathCap = b.pathCap ∧ ba.pathPtr = b.pathPtr ∧ ba.pathRecs = b.pathRecs ∧
          ba.atomRecs = b.atomRecs ∧ ba.nameCap = b.nameCap ∧ ba.namePtr = b.namePtr ∧
          ba.nameRecs = b.nameRecs ∧ al.toNat + 2 ≤ ba.atomCap.toNat)
        (fun _ ba ma ⟨hRa, hNa, hma, hsca, hspa, hswa, hpca, hppa, hpra, hara, hnca, hnpa,
            hnra, haCap⟩ => by
          dsimp only [Blocks.get, Prod.fst, Prod.snd]
          have hpl2 : (pl <<< (1 : Nat)).toNat = 2 * pl.toNat := bv64_shl1 (c := pl) hplLe
          have hextra : ((pl <<< (1 : Nat)) + (1 : BitVec 64)).toNat = 2 * pl.toNat + 1 := by
            rw [bv64_add1 (by rw [hpl2]; omega), hpl2]
          have hlim : ((67108864 : BitVec 64) - ((pl <<< (1 : Nat)) + (1 : BitVec 64))).toNat =
              67108864 - (2 * pl.toNat + 1) := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hextra]; change _ ≤ 67108864; omega),
              show (67108864 : BitVec 64).toNat = 67108864 from rfl, hextra]
          apply FC.Head.head_wp_op2_shl_imm (c := 1) rfl rfl
          apply FC.Head.head_wp_op2_add rfl rfl
          apply FC.Head.head_wp_op2_sub rfl rfl
          apply FC.Head.head_wp_cmp_ugt rfl rfl
          by_cases hlimGt : 67108864 - (2 * pl.toNat + 1) < nl.toNat
          · refine jnz_t (by
              change ((67108864 : BitVec 64) - ((pl <<< (1 : Nat)) + (1 : BitVec 64))).ult nl = true
              exact bv64_ult_t (by rw [hlim]; exact hlimGt)) ?_
            apply FC.Head.head_wp_jump rfl rfl
            have := hOomStep ba ma hRa hNa (by rw [hswa, hws]) (by rw [hara, hal])
              (by rw [hnra, hnl]) (by rw [hpra, hpl]) hma
            simpa [hsca, hspa, hpca, hppa, hnca, hnpa] using this
          · refine jnz_f (by
              change ((67108864 : BitVec 64) -
                ((pl <<< (1 : Nat)) + (1 : BitVec 64))).ult nl = false
              exact bv64_ult_f (by rw [hlim]; exact hlimGt)) ?_
            apply FC.Head.head_wp_op2_add rfl rfl
            have hneed : (nl + ((pl <<< (1 : Nat)) + (1 : BitVec 64))).toNat =
                nl.toNat + (2 * pl.toNat + 1) := by
              rw [BitVec.toNat_add, hextra, Nat.mod_eq_of_lt (by omega)]
            refine wp_join_state (ts := [i64, i64, i32]) (α := LkCanBufSt)
              (fun bn => (bn.nameCap, bn.namePtr, 0#32, ()))
              (fun bn mn => bn.RawInv ext ∧ lkCanNamesWfTz bn H ∧ lkCanMemTz bn rt H ext F mn ∧
                bn.stkCap = b.stkCap ∧ bn.stkPtr = b.stkPtr ∧ bn.stkWords = b.stkWords ∧
                bn.pathCap = b.pathCap ∧ bn.pathPtr = b.pathPtr ∧ bn.pathRecs = b.pathRecs ∧
                bn.atomCap = ba.atomCap ∧ bn.atomPtr = ba.atomPtr ∧ bn.atomRecs = b.atomRecs ∧
                bn.nameRecs = b.nameRecs ∧ nl.toNat + (2 * pl.toNat + 1) ≤ bn.nameCap.toNat)
              (fun _ bn mn ⟨hRn, hNn, hmn, hscn, hspn, hswn, hpcn, hppn, hprn, hacn, hapn, harn,
                  hnrn, hnCap⟩ => by
                dsimp only [Blocks.get, Prod.fst, Prod.snd]
                refine wp_join_state (ts := [i64, i64, i32]) (α := LkCanBufSt)
                  (fun bp => (bp.pathCap, bp.pathPtr, 0#32, ()))
                  (fun bp mp => bp.RawInv ext ∧ lkCanNamesWfTz bp H ∧ lkCanMemTz bp rt H ext F mp ∧
                    bp.stkCap = b.stkCap ∧ bp.stkPtr = b.stkPtr ∧ bp.stkWords = b.stkWords ∧
                    bp.pathRecs = b.pathRecs ∧ bp.atomCap = ba.atomCap ∧ bp.atomPtr = ba.atomPtr ∧
                    bp.atomRecs = b.atomRecs ∧ bp.nameCap = bn.nameCap ∧ bp.namePtr = bn.namePtr ∧
                    bp.nameRecs = b.nameRecs ∧ pl.toNat + 1 ≤ bp.pathCap.toNat)
                  (fun _ bp mp ⟨hRp, hNp, hmp, hscp, hspp, hswp, hprp, hacp, happ, harp, hncp,
                      hnpp, hnrp, hpCap⟩ => by
                    simp only [Blocks.get_here]; rw [← happ, ← hnpp]
                    refine lkCanEmitC_tz_wp (b := bp) (fk := fk) (pathLen := pl) (atomLen := al)
                      (nameLen := nl) (emitC := emitCVal) hRp hNp hfkLt (by rw [hprp, hpl])
                      (by rw [harp, hal]) (by rw [hnrp, hnl]) (by rw [hacp]; exact haCap)
                      (by rw [hncp]; exact hnCap) hmp
                      fun b1 al1 nl1 m1 hR1 hN1 hm1 hsc1 hsp1 _ hsw1 _ hpc1 hpp1 _ hpr1 _
                        hac1 hap1 _ hnc1 hnp1 _ hal1 hnl1 haCap1 hnCap1 htk1 hwa1 => ?_
                    have hemV' : lkCanEmitVRealTz H emitV emitNm? := by
                      cases emitNm? <;> cases imaxU? <;> exact hemV.1
                    have hinP' : lkCanEmitVInPath (b1.pathRecs.map Prod.fst) inPathVal emitNm? := by
                      cases emitNm? <;>
                        simp [lkCanEmitVInPath, inPathVal, lkCanInPathVal, hpr1, hprp]
                    have himU' : lkCanEmitVIMaxTz H fu fk isIMaxV emitNm? imaxU? := by
                      cases emitNm? with
                      | none =>
                        dsimp only [lkCanLeafPreTz] at hemV
                        rw [hemV.2.2.2.1]; exact hemV.2.2.1
                      | some nm =>
                        cases imaxU? with
                        | none => exact hemV.2.2.1
                        | some u => exact ⟨hemV.2.2.1, rfl, hemV.2.2.2.1, hemV.2.2.2.2.1⟩
                    rw [show b.stkPtr = b1.stkPtr by rw [hsp1, hspp], ← hpp1, ← hap1, ← hnp1]
                    refine lkCanEmitV_tz_wp (b := b1) (fu := fu) (fk := fk) (emitV := emitV)
                      (pathLen := pl) (stkTop := top) (atomLen := al1) (nameLen := nl1)
                      (inPath := inPathVal) (isIMaxV := isIMaxV) (rest := rest)
                      (emitNm? := emitNm?) (imaxU? := imaxU?)
                      hR1 hN1 (by rw [hsw1, hswp, hws]) htop hfkLt
                      (by rw [hpr1, hprp, hpl]) hal1.symm hnl1.symm
                      (by rw [hsc1, hscp]; exact hsCap) (by rw [hpc1]; exact hpCap)
                      haCap1 hnCap1 hemV' hinP' himU' hm1
                      fun b2 frs2 al2 nl2 pl2 top2 m2 hR2 hN2 hm2 hC2 hal2 hnl2 hpl2
                        htop2 hsw2 hwf2 htk2 hres2 => ?_
                    apply FC.Head.head_wp_jump rfl rfl
                    have hbase2 : b2.atomRecs.take baseAtoms.length = baseAtoms := by
                      have hleB : baseAtoms.length ≤ b.atomRecs.length := by
                        have := congrArg List.length hbase; simp [List.length_take] at this; omega
                      have hleB1 : baseAtoms.length ≤ b1.atomRecs.length := by
                        have := congrArg List.length htk1; simp [List.length_take, harp] at this
                        omega
                      have h1 : b2.atomRecs.take baseAtoms.length =
                          b1.atomRecs.take baseAtoms.length := by
                        have := congrArg (List.take baseAtoms.length) htk2
                        rwa [List.take_take, Nat.min_eq_left hleB1] at this
                      have h2 : b1.atomRecs.take baseAtoms.length =
                          bp.atomRecs.take baseAtoms.length := by
                        have := congrArg (List.take baseAtoms.length) htk1
                        rwa [List.take_take, Nat.min_eq_left (by rw [harp]; exact hleB)] at this
                      rw [h1, h2, harp, hbase]
                    have hwfAll : ∀ f ∈ frs2, lkCanFrameWfTz f H := fun f hf => by
                      rcases hwf2 f hf with h1 | h2
                      · exact hrestWf f h1
                      · exact h2
                    have hsemAndMeas :
                        lkCanonStackWork frs2 < fr.work + lkCanonStackWork rest ∧
                        lkCanonEvalFrames frs2 (b2.pathRecs.map Prod.fst)
                            (b2.atomRecs.map LkCanAtomRec.atom) =
                          baseAtoms.map LkCanAtomRec.atom ++ lkCanonExpand rootL [] 0 [] := by
                      cases emitNm? with
                      | none =>
                        dsimp only [lkCanLeafPreTz] at hemV; dsimp only [lkCanEmitVRes] at hres2
                        rcases hemV with ⟨_, _, _, _, hfr⟩; rcases hres2 with ⟨rfl, hpr2, har2⟩
                        have hecT : (emitCVal != 0#32) = true := by
                          simp [emitCVal, lkCanEmitCVal]
                        rw [hecT, ite_eq_left rfl, hprp, harp] at hwa1
                        refine ⟨?_, ?_⟩
                        · rcases hfr with ⟨l, rfl, rfl⟩ | ⟨u, v, vp, rfl, rfl⟩ <;>
                            simp [LkCanonFrame.work, lkCanonLevelWork, lkCanonIMaxWork]
                        · rw [har2, hwa1, hpr2, hpr1, hprp]
                          rcases hfr with ⟨l, rfl, rfl⟩ | ⟨u, v, vp, rfl, rfl⟩
                          · simpa [lkCanonEvalFrames] using heval
                          · simpa [lkCanonEvalFrames] using heval
                      | some nm =>
                        cases imaxU? with
                        | none =>
                          dsimp only [lkCanLeafPreTz] at hemV; dsimp only [lkCanEmitVRes] at hres2
                          rcases hemV with ⟨_, _, _, l, rfl, hl⟩
                          rcases hres2 with ⟨rfl, hpr2, har2⟩
                          refine ⟨by rcases hl with rfl | rfl <;>
                            simp [LkCanonFrame.work, lkCanonLevelWork], ?_⟩
                          rw [hpr2, hpr1, hprp, har2, hpr1, hprp, hwa1, hprp, harp]
                          have hEmitEq : (let path := b.pathRecs.map Prod.fst
                              if path.contains nm then
                                if fk.toNat = 0 then
                                  (if emitCVal != 0#32 then lkCanonAddConst fk.toNat path
                                    (b.atomRecs.map LkCanAtomRec.atom)
                                   else b.atomRecs.map LkCanAtomRec.atom)
                                else (if emitCVal != 0#32 then lkCanonAddConst fk.toNat path
                                    (b.atomRecs.map LkCanAtomRec.atom)
                                   else b.atomRecs.map LkCanAtomRec.atom) ++
                                  [⟨some nm, fk.toNat, path⟩]
                              else (if emitCVal != 0#32 then lkCanonAddConst fk.toNat path
                                  (b.atomRecs.map LkCanAtomRec.atom)
                                 else b.atomRecs.map LkCanAtomRec.atom) ++
                                [⟨some nm, fk.toNat, path ++ [nm]⟩]) =
                              lkCanonEmitVar nm fk.toNat (b.pathRecs.map Prod.fst)
                                (b.atomRecs.map LkCanAtomRec.atom) := by
                            dsimp only [emitCVal, lkCanEmitCVal]
                            by_cases hct : (b.pathRecs.map Prod.fst).contains nm = true
                            · simp only [lkCanonEmitVar, hct, ↓reduceIte, bne_self_eq_false,
                                Bool.false_eq_true]
                            · simp only [lkCanonEmitVar, hct, Bool.false_eq_true, ↓reduceIte,
                                show (1#32 != 0#32) = true from rfl]
                          rw [hEmitEq]
                          rcases hl with rfl | rfl <;> simpa [lkCanonEvalFrames] using heval
                        | some u =>
                          dsimp only [lkCanLeafPreTz] at hemV; dsimp only [lkCanEmitVRes] at hres2
                          rcases hemV with ⟨_, _, _, _, _, v, vp, rfl, hv⟩
                          rcases hres2 with ⟨har2, hrest2⟩
                          rw [hpr1, hprp, hwa1, hprp, harp] at har2
                          have hEmitEq : b2.atomRecs.map LkCanAtomRec.atom =
                              lkCanonEmitVar nm fk.toNat (b.pathRecs.map Prod.fst)
                                (b.atomRecs.map LkCanAtomRec.atom) := by
                            rw [har2]; dsimp only [emitCVal, lkCanEmitCVal]
                            by_cases hct : (b.pathRecs.map Prod.fst).contains nm = true
                            · simp only [lkCanonEmitVar, hct, ↓reduceIte, bne_self_eq_false,
                                Bool.false_eq_true]
                            · simp only [lkCanonEmitVar, hct, Bool.false_eq_true, ↓reduceIte,
                                show (1#32 != 0#32) = true from rfl]
                          rw [hpr1, hprp] at hrest2
                          cases hct : (b.pathRecs.map Prod.fst).contains nm with
                          | true =>
                            rw [hct] at hrest2; simp only [↓reduceIte] at hrest2
                            rcases hrest2 with ⟨rfl, hp2Eq⟩
                            refine ⟨by rcases hv with rfl | rfl <;>
                              simp [lkCanonStackWork, LkCanonFrame.work, lkCanonIMaxWork], ?_⟩
                            rw [hp2Eq, hEmitEq]
                            rcases hv with rfl | rfl <;>
                              (simp only [lkCanonEvalFrames, lkCanonExpandIMax_param,
                                lkCanonExpandIMax_mvar, hct, ↓reduceIte] at heval ⊢; exact heval)
                          | false =>
                            rw [hct] at hrest2; simp only [Bool.false_eq_true, ↓reduceIte] at hrest2
                            rcases hrest2 with ⟨rfl, hp2Eq⟩
                            refine ⟨by rcases hv with rfl | rfl <;>
                              (simp [lkCanonStackWork, LkCanonFrame.work, lkCanonIMaxWork]; omega),
                              ?_⟩
                            rw [hp2Eq, hEmitEq]
                            have hdl : (b.pathRecs.map Prod.fst ++ [nm]).dropLast =
                                b.pathRecs.map Prod.fst := by simp
                            rcases hv with rfl | rfl <;>
                              (simp only [lkCanonEvalFrames, lkCanonExpandIMax_param,
                                lkCanonExpandIMax_mvar, hct, Bool.false_eq_true, ↓reduceIte,
                                hdl] at heval ⊢; exact heval)
                    have hih := ih ⟨b2, frs2, al2, nl2, pl2, top2, 0#32⟩ m2
                      (by simp only [LkCanLoopSt.meas, ↓reduceIte]; omega)
                      ⟨hR2, hN2, hal2, hnl2, hpl2, htop2, hsw2, Or.inl rfl,
                       fun _ => ⟨hwfAll, hbase2, hsemAndMeas.2⟩⟩ hm2
                    rcases hC2 with ⟨hsc2, hsp2, hpc2, hpp2, hac2, hap2, hnc2, hnp2⟩
                    simpa [LkCanLoopSt.proj, hsc2, hsp2, hpc2, hpp2, hac2, hap2, hnc2, hnp2,
                      hsc1, hsp1, hpc1, hpp1, hac1, hap1, hnc1, hnp1, hscp, hspp, hacp, happ,
                      hncp, hnpp] using hih)
                  fun Jp hJp => ?_
                dsimp only [Prod.fst, Prod.snd]; rw [← hpcn, ← hppn]
                exact lkCanGrowPath_tz_wp (b := bn) hRealloc (pathLen := pl)
                  (onOom := Expr.jump L (Arg.var b.stkCap, Arg.var bn.pathCap, Arg.var ba.atomCap,
                    Arg.var bn.nameCap, Arg.var b.stkPtr, Arg.var bn.pathPtr, Arg.var ba.atomPtr,
                    Arg.var bn.namePtr, Arg.var al, Arg.var nl, Arg.imm 1, Arg.var pl,
                    Arg.var top, ()))
                  (onOk := fun pc pp => Expr.jump Jp (Arg.var pc, Arg.var pp, Arg.var 0#32, ()))
                  hRn (by rw [hprn, hpl]) hmn
                  (fun m' hm' => by
                    apply FC.Head.head_wp_jump rfl rfl
                    have := hOomStep bn m' hRn hNn (by rw [hswn, hws]) (by rw [harn, hal])
                      (by rw [hnrn, hnl]) (by rw [hprn, hpl]) hm'
                    simpa [hscn, hspn, hacn, hapn] using this)
                  (fun bp mp hRp h1 h2 h3 h4 h5 hprp h7 h8 h9 harp h11 h12 h13 h14 hnrp h16
                      hpCap _ hmp => by
                    apply FC.Head.head_wp_jump rfl rfl
                    exact hJp bp mp ⟨hRp, by rwa [lkCanNamesWfTz, hprp, hnrp, harp], hmp,
                      by rw [h1, hscn], by rw [h2, hspn], by rw [h4, hswn],
                      by rw [hprp, hprn], by rw [h7, hacn], by rw [h8, hapn],
                      by rw [harp, harn], h12, h13, by rw [hnrp, hnrn], hpCap⟩))
              fun Jn hJn => ?_
            dsimp only [Prod.fst, Prod.snd]; rw [← hnca, ← hnpa]
            exact lkCanGrowNamesInner_tz_wp (b := ba) hRealloc (pathLen := pl) (nameLen := nl)
              (needN := nl + ((pl <<< (1 : Nat)) + (1 : BitVec 64)))
              (onOom := Expr.jump L (Arg.var b.stkCap, Arg.var b.pathCap, Arg.var ba.atomCap,
                Arg.var ba.nameCap, Arg.var b.stkPtr, Arg.var b.pathPtr, Arg.var ba.atomPtr,
                Arg.var ba.namePtr, Arg.var al, Arg.var nl, Arg.imm 1, Arg.var pl,
                Arg.var top, ()))
              (onOk := fun nc np => Expr.jump Jn (Arg.var nc, Arg.var np, Arg.var 0#32, ()))
              hRa (by rw [hpra, hpl]) (by rw [hnra, hnl]) hneed (by omega) hma
              (fun m' hm' => by
                apply FC.Head.head_wp_jump rfl rfl
                have := hOomStep ba m' hRa hNa (by rw [hswa, hws]) (by rw [hara, hal])
                  (by rw [hnra, hnl]) (by rw [hpra, hpl]) hm'
                simpa [hsca, hspa, hpca, hppa] using this)
              (fun bn mn hRn h1 h2 h3 h4 h5 h6 h7 h8 hprn h10 h11 h12 h13 harn h15 hnrn hnCap _
                  hmn => by
                apply FC.Head.head_wp_jump rfl rfl
                exact hJn bn mn ⟨hRn, by rwa [lkCanNamesWfTz, hprn, hnrn, harn], hmn,
                  by rw [h1, hsca], by rw [h2, hspa], by rw [h4, hswa],
                  by rw [h6, hpca], by rw [h7, hppa], by rw [hprn, hpra],
                  h11, h12, by rw [harn, hara], by rw [hnrn, hnra], hnCap⟩))
        fun Ja hJa => ?_
      dsimp only [Prod.fst, Prod.snd]
      exact lkCanGrowAtoms_tz_wp (b := b) hRealloc (atomLen := al)
        (onOom := Expr.jump L (Arg.var b.stkCap, Arg.var b.pathCap, Arg.var b.atomCap,
          Arg.var b.nameCap, Arg.var b.stkPtr, Arg.var b.pathPtr, Arg.var b.atomPtr,
          Arg.var b.namePtr, Arg.var al, Arg.var nl, Arg.imm 1, Arg.var pl, Arg.var top, ()))
        (onOk := fun ac ap => Expr.jump Ja (Arg.var ac, Arg.var ap, Arg.var 0#32, ()))
        hRaw hal.symm hm
        (fun m' hm' => by
          apply FC.Head.head_wp_jump rfl rfl
          exact hOomStep b m' hRaw hNWf hws hal.symm hnl.symm hpl.symm hm')
        (fun ba ma hRa h1 h2 h3 h4 h5 h6 h7 h8 hpra h10 hara h12 h13 h14 hnra h16 haCap _ hma => by
          apply FC.Head.head_wp_jump rfl rfl
          exact hJa ba ma ⟨hRa, by rwa [lkCanNamesWfTz, hpra, hnra, hara], hma,
            h1, h2, h4, h6, h7, hpra, hara, h12, h13, hnra, haCap⟩))
    fun Jip hJip => ?_
  apply FC.Head.head_wp_cmp_ne rfl rfl
  cases emitNm? with
  | none =>
    dsimp only [lkCanLeafPreTz] at hemV
    refine jnz_f (by dsimp only [Arg.val]; rw [hemV.1]; decide) ?_
    apply FC.Head.head_wp_jump rfl rfl
    simpa [emitCVal, inPathVal, lkCanEmitCVal, lkCanInPathVal, hemV.2.1] using hJip () m rfl
  | some nm =>
    have hnmR : LiveNameIn H emitV nm ∧ emitC = 0#32 := by
      cases imaxU? <;> exact ⟨hemV.1, hemV.2.1⟩
    refine jnz_t (by dsimp only [Arg.val]; simp [liveNameIn_ne_zero_tz hnmR.1]) ?_
    refine lkCanInPath_tz_wp hNEq hmpzB
      (onDone := fun inP _ =>
        Expr.group (sig := [[i32]]) (fun _Jec =>
          Blocks.cons (fun pec => Expr.jump Jip (Arg.var pec.1, Arg.var inP, ())) Blocks.nil)
          fun Jec =>
        nCmp32 CmpOp.eq (Arg.var inP) (Arg.imm 0) fun cip =>
        Expr.jnz (Arg.var cip) (Expr.jump Jec.1 (Arg.imm 1, ()))
          (Expr.jump Jec.1 (Arg.var emitC, ())))
      hRaw hNWf hpl.symm hnmR.1 hm fun _ => ?_
    refine wp_join_state1 (t := i32) (α := Unit) (fun _ => emitCVal) (fun _ m1 => m1 = m)
      (fun _ _ m1 hm1 => by
        subst hm1; apply FC.Head.head_wp_jump rfl rfl
        simpa [inPathVal, lkCanInPathVal] using hJip () m1 rfl)
      fun Jec hJec => ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    cases hct : (b.pathRecs.map Prod.fst).contains nm with
    | true =>
      refine jnz_f (by dsimp only [Arg.val]; simp) ?_
      apply FC.Head.head_wp_jump rfl rfl
      have h := hJec () m rfl
      dsimp only [emitCVal, lkCanEmitCVal] at h; rw [hct, ite_eq_left rfl] at h
      simpa [hnmR.2] using h
    | false =>
      refine jnz_t (by dsimp only [Arg.val]; simp) ?_
      apply FC.Head.head_wp_jump rfl rfl
      have h := hJec () m rfl
      dsimp only [emitCVal, lkCanEmitCVal] at h; rw [hct, ite_eq_right (by decide)] at h
      exact h

end LeafStepsTz

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkCanFrameWfTz
#assert_std3 lkCanLoopInvTz
#assert_std3 lkCanBuf_pushStk1_tz_wp
#assert_std3 lkCanBuf_pushStk2_tz_wp
#assert_std3 lkCanBuf_pushAtom_tz_wp
#assert_std3 lkCanBuf_pushName_tz_wp
#assert_std3 lkCanBuf_pushPath_tz_wp
#assert_std3 lkCanBuf_popStk_tz
#assert_std3 lkCanBuf_popPath_tz
#assert_std3 lkCanBuf_resetPass_tz_wp
#assert_std3 lkCanGrowNamesInner_tz_wp
#assert_std3 lkCanEmitVRealTz
#assert_std3 lkCanEmitVIMaxTz
#assert_std3 lkCanLeafPreTz
#assert_std3 lkCanEmitC_tz_wp
#assert_std3 lkCanEmitV_tz_wp
#assert_std3 lkCanLeafFull_tz_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpCanonStep
