/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlGeqCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpGeqCore
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalLoop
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
# Wave-E6 Inclusive-MPZ `lk_level_is_geq` (`SingleFile/UnivMpzBoundLeLvlGeq`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) real compiled C0 WP proof of
Lean `4.38.0` `Core/Level.lean:lk_level_is_geq` (including the full `Level.Canonical` fallback)
on `LkTwoZoneExtInv` + exact `LkTempState` with:
- **ZERO `LkBaseWorld`**
- **ZERO `lkLevelSize < 2^60` precondition** (`structDepth < 2^60 < 2^63` comes free from
  `LkHeapAlign16`!)
- **Exact temporary-handle RC balance (`T' = T` on EVERY branch including OOM!)**.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlGeq

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel (lkLevelTag)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2 (lkLevelEqSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalDom
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalStep
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormSub
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpCanonDom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpCanonStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlDec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNormSub1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpGeqCore
  (lkTwoZoneExt_level_succ_arg_ro lkTwoZoneExt_level_max_lhs_ro lkTwoZoneExt_level_max_rhs_ro
   lkTwoZoneExt_level_imax_lhs_ro lkTwoZoneExt_level_imax_rhs_ro
   lkTwoZoneExt_level_param_name_ro lkTwoZoneExt_level_mvar_name_ro)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlGeqCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlCanon
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLvlGeq leaked arch imports: {arch.toList}"

private abbrev nBin32CL (op : OpCode [i32, i32] [i32]) (a b : Arg Val i32)
    {rs : List Ty} (k : BitVec 32 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32, i32], code := op, args := (a, b, ()) } fun p => k p.1

private theorem wp_blocks_get_here_cl {Γ : Env} {rs ts : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {bs : Blocks Val Cont rs sig} {xs : Tup Val ts}
    (h : wp Γ Q X (b xs) m) :
    wp Γ Q X (Blocks.get (Blocks.cons b bs) .here xs) m := h

private abbrev lkCanOuterTsCL : List Ty :=
  [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i32, i32]

/-! ## 1. Stack Push Helpers & Dispatch (`fkind = 0`, `fkind = 1`, `InnerLoop`) -/

section StkPushHelpersTz
variable {Γ : Env} {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
  {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}

private theorem bv64_shl2_add_cl {x : BitVec 64} {j : Nat} (hx : x.toNat ≤ 0x01000002)
    (hj : j ≤ 7) : ((x <<< (2 : Nat)) + BitVec.ofNat 64 j).toNat = 4 * x.toNat + j := by
  have hsh : (x <<< (2 : Nat)).toNat = 4 * x.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_add, hsh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem push1Word_cl {base idx : BitVec 64} {w : Arg Val i64}
    {ws : List (BitVec 64)} {tail : List UInt8} {R : Mem 64 → Prop} {k : Expr Val Cont [i32]}
    (hlen : ws.length = idx.toNat) (h8 : 8 ≤ tail.length)
    (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes base (bytes64 ws ++ tail) ⋆ R) m)
    (hk : ∀ m', (bytes base (bytes64 (ws ++ [w.val]) ++ tail.drop 8) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (nStIdx8 (Arg.var base) (Arg.var idx) w k) m := by
  apply FC.Head.head_wp_op2_mul rfl rfl; apply FC.Head.head_wp_op2_add rfl rfl
  obtain ⟨hok, hst⟩ := lkU64Push1 (stk := base) (top := idx) (w := w.val) hlen h8 hfit hm
    (Q := fun m' => (bytes base (bytes64 (ws ++ [w.val]) ++ tail.drop 8) ⋆ R) m') (fun _ h => h)
  exact ⟨by simpa [Arg.val] using hok, hk _ (by simpa [Arg.val] using hst)⟩

private theorem push1Add1_cl {base idx fk : BitVec 64}
    {ws : List (BitVec 64)} {tail : List UInt8} {R : Mem 64 → Prop} {k : Expr Val Cont [i32]}
    (hlen : ws.length = idx.toNat) (h8 : 8 ≤ tail.length)
    (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes base (bytes64 ws ++ tail) ⋆ R) m)
    (hk : ∀ m', (bytes base (bytes64 (ws ++ [fk + 1#64]) ++ tail.drop 8) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (nStIdx8Add1 (Arg.var base) (Arg.var idx) (Arg.var fk) k) m := by
  apply FC.Head.head_wp_op2_mul rfl rfl; apply FC.Head.head_wp_op2_add rfl rfl
  apply FC.Head.head_wp_op2_add rfl rfl
  obtain ⟨hok, hst⟩ := lkU64Push1 (stk := base) (top := idx) (w := fk + 1#64) hlen h8 hfit hm
    (Q := fun m' => (bytes base (bytes64 (ws ++ [fk + 1#64]) ++ tail.drop 8) ⋆ R) m') (fun _ h => h)
  exact ⟨by simpa [Arg.val] using hok, hk _ (by simpa [Arg.val] using hst)⟩

private theorem push1Get_cl (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    {base idx obj : BitVec 64} {fld : BitVec 32} {P : BitVec 64 → Prop}
    {ws : List (BitVec 64)} {tail : List UInt8} {ext4 : AllocMap} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i32]}
    (hlen : ws.length = idx.toNat) (h8 : 8 ≤ tail.length)
    (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes base (bytes64 ws ++ tail) ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext4 ⋆ R)) m)
    (hcall : ∀ (Q' : Post [i64]), (∀ v, P v → Q' (v, ()) m) → lkCtorGetSpec (obj, fld, ()) m Q' X)
    (hk : ∀ v m', P v → (bytes base (bytes64 (ws ++ [v]) ++ tail.drop 8) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext4 ⋆ R)) m' → wp Γ Q X k m') :
    wp Γ Q X (nStIdx8Get (Arg.var base) (Arg.var idx) (Arg.var obj) fld k) m := by
  apply FC.Head.head_wp_op2_mul rfl rfl; apply FC.Head.head_wp_op2_add rfl rfl
  refine wpCall hGet <| hcall _ fun v hv => ?_
  obtain ⟨hok, hst⟩ := lkU64Push1 (stk := base) (top := idx) (w := v) hlen h8 hfit hm
    (Q := fun m' => (bytes base (bytes64 (ws ++ [v]) ++ tail.drop 8) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext4 ⋆ R)) m') (fun _ h => h)
  exact ⟨by simpa [Arg.val] using hok, hk v _ hv (by simpa [Arg.val] using hst)⟩

private theorem stkMem_unpack_cl {b : LkCanBufSt} (hm : lkCanMemTz b rt H ext F m) :
    (bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
        (bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F))) m := by
  unfold lkCanMemTz at hm; fperm hm

private theorem stkMem_repack1_cl {b : LkCanBufSt} {fr : LkCanonFrame} {rest : List LkCanonFrame}
    {w0 w1 w2 w3 : BitVec 64} {m' : Mem 64}
    (hRaw : b.RawInv ext) (hws : b.stkWords = lkCanonFramesWords rest)
    (hcap : rest.length + 1 ≤ b.stkCap.toNat) (hfw : fr.words = [w0, w1, w2, w3])
    (hm' : (bytes b.stkPtr (bytes64 ((((b.stkWords ++ [w0]) ++ [w1]) ++ [w2]) ++ [w3]) ++
      (((b.stkTail.drop 8).drop 8).drop 8).drop 8) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
        (bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F))) m') :
    let b' : LkCanBufSt :=
      { b with stkWords := lkCanonFramesWords (fr :: rest), stkTail := b.stkTail.drop 32 }
    b'.RawInv ext ∧ lkCanMemTz b' rt H ext F m' := by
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
  unfold lkCanMemTz LkCanBufSt.ext4; dsimp only; unfold LkCanBufSt.ext4 at hm'; fperm hm'

private theorem stkMem_repack2_cl {b : LkCanBufSt} {f1 f2 : LkCanonFrame}
    {rest : List LkCanonFrame} {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {m' : Mem 64}
    (hRaw : b.RawInv ext) (hws : b.stkWords = lkCanonFramesWords rest)
    (hcap : rest.length + 2 ≤ b.stkCap.toNat)
    (hf1 : f1.words = [a0, a1, a2, a3]) (hf2 : f2.words = [b0, b1, b2, b3])
    (hm' : (bytes b.stkPtr (bytes64 ((((((((b.stkWords ++ [a0]) ++ [a1]) ++ [a2]) ++ [a3]) ++
        [b0]) ++ [b1]) ++ [b2]) ++ [b3]) ++
      (((((((b.stkTail.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
        (bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F))) m') :
    let b' : LkCanBufSt :=
      { b with stkWords := lkCanonFramesWords (f2 :: f1 :: rest), stkTail := b.stkTail.drop 64 }
    b'.RawInv ext ∧ lkCanMemTz b' rt H ext F m' := by
  rcases hRaw with ⟨hf4, hmod, hleS, hcpS, hclS, hrgS, hrlS, htotS, hrest⟩
  have hcons : (((((((b.stkWords ++ [a0]) ++ [a1]) ++ [a2]) ++ [a3]) ++
      [b0]) ++ [b1]) ++ [b2]) ++ [b3] = lkCanonFramesWords (f2 :: f1 :: rest) := by
    rw [lkCanonFramesWords_cons, lkCanonFramesWords_cons, hws, hf1, hf2]; simp [List.append_assoc]
  have hlen0 : b.stkWords.length = 4 * rest.length := by rw [hws, lkCanonFramesWords_length]
  have hlen2 : (lkCanonFramesWords (f2 :: f1 :: rest)).length = 4 * (rest.length + 2) := by
    rw [lkCanonFramesWords_length, List.length_cons, List.length_cons]
  simp only [List.drop_drop] at hm'; rw [hcons] at hm'
  refine ⟨⟨hf4, by dsimp; rw [hlen2]; omega, by dsimp; rw [hlen2]; omega, hcpS, hclS, hrgS, hrlS,
    by dsimp; rw [hlen2, List.length_drop]; omega, hrest⟩, ?_⟩
  unfold lkCanMemTz LkCanBufSt.ext4; dsimp only; unfold LkCanBufSt.ext4 at hm'; fperm hm'

private theorem wInv_of_stk_cl {b : LkCanBufSt} {ws : List (BitVec 64)} {tl : List UInt8}
    {m1 : Mem 64}
    (hm1 : (bytes b.stkPtr (bytes64 ws ++ tl) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
        (bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F))) m1) :
    (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
      (bytes b.stkPtr (bytes64 ws ++ tl) ⋆
        (bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F))) m1 := by
  fperm hm1

end StkPushHelpersTz


private def LkCanAtomNb (a : LkCanonAtom) : Prop :=
  (∀ nm, a.var = some nm → LkNameNatsBound nm) ∧ (∀ nm ∈ a.path, LkNameNatsBound nm)

private theorem lkCanonAddConst_nb {k : Nat} {path : List LkName} {acc : List LkCanonAtom}
    (hp : ∀ nm ∈ path, LkNameNatsBound nm) (ha : ∀ a ∈ acc, LkCanAtomNb a) :
    ∀ a ∈ lkCanonAddConst k path acc, LkCanAtomNb a := by
  intro a hmem; unfold lkCanonAddConst at hmem
  split at hmem
  · exact ha a hmem
  · simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h1 | rfl
    · exact ha a h1
    · exact ⟨(fun _ h => by cases h), hp⟩

private theorem lkCanonEmitVar_nb {v : LkName} {k : Nat} {path : List LkName}
    {acc : List LkCanonAtom} (hv : LkNameNatsBound v)
    (hp : ∀ nm ∈ path, LkNameNatsBound nm) (ha : ∀ a ∈ acc, LkCanAtomNb a) :
    ∀ a ∈ lkCanonEmitVar v k path acc, LkCanAtomNb a := by
  intro a hmem; unfold lkCanonEmitVar at hmem
  split at hmem
  · split at hmem
    · exact ha a hmem
    · simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h | rfl
      · exact ha a h
      · exact ⟨fun _ he => by cases he; exact hv, hp⟩
  · have h1 := lkCanonAddConst_nb (k := k) hp ha
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h | rfl
    · exact h1 a h
    · refine ⟨fun _ he => by cases he; exact hv, fun nm hnm => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hnm
      rcases hnm with h | rfl; exact hp nm h; exact hv

private theorem lkCanonExpandPair_nb : ∀ (l : LkLevel), LkLevelNatsBound l →
    (∀ path k acc, (∀ nm ∈ path, LkNameNatsBound nm) → (∀ a ∈ acc, LkCanAtomNb a) →
      ∀ a ∈ (lkCanonExpandPair l).1 path k acc, LkCanAtomNb a) ∧
    (∀ expU, (∀ path k acc, (∀ nm ∈ path, LkNameNatsBound nm) → (∀ a ∈ acc, LkCanAtomNb a) →
      ∀ a ∈ expU path k acc, LkCanAtomNb a) →
      ∀ path k acc, (∀ nm ∈ path, LkNameNatsBound nm) → (∀ a ∈ acc, LkCanAtomNb a) →
      ∀ a ∈ (lkCanonExpandPair l).2 expU path k acc, LkCanAtomNb a)
  | .zero, _ => ⟨fun _ _ _ hp ha => lkCanonAddConst_nb hp ha,
      fun _ _ _ _ _ hp ha => lkCanonAddConst_nb hp ha⟩
  | .succ u, hu =>
    let ih := lkCanonExpandPair_nb u hu
    ⟨fun path k acc hp ha => ih.1 path (k + 1) acc hp ha,
     fun expU he path k acc hp ha => ih.1 path (k + 1) (expU path k acc) hp (he path k acc hp ha)⟩
  | .max u v, ⟨hu, hv⟩ =>
    let ih1 := lkCanonExpandPair_nb u hu
    let ih2 := lkCanonExpandPair_nb v hv
    ⟨fun path k acc hp ha => ih2.1 path k _ hp (ih1.1 path k acc hp ha),
     fun expU he path k acc hp ha =>
       ih2.2 expU he path k _ hp (ih1.2 expU he path k acc hp ha)⟩
  | .imax u v, ⟨hu, hv⟩ =>
    let ih1 := lkCanonExpandPair_nb u hu
    let ih2 := lkCanonExpandPair_nb v hv
    ⟨fun path k acc hp ha => ih2.2 _ ih1.1 path k acc hp ha,
     fun expU he path k acc hp ha =>
       ih2.2 _ ih1.1 path k _ hp (ih2.2 expU he path k acc hp ha)⟩
  | .param nm, hnm | .mvar nm, hnm =>
    ⟨fun path k acc hp ha => lkCanonEmitVar_nb hnm hp ha,
     fun expU he path k acc hp ha => by
       have ha1 := lkCanonEmitVar_nb (k := k) hnm hp ha
       dsimp only [lkCanonExpandPair]
       split
       · exact he path k _ hp ha1
       · exact he (path ++ [nm]) k _ (fun q hq => by
           simp only [List.mem_append, List.mem_singleton] at hq
           rcases hq with h | rfl; exact hp q h; exact hnm) ha1⟩

private theorem lkCanonExpand_nb {l : LkLevel} (hl : LkLevelNatsBound l) :
    ∀ a ∈ lkCanonExpand l [] 0 [], LkCanAtomNb a :=
  (lkCanonExpandPair_nb l hl).1 [] 0 [] (fun _ h => by cases h) (fun _ h => by cases h)

private theorem lkCanDispatchF0_le_wp {Γ : Env} {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {b : LkCanBufSt} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    {L : Cont lkCanInnerTs} {Jdisp : Cont [i64, i32, i64, i32]}
    {baseAtoms : List LkCanAtomRec} {rootL l : LkLevel} {rest : List LkCanonFrame}
    {al nl pl top1 fu fk : BitVec 64}
    (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H)
    (hws : b.stkWords = lkCanonFramesWords rest) (htop : top1.toNat = rest.length)
    (hsCap : top1.toNat + 2 ≤ b.stkCap.toNat)
    (hal : al.toNat = b.atomRecs.length) (hnl : nl.toNat = b.nameRecs.length)
    (hpl : pl.toNat = b.pathRecs.length)
    (hPathNb : ∀ r ∈ b.pathRecs, LkNameNatsBound r.1)
    (hlNb : LkLevelNatsBound l) (hrestNb : ∀ f ∈ rest, lkCanFrameNb f)
    (hlR : LiveLevelIn H fu l) (hfkD : fk.toNat + l.structDepth < 2 ^ 63)
    (hrestWf : ∀ f ∈ rest, lkCanFrameWfTz f H)
    (hbase : b.atomRecs.take baseAtoms.length = baseAtoms)
    (heval : lkCanonEvalFrames (.lvl l fu fk :: rest) (b.pathRecs.map Prod.fst)
        (b.atomRecs.map LkCanAtomRec.atom) =
      baseAtoms.map LkCanAtomRec.atom ++ lkCanonExpand rootL [] 0 [])
    (hm : lkCanMemTz b rt H ext F m)
    (ih : ∀ (st' : LkCanLoopSt) m',
      st'.meas < 1 + (lkCanonLevelWork l + lkCanonStackWork rest) →
      lkCanLoopInvTz st' H ext baseAtoms rootL → (st'.oom = 0#32 → lkCanLoopNb st') →
      lkCanMemTz st'.b rt H ext F m' → L st'.proj m')
    (hLeaf : ∀ (emitC : BitVec 32) (emitV : BitVec 64) (emitNm? : Option LkName),
      (∀ nm, emitNm? = some nm → LkNameNatsBound nm) →
      lkCanLeafPreTz H (.lvl l fu fk) fu fk emitV emitC 0#32 emitNm? none →
      Jdisp (top1, emitC, emitV, 0#32, ()) m) :
    wp Γ Q X (eCanDispatchF0 L Jdisp b.stkCap b.pathCap b.atomCap b.nameCap b.stkPtr b.pathPtr
      b.atomPtr b.namePtr al nl pl top1 fu fk 0#32) m := by
  have hS := hRaw.2
  have hwlen : b.stkWords.length = 4 * top1.toNat := by rw [hws, lkCanonFramesWords_length, htop]
  have hsh : (top1 <<< (2 : Nat)).toNat = 4 * top1.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have h1 := bv64_shl2_add_cl (x := top1) (j := 1) (by omega) (by decide)
  have h2 := bv64_shl2_add_cl (x := top1) (j := 2) (by omega) (by decide)
  have h3 := bv64_shl2_add_cl (x := top1) (j := 3) (by omega) (by decide)
  have h4 := bv64_shl2_add_cl (x := top1) (j := 4) (by omega) (by decide)
  have h5 := bv64_shl2_add_cl (x := top1) (j := 5) (by omega) (by decide)
  have h6 := bv64_shl2_add_cl (x := top1) (j := 6) (by omega) (by decide)
  have h7 := bv64_shl2_add_cl (x := top1) (j := 7) (by omega) (by decide)
  have htop1 : (top1 + 1#64).toNat = top1.toNat + 1 := by
    change (top1 + (1 : BitVec 64)).toNat = _; exact bv64_add1 (by omega)
  have htop2 : (top1 + 2#64).toNat = top1.toNat + 2 := by
    change (top1 + (2 : BitVec 64)).toNat = _; exact bv64_add2 (by omega)
  refine wp_join_state (ts := [i64, i32, i64]) (α := BitVec 32 × BitVec 64 × Option LkName)
    (fun st => (top1, st.1, st.2.1, ()))
    (fun ⟨ec, ev, enm⟩ m1 => m1 = m ∧
      (∀ nm, enm = some nm → LkNameNatsBound nm) ∧
      lkCanLeafPreTz H (.lvl l fu fk) fu fk ev ec 0#32 enm none)
    (fun _ ⟨ec, ev, enm⟩ m1 ⟨hm1, hnb, hpre⟩ => by
      subst hm1; simp only [Blocks.get_here]
      apply FC.Head.head_wp_jump rfl rfl; exact hLeaf ec ev enm hnb hpre)
    fun J0 hJ0 => ?_
  apply FC.Head.head_wp_op2_and rfl rfl; apply FC.Head.head_wp_cmp_ne rfl rfl
  have hmS := stkMem_unpack_cl hm; have hscIff := (liveLevelIn_zero_iff_tz hlR).2
  cases l with
  | zero =>
    have hsc : isTaggedScalar fu = true := hscIff.mpr rfl
    refine jnz_t (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    apply FC.Head.head_wp_jump rfl rfl
    exact hJ0 (1#32, 0#64, none) m ⟨rfl, (fun _ h => by cases h), rfl, rfl, rfl, rfl,
      Or.inl ⟨.zero, rfl, rfl⟩⟩
  | succ u =>
    have hsc : isTaggedScalar fu = false := by
      cases h : isTaggedScalar fu with | false => rfl | true => cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| lkTwoZoneExt_level_tag hcs (wInv_of_stk_cl hmS) hlR ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_t (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_op2_shl_imm (c := 2) rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; omega) (by omega) (by omega) hmS
      fun m1 hm1 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get_cl hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm1
      (fun Q' hQ' => lkTwoZoneExt_level_succ_arg_ro hcs (wInv_of_stk_cl hm1) hlR hQ')
      fun up m2 huR hm2 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm2 fun m3 hm3 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Add1_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm3 fun m4 hm4 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl; apply FC.Head.head_wp_jump rfl rfl
    have hfk1 : (fk + 1#64).toNat = fk.toNat + 1 := by
      change (fk + (1 : BitVec 64)).toNat = _; exact bv64_add1 (by omega)
    obtain ⟨hR', hm'⟩ := stkMem_repack1_cl hRaw hws (by omega)
      (fr := .lvl u up (fk + 1#64)) rfl (by simpa [Arg.val] using hm4)
    let b' : LkCanBufSt :=
      { b with
        stkWords := lkCanonFramesWords (.lvl u up (fk + 1#64) :: rest),
        stkTail := b.stkTail.drop 32 }
    have hih := ih ⟨b', .lvl u up (fk + 1#64) :: rest, al, nl, pl, top1 + 1#64, 0#32⟩ m4
      (by simp only [LkCanLoopSt.meas, lkCanonStackWork, LkCanonFrame.work, lkCanonLevelWork,
        ↓reduceIte]; omega)
      ⟨hR', hNWf, hal, hnl, hpl, by rw [htop1, htop]; rfl, rfl, Or.inl rfl, fun _ =>
        ⟨fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · exact ⟨huR, by simp [LkLevel.structDepth] at hfkD; rw [hfk1]; omega⟩
          · exact hrestWf f h,
         hbase, by simp only [lkCanonEvalFrames, hfk1]; simpa [lkCanonEvalFrames] using heval⟩⟩
      (fun _ => ⟨hPathNb, fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact hlNb
        · exact hrestNb f h1⟩) hm'
    simpa [LkCanLoopSt.proj, b', Arg.val] using hih
  | max u1 u2 =>
    have hsc : isTaggedScalar fu = false := by
      cases h : isTaggedScalar fu with | false => rfl | true => cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| lkTwoZoneExt_level_tag hcs (wInv_of_stk_cl hmS) hlR ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_t (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_op2_shl_imm (c := 2) rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; omega) (by omega) (by omega) hmS
      fun m1 hm1 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get_cl hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm1
      (fun Q' hQ' => lkTwoZoneExt_level_max_rhs_ro hcs (wInv_of_stk_cl hm1) hlR hQ')
      fun vp2 m2 hv2R hm2 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm2 fun m3 hm3 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm3 fun m4 hm4 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm4 fun m5 hm5 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get_cl hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm5
      (fun Q' hQ' => lkTwoZoneExt_level_max_lhs_ro hcs (wInv_of_stk_cl hm5) hlR hQ')
      fun vp1 m6 hv1R hm6 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm6 fun m7 hm7 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm7 fun m8 hm8 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl; apply FC.Head.head_wp_jump rfl rfl
    obtain ⟨hR', hm'⟩ := stkMem_repack2_cl hRaw hws (by omega)
      (f1 := .lvl u2 vp2 fk) (f2 := .lvl u1 vp1 fk) rfl rfl (by simpa [Arg.val] using hm8)
    let b' : LkCanBufSt :=
      { b with
        stkWords := lkCanonFramesWords (.lvl u1 vp1 fk :: .lvl u2 vp2 fk :: rest),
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
         hbase, by simpa [lkCanonEvalFrames] using heval⟩⟩
      (fun _ => ⟨hPathNb, fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact hlNb.1
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hlNb.2
          · exact hrestNb f h2⟩) hm'
    simpa [LkCanLoopSt.proj, b', Arg.val] using hih
  | imax u1 u2 =>
    have hsc : isTaggedScalar fu = false := by
      cases h : isTaggedScalar fu with | false => rfl | true => cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| lkTwoZoneExt_level_tag hcs (wInv_of_stk_cl hmS) hlR ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_t (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_op2_shl_imm (c := 2) rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; omega) (by omega) (by omega) hmS
      fun m1 hm1 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get_cl hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm1
      (fun Q' hQ' => lkTwoZoneExt_level_imax_lhs_ro hcs (wInv_of_stk_cl hm1) hlR hQ')
      fun vp1 m2 hv1R hm2 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get_cl hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm2
      (fun Q' hQ' => lkTwoZoneExt_level_imax_rhs_ro hcs (wInv_of_stk_cl hm2) hlR hQ')
      fun vp2 m3 hv2R hm3 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm3 fun m4 hm4 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl; apply FC.Head.head_wp_jump rfl rfl
    obtain ⟨hR', hm'⟩ := stkMem_repack1_cl hRaw hws (by omega)
      (fr := .imax u1 u2 vp1 vp2 fk) rfl (by simpa [Arg.val] using hm4)
    let b' : LkCanBufSt :=
      { b with
        stkWords := lkCanonFramesWords (.imax u1 u2 vp1 vp2 fk :: rest),
        stkTail := b.stkTail.drop 32 }
    have hih := ih ⟨b', .imax u1 u2 vp1 vp2 fk :: rest, al, nl, pl, top1 + 1#64, 0#32⟩ m4
      (by simp only [LkCanLoopSt.meas, lkCanonStackWork, LkCanonFrame.work, lkCanonLevelWork,
        ↓reduceIte]; omega)
      ⟨hR', hNWf, hal, hnl, hpl, by rw [htop1, htop]; rfl, rfl, Or.inl rfl, fun _ =>
        ⟨fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · exact ⟨hv1R, hv2R, by simp [LkLevel.structDepth] at hfkD; omega⟩
          · exact hrestWf f h,
         hbase, by simpa [lkCanonEvalFrames] using heval⟩⟩
      (fun _ => ⟨hPathNb, fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact hlNb
        · exact hrestNb f h1⟩) hm'
    simpa [LkCanLoopSt.proj, b', Arg.val] using hih
  | param nm =>
    have hsc : isTaggedScalar fu = false := by
      cases h : isTaggedScalar fu with | false => rfl | true => cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| lkTwoZoneExt_level_tag hcs (wInv_of_stk_cl hmS) hlR ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    refine wpCall hGet <| lkTwoZoneExt_level_param_name_ro hcs (wInv_of_stk_cl hmS) hlR
      fun np hnpR => ?_
    apply FC.Head.head_wp_jump rfl rfl
    exact hJ0 (0#32, np, some nm) m ⟨rfl, (fun _ h => by cases h; exact hlNb),
      hnpR, rfl, rfl, .param nm, rfl, Or.inl rfl⟩
  | mvar nm =>
    have hsc : isTaggedScalar fu = false := by
      cases h : isTaggedScalar fu with | false => rfl | true => cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| lkTwoZoneExt_level_tag hcs (wInv_of_stk_cl hmS) hlR ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    refine wpCall hGet <| lkTwoZoneExt_level_mvar_name_ro hcs (wInv_of_stk_cl hmS) hlR
      fun np hnpR => ?_
    apply FC.Head.head_wp_jump rfl rfl
    exact hJ0 (0#32, np, some nm) m ⟨rfl, (fun _ h => by cases h; exact hlNb),
      hnpR, rfl, rfl, .mvar nm, rfl, Or.inr rfl⟩

private theorem lkCanDispatchF1_le_wp {Γ : Env} {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {b : LkCanBufSt} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    {L : Cont lkCanInnerTs} {Jdisp : Cont [i64, i32, i64, i32]}
    {baseAtoms : List LkCanAtomRec} {rootL u v : LkLevel} {rest : List LkCanonFrame}
    {al nl pl top1 fu fv fk : BitVec 64}
    (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H)
    (hws : b.stkWords = lkCanonFramesWords rest) (htop : top1.toNat = rest.length)
    (hsCap : top1.toNat + 2 ≤ b.stkCap.toNat)
    (hal : al.toNat = b.atomRecs.length) (hnl : nl.toNat = b.nameRecs.length)
    (hpl : pl.toNat = b.pathRecs.length)
    (hPathNb : ∀ r ∈ b.pathRecs, LkNameNatsBound r.1)
    (huNb : LkLevelNatsBound u) (hvNb : LkLevelNatsBound v)
    (hrestNb : ∀ f ∈ rest, lkCanFrameNb f)
    (huR : LiveLevelIn H fu u) (hvR : LiveLevelIn H fv v)
    (hfkD : fk.toNat + Nat.max u.structDepth v.structDepth < 2 ^ 63)
    (hrestWf : ∀ f ∈ rest, lkCanFrameWfTz f H)
    (hbase : b.atomRecs.take baseAtoms.length = baseAtoms)
    (heval : lkCanonEvalFrames (.imax u v fu fv fk :: rest) (b.pathRecs.map Prod.fst)
        (b.atomRecs.map LkCanAtomRec.atom) =
      baseAtoms.map LkCanAtomRec.atom ++ lkCanonExpand rootL [] 0 [])
    (hm : lkCanMemTz b rt H ext F m)
    (ih : ∀ (st' : LkCanLoopSt) m',
      st'.meas < 1 + (lkCanonIMaxWork u v + lkCanonStackWork rest) →
      lkCanLoopInvTz st' H ext baseAtoms rootL → (st'.oom = 0#32 → lkCanLoopNb st') →
      lkCanMemTz st'.b rt H ext F m' → L st'.proj m')
    (hLeaf : ∀ (emitC isIMaxV : BitVec 32) (emitV : BitVec 64)
        (emitNm? : Option LkName) (imaxU? : Option LkLevel),
      (∀ nm, emitNm? = some nm → LkNameNatsBound nm) →
      (∀ u0, imaxU? = some u0 → LkLevelNatsBound u0) →
      lkCanLeafPreTz H (.imax u v fu fv fk) fu fk emitV emitC isIMaxV emitNm? imaxU? →
      Jdisp (top1, emitC, emitV, isIMaxV, ()) m) :
    wp Γ Q X (eCanDispatchF1 L Jdisp b.stkCap b.pathCap b.atomCap b.nameCap b.stkPtr b.pathPtr
      b.atomPtr b.namePtr al nl pl top1 fu fv fk 0#32) m := by
  have hS := hRaw.2
  have hwlen : b.stkWords.length = 4 * top1.toNat := by rw [hws, lkCanonFramesWords_length, htop]
  have hsh : (top1 <<< (2 : Nat)).toNat = 4 * top1.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have h1 := bv64_shl2_add_cl (x := top1) (j := 1) (by omega) (by decide)
  have h2 := bv64_shl2_add_cl (x := top1) (j := 2) (by omega) (by decide)
  have h3 := bv64_shl2_add_cl (x := top1) (j := 3) (by omega) (by decide)
  have h4 := bv64_shl2_add_cl (x := top1) (j := 4) (by omega) (by decide)
  have h5 := bv64_shl2_add_cl (x := top1) (j := 5) (by omega) (by decide)
  have h6 := bv64_shl2_add_cl (x := top1) (j := 6) (by omega) (by decide)
  have h7 := bv64_shl2_add_cl (x := top1) (j := 7) (by omega) (by decide)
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
      m1 = m ∧ (∀ nm, enm = some nm → LkNameNatsBound nm) ∧
      (∀ u0, imu = some u0 → LkLevelNatsBound u0) ∧
      lkCanLeafPreTz H (.imax u v fu fv fk) fu fk ev ec im enm imu)
    (fun _ ⟨ec, im, ev, enm, imu⟩ m1 ⟨hm1, hnbE, hnbI, hpre⟩ => by
      subst hm1; simp only [Blocks.get_here]
      apply FC.Head.head_wp_jump rfl rfl; exact hLeaf ec im ev enm imu hnbE hnbI hpre)
    fun J1 hJ1 => ?_
  apply FC.Head.head_wp_op2_and rfl rfl; apply FC.Head.head_wp_cmp_ne rfl rfl
  have hmS := stkMem_unpack_cl hm; have hscIff := (liveLevelIn_zero_iff_tz hvR).2
  cases v with
  | zero =>
    have hsc : isTaggedScalar fv = true := hscIff.mpr rfl
    refine jnz_t (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    apply FC.Head.head_wp_jump rfl rfl
    exact hJ1 (1#32, 0#32, 0#64, none, none) m
      ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h),
        rfl, rfl, rfl, rfl, Or.inr ⟨u, .zero, fv, rfl, rfl⟩⟩
  | succ v' =>
    have hsc : isTaggedScalar fv = false := by
      cases h : isTaggedScalar fv with | false => rfl | true => cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| lkTwoZoneExt_level_tag hcs (wInv_of_stk_cl hmS) hvR ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_t (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_op2_shl_imm (c := 2) rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; omega) (by omega) (by omega) hmS
      fun m1 hm1 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get_cl hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm1
      (fun Q' hQ' => lkTwoZoneExt_level_succ_arg_ro hcs (wInv_of_stk_cl hm1) hvR hQ')
      fun vp' m2 hv'R hm2 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm2 fun m3 hm3 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Add1_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm3 fun m4 hm4 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm4 fun m5 hm5 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm5 fun m6 hm6 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm6 fun m7 hm7 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm7 fun m8 hm8 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl; apply FC.Head.head_wp_jump rfl rfl
    have hfk1 : (fk + 1#64).toNat = fk.toNat + 1 := by
      change (fk + (1 : BitVec 64)).toNat = _; exact bv64_add1 (by omega)
    obtain ⟨hR', hm'⟩ := stkMem_repack2_cl hRaw hws (by omega)
      (f1 := .lvl v' vp' (fk + 1#64)) (f2 := .lvl u fu fk) rfl rfl (by simpa [Arg.val] using hm8)
    let b' : LkCanBufSt :=
      { b with
        stkWords := lkCanonFramesWords (.lvl u fu fk :: .lvl v' vp' (fk + 1#64) :: rest),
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
         hbase, by simp only [lkCanonEvalFrames, hfk1]; simpa [lkCanonEvalFrames] using heval⟩⟩
      (fun _ => ⟨hPathNb, fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact huNb
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hvNb
          · exact hrestNb f h2⟩) hm'
    simpa [LkCanLoopSt.proj, b', Arg.val] using hih
  | max v1 v2 =>
    have hsc : isTaggedScalar fv = false := by
      cases h : isTaggedScalar fv with | false => rfl | true => cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| lkTwoZoneExt_level_tag hcs (wInv_of_stk_cl hmS) hvR ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_t (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_op2_shl_imm (c := 2) rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; omega) (by omega) (by omega) hmS
      fun m1 hm1 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm1 fun m2 hm2 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get_cl hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm2
      (fun Q' hQ' => lkTwoZoneExt_level_max_rhs_ro hcs (wInv_of_stk_cl hm2) hvR hQ')
      fun vp2 m3 hv2R hm3 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm3 fun m4 hm4 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm4 fun m5 hm5 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm5 fun m6 hm6 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get_cl hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm6
      (fun Q' hQ' => lkTwoZoneExt_level_max_lhs_ro hcs (wInv_of_stk_cl hm6) hvR hQ')
      fun vp1 m7 hv1R hm7 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm7 fun m8 hm8 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl; apply FC.Head.head_wp_jump rfl rfl
    obtain ⟨hR', hm'⟩ := stkMem_repack2_cl hRaw hws (by omega)
      (f1 := .imax u v2 fu vp2 fk) (f2 := .imax u v1 fu vp1 fk) rfl rfl
      (by simpa [Arg.val] using hm8)
    let b' : LkCanBufSt :=
      { b with
        stkWords := lkCanonFramesWords (.imax u v1 fu vp1 fk :: .imax u v2 fu vp2 fk :: rest),
        stkTail := b.stkTail.drop 64 }
    have hih := ih ⟨b', .imax u v1 fu vp1 fk :: .imax u v2 fu vp2 fk :: rest, al, nl, pl,
      top1 + 2#64, 0#32⟩ m8
      (by simp only [LkCanLoopSt.meas, lkCanonStackWork, LkCanonFrame.work, lkCanonIMaxWork,
        ↓reduceIte]; omega)
      ⟨hR', hNWf, hal, hnl, hpl, by rw [htop2, htop]; rfl, rfl, Or.inl rfl, fun _ =>
        ⟨fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h1
          · exact ⟨huR, hv1R, by
              simp [LkLevel.structDepth, Nat.max_def] at hvD ⊢; split at hvD <;> split <;> omega⟩
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact ⟨huR, hv2R, by
                simp [LkLevel.structDepth, Nat.max_def] at hvD ⊢; split at hvD <;> split <;> omega⟩
            · exact hrestWf f h2,
         hbase, by simpa [lkCanonEvalFrames] using heval⟩⟩
      (fun _ => ⟨hPathNb, fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact ⟨huNb, hvNb.1⟩
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact ⟨huNb, hvNb.2⟩
          · exact hrestNb f h2⟩) hm'
    simpa [LkCanLoopSt.proj, b', Arg.val] using hih
  | imax v1 v2 =>
    have hsc : isTaggedScalar fv = false := by
      cases h : isTaggedScalar fv with | false => rfl | true => cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| lkTwoZoneExt_level_tag hcs (wInv_of_stk_cl hmS) hvR ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_t (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_op2_shl_imm (c := 2) rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; omega) (by omega) (by omega) hmS
      fun m1 hm1 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get_cl hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm1
      (fun Q' hQ' => lkTwoZoneExt_level_imax_lhs_ro hcs (wInv_of_stk_cl hm1) hvR hQ')
      fun vp1 m2 hv1R hm2 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get_cl hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm2
      (fun Q' hQ' => lkTwoZoneExt_level_imax_rhs_ro hcs (wInv_of_stk_cl hm2) hvR hQ')
      fun vp2a m3 hv2aR hm3 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm3 fun m4 hm4 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm4 fun m5 hm5 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm5 fun m6 hm6 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Get_cl hGet (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm6
      (fun Q' hQ' => lkTwoZoneExt_level_imax_rhs_ro hcs (wInv_of_stk_cl hm6) hvR hQ')
      fun vp2b m7 hv2bR hm7 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl
    refine push1Word_cl (by dsimp only [Arg.val, Prod.fst]; simp [List.length_append]; omega)
      (by simp [List.length_drop]; omega)
      (by simp [List.length_append, List.length_drop]; omega) hm7 fun m8 hm8 => ?_
    apply FC.Head.head_wp_op2_add rfl rfl; apply FC.Head.head_wp_jump rfl rfl
    obtain ⟨hR', hm'⟩ := stkMem_repack2_cl hRaw hws (by omega)
      (f1 := .imax v1 v2 vp1 vp2a fk) (f2 := .imax u v2 fu vp2b fk) rfl rfl
      (by simpa [Arg.val] using hm8)
    let b' : LkCanBufSt :=
      { b with
        stkWords := lkCanonFramesWords (.imax u v2 fu vp2b fk :: .imax v1 v2 vp1 vp2a fk :: rest),
        stkTail := b.stkTail.drop 64 }
    have hih := ih ⟨b', .imax u v2 fu vp2b fk :: .imax v1 v2 vp1 vp2a fk :: rest, al, nl, pl,
      top1 + 2#64, 0#32⟩ m8
      (by simp only [LkCanLoopSt.meas, lkCanonStackWork, LkCanonFrame.work, lkCanonIMaxWork,
        ↓reduceIte]; omega)
      ⟨hR', hNWf, hal, hnl, hpl, by rw [htop2, htop]; rfl, rfl, Or.inl rfl, fun _ =>
        ⟨fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h1
          · exact ⟨huR, hv2bR, by
              simp [LkLevel.structDepth, Nat.max_def] at hvD ⊢; split at hvD <;> split <;> omega⟩
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact ⟨hv1R, hv2aR, by simp [LkLevel.structDepth] at hvD; omega⟩
            · exact hrestWf f h2,
         hbase, by simpa [lkCanonEvalFrames] using heval⟩⟩
      (fun _ => ⟨hPathNb, fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1
        · exact ⟨huNb, hvNb.2⟩
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hvNb
          · exact hrestNb f h2⟩) hm'
    simpa [LkCanLoopSt.proj, b', Arg.val] using hih
  | param nm =>
    have hsc : isTaggedScalar fv = false := by
      cases h : isTaggedScalar fv with | false => rfl | true => cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| lkTwoZoneExt_level_tag hcs (wInv_of_stk_cl hmS) hvR ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    refine wpCall hGet <| lkTwoZoneExt_level_param_name_ro hcs (wInv_of_stk_cl hmS) hvR
      fun np hnpR => ?_
    apply FC.Head.head_wp_jump rfl rfl
    exact hJ1 (0#32, 1#32, np, some nm, some u) m
      ⟨rfl, (fun _ h => by cases h; exact hvNb), (fun _ h => by cases h; exact huNb),
        hnpR, rfl, rfl, huR, huD, .param nm, fv, rfl, Or.inl rfl⟩
  | mvar nm =>
    have hsc : isTaggedScalar fv = false := by
      cases h : isTaggedScalar fv with | false => rfl | true => cases hscIff.mp h
    refine jnz_f (by simpa [Arg.val, isTaggedScalar] using hsc) ?_
    refine wpCall hTag <| lkTwoZoneExt_level_tag hcs (wInv_of_stk_cl hmS) hvR ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    refine jnz_f (by dsimp only [Arg.val, lkLevelTag]; decide) ?_
    refine wpCall hGet <| lkTwoZoneExt_level_mvar_name_ro hcs (wInv_of_stk_cl hmS) hvR
      fun np hnpR => ?_
    apply FC.Head.head_wp_jump rfl rfl
    exact hJ1 (0#32, 1#32, np, some nm, some u) m
      ⟨rfl, (fun _ h => by cases h; exact hvNb), (fun _ h => by cases h; exact huNb),
        hnpR, rfl, rfl, huR, huD, .mvar nm, fv, rfl, Or.inr rfl⟩

private theorem lkCanInnerLoop_le_wp {Γ : Env} {rt pool : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hwf : LkHeapWf H) (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hmpzLe : LkHeapMpzBoundLe H)
    {st0 : LkCanLoopSt} {init : Tup (Arg Val) lkCanInnerTs}
    {baseAtoms : List LkCanAtomRec} {rootL : LkLevel}
    {onBreak : Tup Val lkCanInnerTs → Expr Val Cont [i32]}
    (hinit : vals init = st0.proj) (hinv0 : lkCanLoopInvTz st0 H ext baseAtoms rootL)
    (hnb0 : st0.oom = 0#32 → lkCanLoopNb st0)
    (hm0 : lkCanMemTz st0.b rt H ext F m)
    (hBreak : ∀ (st : LkCanLoopSt) m', lkCanLoopInvTz st H ext baseAtoms rootL →
      (st.oom ≠ 0#32 ∨ (st.oom = 0#32 ∧ st.frames = [])) →
      lkCanMemTz st.b rt H ext F m' → wp Γ Q X (onBreak st.proj) m') :
    wp Γ Q X (eCanInnerLoop rt pool init onBreak) m := by
  refine wp_while_record_break (brkTs := lkCanInnerTs) (lpTs := lkCanInnerTs)
    LkCanLoopSt.proj
    (fun st => lkCanLoopInvTz st H ext baseAtoms rootL ∧ (st.oom ≠ 0#32 ∨ (st.oom = 0#32 ∧
      st.frames = [])))
    (fun st => lkCanMemTz st.b rt H ext F) LkCanLoopSt.proj LkCanLoopSt.meas
    (fun st => lkCanLoopInvTz st H ext baseAtoms rootL ∧ (st.oom = 0#32 → lkCanLoopNb st))
    (fun st => lkCanMemTz st.b rt H ext F) emp
    (fun _B st ml ⟨hinv, hdone⟩ hml => by
      rw [sep_emp] at hml; simp only [Blocks.get_here]; exact hBreak st ml hinv hdone hml)
    (fun B L st ml hB ih ⟨hinv, hnbS⟩ hml => by
      rw [sep_emp] at hml; simp only [Blocks.get_here]
      rcases st with ⟨b, frs, al, nl, pl, top, oom⟩; dsimp only [LkCanLoopSt.proj]
      rcases hinv with ⟨hRaw, hNWf, hal, hnl, hpl, htop, hws, hoomC, hSem⟩
      apply FC.Head.head_wp_cmp_eq rfl rfl
      rcases hoomC with rfl | rfl
      · refine jnz_t (by dsimp only [Arg.val]; decide) ?_
        obtain ⟨hfrsWf, hbase, heval⟩ := hSem rfl
        obtain ⟨hPathNb, hfrsNb⟩ := hnbS rfl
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
          apply FC.Head.head_wp_op2_sub rfl rfl; apply FC.Head.head_wp_op2_shl_imm (c := 2) rfl rfl
          obtain ⟨hfrWf, hrestWf⟩ : lkCanFrameWfTz fr H ∧ ∀ f ∈ rest, lkCanFrameWfTz f H :=
            ⟨hfrsWf fr List.mem_cons_self, fun f hf => hfrsWf f (List.mem_cons_of_mem _ hf)⟩
          have hpopStep := fun (w0 w1 w2 w3 : BitVec 64) (hfw : fr.words = [w0, w1, w2, w3]) =>
            lkCanBuf_popStk_tz (b := b) (top := top) (fr := fr) (rest := rest)
              hRaw hws htop hfw hml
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
                stkWords := lkCanonFramesWords rest,
                stkTail := bytes64 LkCanonFrame.pop.words ++ b.stkTail }
            obtain ⟨hR2, hN2, hm2, hp2Eq⟩ := lkCanBuf_popPath_tz (b := b1) hRaw' hNWf hm'
            let b2 : LkCanBufSt :=
              { b1 with
                pathRecs := b1.pathRecs.dropLast,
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
                  ⟨⟨hR2, hN2, hal, hnl, hpl', htop', rfl, Or.inl rfl, fun _ =>
                    ⟨hrestWf, hbase, by rw [hp2Eq]; simpa [lkCanonEvalFrames] using heval⟩⟩,
                   fun _ => ⟨fun r hr => hPathNb r (by
                       dsimp only [b2, b1] at hr; rw [List.dropLast_eq_take] at hr
                       exact List.mem_of_mem_take hr),
                     fun f hf => hfrsNb f (List.mem_cons_of_mem _ hf)⟩⟩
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
                stkWords := lkCanonFramesWords rest,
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
              (fun bs ms => bs.RawInv ext ∧ lkCanNamesWfTz bs H ∧ lkCanMemTz bs rt H ext F ms ∧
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
                    (∀ nm, enm = some nm → LkNameNatsBound nm) ∧
                    (∀ u0, imu = some u0 → LkLevelNatsBound u0) ∧
                    lkCanLeafPreTz H (.lvl l fu fk) fu fk ev ec im enm imu)
                  (fun _ ⟨ec, ev, im, enm, imu⟩ m1 ⟨hm1, hnbE, hnbI, hpre⟩ => by
                    subst hm1; simp only [Blocks.get_here]
                    rw [← hpcs, ← hacs, ← hncs, ← hpps, ← haps, ← hnps]
                    exact lkCanLeafFull_le_wp (b := bs) hRealloc hNEq hwf hmpzLe
                      (by rw [hprs]; exact hPathNb) hnbE hnbI
                      (fun f hf => hfrsNb f (List.mem_cons_of_mem _ hf))
                      hRs hNs hsws htop'
                      hsCap (by rw [hars, hal]) (by rw [hnrs, hnl]) (by rw [hprs, hpl])
                      (by have := hfrWf.2; omega) hrestWf (by rw [hars]; exact hbase)
                      (by rw [hprs, hars]; exact heval) hpre hms fun st' m' hms' hinv' hnb' hm' =>
                      ih st' m' hms' ⟨hinv', hnb'⟩ (by rw [sep_emp]; exact hm'))
                  fun Jdisp hJdisp => ?_
                apply FC.Head.head_wp_cmp_eq rfl rfl
                refine jnz_t (by dsimp only [Arg.val]; decide) ?_
                rw [← hpcs, ← hacs, ← hncs, ← hpps, ← haps, ← hnps]
                exact lkCanDispatchF0_le_wp (b := bs) hTag hGet hcs hRs hNs hsws htop' hsCap
                  (by rw [hars, hal]) (by rw [hnrs, hnl]) (by rw [hprs, hpl])
                  (by rw [hprs]; exact hPathNb) (hfrsNb _ (List.mem_cons_self ..))
                  (fun f hf => hfrsNb f (List.mem_cons_of_mem _ hf)) hfrWf.1 hfrWf.2
                  hrestWf (by rw [hars]; exact hbase) (by rw [hprs, hars]; exact heval) hms
                  (fun st' m' hms' hinv' hnb' hm' =>
                    ih st' m' hms' ⟨hinv', hnb'⟩ (by rw [sep_emp]; exact hm'))
                  fun ec ev enm hnbE hpre =>
                    hJdisp (ec, ev, 0#32, enm, none) ms
                      ⟨rfl, hnbE, (fun _ h => by cases h), hpre⟩)
              fun Jstk hJstk => ?_
            exact lkCanGrowStk_tz_wp (b := b1) hRealloc (stkTop := top - 1#64)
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
                  ⟨⟨hRaw', hNWf, hal, hnl, hpl, htop', rfl, Or.inr rfl, fun h => by cases h⟩,
                   fun h => by cases h⟩
                  (by rw [sep_emp]; exact hm''))
              (fun bs ms hRs hsws hpcs hpps _ hprs _ hacs haps _ hars _ hncs hnps _ hnrs _ hsCap _
                  hms => by
                apply FC.Head.head_wp_jump rfl rfl
                exact hJstk bs ms ⟨hRs, by rwa [lkCanNamesWfTz, hprs, hnrs, hars], hms, hsws,
                  hpcs, hpps, hprs, hacs, haps, hars, hncs, hnps, hnrs, hsCap⟩)
          | imax u v fu fv fk =>
            obtain ⟨htop', hRaw', hm', hld0, hld1, hld2, hld3⟩ := hpopStep 1#64 fu fv fk rfl
            let b1 : LkCanBufSt :=
              { b with
                stkWords := lkCanonFramesWords rest,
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
              (fun bs ms => bs.RawInv ext ∧ lkCanNamesWfTz bs H ∧ lkCanMemTz bs rt H ext F ms ∧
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
                    (∀ nm, enm = some nm → LkNameNatsBound nm) ∧
                    (∀ u0, imu = some u0 → LkLevelNatsBound u0) ∧
                    lkCanLeafPreTz H (.imax u v fu fv fk) fu fk ev ec im enm imu)
                  (fun _ ⟨ec, ev, im, enm, imu⟩ m1 ⟨hm1, hnbE, hnbI, hpre⟩ => by
                    subst hm1; simp only [Blocks.get_here]
                    rw [← hpcs, ← hacs, ← hncs, ← hpps, ← haps, ← hnps]
                    exact lkCanLeafFull_le_wp (b := bs) hRealloc hNEq hwf hmpzLe
                      (by rw [hprs]; exact hPathNb) hnbE hnbI
                      (fun f hf => hfrsNb f (List.mem_cons_of_mem _ hf))
                      hRs hNs hsws htop'
                      hsCap (by rw [hars, hal]) (by rw [hnrs, hnl]) (by rw [hprs, hpl])
                      (by have := hfrWf.2.2; omega) hrestWf (by rw [hars]; exact hbase)
                      (by rw [hprs, hars]; exact heval) hpre hms fun st' m' hms' hinv' hnb' hm' =>
                      ih st' m' hms' ⟨hinv', hnb'⟩ (by rw [sep_emp]; exact hm'))
                  fun Jdisp hJdisp => ?_
                apply FC.Head.head_wp_cmp_eq rfl rfl
                refine jnz_f (by dsimp only [Arg.val]; decide) ?_
                rw [← hpcs, ← hacs, ← hncs, ← hpps, ← haps, ← hnps]
                exact lkCanDispatchF1_le_wp (b := bs) hTag hGet hcs hRs hNs hsws htop' hsCap
                  (by rw [hars, hal]) (by rw [hnrs, hnl]) (by rw [hprs, hpl])
                  (by rw [hprs]; exact hPathNb) (hfrsNb _ (List.mem_cons_self ..)).1
                  (hfrsNb _ (List.mem_cons_self ..)).2
                  (fun f hf => hfrsNb f (List.mem_cons_of_mem _ hf)) hfrWf.1 hfrWf.2.1
                  hfrWf.2.2 hrestWf (by rw [hars]; exact hbase) (by rw [hprs, hars]; exact heval)
                  hms
                  (fun st' m' hms' hinv' hnb' hm' =>
                    ih st' m' hms' ⟨hinv', hnb'⟩ (by rw [sep_emp]; exact hm'))
                  fun ec im ev enm imu hnbE hnbI hpre =>
                    hJdisp (ec, ev, im, enm, imu) ms ⟨rfl, hnbE, hnbI, hpre⟩)
              fun Jstk hJstk => ?_
            exact lkCanGrowStk_tz_wp (b := b1) hRealloc (stkTop := top - 1#64)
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
                  ⟨⟨hRaw', hNWf, hal, hnl, hpl, htop', rfl, Or.inr rfl, fun h => by cases h⟩,
                   fun h => by cases h⟩
                  (by rw [sep_emp]; exact hm''))
              (fun bs ms hRs hsws hpcs hpps _ hprs _ hacs haps _ hars _ hncs hnps _ hnrs _ hsCap _
                  hms => by
                apply FC.Head.head_wp_jump rfl rfl
                exact hJstk bs ms ⟨hRs, by rwa [lkCanNamesWfTz, hprs, hnrs, hars], hms, hsws,
                  hpcs, hpps, hprs, hacs, haps, hars, hncs, hnps, hnrs, hsCap⟩)
      · refine jnz_f (by dsimp only [Arg.val]; decide) ?_
        apply FC.Head.head_wp_jump rfl rfl
        exact hB ⟨b, frs, al, nl, pl, top, 1#32⟩ ml
          ⟨⟨hRaw, hNWf, hal, hnl, hpl, htop, hws, Or.inr rfl, hSem⟩, Or.inl (by dsimp; decide)⟩
          (by rw [sep_emp]; exact hml))
    (fun _B _L _hB hL => by
      apply FC.Head.head_wp_jump rfl rfl; rw [hinit]; exact hL st0 m ⟨hinv0, hnb0⟩
        (by rw [sep_emp]; exact hm0))

private theorem lkCanOuterPass_le_wp {Γ : Env} {rt pool : BitVec 64} {H : LkHeapMap}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hwf : LkHeapWf H) (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hmpzLe : LkHeapMpzBoundLe H)
    {ext : AllocMap} {F : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    {Lout : Cont lkCanOuterTsCL} {b : LkCanBufSt} {al nl mid root : BitVec 64} {pass : BitVec 32}
    {baseAtoms : List LkCanAtomRec} {rootL : LkLevel} {m : Mem 64}
    (hpass01 : pass = 0#32 ∨ pass = 1#32)
    (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H)
    (hstkNil : b.stkWords = []) (hal : al.toNat = b.atomRecs.length)
    (hnl : nl.toNat = b.nameRecs.length) (hrootR : LiveLevelIn H root rootL)
    (hrootNb : LkLevelNatsBound rootL)
    (hrootD : rootL.structDepth < 2 ^ 63) (hbaseEq : b.atomRecs = baseAtoms)
    (hm : lkCanMemTz b rt H ext F m)
    (hCont : ∀ (b3 : LkCanBufSt) al3 nl3 (oom3 : BitVec 32) m3,
      b3.RawInv ext → lkCanNamesWfTz b3 H → al3.toNat = b3.atomRecs.length →
      nl3.toNat = b3.nameRecs.length → (oom3 = 0#32 ∨ oom3 = 1#32) →
      (oom3 = 0#32 →
        b3.stkWords = [] ∧ b3.atomRecs.take baseAtoms.length = baseAtoms ∧
        b3.atomRecs.map LkCanAtomRec.atom =
          baseAtoms.map LkCanAtomRec.atom ++ lkCanonExpand rootL [] 0 []) →
      lkCanMemTz b3 rt H ext F m3 →
      Lout (b3.stkCap, b3.pathCap, b3.atomCap, b3.nameCap, b3.stkPtr, b3.pathPtr,
        b3.atomPtr, b3.namePtr, al3, nl3, if pass = 0#32 then al3 else mid, oom3,
        pass + 1#32, ()) m3) :
    wp Γ Q X
      (nStIdx8 (Arg.var b.stkPtr) (Arg.imm 0) (Arg.imm 0)
        (nStIdx8 (Arg.var b.stkPtr) (Arg.imm 1) (Arg.var root)
          (nStIdx8 (Arg.var b.stkPtr) (Arg.imm 2) (Arg.imm 0)
            (nStIdx8 (Arg.var b.stkPtr) (Arg.imm 3) (Arg.imm 0)
              (eCanInnerLoop rt pool
                (Arg.var b.stkCap, Arg.var b.pathCap, Arg.var b.atomCap, Arg.var b.nameCap,
                 Arg.var b.stkPtr, Arg.var b.pathPtr, Arg.var b.atomPtr, Arg.var b.namePtr,
                 Arg.var al, Arg.var nl, Arg.var 0#32, Arg.imm 0, Arg.imm 1, ())
                (fun p =>
                  Expr.group (sig := [[i64]]) (fun _Jm =>
                    Blocks.cons (fun pm =>
                      nBin32CL (OpCode.add i32) (Arg.var pass) (Arg.imm 1) fun pn =>
                      Expr.jump Lout (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1,
                        Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var p.2.2.2.2.2.1,
                        Arg.var p.2.2.2.2.2.2.1, Arg.var p.2.2.2.2.2.2.2.1,
                        Arg.var p.2.2.2.2.2.2.2.2.1, Arg.var p.2.2.2.2.2.2.2.2.2.1,
                        Arg.var pm.1, Arg.var p.2.2.2.2.2.2.2.2.2.2.1, Arg.var pn, ()))
                    Blocks.nil) fun Jm =>
                  nCmp32 CmpOp.eq (Arg.var pass) (Arg.imm 0) fun cp =>
                  Expr.jnz (Arg.var cp)
                    (Expr.jump Jm.1 (Arg.var p.2.2.2.2.2.2.2.2.1, ()))
                    (Expr.jump Jm.1 (Arg.var mid, ())))))))) m := by
  refine lkCanBuf_resetPass_tz_wp (root := root) (rootL := rootL) hRaw hNWf hstkNil hm
    fun m2 hR2 hN2 hm2 => ?_
  let b2 : LkCanBufSt :=
    { b with
      stkWords := lkCanonFramesWords [.lvl rootL root 0#64], stkTail := b.stkTail.drop 32,
      pathRecs := [], pathTail := bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail }
  refine lkCanInnerLoop_le_wp (st0 := ⟨b2, [.lvl rootL root 0#64], al, nl, 0#64, 1#64, 0#32⟩)
    (baseAtoms := baseAtoms) (rootL := rootL) hRealloc hTag hGet hNEq hwf hcs hmpzLe rfl
    ⟨hR2, hN2, hal, hnl, rfl, rfl, rfl, Or.inl rfl, fun _ =>
      ⟨fun f hf => by simp at hf; subst hf; exact ⟨hrootR, by simpa using hrootD⟩,
       by simp [b2, hbaseEq], by
         simp only [b2, hbaseEq, List.map_nil, lkCanonEvalFrames, BitVec.toNat_ofNat, Nat.zero_mod]
         simpa using lkCanonExpand_append rootL [] 0 (baseAtoms.map LkCanAtomRec.atom) []⟩⟩
    (fun _ => ⟨fun _ h => by simp [b2] at h,
      fun f hf => by simp at hf; subst hf; exact hrootNb⟩)
    hm2 fun st m3 hinv3 hdone3 hm3 => ?_
  rcases st with ⟨b3, frs3, al3, nl3, pl3, top3, oom3⟩
  rcases hinv3 with ⟨hR3, hN3, hal3, hnl3, _, _, hws3, hoom3, hS3⟩
  refine wp_join_state1 (t := i64) (α := Unit) (fun _ => if pass = 0#32 then al3 else mid)
    (fun _ m4 => m4 = m3)
    (fun _ _ m4 hm4 => by
      subst hm4; refine wp_blocks_get_here_cl ?_
      apply FC.Head.head_wp_op2_add rfl rfl; apply FC.Head.head_wp_jump rfl rfl
      exact hCont b3 al3 nl3 oom3 m4 hR3 hN3 hal3 hnl3 hoom3 (fun h0 => by
        obtain ⟨_, htk3, hev3⟩ := hS3 h0
        have hfrsNil : frs3 = [] := by
          rcases hdone3 with hne | ⟨_, hnil⟩; exact absurd h0 hne; exact hnil
        subst hfrsNil
        exact ⟨by simpa [lkCanonFramesWords] using hws3, htk3,
          by simpa [lkCanonEvalFrames] using hev3⟩) hm3)
    fun Jm hJm => by
      apply FC.Head.head_wp_cmp_eq rfl rfl
      rcases hpass01 with rfl | rfl
      · refine jnz_t (by dsimp only [Arg.val]; decide) ?_
        apply FC.Head.head_wp_jump rfl rfl; simpa [LkCanLoopSt.proj] using hJm () m3 rfl
      · refine jnz_f (by dsimp only [Arg.val]; decide) ?_
        apply FC.Head.head_wp_jump rfl rfl; simpa [LkCanLoopSt.proj] using hJm () m3 rfl

private theorem region_sep_unpack_cl {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (bytes p bs ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨bs, hlen, hm1⟩, h2⟩ := sep_iff.mp hm
  exact ⟨bs, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hm1.symm, h2⟩⟩

public section

/-! ## 2. Public Specification & Main Theorem (`lk_level_is_geq_le_wp`) -/

/-- Exact-RC two-zone FrameCalc WP specification of Lean `4.38.0` `Core/Level.lean:lk_level_is_geq`
(ZERO `LkBaseWorld`, ZERO `lkLevelSize < 2^60` precondition!). -/
@[expose] def lkLevelIsGeqLeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, u, v, ()) m Q _ =>
    ∃ (H0 H : LkHeapMap) (R0 T : BitVec 64 → Nat) (lu lv : LkLevel) (ext : AllocMap)
      (F : Mem 64 → Prop),
      LkTempStateLe H0 R0 H T ∧ LkExtFramed ext F ∧
      LiveLevelIn H u lu ∧ LiveLevelIn H v lv ∧
      LkLevelNatsBound lu ∧ LkLevelNatsBound lv ∧
      LkProtected H0 H T u ∧ LkProtected H0 H T v ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ res H' m',
        LkHeapLeOn (LkProtected H0 H T) H H' →
        LkTempStateLe H0 R0 H' T →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (res = (if lkLevelIsGeqBool lu lv then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

theorem lkLevelIsGeqLeSpec_xfree : lkLevelIsGeqLeSpec.XFree := by xfree

/-- Exact-RC two-zone FrameCalc WP soundness proof of Lean `4.38.0`
`Core/Level.lean:lk_level_is_geq` (ZERO `LkBaseWorld`, ZERO `lkLevelSize < 2^60`!). -/
theorem lk_level_is_geq_le_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hNorm : Γ.Has "lk_level_normalize" lkLevelNormalizeLeSpec)
    (hGeqCore : Γ.Has "lk_level_is_geq_core" lkLevelIsGeqCoreLeSpec) :
    ∀ xs m Q X, lkLevelIsGeqLeSpec xs m Q X → Func.wp Γ lk_level_is_geq.body xs m Q X := by
  dsimp [lk_level_is_geq]
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m0 Q X
    ⟨H0, H1, R0, T, lu, lv, ext, F, hs1, hExtFr, hu, hv, huNb, hvNb, huProt, hvProt, hm0, hQ0⟩
  unfold Func.wp lk_level_is_geq_body
  refine wpCall hEq <| lkTwoZoneExt_level_eq_le hs1.2.1 (lkTempStateLe_mpzBoundLe hs1)
    hm0 hu hv huNb hvNb fun eq0 m1 hm1 heq0 => ?_
  rcases heq0 with rfl | rfl
  · cases huv : (lu == lv) with
    | true =>
      apply FC.Head.head_wp_cmp_ne rfl rfl; refine jnz_t (by decide) ?_
      apply FC.Head.head_wp_ret rfl
      exact hQ0 1#32 H1 m1 (LkHeapLeOn.refl _ H1) hs1 hm1 (Or.inl (by simp [lkLevelIsGeqBool, huv]))
    | false =>
      apply FC.Head.head_wp_cmp_ne rfl rfl
      refine jnz_f (by decide) <| wpCall hNorm ⟨H0, H1, R0, T, lu, ext, F, hs1, hExtFr, hu, huNb,
        huProt, hm1, fun nu H2 m2 hle12 hs2 hnuL hm2 => ?_⟩
      by_cases hnu0 : nu = 0#64
      · subst hnu0; rw [ite_eq_left rfl] at hs2
        apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_t (by decide) ?_
        apply FC.Head.head_wp_ret rfl; exact hQ0 2#32 H2 m2 hle12 hs2 hm2 (Or.inr rfl)
      · rw [ite_eq_right hnu0] at hs2
        have hv2 : LiveLevelIn H2 v lv := liveLevelIn_mono_protectedLe hs1 hle12 hvProt hv
        have hvProt2 : LkProtected H0 H2 (rcAdd1 T nu) v :=
          lkProtected_mono_T (rc_le_add1 T nu) (hvProt.elim Or.inl fun hT1 =>
            Or.inr (heapReach_of_heapLeOn
              (liveFootprint_reach hs1.2.2.1 fun q hq => hs1.2.2.2.1 q hq)
              (LkHeapLeOn.anti (fun _ h => Or.inr h) hle12)
              (fun _ hr => TwoZoneReach.root hr) v hT1))
        apply FC.Head.head_wp_cmp_eq rfl rfl
        refine jnz_f (beq_false_of_ne hnu0) <| wpCall hNorm ⟨H0, H2, R0, rcAdd1 T nu, lv, ext, F,
          hs2, hExtFr, hv2, hvNb, hvProt2, hm2, fun nv H3 m3 hle23 hs3 hnvL hm3 => ?_⟩
        have hle23T : LkHeapLeOn (LkProtected H0 H2 T) H2 H3 :=
          LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T (rc_le_add1 T nu) hp) hle23
        have hle13 : LkHeapLeOn (LkProtected H0 H1 T) H1 H3 :=
          lkHeapLeOn_protectedLe_trans hs1 hle12 hle23T
        by_cases hnv0 : nv = 0#64
        · subst hnv0; rw [ite_eq_left rfl] at hs3
          apply FC.Head.head_wp_cmp_eq rfl rfl
          refine jnz_t (by decide) <| wpCall hDec <| lkTempStateLe_dec hs3 hExtFr hm3
            fun _ H4 m4 hs4 hle34 hm4 => by
              apply FC.Head.head_wp_ret rfl
              exact hQ0 2#32 H4 m4 (lkHeapLeOn_protectedLe_trans hs1 hle13 hle34) hs4 hm4
                (Or.inr rfl)
        · rw [ite_eq_right hnv0] at hs3
          have hnuReal3 : LiveLevelIn H3 nu (lkLevelNormalizeLex lu) :=
            liveLevelIn_mono_protectedLe hs2 hle23 (lkProtected_of_T (rcAdd1_self_pos T nu))
              (hnuL hnu0)
          have hnvReal3 : LiveLevelIn H3 nv (lkLevelNormalizeLex lv) := hnvL hnv0
          have hnuNb3 := lkLevelNatsBound_normalizeLex lu huNb
          have hnvNb3 := lkLevelNatsBound_normalizeLex lv hvNb
          have hs3Sw : LkTempStateLe H0 R0 H3 (rcAdd1 (rcAdd1 T nv) nu) := by rwa [rcAdd1_comm]
          have hdrop2 : ∀ (res : BitVec 32) m',
              (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ F) m' →
              (res = (if lkLevelIsGeqBool lu lv then 1#32 else 0#32) ∨ res = 2#32) →
              wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                  (Arg.var rt, Arg.var nu, ()) fun _ =>
                Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                  (Arg.var rt, Arg.var nv, ()) fun _ =>
                Expr.ret (Arg.var res, ())) m' := fun res m' hm' hres =>
            wpCall hDec <| lkTempStateLe_dec hs3Sw hExtFr hm' fun _ H4 m4 hs4 hle34 hm4 =>
            wpCall hDec <| lkTempStateLe_dec hs4 hExtFr hm4 fun _ H5 m5 hs5 hle45 hm5 => by
              apply FC.Head.head_wp_ret rfl
              have hle34T : LkHeapLeOn (LkProtected H0 H3 T) H3 H4 :=
                LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T (rc_le_add1 T nv) hp) hle34
              have hle14 := lkHeapLeOn_protectedLe_trans hs1 hle13 hle34T
              exact hQ0 res H5 m5 (lkHeapLeOn_protectedLe_trans hs1 hle14 hle45) hs5 hm5 hres
          have hwf3 := hs3.2.1
          have hcs3 := lkTempStateLe_objWf_csSz hs3
          have hmpzLe3 := lkTempStateLe_mpzBoundLe hs3
          have hal3 := lkTwoZoneExt_align16 hm3
          apply FC.Head.head_wp_cmp_eq rfl rfl
          refine jnz_f (beq_false_of_ne hnv0) (wpCall hGeqCore ⟨H3, ext, lkLevelNormalizeLex lu,
            lkLevelNormalizeLex lv, F, hcs3, hwf3, hmpzLe3, hnuNb3, hnvNb3, hnuReal3, hnvReal3,
            hm3,
            fun r m4 hm4 hr => ?_⟩)
          rcases hr with rfl | rfl
          · cases hgc : (lkLevelNormalizeLex lu).geqCore (lkLevelNormalizeLex lv) with
            | true =>
              apply FC.Head.head_wp_cmp_ne rfl rfl
              exact jnz_t (by decide) (hdrop2 1#32 m4 hm4
                (Or.inl (by simp [lkLevelIsGeqBool, huv, hgc])))
            | false =>
              apply FC.Head.head_wp_cmp_ne rfl rfl; refine jnz_f (by decide) ?_
              apply FC.Head.head_wp_op2_shl rfl rfl
              refine wpCall hMalloc <| lkTwoZoneExt_malloc hm4 fun stkRaw m5 hres1 => ?_
              rcases hres1 with ⟨rfl, _, hm5⟩ | ⟨stkCap0, hs0, _, hsLe, _, _, hsLt, hsNone, _, hm5⟩
              · apply FC.Head.head_wp_cmp_eq rfl rfl
                exact jnz_t (by decide) (hdrop2 2#32 m5 hm5 (Or.inr rfl))
              · have hsLe512 : 512 ≤ stkCap0 := by simpa [Arg.val] using hsLe
                apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_f (beq_false_of_ne hs0) ?_
                apply FC.Head.head_wp_op2_shl rfl rfl
                refine wpCall hMalloc <| lkTwoZoneExt_malloc (F := region stkRaw stkCap0 ⋆ F)
                  (by fperm hm5) fun pathRaw m6 hres2 => ?_
                rcases hres2 with ⟨rfl, _, hm6⟩ | ⟨pathCap0, hp0, _, hpLe, _, _, hpLt, hpNone, _,
                  hm6⟩
                · apply FC.Head.head_wp_cmp_eq rfl rfl
                  refine jnz_t (by decide) (wpCall hFree <| lkTwoZoneExt_free (H_heap := H3)
                    (H_persist := LkPersistMap.empty) (ext := ext.insert stkRaw stkCap0)
                    (cap := stkCap0) (F := F) hs0 (by omega)
                    (by dsimp only [Arg.val]; exact AllocMap.insert_self _ _ _)
                    (by dsimp only [Arg.val]; fperm hm6) fun m7 _ hm7 => by
                    dsimp only [Arg.val] at hm7; rw [allocMap_erase_insert6 hsNone] at hm7
                    exact hdrop2 2#32 m7 hm7 (Or.inr rfl))
                · have hpLe128 : 128 ≤ pathCap0 := by simpa [Arg.val] using hpLe
                  apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_f (beq_false_of_ne hp0) ?_
                  apply FC.Head.head_wp_op2_shl rfl rfl
                  refine wpCall hMalloc <| lkTwoZoneExt_malloc
                    (F := region pathRaw pathCap0 ⋆ region stkRaw stkCap0 ⋆ F) (by fperm hm6)
                    fun atomRaw m7 hres3 => ?_
                  rcases hres3 with ⟨rfl, _, hm7⟩ | ⟨atomCap0, ha0, _, haLe, _, _, haLt, haNone,
                    _, hm7⟩
                  · apply FC.Head.head_wp_cmp_eq rfl rfl
                    refine jnz_t (by decide) (wpCall hFree <| lkTwoZoneExt_free (H_heap := H3)
                      (H_persist := LkPersistMap.empty)
                      (ext := (ext.insert stkRaw stkCap0).insert pathRaw pathCap0)
                      (cap := pathCap0) (F := region stkRaw stkCap0 ⋆ F) hp0 (by omega)
                      (by dsimp only [Arg.val]; exact AllocMap.insert_self _ _ _)
                      (by dsimp only [Arg.val]; fperm hm7) fun m8 _ hm8 => by
                      dsimp only [Arg.val] at hm8; rw [allocMap_erase_insert6 hpNone] at hm8
                      exact wpCall hFree <| lkTwoZoneExt_free (H_heap := H3)
                        (H_persist := LkPersistMap.empty) (ext := ext.insert stkRaw stkCap0)
                        (cap := stkCap0) (F := F) hs0 (by omega)
                        (by dsimp only [Arg.val]; exact AllocMap.insert_self _ _ _)
                        (by dsimp only [Arg.val]; fperm hm8) fun m9 _ hm9 => by
                        dsimp only [Arg.val] at hm9; rw [allocMap_erase_insert6 hsNone] at hm9
                        exact hdrop2 2#32 m9 hm9 (Or.inr rfl))
                  · have haLe512 : 512 ≤ atomCap0 := by simpa [Arg.val] using haLe
                    apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_f (beq_false_of_ne ha0) ?_
                    apply FC.Head.head_wp_op2_shl rfl rfl
                    refine wpCall hMalloc <| lkTwoZoneExt_malloc
                      (F := region atomRaw atomCap0 ⋆ region pathRaw pathCap0 ⋆
                        region stkRaw stkCap0 ⋆ F) (by fperm hm7) fun nameRaw m8 hres4 => ?_
                    rcases hres4 with ⟨rfl, _, hm8⟩ | ⟨nameCap0, hn0, _, hnLe, _, _, hnLt, hnNone,
                      _, hm8⟩
                    · apply FC.Head.head_wp_cmp_eq rfl rfl
                      refine jnz_t (by decide) (wpCall hFree <| lkTwoZoneExt_free (H_heap := H3)
                        (H_persist := LkPersistMap.empty)
                        (ext := ((ext.insert stkRaw stkCap0).insert pathRaw pathCap0).insert
                          atomRaw atomCap0) (cap := atomCap0)
                        (F := region pathRaw pathCap0 ⋆ region stkRaw stkCap0 ⋆ F) ha0 (by omega)
                        (by dsimp only [Arg.val]; exact AllocMap.insert_self _ _ _)
                        (by dsimp only [Arg.val]; fperm hm8) fun m9 _ hm9 => by
                        dsimp only [Arg.val] at hm9; rw [allocMap_erase_insert6 haNone] at hm9
                        exact wpCall hFree <| lkTwoZoneExt_free (H_heap := H3)
                          (H_persist := LkPersistMap.empty)
                          (ext := (ext.insert stkRaw stkCap0).insert pathRaw pathCap0)
                          (cap := pathCap0) (F := region stkRaw stkCap0 ⋆ F) hp0 (by omega)
                          (by dsimp only [Arg.val]; exact AllocMap.insert_self _ _ _)
                          (by dsimp only [Arg.val]; fperm hm9) fun m10 _ hm10 => by
                          dsimp only [Arg.val] at hm10; rw [allocMap_erase_insert6 hpNone] at hm10
                          exact wpCall hFree <| lkTwoZoneExt_free (H_heap := H3)
                            (H_persist := LkPersistMap.empty) (ext := ext.insert stkRaw stkCap0)
                            (cap := stkCap0) (F := F) hs0 (by omega)
                            (by dsimp only [Arg.val]; exact AllocMap.insert_self _ _ _)
                            (by dsimp only [Arg.val]; fperm hm10) fun m11 _ hm11 => by
                            dsimp only [Arg.val] at hm11; rw [allocMap_erase_insert6 hsNone] at hm11
                            exact hdrop2 2#32 m11 hm11 (Or.inr rfl))
                    · have hnLe256 : 256 ≤ nameCap0 := by simpa [Arg.val] using hnLe
                      apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_f (beq_false_of_ne hn0) ?_
                      have hf4Init : Alloc4Fresh ext stkRaw pathRaw atomRaw nameRaw := by
                        have hsp : stkRaw ≠ pathRaw := fun h => by
                          subst h; simp [AllocMap.insert] at hpNone
                        have hsa : stkRaw ≠ atomRaw := fun h => by
                          subst h; rw [AllocMap.insert_ne _ hsp, AllocMap.insert_self] at haNone
                          cases haNone
                        have hpa : pathRaw ≠ atomRaw := fun h => by
                          subst h; simp [AllocMap.insert] at haNone
                        have hsn : stkRaw ≠ nameRaw := fun h => by
                          subst h; rw [AllocMap.insert_ne _ hsa, AllocMap.insert_ne _ hsp,
                            AllocMap.insert_self] at hnNone; cases hnNone
                        have hpn : pathRaw ≠ nameRaw := fun h => by
                          subst h; rw [AllocMap.insert_ne _ hpa, AllocMap.insert_self] at hnNone
                          cases hnNone
                        have han : atomRaw ≠ nameRaw := fun h => by
                          subst h; simp [AllocMap.insert] at hnNone
                        have heP : ext pathRaw = none := by
                          rwa [AllocMap.insert_ne _ hsp.symm] at hpNone
                        have heA : ext atomRaw = none := by
                          rwa [AllocMap.insert_ne _ hpa.symm,
                            AllocMap.insert_ne _ hsa.symm] at haNone
                        have heN : ext nameRaw = none := by
                          rwa [AllocMap.insert_ne _ han.symm, AllocMap.insert_ne _ hpn.symm,
                            AllocMap.insert_ne _ hsn.symm] at hnNone
                        exact ⟨hs0, hp0, ha0, hn0, hsNone, heP, heA, heN,
                          hsp, hsa, hsn, hpa, hpn, han⟩
                      obtain ⟨bsS, hbsS, hm8a⟩ := region_sep_unpack_cl
                        (by fperm hm8 : (region stkRaw stkCap0 ⋆ _) m8)
                      obtain ⟨bsP, hbsP, hm8b⟩ := region_sep_unpack_cl
                        (by fperm hm8a : (region pathRaw pathCap0 ⋆ _) m8)
                      obtain ⟨bsA, hbsA, hm8c⟩ := region_sep_unpack_cl
                        (by fperm hm8b : (region atomRaw atomCap0 ⋆ _) m8)
                      obtain ⟨bsN, hbsN, hm8d⟩ := region_sep_unpack_cl
                        (by fperm hm8c : (region nameRaw nameCap0 ⋆ _) m8)
                      let b0 : LkCanBufSt :=
                        { stkCap := 16#64, stkPtr := stkRaw, stkRaw := stkCap0
                          stkWords := [], stkTail := bsS
                          pathCap := 16#64, pathPtr := pathRaw, pathRaw := pathCap0
                          pathRecs := [], pathTail := bsP
                          atomCap := 16#64, atomPtr := atomRaw, atomRaw := atomCap0
                          atomRecs := [], atomTail := bsA
                          nameCap := 32#64, namePtr := nameRaw, nameRaw := nameCap0
                          nameRecs := [], nameTail := bsN }
                      have hb0Raw : b0.RawInv ext :=
                        ⟨hf4Init, rfl, by simp [b0], by dsimp [b0]; decide, by dsimp [b0]; decide,
                         by dsimp [b0]; omega, by dsimp [b0]; omega, by simp [b0, hbsS],
                         by simp [b0], by dsimp [b0]; decide, by dsimp [b0]; decide,
                         by dsimp [b0]; omega, by dsimp [b0]; omega, by simp [b0, hbsP],
                         by simp [b0], by dsimp [b0]; decide, by dsimp [b0]; decide,
                         by dsimp [b0]; omega, by dsimp [b0]; omega, by simp [b0, hbsA],
                         by simp [b0], by dsimp [b0]; decide, by dsimp [b0]; decide,
                         by dsimp [b0]; omega, by dsimp [b0]; omega, by simp [b0, hbsN]⟩
                      have hcs3 := lkTempStateLe_objWf_csSz hs3
                      have hmpzLe3 := lkTempStateLe_mpzBoundLe hs3
                      have hb0Mem : lkCanMemTz b0 rt H3 ext F m8 := by
                        unfold lkCanMemTz LkCanBufSt.ext4 allocMap4Can
                        dsimp only [b0, List.map_nil, lkCanAtomWords, List.flatMap_nil,
                          bytes64, List.nil_append]
                        fperm hm8d
                      let outerProj : LkCanBufSt × BitVec 64 × BitVec 64 × BitVec 64 ×
                          BitVec 32 × BitVec 32 → Tup Val lkCanOuterTsCL :=
                        fun ⟨b, al, nl, mid, oom, pass⟩ =>
                          (b.stkCap, b.pathCap, b.atomCap, b.nameCap, b.stkPtr, b.pathPtr,
                           b.atomPtr, b.namePtr, al, nl, mid, oom, pass, ())
                      let outerInv : LkCanBufSt × BitVec 64 × BitVec 64 × BitVec 64 ×
                          BitVec 32 × BitVec 32 → Prop :=
                        fun ⟨b, al, nl, mid, oom, pass⟩ =>
                          b.RawInv ext ∧ lkCanNamesWfTz b H3 ∧
                          al.toNat = b.atomRecs.length ∧ nl.toNat = b.nameRecs.length ∧
                          (oom = 0#32 ∨ oom = 1#32) ∧ (pass = 0#32 ∨ pass = 1#32 ∨ pass = 2#32) ∧
                          (oom = 0#32 →
                            b.stkWords = [] ∧
                            (pass = 0#32 → b.atomRecs = [] ∧ mid = 0#64) ∧
                            (pass = 1#32 →
                              mid.toNat = b.atomRecs.length ∧
                              b.atomRecs.map LkCanAtomRec.atom =
                                lkCanonExpand (lkLevelNormalizeLex lv) [] 0 []) ∧
                            (pass = 2#32 →
                              mid.toNat ≤ b.atomRecs.length ∧
                              (b.atomRecs.take mid.toNat).map LkCanAtomRec.atom =
                                lkCanonExpand (lkLevelNormalizeLex lv) [] 0 [] ∧
                              (b.atomRecs.drop mid.toNat).map LkCanAtomRec.atom =
                                lkCanonExpand (lkLevelNormalizeLex lu) [] 0 []))
                      refine wp_while_record_break (brkTs := lkCanOuterTsCL) (lpTs :=
                        lkCanOuterTsCL)
                        outerProj
                          (fun st => outerInv st ∧ (st.2.2.2.2.1 ≠ 0#32 ∨ st.2.2.2.2.2 = 2#32))
                        (fun st => lkCanMemTz st.1 rt H3 ext F)
                        outerProj (fun st => (if st.2.2.2.2.1 = 0#32 then 1 else 0) +
                          (2 - st.2.2.2.2.2.toNat))
                        outerInv (fun st => lkCanMemTz st.1 rt H3 ext F) emp
                        (fun _B ⟨b, al, nl, mid, oom, pass⟩ ml ⟨hinv, hdone⟩ hml => by
                          rw [sep_emp] at hml; refine wp_blocks_get_here_cl ?_
                          dsimp only [outerProj, Prod.fst, Prod.snd]
                          rcases hinv with ⟨hRaw, hNWf, halEq, hnlEq, hoomC, hpassC, hSem⟩
                          have hResPost : ∀ res : BitVec 32,
                              (oom = 0#32 → res = if (lkLevelNormalizeLex lv).canonLe
                                (lkLevelNormalizeLex lu) then 1#32 else 0#32) →
                              (oom ≠ 0#32 → res = 2#32) →
                              wp Γ Q X
                                (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                                  (Arg.var rt, Arg.var b.namePtr, ()) fun _ =>
                                Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                                  (Arg.var rt, Arg.var b.atomPtr, ()) fun _ =>
                                Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                                  (Arg.var rt, Arg.var b.pathPtr, ()) fun _ =>
                                Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                                  (Arg.var rt, Arg.var b.stkPtr, ()) fun _ =>
                                Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                                  (Arg.var rt, Arg.var nu, ()) fun _ =>
                                Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                                  (Arg.var rt, Arg.var nv, ()) fun _ =>
                                Expr.ret (Arg.var res, ())) ml := fun res h0 h1 =>
                            lkCanFreeAll_le_wp hFree hDec hRaw hExtFr hs3Sw hml
                              fun H' m' hle3' hs' hm' =>
                              hQ0 res H' m' (lkHeapLeOn_protectedLe_trans hs1 hle13 hle3') hs' hm'
                                (by rcases hoomC with rfl | rfl
                                    · left; rw [h0 rfl]; simp [lkLevelIsGeqBool, huv, hgc]
                                    · right; exact h1 (by decide))
                          refine wp_join_state1 (t := i32) (α := BitVec 32) id
                            (fun res m' => m' = ml ∧
                              (oom = 0#32 → res = if (lkLevelNormalizeLex lv).canonLe
                                (lkLevelNormalizeLex lu) then 1#32 else 0#32) ∧
                              (oom ≠ 0#32 → res = 2#32))
                            (fun _ res m' ⟨hmEq, h0, h1⟩ => by
                              subst hmEq; dsimp only [id, Blocks.get]; exact hResPost res h0 h1)
                            fun Jres hJres => ?_
                          apply FC.Head.head_wp_cmp_ne rfl rfl
                          rcases hoomC with rfl | rfl
                          · refine jnz_f (by dsimp only [Arg.val]; decide) ?_
                            have hp2 : pass = 2#32 := by
                              rcases hdone with hne | h2; exact absurd rfl hne; exact h2
                            obtain ⟨hmidLe, ha1Eq, ha2Eq⟩ := (hSem rfl).2.2.2 hp2
                            have hAtNb : ∀ r ∈ b.atomRecs,
                                (∀ nm, r.atom.var = some nm → LkNameNatsBound nm) ∧
                                (∀ nm ∈ r.atom.path, LkNameNatsBound nm) := by
                              intro r hr
                              have hm2 :
                                  r.atom ∈ (b.atomRecs.take mid.toNat).map LkCanAtomRec.atom ∨
                                  r.atom ∈ (b.atomRecs.drop mid.toNat).map LkCanAtomRec.atom := by
                                have hsp := List.take_append_drop mid.toNat b.atomRecs
                                have hr' : r ∈ b.atomRecs.take mid.toNat ++
                                    b.atomRecs.drop mid.toNat := by
                                  rwa [hsp]
                                rcases List.mem_append.mp hr' with h1 | h2
                                · exact Or.inl (List.mem_map_of_mem h1)
                                · exact Or.inr (List.mem_map_of_mem h2)
                              rcases hm2 with h1 | h2
                              · rw [ha1Eq] at h1; exact lkCanonExpand_nb hnvNb3 _ h1
                              · rw [ha2Eq] at h2; exact lkCanonExpand_nb hnuNb3 _ h2
                            refine lkCanLoopAi_le_wp (midAtoms := mid) (atomLen := al)
                              (onDone := fun res _ => Expr.jump Jres (Arg.var res, ()))
                              hNEq hwf3 hmpzLe3 hAtNb hRaw hNWf (by rw [halEq]; exact hmidLe)
                              halEq hml fun _ => ?_
                            apply FC.Head.head_wp_jump rfl rfl
                            exact hJres _ ml ⟨rfl,
                              fun _ => by unfold LkLevel.canonLe; rw [← ha1Eq, ← ha2Eq],
                              fun h => absurd rfl h⟩
                          · refine jnz_t (by dsimp only [Arg.val]; decide) ?_
                            apply FC.Head.head_wp_jump rfl rfl
                            exact hJres 2#32 ml
                              ⟨rfl, fun h => absurd h (by decide), fun _ => rfl⟩)
                        (fun _B _L ⟨b, al, nl, mid, oom, pass⟩ ml hB ih hinv hml => by
                          rw [sep_emp] at hml; refine wp_blocks_get_here_cl ?_
                          dsimp only [outerProj, Prod.fst, Prod.snd]
                          have hinvFull := hinv
                          rcases hinv with ⟨hRaw, hNWf, halEq, hnlEq, hoomC, hpassC, hSem⟩
                          apply FC.Head.head_wp_cmp_ult rfl rfl
                          rcases hpassC with rfl | rfl | rfl
                          · refine jnz_t (by dsimp only [Arg.val]; decide) ?_
                            apply FC.Head.head_wp_cmp_ne rfl rfl
                            rcases hoomC with rfl | rfl
                            · refine jnz_f (by dsimp only [Arg.val]; decide) ?_
                              obtain ⟨hstkNil, h0Sem, _, _⟩ := hSem rfl
                              obtain ⟨hAtNil, _⟩ := h0Sem rfl
                              refine wp_join_state1 (t := i64) (α := Unit) (fun _ => nv)
                                (fun _ m1 => m1 = ml)
                                (fun _ _ m1 hm1 => by
                                  subst hm1; refine wp_blocks_get_here_cl ?_
                                  dsimp only [Prod.fst, Prod.snd]
                                  exact lkCanOuterPass_le_wp hRealloc hTag hGet hNEq hwf3 hcs3
                                    hmpzLe3 (Or.inl rfl) hRaw hNWf hstkNil halEq hnlEq hnvReal3
                                    hnvNb3
                                    (Nat.lt_trans (liveLevelIn_structDepth_lt_2_60 hal3 hnvReal3)
                                      (by decide))
                                    hAtNil hml fun b3 al3 nl3 oom3 m3 hR3 hN3 hal3 hnl3 hoom3 hS3
                                      hm3 =>
                                    ih (b3, al3, nl3, al3, oom3, 1#32) m3
                                      (by rcases hoom3 with rfl | rfl <;> simp)
                                      ⟨hR3, hN3, hal3, hnl3, hoom3, Or.inr (Or.inl rfl),
                                       fun h0 => by
                                         obtain ⟨hsw3, _, hev3⟩ := hS3 h0
                                         exact ⟨hsw3, fun h => absurd h (by decide),
                                           fun _ => ⟨hal3, by simpa using hev3⟩,
                                           fun h => absurd h (by decide)⟩⟩
                                      (by rw [sep_emp]; exact hm3))
                                fun Jr hJr => by
                                  apply FC.Head.head_wp_cmp_eq rfl rfl
                                  refine jnz_t (by dsimp only [Arg.val]; decide) ?_
                                  apply FC.Head.head_wp_jump rfl rfl; exact hJr () ml rfl
                            · refine jnz_t (by dsimp only [Arg.val]; decide) ?_
                              apply FC.Head.head_wp_jump rfl rfl
                              exact hB (b, al, nl, mid, 1#32, 0#32) ml
                                ⟨hinvFull, Or.inl (by dsimp only; decide)⟩
                                (by rw [sep_emp]; exact hml)
                          · refine jnz_t (by dsimp only [Arg.val]; decide) ?_
                            apply FC.Head.head_wp_cmp_ne rfl rfl
                            rcases hoomC with rfl | rfl
                            · refine jnz_f (by dsimp only [Arg.val]; decide) ?_
                              obtain ⟨hstkNil, _, h1Sem, _⟩ := hSem rfl
                              obtain ⟨hmidEq, ha1Eq⟩ := h1Sem rfl
                              refine wp_join_state1 (t := i64) (α := Unit) (fun _ => nu)
                                (fun _ m1 => m1 = ml)
                                (fun _ _ m1 hm1 => by
                                  subst hm1; refine wp_blocks_get_here_cl ?_
                                  dsimp only [Prod.fst, Prod.snd]
                                  exact lkCanOuterPass_le_wp hRealloc hTag hGet hNEq hwf3 hcs3
                                    hmpzLe3 (Or.inr rfl) hRaw hNWf hstkNil halEq hnlEq hnuReal3
                                    hnuNb3
                                    (Nat.lt_trans (liveLevelIn_structDepth_lt_2_60 hal3 hnuReal3)
                                      (by decide))
                                    rfl hml fun b3 al3 nl3 oom3 m3 hR3 hN3 hal3 hnl3 hoom3 hS3
                                      hm3 =>
                                    ih (b3, al3, nl3, mid, oom3, 2#32) m3
                                      (by rcases hoom3 with rfl | rfl <;> simp)
                                      ⟨hR3, hN3, hal3, hnl3, hoom3, Or.inr (Or.inr rfl),
                                       fun h0 => by
                                         obtain ⟨hsw3, htk3, hev3⟩ := hS3 h0
                                         have hmidLe3 : mid.toNat ≤ b3.atomRecs.length := by
                                           have := congrArg List.length htk3
                                           simp [List.length_take] at this; omega
                                         refine ⟨hsw3, fun h => absurd h (by decide),
                                           fun h => absurd h (by decide),
                                           fun _ => ⟨hmidLe3, by rw [hmidEq, htk3, ha1Eq], ?_⟩⟩
                                         have hdp := congrArg (List.drop mid.toNat) hev3
                                         rw [← List.map_drop, hmidEq,
                                           ← List.length_map (f := LkCanAtomRec.atom),
                                           List.drop_left] at hdp
                                         rwa [List.length_map, ← hmidEq] at hdp⟩
                                      (by rw [sep_emp]; exact hm3))
                                fun Jr hJr => by
                                  apply FC.Head.head_wp_cmp_eq rfl rfl
                                  refine jnz_f (by dsimp only [Arg.val]; decide) ?_
                                  apply FC.Head.head_wp_jump rfl rfl; exact hJr () ml rfl
                            · refine jnz_t (by dsimp only [Arg.val]; decide) ?_
                              apply FC.Head.head_wp_jump rfl rfl
                              exact hB (b, al, nl, mid, 1#32, 1#32) ml
                                ⟨hinvFull, Or.inl (by dsimp only; decide)⟩
                                (by rw [sep_emp]; exact hml)
                          · refine jnz_f (by dsimp only [Arg.val]; decide) ?_
                            apply FC.Head.head_wp_jump rfl rfl
                            exact hB (b, al, nl, mid, oom, 2#32) ml
                              ⟨hinvFull, Or.inr rfl⟩ (by rw [sep_emp]; exact hml))
                        (fun _ _ _ hL => hL (b0, 0#64, 0#64, 0#64, 0#32, 0#32) m8
                          (by
                            dsimp only [outerInv]
                            refine ⟨hb0Raw, ⟨fun _ h => by simp [b0] at h,
                              fun _ h => by simp [b0] at h, fun _ h => by simp [b0] at h⟩,
                              rfl, rfl, Or.inl rfl, Or.inl rfl,
                              fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩,
                                fun h => absurd h (by decide),
                                fun h => absurd h (by decide)⟩⟩)
                          (by rw [sep_emp]; exact hb0Mem))
          · apply FC.Head.head_wp_cmp_ne rfl rfl
            exact jnz_t (by decide) (hdrop2 2#32 m4 hm4 (Or.inr rfl))
  · apply FC.Head.head_wp_cmp_ne rfl rfl; refine jnz_t (by decide) ?_
    apply FC.Head.head_wp_ret rfl
    exact hQ0 2#32 H1 m1 (LkHeapLeOn.refl _ H1) hs1 hm1 (Or.inr rfl)

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkLevelIsGeqLeSpec
#assert_std3 lkLevelIsGeqLeSpec_xfree
#assert_std3 lk_level_is_geq_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlGeq
