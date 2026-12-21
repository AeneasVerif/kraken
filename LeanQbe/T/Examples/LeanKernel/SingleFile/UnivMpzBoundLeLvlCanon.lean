/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlDec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpCanonDom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpCanonStep
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inclusive-MPZ Canonicalization Dom & Leaf WPs (`SingleFile/UnivMpzBoundLeLvlCanon`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) inclusive-MPZ mirrors of
`lkCanFreeAll`, `lkCanLoop{P1,P2,Aj,Ai}`, `lkCanInPath`, and `lkCanLeafFull`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option Elab.async false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlCanon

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormSub
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpGeqCore
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpCanonDom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpCanonStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlDec
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLvlCanon leaked arch imports: {arch.toList}"

local fc_simp_set! wpCD := [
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

private theorem lkCanFreeBytes_tz {Γ : Env} {rt p : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {cap : Nat} {bs : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost} {k : Expr Val Cont [i32]}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hp0 : p ≠ 0#64) (hpos : 0 < cap)
    (hext : ext p = some cap) (hlen : bs.length = cap)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ bytes p bs ⋆ F) m)
    (hk : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.erase ext p) ⋆ F) m' →
      wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
      (Arg.var rt, Arg.var p, ()) fun _ => k) m := by
  refine wpCall hFree <| lkTwoZoneExt_free (cap := cap) hp0 hpos hext ?_ (fun m' _ hm' => hk m' hm')
  have hm1 : (bytes p bs ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m := by fperm hm
  have hm2 : (region p cap ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m :=
    sep_mono (fun _ hb => (⟨bs, hlen, hb.symm⟩ : region p cap _)) hm1
  fperm hm2

/-- Frees all 4 buffers (`names`, `atoms`, `path`, `stk`) and drops `nu`, `nv` with exact RC
preservation on `LkTempStateLe`, returning `res`. -/
theorem lkCanFreeAll_le_wp {Γ : Env} {rt nu nv : BitVec 64} {res : BitVec 32}
    {H0 H : LkHeapMap} {R0 T : BitVec 64 → Nat} {ext : AllocMap}
    {F : Mem 64 → Prop} {b : LkCanBufSt} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hRaw : b.RawInv ext) (hExtFr : LkExtFramed ext F)
    (hs : LkTempStateLe H0 R0 H (rcAdd1 (rcAdd1 T nv) nu))
    (hm : lkCanMemTz b rt H ext F m)
    (hQ : ∀ H' m', LkHeapLeOn (LkProtected H0 H T) H H' → LkTempStateLe H0 R0 H' T →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (res, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var b.namePtr, ())
        fun _ =>
      Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var b.atomPtr, ())
        fun _ =>
      Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var b.pathPtr, ())
        fun _ =>
      Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var b.stkPtr, ())
        fun _ =>
      Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var nu, ()) fun _ =>
      Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var nv, ()) fun _ =>
      Expr.ret (Arg.var res, ())) m := by
  rcases hRaw with ⟨hf4, _, _, hscP, _, hscG, _, hstkL, _, hpcP, _, hpcG, _, hpathL,
    _, hacP, _, hacG, _, hatomL, _, hncP, _, hncG, _, hnameL⟩
  rcases hf4 with ⟨h10, h20, h30, h40, he1, he2, he3, he4, h12, h13, h14, h23, h24, h34⟩
  have hlk := allocMap4Can_lookup (c1 := b.stkRaw) (c2 := b.pathRaw)
    (c3 := b.atomRaw) (c4 := b.nameRaw)
    ⟨h10, h20, h30, h40, he1, he2, he3, he4, h12, h13, h14, h23, h24, h34⟩
  unfold lkCanMemTz LkCanBufSt.ext4 at hm
  refine lkCanFreeBytes_tz (bs := bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) hFree h40
    (by omega) hlk.2.2.2
    (by rw [List.length_append, bytes64_length, List.length_map]; exact hnameL)
    (by fperm hm) fun m1 hm1 => ?_
  have h3lk : AllocMap.erase (allocMap4Can ext b.stkPtr b.stkRaw b.pathPtr b.pathRaw
      b.atomPtr b.atomRaw b.namePtr b.nameRaw) b.namePtr b.atomPtr = some b.atomRaw := by
    rw [AllocMap.erase_ne _ h34]; exact hlk.2.2.1
  refine lkCanFreeBytes_tz (bs := bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) hFree h30
    (by omega) h3lk
    (by rw [List.length_append, bytes64_length, lkCanAtomWords_length]; exact hatomL)
    (by fperm hm1) fun m2 hm2 => ?_
  have h2lk : AllocMap.erase (AllocMap.erase (allocMap4Can ext b.stkPtr b.stkRaw
      b.pathPtr b.pathRaw b.atomPtr b.atomRaw b.namePtr b.nameRaw) b.namePtr) b.atomPtr
      b.pathPtr = some b.pathRaw := by
    rw [AllocMap.erase_ne _ h23, AllocMap.erase_ne _ h24]; exact hlk.2.1
  refine lkCanFreeBytes_tz (bs := bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) hFree h20
    (by omega) h2lk
    (by rw [List.length_append, bytes64_length, List.length_map]; exact hpathL)
    (by fperm hm2) fun m3 hm3 => ?_
  have h1lk : AllocMap.erase (AllocMap.erase (AllocMap.erase (allocMap4Can ext b.stkPtr b.stkRaw
      b.pathPtr b.pathRaw b.atomPtr b.atomRaw b.namePtr b.nameRaw) b.namePtr) b.atomPtr)
      b.pathPtr b.stkPtr = some b.stkRaw := by
    rw [AllocMap.erase_ne _ h12, AllocMap.erase_ne _ h13, AllocMap.erase_ne _ h14]; exact hlk.1
  refine lkCanFreeBytes_tz (bs := bytes64 b.stkWords ++ b.stkTail) hFree h10 (by omega) h1lk
    (by rw [List.length_append, bytes64_length]; exact hstkL)
    (by fperm hm3) fun m4 hm4 => ?_
  rw [allocMap4Can_free_all ⟨h10, h20, h30, h40, he1, he2, he3, he4,
    h12, h13, h14, h23, h24, h34⟩] at hm4
  refine wpCall hDec <| lkTempStateLe_dec hs hExtFr hm4 fun _ H1 m5 hs1 hle1 hm5 =>
    wpCall hDec <| lkTempStateLe_dec hs1 hExtFr hm5 fun _ H2 m6 hs2 hle2 hm6 => ?_
  have hle1T : LkHeapLeOn (LkProtected H0 H T) H H1 :=
    LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T (rc_le_add1 T nv) hp) hle1
  have hsub12 : ∀ p, LkProtected H0 H T p → LkProtected H0 H1 T p := fun p hp =>
    hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
      (liveFootprint_reach hs.2.2.1 fun q hq => hs.2.2.2.1 q
        (Nat.lt_of_lt_of_le hq (Nat.le_trans (rc_le_add1 T nv q) (rc_le_add1 _ nu q))))
      (LkHeapLeOn.anti (fun _ h => Or.inr h) hle1T) (fun _ hr => TwoZoneReach.root hr) p hR)
  fsimp [wpCD]; exact hQ H2 m6 (LkHeapLeOn.trans hle1T (LkHeapLeOn.anti hsub12 hle2)) hs2 hm6


section DomLoopsTz
variable {Γ : Env} {rt pool : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop}
  {b : LkCanBufSt} {m : Mem 64} {Q : Post [i32]} {X : XPost}

private theorem wp_ePassI32_tz {J : Cont [i32]} {entry : Tup Cont [[i32]] → Expr Val Cont [i32]}
    (h : ∀ J' : Cont [i32], (∀ x m', J (x, ()) m' → J' (x, ()) m') →
      wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (ePassI32 J entry) m :=
  wp_join_group J (fun _ ⟨x, ⟨⟩⟩ ml hx => by simpa [wp, Blocks.get, vals] using hx)
    fun J' hJ' => h J' (fun x m' hx => hJ' (x, ()) m' hx)

theorem lkCanLoopP1_le_wp (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hwf : LkHeapWf H) (hmpzLe : LkHeapMpzBoundLe H)
    {off1 len1 target : BitVec 64} {tNm : LkName}
    (hNmNb : ∀ nm ∈ ((b.nameRecs.drop off1.toNat).take len1.toNat).map Prod.fst, LkNameNatsBound nm)
    (htNb : LkNameNatsBound tNm)
    {onDone : BitVec 32 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H)
    (hoff : off1.toNat + len1.toNat ≤ b.nameRecs.length)
    (htR : LiveNameIn H target tNm) (hm : lkCanMemTz b rt H ext F m)
    (hDone : ∀ p1Fin, wp Γ Q X (onDone (if (((b.nameRecs.drop off1.toNat).take len1.toNat).map
        Prod.fst).contains tNm then 1#32 else 0#32) p1Fin) m) :
    wp Γ Q X (eCanLoopP1 pool b.namePtr off1 len1 target onDone) m := by
  let p1List := ((b.nameRecs.drop off1.toNat).take len1.toNat).map Prod.fst
  have hp1Len : p1List.length = len1.toNat := by
    simp [p1List, List.length_map, List.length_take, List.length_drop]; omega
  have hnameB := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfitN : 8 * (b.nameRecs.map Prod.snd).length + b.nameTail.length < 2 ^ 64 := by
    rw [List.length_map]; omega
  refine wp_join_state (ts := [i32, i64]) (α := BitVec 64)
    (fun p1Fin => (if p1List.contains tNm then 1#32 else 0#32, p1Fin, ()))
    (fun _ m1 => m1 = m) (fun _ p1Fin m1 hm1 => by subst hm1; exact hDone p1Fin) fun Jb hJb => ?_
  refine wp_while_record_pure (ts := [i64]) (α := BitVec 64)
    (fun p1 => (p1, ())) (fun p1 => len1.toNat - p1.toNat)
    (fun p1 => p1.toNat ≤ len1.toNat ∧ (p1List.drop p1.toNat).contains tNm = p1List.contains tNm)
    (fun _ hL => hL 0#64 ⟨Nat.zero_le _, by simp⟩)
    fun _ p1 ⟨hle, hcont⟩ ih => ?_
  dsimp only [Blocks.get] at hle hcont ⊢; fsimp [wpCD]
  by_cases hlt : p1.toNat < len1.toNat
  · refine jnz_t (bv64_ult_t hlt) ?_
    have hidx : (off1 + p1).toNat = off1.toNat + p1.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hidxLt : (off1 + p1).toNat < (b.nameRecs.map Prod.snd).length := by
      rw [List.length_map]; omega
    have hnmMem : (bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
         bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆ F)) m := by
      unfold lkCanMemTz at hm; fperm hm
    refine lkU64LoadAt hidxLt hfitN hnmMem ?_
    have hget : (b.nameRecs.map Prod.snd)[(off1 + p1).toNat]'hidxLt =
        (b.nameRecs[off1.toNat + p1.toNat]'(by omega)).2 := by simp [List.getElem_map, hidx]
    rw [hget]
    have hnrR : LiveNameIn H (b.nameRecs[off1.toNat + p1.toNat]'(by omega)).2
        (b.nameRecs[off1.toNat + p1.toNat]'(by omega)).1 := hNWf.2.1 _ (List.getElem_mem _)
    have hmW : (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
        (bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
      unfold lkCanMemTz at hm; fperm hm
    have hp1El : p1List[p1.toNat]'(by omega) =
        (b.nameRecs[off1.toNat + p1.toNat]'(by omega)).1 := by
      simp [p1List, List.getElem_map, List.getElem_take, List.getElem_drop]
    refine wpCall hNEq <| lkTwoZoneExt_name_eq_le hwf hmpzLe hmW hnrR htR
      (hp1El ▸ hNmNb _ (List.getElem_mem _)) htNb ?_
    have hdrop := list_contains_drop_iff p1List p1.toNat tNm (by omega)
    rw [hp1El] at hdrop
    cases heq : ((b.nameRecs[off1.toNat + p1.toNat]'(by omega)).1 == tNm) with
    | true =>
      have hsym : (tNm == (b.nameRecs[off1.toNat + p1.toNat]'(by omega)).1) = true := by
        rw [beq_iff_eq] at heq ⊢; exact heq.symm
      rw [hsym, Bool.true_or] at hdrop
      have hct : p1List.contains tNm = true := by rw [← hcont, hdrop]
      fsimp [wpCD]
      exact jnz_ne_t (by decide) (by have h := hJb p1 m rfl; rw [hct] at h; simpa using h)
    | false =>
      have hsym : (tNm == (b.nameRecs[off1.toNat + p1.toNat]'(by omega)).1) = false := by
        rw [beq_eq_false_iff_ne] at heq ⊢; exact Ne.symm heq
      rw [hsym, Bool.false_or] at hdrop; fsimp [wpCD]
      have hp1n : (p1 + 1#64).toNat = p1.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact jnz_ne_f rfl (ih (p1 + 1#64) (by rw [hp1n]; omega)
        ⟨by rw [hp1n]; omega, by rw [hp1n, ← hdrop, hcont]⟩)
  · refine jnz_f (bv64_ult_f hlt) ?_
    have hdnil : p1List.drop p1.toNat = [] := by rw [List.drop_eq_nil_iff]; omega
    rw [hdnil] at hcont
    have hcf : p1List.contains tNm = false := by simpa using hcont.symm
    have h := hJb p1 m rfl; rw [hcf] at h; simpa using h

theorem lkCanLoopP2_le_wp (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hwf : LkHeapWf H) (hmpzLe : LkHeapMpzBoundLe H)
    {off1 len1 off2 len2 : BitVec 64}
    (hNmNb1 : ∀ nm ∈ ((b.nameRecs.drop off1.toNat).take len1.toNat).map Prod.fst,
      LkNameNatsBound nm)
    (hNmNb2 : ∀ nm ∈ ((b.nameRecs.drop off2.toNat).take len2.toNat).map Prod.fst,
      LkNameNatsBound nm)
    {onDone : BitVec 32 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H)
    (hoff1 : off1.toNat + len1.toNat ≤ b.nameRecs.length)
    (hoff2 : off2.toNat + len2.toNat ≤ b.nameRecs.length)
    (hm : lkCanMemTz b rt H ext F m)
    (hDone : ∀ p2Fin, wp Γ Q X (onDone (if lkCanonPathSubset
        (((b.nameRecs.drop off2.toNat).take len2.toNat).map Prod.fst)
        (((b.nameRecs.drop off1.toNat).take len1.toNat).map Prod.fst)
        then 1#32 else 0#32) p2Fin) m) :
    wp Γ Q X (eCanLoopP2 pool b.namePtr off1 len1 off2 len2 onDone) m := by
  let p1List := ((b.nameRecs.drop off1.toNat).take len1.toNat).map Prod.fst
  let p2List := ((b.nameRecs.drop off2.toNat).take len2.toNat).map Prod.fst
  have hp2Len : p2List.length = len2.toNat := by
    simp [p2List, List.length_map, List.length_take, List.length_drop]; omega
  have hnameB := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfitN : 8 * (b.nameRecs.map Prod.snd).length + b.nameTail.length < 2 ^ 64 := by
    rw [List.length_map]; omega
  refine wp_join_state (ts := [i32, i64]) (α := BitVec 64)
    (fun p2Fin => (if lkCanonPathSubset p2List p1List then 1#32 else 0#32, p2Fin, ()))
    (fun _ m1 => m1 = m) (fun _ p2Fin m1 hm1 => by subst hm1; exact hDone p2Fin) fun Jb hJb => ?_
  refine wp_while_record_pure (ts := [i64]) (α := BitVec 64)
    (fun p2 => (p2, ())) (fun p2 => len2.toNat - p2.toNat)
    (fun p2 => p2.toNat ≤ len2.toNat ∧
      lkCanonPathSubset (p2List.drop p2.toNat) p1List = lkCanonPathSubset p2List p1List)
    (fun _ hL => hL 0#64 ⟨Nat.zero_le _, by simp⟩)
    fun _ p2 ⟨hle, hsub⟩ ih => ?_
  dsimp only [Blocks.get] at hle hsub ⊢; fsimp [wpCD]
  by_cases hlt : p2.toNat < len2.toNat
  · refine jnz_t (bv64_ult_t hlt) ?_
    have hidx : (off2 + p2).toNat = off2.toNat + p2.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hidxLt : (off2 + p2).toNat < (b.nameRecs.map Prod.snd).length := by
      rw [List.length_map]; omega
    have hnmMem : (bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
         bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆ F)) m := by
      unfold lkCanMemTz at hm; fperm hm
    refine lkU64LoadAt hidxLt hfitN hnmMem ?_
    have hget : (b.nameRecs.map Prod.snd)[(off2 + p2).toNat]'hidxLt =
        (b.nameRecs[off2.toNat + p2.toNat]'(by omega)).2 := by simp [List.getElem_map, hidx]
    rw [hget]
    have htR : LiveNameIn H (b.nameRecs[off2.toNat + p2.toNat]'(by omega)).2
        (b.nameRecs[off2.toNat + p2.toNat]'(by omega)).1 := hNWf.2.1 _ (List.getElem_mem _)
    have hp2El : p2List[p2.toNat]'(by omega) =
        (b.nameRecs[off2.toNat + p2.toNat]'(by omega)).1 := by
      simp [p2List, List.getElem_map, List.getElem_take, List.getElem_drop]
    refine lkCanLoopP1_le_wp hNEq hwf hmpzLe hNmNb1 (hp2El ▸ hNmNb2 _ (List.getElem_mem _))
      hRaw hNWf hoff1 htR hm fun _ => ?_
    have hdrop := list_all_drop_iff p2List p2.toNat (fun n => p1List.contains n) (by omega)
    rw [hp2El] at hdrop; unfold lkCanonPathSubset at hsub
    cases hc : p1List.contains (b.nameRecs[off2.toNat + p2.toNat]'(by omega)).1 with
    | false =>
      rw [hc, Bool.false_and] at hdrop
      have hsf : lkCanonPathSubset p2List p1List = false := by
        unfold lkCanonPathSubset; rw [← hsub, hdrop]
      simp only [Bool.false_eq_true, ↓reduceIte]; fsimp [wpCD]
      exact jnz_p rfl (by simpa [hsf] using hJb p2 m rfl)
    | true =>
      rw [hc, Bool.true_and] at hdrop; simp only [↓reduceIte]; fsimp [wpCD]
      have hp2n : (p2 + 1#64).toNat = p2.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact jnz_np (by decide) (ih (p2 + 1#64) (by rw [hp2n]; omega)
        ⟨by rw [hp2n]; omega, by unfold lkCanonPathSubset; rw [hp2n, ← hdrop, hsub]⟩)
  · refine jnz_f (bv64_ult_f hlt) ?_
    have hdnil : p2List.drop p2.toNat = [] := by rw [List.drop_eq_nil_iff]; omega
    unfold lkCanonPathSubset at hsub; rw [hdnil] at hsub
    have hst : lkCanonPathSubset p2List p1List = true := by
      unfold lkCanonPathSubset; simpa using hsub.symm
    simpa [hst] using hJb p2 m rfl

theorem lkCanLoopAj_le_wp (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hwf : LkHeapWf H) (hmpzLe : LkHeapMpzBoundLe H)
    (hAtNb : ∀ r ∈ b.atomRecs, (∀ nm, r.atom.var = some nm → LkNameNatsBound nm) ∧
      (∀ nm ∈ r.atom.path, LkNameNatsBound nm))
    {r1 : LkCanAtomRec}
    (hr1Nb : (∀ nm, r1.atom.var = some nm → LkNameNatsBound nm) ∧
      (∀ nm ∈ r1.atom.path, LkNameNatsBound nm))
    {midAtoms atomLen : BitVec 64}
    {onDone : BitVec 32 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H) (hr1Wf : lkCanAtomWfTz r1 H b.nameRecs)
    (hmidLe : midAtoms.toNat ≤ atomLen.toNat) (hatomEq : atomLen.toNat = b.atomRecs.length)
    (hm : lkCanMemTz b rt H ext F m)
    (hDone : ∀ ajFin, wp Γ Q X (onDone (if ((b.atomRecs.drop midAtoms.toNat).map
        LkCanAtomRec.atom).any (fun a2 => r1.atom.le a2) then 1#32 else 0#32) ajFin) m) :
    wp Γ Q X (eCanLoopAj pool b.atomPtr b.namePtr r1.varPtr (BitVec.ofNat 64 r1.atom.k)
      r1.noff r1.nlen midAtoms atomLen onDone) m := by
  let a2List := (b.atomRecs.drop midAtoms.toNat).map LkCanAtomRec.atom
  have ha2Len : a2List.length = atomLen.toNat - midAtoms.toNat := by
    simp [a2List, List.length_map, List.length_drop, hatomEq]
  have hatomB := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfitA : 8 * (4 * b.atomRecs.length) + b.atomTail.length < 2 ^ 64 := by omega
  refine wp_join_state (ts := [i32, i64]) (α := BitVec 64)
    (fun ajFin => (if a2List.any (fun a2 => r1.atom.le a2) then 1#32 else 0#32, ajFin, ()))
    (fun _ m1 => m1 = m) (fun _ ajFin m1 hm1 => by subst hm1; exact hDone ajFin) fun Jb hJb => ?_
  refine wp_while_record_pure (ts := [i64]) (α := BitVec 64)
    (fun aj => (aj, ())) (fun aj => atomLen.toNat - aj.toNat)
    (fun aj => midAtoms.toNat ≤ aj.toNat ∧ aj.toNat ≤ atomLen.toNat ∧
      (a2List.drop (aj.toNat - midAtoms.toNat)).any (fun a2 => r1.atom.le a2) =
        a2List.any (fun a2 => r1.atom.le a2))
    (fun _ hL => hL midAtoms ⟨Nat.le_refl _, hmidLe, by simp⟩)
    fun _ aj ⟨hge, hle, hany⟩ ih => ?_
  dsimp only [Blocks.get] at hge hle hany ⊢; fsimp [wpCD]
  by_cases hlt : aj.toNat < atomLen.toNat
  · refine jnz_t (bv64_ult_t hlt) ?_
    have hajLt : aj.toNat < b.atomRecs.length := by omega
    have hAMem : (bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
         bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
      unfold lkCanMemTz at hm; fperm hm
    obtain ⟨hld0, hld1, hld2, hld3⟩ := lkCanQuadLoadAt hajLt hfitA hAMem
    let r2 := b.atomRecs[aj.toNat]'hajLt
    have hr2Wf : lkCanAtomWfTz r2 H b.nameRecs := hNWf.2.2 _ (List.getElem_mem _)
    refine ⟨_, hld0, _, hld1, ?_⟩
    let headOk : Bool := match r1.atom.var, r2.atom.var with
      | none, none => decide (r1.atom.k ≤ r2.atom.k)
      | none, some _ => decide (r1.atom.k ≤ r2.atom.k + 1)
      | some v1, some v2 => v1 == v2 && decide (r1.atom.k ≤ r2.atom.k)
      | some _, none => false
    have hleEq : r1.atom.le r2.atom =
        (headOk && lkCanonPathSubset r2.atom.path r1.atom.path) := by
      dsimp only [LkCanonAtom.le, headOk]
      cases r1.atom.var <;> cases r2.atom.var <;> simp [Bool.and_assoc]
    have ha2El : a2List[aj.toNat - midAtoms.toNat]'(by omega) = r2.atom := by
      simp [a2List, r2, List.getElem_map, List.getElem_drop,
        show midAtoms.toNat + (aj.toNat - midAtoms.toNat) = aj.toNat by omega]
    have hdrop := list_any_drop_iff a2List (aj.toNat - midAtoms.toNat) (fun a2 => r1.atom.le a2)
      (by omega)
    rw [ha2El, hleEq] at hdrop
    have hajn : (aj + 1#64).toNat = aj.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hsub1 : (aj + 1#64).toNat - midAtoms.toNat = (aj.toNat - midAtoms.toNat) + 1 := by omega
    refine wp_join_state1 (t := i32) (α := Unit) (fun _ => if headOk then 1#32 else 0#32)
      (fun _ m1 => m1 = m) (fun _ _ m1 hm1 => ?_) fun Jok hJok => ?_
    · subst hm1
      refine wp_join_state1 (t := i32) (α := Unit) (fun _ => 0#32)
        (fun _ m2 => m2 = m1 ∧ (headOk && lkCanonPathSubset r2.atom.path r1.atom.path) = false)
        (fun _ _ m2 ⟨hm2, hnotDom⟩ => by
          subst hm2; rw [hnotDom, Bool.false_or] at hdrop; fsimp [wpCD]
          exact ih (aj + 1#64) (by rw [hajn]; omega)
            ⟨by rw [hajn]; omega, by rw [hajn]; omega, by rw [hsub1, ← hdrop, hany]⟩)
        fun Jpost hJpost => ?_
      fsimp [wpCD]
      cases hok : headOk with
      | false => fsimp [wpCD]; exact jnz_ne_f rfl (hJpost () m1 ⟨rfl, by simp [hok]⟩)
      | true =>
        fsimp [wpCD]; refine jnz_ne_t (by decide) ⟨_, hld2, _, hld3, ?_⟩
        refine lkCanLoopP2_le_wp hNEq hwf hmpzLe
          (by rw [hr1Wf.2.2.2]; exact hr1Nb.2)
          (by rw [hr2Wf.2.2.2]; exact (hAtNb r2 (List.getElem_mem _)).2)
          hRaw hNWf hr1Wf.2.2.1 hr2Wf.2.2.1
          hm fun _ => ?_
        rw [hr1Wf.2.2.2, hr2Wf.2.2.2]
        cases hps : lkCanonPathSubset r2.atom.path r1.atom.path with
        | true =>
          rw [hok, hps, Bool.true_and, Bool.true_or] at hdrop
          have hat : a2List.any (fun a2 => r1.atom.le a2) = true := by rw [← hany, hdrop]
          fsimp [wpCD]
          exact jnz_ne_t (by decide) (by have h := hJb aj m1 rfl; rw [hat] at h; simpa using h)
        | false => fsimp [wpCD]; exact jnz_ne_f rfl (hJpost () m1 ⟨rfl, by simp [hok, hps]⟩)
    · have hk1t : (BitVec.ofNat 64 r1.atom.k).toNat = r1.atom.k := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hr1Wf.1; omega)]
      have hk2t : (BitVec.ofNat 64 r2.atom.k).toNat = r2.atom.k := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hr2Wf.1; omega)]
      have hk2p1 : (BitVec.ofNat 64 r2.atom.k + 1#64).toNat = r2.atom.k + 1 := by
        rw [BitVec.toNat_add, hk2t, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := hr2Wf.1; omega)]
      have hmW : (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
          (bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
           bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
           bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
           bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
        unfold lkCanMemTz at hm; fperm hm
      rcases hr1Wf with ⟨hk1Lt, hv1Wf, _, _⟩; rcases hr2Wf with ⟨hk2Lt, hv2Wf, _, _⟩
      fsimp [wpCD]
      cases hv1 : r1.atom.var with
      | none =>
        rw [hv1] at hv1Wf; dsimp only at hv1Wf
        refine jnz_p hv1Wf (wp_ePassI32_tz fun J1 hJ1 => ?_); fsimp [wpCD]
        cases hv2 : r2.atom.var with
        | none =>
          rw [hv2] at hv2Wf; dsimp only at hv2Wf
          refine jnz_p hv2Wf (wp_ePassI32_tz fun J2 hJ2 => ?_); fsimp [wpCD]
          have hule : (BitVec.ofNat 64 r1.atom.k).ule (BitVec.ofNat 64 r2.atom.k) =
              decide (r1.atom.k ≤ r2.atom.k) := by simp [BitVec.ule, hk1t, hk2t]
          have hh : headOk = decide (r1.atom.k ≤ r2.atom.k) := by simp [headOk, hv1, hv2]
          rw [hule]; cases hdk : decide (r1.atom.k ≤ r2.atom.k)
          · exact jnz_f rfl (hJ2 _ _ (hJ1 _ _ (by simpa [hh, hdk] using hJok () m rfl)))
          · exact jnz_t rfl (hJ2 _ _ (hJ1 _ _ (by simpa [hh, hdk] using hJok () m rfl)))
        | some nm2 =>
          rw [hv2] at hv2Wf; dsimp only at hv2Wf
          have hv2Ne : r2.varPtr ≠ 0#64 := liveNameIn_ne_zero_tz hv2Wf
          refine jnz_np hv2Ne (wp_ePassI32_tz fun J2 hJ2 => ?_); fsimp [wpCD]
          have hule :
              (BitVec.ofNat 64 r1.atom.k).ule (BitVec.ofNat 64 r2.atom.k + (1 : BitVec 64)) =
              decide (r1.atom.k ≤ r2.atom.k + 1) := by simp [BitVec.ule, hk1t, hk2p1]
          have hh : headOk = decide (r1.atom.k ≤ r2.atom.k + 1) := by simp [headOk, hv1, hv2]
          dsimp only [r2] at hule
          rw [hule]; cases hdk : decide (r1.atom.k ≤ r2.atom.k + 1)
          · exact jnz_f rfl (hJ2 _ _ (hJ1 _ _ (by simpa [hh, hdk] using hJok () m rfl)))
          · exact jnz_t rfl (hJ2 _ _ (hJ1 _ _ (by simpa [hh, hdk] using hJok () m rfl)))
      | some nm1 =>
        rw [hv1] at hv1Wf; dsimp only at hv1Wf
        have hv1Ne : r1.varPtr ≠ 0#64 := liveNameIn_ne_zero_tz hv1Wf
        refine jnz_np hv1Ne (wp_ePassI32_tz fun J1 hJ1 => ?_); fsimp [wpCD]
        cases hv2 : r2.atom.var with
        | none =>
          rw [hv2] at hv2Wf; dsimp only at hv2Wf
          have hh : headOk = false := by simp [headOk, hv1, hv2]
          exact jnz_ne_f hv2Wf (hJ1 _ _ (by simpa [hh] using hJok () m rfl))
        | some nm2 =>
          rw [hv2] at hv2Wf; dsimp only at hv2Wf
          have hv2Ne : r2.varPtr ≠ 0#64 := liveNameIn_ne_zero_tz hv2Wf
          refine jnz_ne_t hv2Ne (wp_ePassI32_tz fun J2 hJ2 => ?_); fsimp [wpCD]
          have hule : (BitVec.ofNat 64 r1.atom.k).ule (BitVec.ofNat 64 r2.atom.k) =
              decide (r1.atom.k ≤ r2.atom.k) := by simp [BitVec.ule, hk1t, hk2t]
          have hh : headOk = (nm1 == nm2 && decide (r1.atom.k ≤ r2.atom.k)) := by
            simp [headOk, hv1, hv2]
          rw [hule]; cases hdk : decide (r1.atom.k ≤ r2.atom.k)
          · exact jnz_f rfl
              (hJ2 _ _ (hJ1 _ _ (by simpa [hh, hdk, Bool.and_false] using hJok () m rfl)))
          · refine jnz_t rfl (wp_ePassI32_tz fun J3 hJ3 =>
              wpCall hNEq <| lkTwoZoneExt_name_eq_le hwf hmpzLe hmW hv1Wf hv2Wf
                (hr1Nb.1 nm1 hv1) ((hAtNb r2 (List.getElem_mem _)).1 nm2 hv2) ?_)
            cases hnm : (nm1 == nm2)
            · simp only [Bool.false_eq_true, ↓reduceIte]; fsimp [wpCD]
              exact jnz_ne_f rfl
                (hJ3 _ _ (hJ2 _ _ (hJ1 _ _ (by simpa [hh, hdk, hnm] using hJok () m rfl))))
            · simp only [↓reduceIte]; fsimp [wpCD]
              exact jnz_ne_t (by decide)
                (hJ3 _ _ (hJ2 _ _ (hJ1 _ _ (by simpa [hh, hdk, hnm] using hJok () m rfl))))
  · refine jnz_f (bv64_ult_f hlt) ?_
    have hdnil : a2List.drop (aj.toNat - midAtoms.toNat) = [] := by
      rw [List.drop_eq_nil_iff]; omega
    rw [hdnil] at hany
    have haf : a2List.any (fun a2 => r1.atom.le a2) = false := by simpa using hany.symm
    simpa [haf] using hJb aj m rfl

theorem lkCanLoopAi_le_wp (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hwf : LkHeapWf H) (hmpzLe : LkHeapMpzBoundLe H)
    (hAtNb : ∀ r ∈ b.atomRecs, (∀ nm, r.atom.var = some nm → LkNameNatsBound nm) ∧
      (∀ nm ∈ r.atom.path, LkNameNatsBound nm))
    {midAtoms atomLen : BitVec 64}
    {onDone : BitVec 32 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H)
    (hmidLe : midAtoms.toNat ≤ atomLen.toNat) (hatomEq : atomLen.toNat = b.atomRecs.length)
    (hm : lkCanMemTz b rt H ext F m)
    (hDone : ∀ aiFin, wp Γ Q X (onDone (if ((b.atomRecs.take midAtoms.toNat).map
        LkCanAtomRec.atom).all (fun a1 => ((b.atomRecs.drop midAtoms.toNat).map
          LkCanAtomRec.atom).any (fun a2 => a1.le a2)) then 1#32 else 0#32) aiFin) m) :
    wp Γ Q X (eCanLoopAi pool b.atomPtr b.namePtr midAtoms atomLen onDone) m := by
  let a1List := (b.atomRecs.take midAtoms.toNat).map LkCanAtomRec.atom
  let a2List := (b.atomRecs.drop midAtoms.toNat).map LkCanAtomRec.atom
  have ha1Len : a1List.length = midAtoms.toNat := by
    simp [a1List, List.length_map, List.length_take]; omega
  have hatomB := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfitA : 8 * (4 * b.atomRecs.length) + b.atomTail.length < 2 ^ 64 := by omega
  refine wp_join_state (ts := [i32, i64]) (α := BitVec 64)
    (fun aiFin => (if a1List.all (fun a1 => a2List.any (fun a2 => a1.le a2))
      then 1#32 else 0#32, aiFin, ()))
    (fun _ m1 => m1 = m) (fun _ aiFin m1 hm1 => by subst hm1; exact hDone aiFin) fun Jb hJb => ?_
  refine wp_while_record_pure (ts := [i64]) (α := BitVec 64)
    (fun ai => (ai, ())) (fun ai => midAtoms.toNat - ai.toNat)
    (fun ai => ai.toNat ≤ midAtoms.toNat ∧
      (a1List.drop ai.toNat).all (fun a1 => a2List.any (fun a2 => a1.le a2)) =
        a1List.all (fun a1 => a2List.any (fun a2 => a1.le a2)))
    (fun _ hL => hL 0#64 ⟨Nat.zero_le _, by simp⟩)
    fun _ ai ⟨hle, hall⟩ ih => ?_
  dsimp only [Blocks.get] at hle hall ⊢; fsimp [wpCD]
  by_cases hlt : ai.toNat < midAtoms.toNat
  · refine jnz_t (bv64_ult_t hlt) ?_
    have haiLt : ai.toNat < b.atomRecs.length := by omega
    have hAMem : (bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
         bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
      unfold lkCanMemTz at hm; fperm hm
    obtain ⟨hld0, hld1, hld2, hld3⟩ := lkCanQuadLoadAt haiLt hfitA hAMem
    let r1 := b.atomRecs[ai.toNat]'haiLt
    have hr1Wf : lkCanAtomWfTz r1 H b.nameRecs := hNWf.2.2 _ (List.getElem_mem _)
    refine ⟨_, hld0, _, hld1, _, hld2, _, hld3, ?_⟩
    refine lkCanLoopAj_le_wp hNEq hwf hmpzLe hAtNb
      (hAtNb r1 (List.getElem_mem _)) hRaw hNWf hr1Wf hmidLe hatomEq hm fun _ => ?_
    have ha1El : a1List[ai.toNat]'(by omega) = r1.atom := by
      simp [a1List, r1, List.getElem_map, List.getElem_take]
    have hdrop := list_all_drop_iff a1List ai.toNat
      (fun a1 => a2List.any (fun a2 => a1.le a2)) (by omega)
    rw [ha1El] at hdrop
    cases hdom : a2List.any (fun a2 => r1.atom.le a2) with
    | false =>
      rw [hdom, Bool.false_and] at hdrop
      have haf : a1List.all (fun a1 => a2List.any (fun a2 => a1.le a2)) = false := by
        rw [← hall, hdrop]
      simp only [Bool.false_eq_true, ↓reduceIte]; fsimp [wpCD]
      exact jnz_p rfl (by simpa [haf] using hJb ai m rfl)
    | true =>
      rw [hdom, Bool.true_and] at hdrop; simp only [↓reduceIte]; fsimp [wpCD]
      have hain : (ai + 1#64).toNat = ai.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact jnz_np (by decide) (ih (ai + 1#64) (by rw [hain]; omega)
        ⟨by rw [hain]; omega, by rw [hain, ← hdrop, hall]⟩)
  · refine jnz_f (bv64_ult_f hlt) ?_
    have hdnil : a1List.drop ai.toNat = [] := by rw [List.drop_eq_nil_iff]; omega
    rw [hdnil] at hall
    have hat : a1List.all (fun a1 => a2List.any (fun a2 => a1.le a2)) = true := by
      simpa using hall.symm
    simpa [hat] using hJb ai m rfl

end DomLoopsTz

/-! ## 3. Four Buffer-Grow & Leaf Helpers on `LkTwoZoneExtInv` -/

section GrowAndLeafTz
variable {Γ : Env} {rt pool : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop}
  {b : LkCanBufSt} {m : Mem 64} {Q : Post [i32]} {X : XPost}


theorem lkCanInPath_le_wp (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hwf : LkHeapWf H) (hmpzLe : LkHeapMpzBoundLe H)
    (hPathNb : ∀ r ∈ b.pathRecs, LkNameNatsBound r.1)
    {pathLen nmPtr : BitVec 64} {nm : LkName} (hnmNb : LkNameNatsBound nm)
    {onDone : BitVec 32 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H)
    (hplenEq : b.pathRecs.length = pathLen.toNat) (hnmR : LiveNameIn H nmPtr nm)
    (hm : lkCanMemTz b rt H ext F m)
    (hDone : ∀ piFin, wp Γ Q X
      (onDone (if (b.pathRecs.map Prod.fst).contains nm then 1#32 else 0#32) piFin) m) :
    wp Γ Q X
      (Expr.group (sig := [[i32, i64]]) (fun _Jb => Blocks.cons (fun p => onDone p.1 p.2.1)
        Blocks.nil) fun Jb =>
       Expr.group (sig := [[i64]]) (fun L => Blocks.cons (fun p =>
         nCmp64 CmpOp.ult (Arg.var p.1) (Arg.var pathLen) fun clt =>
         Expr.jnz (Arg.var clt)
           (nLdIdx8 (Arg.var b.pathPtr) (Arg.var p.1) fun pn =>
            Expr.call (as := [i64, i64, i64]) (bs := [i32]) "lk_name_eq"
              (Arg.var pool, Arg.var pn, Arg.var nmPtr, ()) fun eqr =>
            nCmp32 CmpOp.ne (Arg.var eqr.1) (Arg.imm 0) fun cne =>
            Expr.jnz (Arg.var cne)
              (Expr.jump Jb.1 (Arg.imm 1, Arg.var p.1, ()))
              (nBin64 (OpCode.add i64) (Arg.var p.1) (Arg.imm 1) fun pin =>
                Expr.jump L.1 (Arg.var pin, ())))
           (Expr.jump Jb.1 (Arg.imm 0, Arg.var p.1, ()))) Blocks.nil) fun L =>
       Expr.jump L.1 (Arg.imm 0, ())) m := by
  let pList := b.pathRecs.map Prod.fst
  have hpLen : pList.length = pathLen.toNat := by simp [pList, List.length_map, hplenEq]
  have hP := hRaw.2.2.2.2.2.2.2.2
  have hfitP : 8 * (b.pathRecs.map Prod.snd).length + b.pathTail.length < 2 ^ 64 := by
    rw [List.length_map]; omega
  refine wp_join_state (ts := [i32, i64]) (α := BitVec 64)
    (fun piFin => (if pList.contains nm then 1#32 else 0#32, piFin, ()))
    (fun _ m1 => m1 = m) (fun _ piFin m1 hm1 => by subst hm1; exact hDone piFin) fun Jb hJb => ?_
  refine wp_while_record_pure (ts := [i64]) (α := BitVec 64)
    (fun pi => (pi, ())) (fun pi => pathLen.toNat - pi.toNat)
    (fun pi => pi.toNat ≤ pathLen.toNat ∧ (pList.drop pi.toNat).contains nm = pList.contains nm)
    (fun _ hL => hL 0#64 ⟨Nat.zero_le _, by simp⟩)
    fun _ pi ⟨hle, hcont⟩ ih => ?_
  dsimp only [Blocks.get] at hle hcont ⊢; fsimp [wpCD]
  by_cases hlt : pi.toNat < pathLen.toNat
  · refine jnz_t (bv64_ult_t hlt) ?_
    have hpiLt : pi.toNat < (b.pathRecs.map Prod.snd).length := by rw [List.length_map]; omega
    have hPMem : (bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
         bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
      unfold lkCanMemTz at hm; fperm hm
    refine lkU64LoadAt hpiLt hfitP hPMem ?_
    rw [List.getElem_map]
    have hprR := hNWf.1 _ (List.getElem_mem (n := pi.toNat) (by omega))
    have hmW : (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
        (bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
      unfold lkCanMemTz at hm; fperm hm
    refine wpCall hNEq <| lkTwoZoneExt_name_eq_le hwf hmpzLe hmW hprR hnmR
      (hPathNb _ (List.getElem_mem (n := pi.toNat) (by omega))) hnmNb ?_
    have hdrop := list_contains_drop_iff pList pi.toNat nm (by omega)
    have hpEl : pList[pi.toNat]'(by omega) = (b.pathRecs[pi.toNat]'(by omega)).1 := by
      simp [pList, List.getElem_map]
    rw [hpEl] at hdrop
    cases heq : ((b.pathRecs[pi.toNat]'(by omega)).1 == nm) with
    | true =>
      have hsym : (nm == (b.pathRecs[pi.toNat]'(by omega)).1) = true := by
        rw [beq_iff_eq] at heq ⊢; exact heq.symm
      rw [hsym, Bool.true_or] at hdrop
      have hct : pList.contains nm = true := by rw [← hcont, hdrop]
      fsimp [wpCD]
      exact jnz_ne_t (by decide) (by have h := hJb pi m rfl; rw [hct] at h; simpa using h)
    | false =>
      have hsym : (nm == (b.pathRecs[pi.toNat]'(by omega)).1) = false := by
        rw [beq_eq_false_iff_ne] at heq ⊢; exact Ne.symm heq
      rw [hsym, Bool.false_or] at hdrop; fsimp [wpCD]
      have hpin : (pi + 1#64).toNat = pi.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact jnz_ne_f rfl (ih (pi + 1#64) (by rw [hpin]; omega)
        ⟨by rw [hpin]; omega, by rw [hpin, ← hdrop, hcont]⟩)
  · refine jnz_f (bv64_ult_f hlt) ?_
    have hdnil : pList.drop pi.toNat = [] := by rw [List.drop_eq_nil_iff]; omega
    rw [hdnil] at hcont
    have hcf : pList.contains nm = false := by simpa using hcont.symm
    have h := hJb pi m rfl; rw [hcf] at h; simpa using h


/-- `LkLevelNatsBound` invariant on a single canonicalization stack frame. -/
@[expose] def lkCanFrameNb : LkCanonFrame → Prop
  | .lvl l _ _ => LkLevelNatsBound l
  | .imax u v _ _ _ => LkLevelNatsBound u ∧ LkLevelNatsBound v
  | .pop => True

/-- `LkNameNatsBound` / `LkLevelNatsBound` invariant on canonicalization inner-loop state. -/
@[expose] def lkCanLoopNb (st : LkCanLoopSt) : Prop :=
  (∀ r ∈ st.b.pathRecs, LkNameNatsBound r.1) ∧ (∀ f ∈ st.frames, lkCanFrameNb f)

theorem lkCanLeafFull_le_wp
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hwf : LkHeapWf H) (hmpzLe : LkHeapMpzBoundLe H)
    (hPathNb : ∀ r ∈ b.pathRecs, LkNameNatsBound r.1)
    {L : Cont lkCanInnerTs} {baseAtoms : List LkCanAtomRec} {rootL : LkLevel}
    {fr : LkCanonFrame} {rest : List LkCanonFrame}
    {al nl pl top fu fk emitV : BitVec 64} {emitC isIMaxV : BitVec 32}
    {emitNm? : Option LkName} {imaxU? : Option LkLevel}
    (hemNb : ∀ nm, emitNm? = some nm → LkNameNatsBound nm)
    (hImNb : ∀ u, imaxU? = some u → LkLevelNatsBound u)
    (hrestNb : ∀ f ∈ rest, lkCanFrameNb f)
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
      lkCanLoopInvTz st' H ext baseAtoms rootL →
      (st'.oom = 0#32 → lkCanLoopNb st') →
      lkCanMemTz st'.b rt H ext F m' → L st'.proj m') :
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
      ⟨hR1, hN1, ha1.symm, hn1.symm, hp1.symm, htop, hsw1, Or.inr rfl, fun h => by cases h⟩
      (fun h => by cases h) hm1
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
                    have hnb2 : lkCanLoopNb ⟨b2, frs2, al2, nl2, pl2, top2, 0#32⟩ := by
                      have hpathEq : ∀ r ∈ b2.pathRecs,
                          r.1 ∈ b.pathRecs.map Prod.fst ∨
                          (∃ nm, emitNm? = some nm ∧ r.1 = nm) → LkNameNatsBound r.1 := by
                        intro r _ hr
                        rcases hr with h | ⟨nm, heq, rfl⟩
                        · obtain ⟨r0, hr0, heq0⟩ := List.mem_map.mp h
                          rw [← heq0]; exact hPathNb r0 hr0
                        · exact hemNb r.1 heq
                      cases emitNm? with
                      | none =>
                        dsimp only [lkCanEmitVRes] at hres2; rcases hres2 with ⟨rfl, hpr2, _⟩
                        refine ⟨fun r hr => hpathEq r hr (Or.inl (by
                          have hm := List.mem_map_of_mem (f := Prod.fst) hr
                          rwa [hpr2, hpr1, hprp] at hm)), hrestNb⟩
                      | some nm =>
                        cases imaxU? with
                        | none =>
                          dsimp only [lkCanEmitVRes] at hres2; rcases hres2 with ⟨rfl, hpr2, _⟩
                          refine ⟨fun r hr => hpathEq r hr (Or.inl (by
                            have hm := List.mem_map_of_mem (f := Prod.fst) hr
                            rwa [hpr2, hpr1, hprp] at hm)), hrestNb⟩
                        | some u =>
                          dsimp only [lkCanEmitVRes] at hres2; rcases hres2 with ⟨_, hrest2⟩
                          rw [hpr1, hprp] at hrest2
                          cases hct : (b.pathRecs.map Prod.fst).contains nm with
                          | true =>
                            rw [hct] at hrest2; simp only [↓reduceIte] at hrest2
                            rcases hrest2 with ⟨rfl, hpr2⟩
                            refine ⟨fun r hr => hpathEq r hr (Or.inl (by
                              have hm := List.mem_map_of_mem (f := Prod.fst) hr
                              rwa [hpr2] at hm)), fun f hf => by
                              rcases List.mem_cons.mp hf with rfl | hf
                              · exact hImNb u rfl
                              · exact hrestNb f hf⟩
                          | false =>
                            rw [hct] at hrest2
                            simp only [Bool.false_eq_true, ↓reduceIte] at hrest2
                            rcases hrest2 with ⟨rfl, hpr2⟩
                            refine ⟨fun r hr => by
                              have hm := List.mem_map_of_mem (f := Prod.fst) hr
                              rw [hpr2] at hm
                              rcases List.mem_append.mp hm with h1 | h2
                              · exact hpathEq r hr (Or.inl h1)
                              · exact hpathEq r hr (Or.inr ⟨nm, rfl, List.mem_singleton.mp h2⟩),
                              fun f hf => by
                              rcases List.mem_cons.mp hf with rfl | hf
                              · exact hImNb u rfl
                              · rcases List.mem_cons.mp hf with rfl | hf
                                · trivial
                                · exact hrestNb f hf⟩
                    have hih := ih ⟨b2, frs2, al2, nl2, pl2, top2, 0#32⟩ m2
                      (by simp only [LkCanLoopSt.meas, ↓reduceIte]; omega)
                      ⟨hR2, hN2, hal2, hnl2, hpl2, htop2, hsw2, Or.inl rfl,
                       fun _ => ⟨hwfAll, hbase2, hsemAndMeas.2⟩⟩ (fun _ => hnb2) hm2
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
    refine lkCanInPath_le_wp hNEq hwf hmpzLe hPathNb (hemNb _ rfl)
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

end GrowAndLeafTz

end

#assert_std3 lkCanFreeAll_le_wp
#assert_std3 lkCanLoopP1_le_wp
#assert_std3 lkCanLoopP2_le_wp
#assert_std3 lkCanLoopAj_le_wp
#assert_std3 lkCanLoopAi_le_wp
#assert_std3 lkCanInPath_le_wp
#assert_std3 lkCanFrameNb
#assert_std3 lkCanLoopNb
#assert_std3 lkCanLeafFull_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlCanon
