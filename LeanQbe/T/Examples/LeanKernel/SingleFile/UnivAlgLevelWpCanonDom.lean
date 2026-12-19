/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpGeqCore
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalDom
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonical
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
# Wave-E3 `Level.Canonical` Dom, Grow, & Leaf WPs on `LkTwoZoneExtInv` (`UnivAlgLevelWpCanonDom`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) real compiled C0 WP helpers for
Lean `4.38.0` `Level.Canonical` fallback on `LkTwoZoneExtInv` + exact `LkTempState` (ZERO
`LkBaseWorld`!):

1. **Two-Zone 4-Buffer Views & Cleanup:** `lkCanAtomWfTz`, `lkCanMemTz`,
   `lkCanNamesWfTz`, `lkTwoZoneExt_grow_realloc32_wp`, and exact-RC `lkCanFreeAll_tz_wp`.
2. **Read-Only Dominance-Check WPs:** `lkCanLoopP1_tz_wp`, `lkCanLoopP2_tz_wp`,
   `lkCanLoopAj_tz_wp`, `lkCanLoopAi_tz_wp`.
3. **4 Buffer-Grow & Leaf WPs:** `lkCanGrowStk_tz_wp`, `lkCanGrowAtoms_tz_wp`,
   `lkCanGrowPath_tz_wp`, `lkCanGrowNames_tz_wp`, `lkCanInPath_tz_wp`, `lkCanCopyPath_tz_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpCanonDom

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

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLevelWpCanonDom leaked arch imports: {arch.toList}"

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

/-! ## 1. Two-Zone 4-Buffer Views, `[i32]` Realloc, & Exact-RC Cleanup -/

theorem liveNameIn_ne_zero_tz {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ | num _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1

/-- Two-zone realization of an `LkCanAtomRec` against the flat `names` pool `nameRecs`. -/
@[expose] def lkCanAtomWfTz (r : LkCanAtomRec) (H : LkHeapMap)
    (nameRecs : List (LkName × BitVec 64)) : Prop :=
  r.atom.k < 2 ^ 63 ∧
  (match r.atom.var with
   | none => r.varPtr = 0#64
   | some nm => LiveNameIn H r.varPtr nm) ∧
  r.noff.toNat + r.nlen.toNat ≤ nameRecs.length ∧
  ((nameRecs.drop r.noff.toNat).take r.nlen.toNat).map Prod.fst = r.atom.path

theorem lkCanAtomWfTz_append_names {H : LkHeapMap} {nameRecs extra : List (LkName × BitVec 64)}
    {r : LkCanAtomRec} (hwf : lkCanAtomWfTz r H nameRecs) :
    lkCanAtomWfTz r H (nameRecs ++ extra) := by
  rcases hwf with ⟨hk, hv, hle, hpath⟩
  refine ⟨hk, hv, by simp [List.length_append]; omega, ?_⟩
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp [List.length_drop]; omega)]
  exact hpath

/-- Two-zone separation-logic view of the 4 growable Canonical scratch buffers. -/
@[expose] def lkCanMemTz (b : LkCanBufSt) (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap)
    (F : Mem 64 → Prop) : Mem 64 → Prop :=
  LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
    bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
    bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
    bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
    bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F

/-- Two-zone well-formedness of all names stored in `path`, `names`, and `atoms`. -/
@[expose] def lkCanNamesWfTz (b : LkCanBufSt) (H : LkHeapMap) : Prop :=
  (∀ nr ∈ b.pathRecs, LiveNameIn H nr.2 nr.1) ∧
  (∀ nr ∈ b.nameRecs, LiveNameIn H nr.2 nr.1) ∧
  (∀ ar ∈ b.atomRecs, lkCanAtomWfTz ar H b.nameRecs)

private theorem bytes_u64_realloc_eq_cd {ws : List (BitVec 64)} {tail bs' : List UInt8}
    {oldCap nsz : Nat}
    (hpre : bs'.take (min oldCap nsz) = (bytes64 ws ++ tail).take (min oldCap nsz))
    (hle1 : 8 * ws.length ≤ oldCap) (hle2 : 8 * ws.length ≤ nsz) :
    bs' = bytes64 ws ++ bs'.drop (8 * ws.length) := by
  have hmin : 8 * ws.length ≤ min oldCap nsz := Nat.le_min.mpr ⟨hle1, hle2⟩
  have htk : bs'.take (8 * ws.length) = bytes64 ws := by
    have h1 := congrArg (List.take (8 * ws.length)) hpre
    rw [List.take_take, List.take_take, Nat.min_eq_left hmin] at h1
    rw [List.take_append_of_le_length (by rw [bytes64_length]; exact Nat.le_refl _),
      ← bytes64_length ws, List.take_length] at h1
    simpa [bytes64_length] using h1
  rw [← htk, List.take_append_drop]

theorem lkTwoZoneExt_grow_realloc32_wp {Γ : Env} {rt ptr nc sz : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {stride rawCap : Nat} {ws : List (BitVec 64)} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    {onOomNull : Expr Val Cont [i32]} {onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hp0 : ptr ≠ 0#64) (hrawPos : 0 < rawCap) (hext : ext ptr = some rawCap)
    (husedLe : 8 * ws.length ≤ stride * nc.toNat) (htot : 8 * ws.length + tail.length = rawCap)
    (hszVal : sz.toNat = stride * nc.toNat) (hszPos : 0 < sz.toNat)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ bytes ptr (bytes64 ws ++ tail) ⋆ F) m)
    (hNull : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      bytes ptr (bytes64 ws ++ tail) ⋆ F) m' → wp Γ Q X onOomNull m')
    (hOk : ∀ np newCap tail' m', np ≠ 0#64 → AllocMap.erase ext ptr np = none →
      stride * nc.toNat ≤ newCap → newCap < 2 ^ 64 → 8 * ws.length + tail'.length = newCap →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert
        (AllocMap.erase ext ptr) np newCap) ⋆
        bytes np (bytes64 ws ++ tail') ⋆ F) m' → wp Γ Q X (onOk nc np) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
      (Arg.var rt, Arg.var ptr, Arg.var sz, ()) fun np =>
      nCmp64 CmpOp.eq (Arg.var np.1) (Arg.imm 0) fun cz =>
      Expr.jnz (Arg.var cz) onOomNull (onOk nc np.1)) m := by
  have hbsLen : (bytes64 ws ++ tail).length = rawCap := by
    rw [List.length_append, bytes64_length]; omega
  have hszNe : sz ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; change sz.toNat = 0 at this; omega
  refine wpCall hRealloc <| lkTwoZoneExt_realloc_any hp0 hszNe hrawPos hext hbsLen hm
    fun np m' hres => ?_
  rcases hres with ⟨rfl, hm'⟩ | ⟨newCap, bs', hnp0, hnewLe, hnewLt, _, hnone', hbsLen', hpre', hm'⟩
  · fsimp [wpCD]; exact jnz_p rfl (hNull m' hm')
  · dsimp only [vals, Arg.val] at hnewLe hpre' hnone' hm'
    rw [bytes_u64_realloc_eq_cd hpre' (by omega) (by omega)] at hm'
    fsimp [wpCD]; refine jnz_np hnp0 (hOk np newCap (bs'.drop (8 * ws.length)) m' hnp0 hnone'
      (by omega) hnewLt (by simp [List.length_drop, hbsLen']; omega) hm')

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
preservation on `LkTempState`, returning `res`. -/
theorem lkCanFreeAll_tz_wp {Γ : Env} {rt nu nv : BitVec 64} {res : BitVec 32}
    {H0 H : LkHeapMap} {R0 T : BitVec 64 → Nat} {ext : AllocMap}
    {F : Mem 64 → Prop} {b : LkCanBufSt} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hRaw : b.RawInv ext) (hExtFr : LkExtFramed ext F)
    (hs : LkTempState H0 R0 H (rcAdd1 (rcAdd1 T nv) nu))
    (hm : lkCanMemTz b rt H ext F m)
    (hQ : ∀ H' m', LkHeapLeOn (LkProtected H0 H T) H H' → LkTempState H0 R0 H' T →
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
  refine wpCall hDec <| lkTempState_dec hs hExtFr hm4 fun _ H1 m5 hs1 hle1 hm5 =>
    wpCall hDec <| lkTempState_dec hs1 hExtFr hm5 fun _ H2 m6 hs2 hle2 hm6 => ?_
  have hle1T : LkHeapLeOn (LkProtected H0 H T) H H1 :=
    LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T (rc_le_add1 T nv) hp) hle1
  have hsub12 : ∀ p, LkProtected H0 H T p → LkProtected H0 H1 T p := fun p hp =>
    hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
      (liveFootprint_reach hs.2.2.1 fun q hq => hs.2.2.2.1 q
        (Nat.lt_of_lt_of_le hq (Nat.le_trans (rc_le_add1 T nv q) (rc_le_add1 _ nu q))))
      (LkHeapLeOn.anti (fun _ h => Or.inr h) hle1T) (fun _ hr => TwoZoneReach.root hr) p hR)
  fsimp [wpCD]; exact hQ H2 m6 (LkHeapLeOn.trans hle1T (LkHeapLeOn.anti hsub12 hle2)) hs2 hm6

/-! ## 2. Read-Only Dominance-Check WPs (`p1`, `p2`, `aj`, `ai`) on `LkTwoZoneExtInv` -/

section DomLoopsTz
variable {Γ : Env} {rt pool : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop}
  {b : LkCanBufSt} {m : Mem 64} {Q : Post [i32]} {X : XPost}

private theorem wp_ePassI32_tz {J : Cont [i32]} {entry : Tup Cont [[i32]] → Expr Val Cont [i32]}
    (h : ∀ J' : Cont [i32], (∀ x m', J (x, ()) m' → J' (x, ()) m') →
      wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (ePassI32 J entry) m :=
  wp_join_group J (fun _ ⟨x, ⟨⟩⟩ ml hx => by simpa [wp, Blocks.get, vals] using hx)
    fun J' hJ' => h J' (fun x m' hx => hJ' (x, ()) m' hx)

theorem lkCanLoopP1_tz_wp (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hmpzB : LkHeapMpzBounded H) {off1 len1 target : BitVec 64} {tNm : LkName}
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
    refine wpCall hNEq <| lkTwoZoneExt_name_eq hmpzB hmW hnrR htR ?_
    have hp1El : p1List[p1.toNat]'(by omega) =
        (b.nameRecs[off1.toNat + p1.toNat]'(by omega)).1 := by
      simp [p1List, List.getElem_map, List.getElem_take, List.getElem_drop]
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

theorem lkCanLoopP2_tz_wp (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hmpzB : LkHeapMpzBounded H) {off1 len1 off2 len2 : BitVec 64}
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
    refine lkCanLoopP1_tz_wp hNEq hmpzB hRaw hNWf hoff1 htR hm fun _ => ?_
    have hp2El : p2List[p2.toNat]'(by omega) =
        (b.nameRecs[off2.toNat + p2.toNat]'(by omega)).1 := by
      simp [p2List, List.getElem_map, List.getElem_take, List.getElem_drop]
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

theorem lkCanLoopAj_tz_wp (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hmpzB : LkHeapMpzBounded H) {r1 : LkCanAtomRec} {midAtoms atomLen : BitVec 64}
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
        refine lkCanLoopP2_tz_wp hNEq hmpzB hRaw hNWf hr1Wf.2.2.1 hr2Wf.2.2.1 hm fun _ => ?_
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
              wpCall hNEq <| lkTwoZoneExt_name_eq hmpzB hmW hv1Wf hv2Wf ?_)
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

theorem lkCanLoopAi_tz_wp (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hmpzB : LkHeapMpzBounded H) {midAtoms atomLen : BitVec 64}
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
    refine lkCanLoopAj_tz_wp hNEq hmpzB hRaw hNWf hr1Wf hmidLe hatomEq hm fun _ => ?_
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

theorem lkCanGrowStk_tz_wp (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {stkTop : BitVec 64} {onOom : Expr Val Cont [i32]}
    {onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (htopEq : b.stkWords.length = 4 * stkTop.toNat)
    (hm : lkCanMemTz b rt H ext F m)
    (hOom : ∀ m', lkCanMemTz b rt H ext F m' → wp Γ Q X onOom m')
    (hOk : ∀ (b' : LkCanBufSt) m', b'.RawInv ext →
      b'.stkWords = b.stkWords → b'.pathCap = b.pathCap → b'.pathPtr = b.pathPtr →
      b'.pathRaw = b.pathRaw → b'.pathRecs = b.pathRecs → b'.pathTail = b.pathTail →
      b'.atomCap = b.atomCap → b'.atomPtr = b.atomPtr → b'.atomRaw = b.atomRaw →
      b'.atomRecs = b.atomRecs → b'.atomTail = b.atomTail →
      b'.nameCap = b.nameCap → b'.namePtr = b.namePtr → b'.nameRaw = b.nameRaw →
      b'.nameRecs = b.nameRecs → b'.nameTail = b.nameTail →
      stkTop.toNat + 2 ≤ b'.stkCap.toNat → 64 ≤ b'.stkTail.length →
      lkCanMemTz b' rt H ext F m' → wp Γ Q X (onOk b'.stkCap b'.stkPtr) m') :
    wp Γ Q X
      (nBin64 (OpCode.add i64) (Arg.var stkTop) (Arg.imm 2) fun need =>
       nCmp64 CmpOp.ugt (Arg.var need) (Arg.var b.stkCap) fun cgt =>
       Expr.jnz (Arg.var cgt)
         (nBin64 (OpCode.shl i64) (Arg.var b.stkCap) (Arg.imm 1) fun sh =>
          nBin64 (OpCode.add i64) (Arg.var sh) (Arg.imm 2) fun nc =>
          nCmp64 CmpOp.ule (Arg.var nc) (Arg.var b.stkCap) fun cov =>
          Expr.jnz (Arg.var cov) onOom
            (nCmp64 CmpOp.ugt (Arg.var nc) (Arg.imm 16777216) fun cbg =>
             Expr.jnz (Arg.var cbg) onOom
               (nBin64 (OpCode.shl i64) (Arg.var nc) (Arg.imm 5) fun sz =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
                  (Arg.var rt, Arg.var b.stkPtr, Arg.var sz, ()) fun np =>
                nCmp64 CmpOp.eq (Arg.var np.1) (Arg.imm 0) fun cz =>
                Expr.jnz (Arg.var cz) onOom (onOk nc np.1))))
         (onOk b.stkCap b.stkPtr)) m := by
  have hRawFull := hRaw
  rcases hRaw with ⟨hf4, hmod, hleS, hcpS, hclS, hrgS, hrlS, htotS, hrest⟩
  have hneed : (stkTop + (2 : BitVec 64)).toNat = stkTop.toNat + 2 := by rw [bv64_add2 (by omega)]
  fsimp [wpCD]
  by_cases hgt : b.stkCap.toNat < stkTop.toNat + 2
  · refine jnz_t (bv64_ult_t (by rw [hneed]; exact hgt)) ?_
    have hnc : ((b.stkCap <<< (1 : Nat)) + (2 : BitVec 64)).toNat =
        2 * b.stkCap.toNat + 2 := bv64_shl1_add2 (c := b.stkCap) hclS
    refine jnz_f (bv64_ule_f (by rw [hnc]; omega)) ?_
    by_cases hbig : 16777216 < 2 * b.stkCap.toNat + 2
    · exact jnz_t (bv64_ult_t (by rw [hnc]; exact hbig)) (hOom m hm)
    · refine jnz_f (bv64_ult_f (by rw [hnc]; exact hbig)) ?_
      have hlk := (allocMap4Can_lookup (c1 := b.stkRaw) (c2 := b.pathRaw)
        (c3 := b.atomRaw) (c4 := b.nameRaw) hf4).1
      have hsz : (((b.stkCap <<< (1 : Nat)) + (2 : BitVec 64)) <<< (5 : Nat)).toNat =
          32 * ((b.stkCap <<< (1 : Nat)) + (2 : BitVec 64)).toNat := by
        simpa using bv64_shl5_eq (c := (b.stkCap <<< (1 : Nat)) + (2 : BitVec 64))
          (by rw [hnc]; omega)
      refine lkTwoZoneExt_grow_realloc32_wp (stride := 32) (rawCap := b.stkRaw) (ws := b.stkWords)
        (tail := b.stkTail) (ext := b.ext4 ext) hRealloc hf4.1 (by omega) hlk (by rw [hnc]; omega)
        htotS hsz (by rw [hsz, hnc]; omega) (by unfold lkCanMemTz at hm; fperm hm)
        (fun m' hm' => hOom m' (by unfold lkCanMemTz; fperm hm'))
        (fun np newCap tail' m' hnp0 hnone' hnewGe hnewLt htot' hm' => ?_)
      obtain ⟨hf4', hext'⟩ := allocMap4Can_realloc_1 hf4 hnp0 hnone' (nc := newCap)
      let b' : LkCanBufSt :=
        { b with
          stkCap := (b.stkCap <<< (1 : Nat)) + (2 : BitVec 64), stkPtr := np,
          stkRaw := newCap, stkTail := tail' }
      have hRaw' : b'.RawInv ext :=
        ⟨hf4', hmod, by dsimp only [b']; rw [hnc]; omega, by dsimp only [b']; rw [hnc]; omega,
         by dsimp only [b']; rw [hnc]; omega, hnewGe, hnewLt, htot', hrest⟩
      refine hOk b' m' hRaw' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by dsimp only [b']; rw [hnc]; omega) (by dsimp only [b']; rw [hnc] at hnewGe; omega) ?_
      unfold lkCanMemTz LkCanBufSt.ext4; dsimp only [b']
      unfold LkCanBufSt.ext4 at hm'; rw [← hext']; fperm hm'
  · refine jnz_f (bv64_ult_f (by rw [hneed]; exact hgt)) ?_
    exact hOk b m hRawFull rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by omega) (by omega) hm

theorem lkCanGrowAtoms_tz_wp (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {atomLen : BitVec 64} {onOom : Expr Val Cont [i32]}
    {onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (halenEq : b.atomRecs.length = atomLen.toNat)
    (hm : lkCanMemTz b rt H ext F m)
    (hOom : ∀ m', lkCanMemTz b rt H ext F m' → wp Γ Q X onOom m')
    (hOk : ∀ (b' : LkCanBufSt) m', b'.RawInv ext →
      b'.stkCap = b.stkCap → b'.stkPtr = b.stkPtr → b'.stkRaw = b.stkRaw →
      b'.stkWords = b.stkWords → b'.stkTail = b.stkTail →
      b'.pathCap = b.pathCap → b'.pathPtr = b.pathPtr → b'.pathRaw = b.pathRaw →
      b'.pathRecs = b.pathRecs → b'.pathTail = b.pathTail →
      b'.atomRecs = b.atomRecs →
      b'.nameCap = b.nameCap → b'.namePtr = b.namePtr → b'.nameRaw = b.nameRaw →
      b'.nameRecs = b.nameRecs → b'.nameTail = b.nameTail →
      atomLen.toNat + 2 ≤ b'.atomCap.toNat → 64 ≤ b'.atomTail.length →
      lkCanMemTz b' rt H ext F m' → wp Γ Q X (onOk b'.atomCap b'.atomPtr) m') :
    wp Γ Q X
      (nBin64 (OpCode.add i64) (Arg.var atomLen) (Arg.imm 2) fun need =>
       nCmp64 CmpOp.ugt (Arg.var need) (Arg.var b.atomCap) fun cgt =>
       Expr.jnz (Arg.var cgt)
         (nBin64 (OpCode.shl i64) (Arg.var b.atomCap) (Arg.imm 1) fun sh =>
          nBin64 (OpCode.add i64) (Arg.var sh) (Arg.imm 2) fun nc =>
          nCmp64 CmpOp.ule (Arg.var nc) (Arg.var b.atomCap) fun cov =>
          Expr.jnz (Arg.var cov) onOom
            (nCmp64 CmpOp.ugt (Arg.var nc) (Arg.imm 16777216) fun cbg =>
             Expr.jnz (Arg.var cbg) onOom
               (nBin64 (OpCode.shl i64) (Arg.var nc) (Arg.imm 5) fun sz =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
                  (Arg.var rt, Arg.var b.atomPtr, Arg.var sz, ()) fun np =>
                nCmp64 CmpOp.eq (Arg.var np.1) (Arg.imm 0) fun cz =>
                Expr.jnz (Arg.var cz) onOom (onOk nc np.1))))
         (onOk b.atomCap b.atomPtr)) m := by
  have hRawFull := hRaw
  rcases hRaw with ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
    hleA, hcpA, hclA, hrgA, hrlA, htotA, hN⟩
  have hneed : (atomLen + (2 : BitVec 64)).toNat = atomLen.toNat + 2 := by rw [bv64_add2 (by omega)]
  fsimp [wpCD]
  by_cases hgt : b.atomCap.toNat < atomLen.toNat + 2
  · refine jnz_t (bv64_ult_t (by rw [hneed]; exact hgt)) ?_
    have hnc : ((b.atomCap <<< (1 : Nat)) + (2 : BitVec 64)).toNat =
        2 * b.atomCap.toNat + 2 := bv64_shl1_add2 (c := b.atomCap) hclA
    refine jnz_f (bv64_ule_f (by rw [hnc]; omega)) ?_
    by_cases hbig : 16777216 < 2 * b.atomCap.toNat + 2
    · exact jnz_t (bv64_ult_t (by rw [hnc]; exact hbig)) (hOom m hm)
    · refine jnz_f (bv64_ult_f (by rw [hnc]; exact hbig)) ?_
      have hlk := (allocMap4Can_lookup (c1 := b.stkRaw) (c2 := b.pathRaw)
        (c3 := b.atomRaw) (c4 := b.nameRaw) hf4).2.2.1
      have hsz : (((b.atomCap <<< (1 : Nat)) + (2 : BitVec 64)) <<< (5 : Nat)).toNat =
          32 * ((b.atomCap <<< (1 : Nat)) + (2 : BitVec 64)).toNat := by
        simpa using bv64_shl5_eq (c := (b.atomCap <<< (1 : Nat)) + (2 : BitVec 64))
          (by rw [hnc]; omega)
      have hwlen := lkCanAtomWords_length b.atomRecs
      refine lkTwoZoneExt_grow_realloc32_wp (stride := 32) (rawCap := b.atomRaw)
        (ws := lkCanAtomWords b.atomRecs) (tail := b.atomTail) (ext := b.ext4 ext) hRealloc
        hf4.2.2.1 (by omega) hlk (by rw [hwlen, hnc]; omega) (by rw [hwlen]; exact htotA) hsz
        (by rw [hsz, hnc]; omega) (by unfold lkCanMemTz at hm; fperm hm)
        (fun m' hm' => hOom m' (by unfold lkCanMemTz; fperm hm'))
        (fun np newCap tail' m' hnp0 hnone' hnewGe hnewLt htot' hm' => ?_)
      obtain ⟨hf4', hext'⟩ := allocMap4Can_realloc_3 hf4 hnp0 hnone' (nc := newCap)
      let b' : LkCanBufSt :=
        { b with
          atomCap := (b.atomCap <<< (1 : Nat)) + (2 : BitVec 64), atomPtr := np,
          atomRaw := newCap, atomTail := tail' }
      have hRaw' : b'.RawInv ext :=
        ⟨hf4', hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
         by dsimp only [b']; rw [hnc]; omega, by dsimp only [b']; rw [hnc]; omega,
         by dsimp only [b']; rw [hnc]; omega, hnewGe, hnewLt,
         by dsimp only [b']; rw [hwlen] at htot'; exact htot', hN⟩
      refine hOk b' m' hRaw' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by dsimp only [b']; rw [hnc]; omega)
        (by dsimp only [b']; rw [hnc] at hnewGe; rw [hwlen] at htot'; omega) ?_
      unfold lkCanMemTz LkCanBufSt.ext4; dsimp only [b']
      unfold LkCanBufSt.ext4 at hm'; rw [← hext']; fperm hm'
  · refine jnz_f (bv64_ult_f (by rw [hneed]; exact hgt)) ?_
    exact hOk b m hRawFull rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by omega) (by omega) hm

theorem lkCanGrowPath_tz_wp (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {pathLen : BitVec 64} {onOom : Expr Val Cont [i32]}
    {onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hplenEq : b.pathRecs.length = pathLen.toNat)
    (hm : lkCanMemTz b rt H ext F m)
    (hOom : ∀ m', lkCanMemTz b rt H ext F m' → wp Γ Q X onOom m')
    (hOk : ∀ (b' : LkCanBufSt) m', b'.RawInv ext →
      b'.stkCap = b.stkCap → b'.stkPtr = b.stkPtr → b'.stkRaw = b.stkRaw →
      b'.stkWords = b.stkWords → b'.stkTail = b.stkTail →
      b'.pathRecs = b.pathRecs →
      b'.atomCap = b.atomCap → b'.atomPtr = b.atomPtr → b'.atomRaw = b.atomRaw →
      b'.atomRecs = b.atomRecs → b'.atomTail = b.atomTail →
      b'.nameCap = b.nameCap → b'.namePtr = b.namePtr → b'.nameRaw = b.nameRaw →
      b'.nameRecs = b.nameRecs → b'.nameTail = b.nameTail →
      pathLen.toNat + 1 ≤ b'.pathCap.toNat → 8 ≤ b'.pathTail.length →
      lkCanMemTz b' rt H ext F m' → wp Γ Q X (onOk b'.pathCap b'.pathPtr) m') :
    wp Γ Q X
      (nBin64 (OpCode.add i64) (Arg.var pathLen) (Arg.imm 1) fun need =>
       nCmp64 CmpOp.ugt (Arg.var need) (Arg.var b.pathCap) fun cgt =>
       Expr.jnz (Arg.var cgt)
         (nBin64 (OpCode.shl i64) (Arg.var b.pathCap) (Arg.imm 1) fun nc =>
          nCmp64 CmpOp.ule (Arg.var nc) (Arg.var b.pathCap) fun cov =>
          Expr.jnz (Arg.var cov) onOom
            (nCmp64 CmpOp.ugt (Arg.var nc) (Arg.imm 16777216) fun cbg =>
             Expr.jnz (Arg.var cbg) onOom
               (nBin64 (OpCode.shl i64) (Arg.var nc) (Arg.imm 3) fun sz =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
                  (Arg.var rt, Arg.var b.pathPtr, Arg.var sz, ()) fun np =>
                nCmp64 CmpOp.eq (Arg.var np.1) (Arg.imm 0) fun cz =>
                Expr.jnz (Arg.var cz) onOom (onOk nc np.1))))
         (onOk b.pathCap b.pathPtr)) m := by
  have hRawFull := hRaw
  rcases hRaw with ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hleP, hcpP, hclP, hrgP, hrlP, htotP,
    hAN⟩
  have hneed : (pathLen + (1 : BitVec 64)).toNat = pathLen.toNat + 1 := by rw [bv64_add1 (by omega)]
  fsimp [wpCD]
  by_cases hgt : b.pathCap.toNat < pathLen.toNat + 1
  · refine jnz_t (bv64_ult_t (by rw [hneed]; exact hgt)) ?_
    have hnc : (b.pathCap <<< (1 : Nat)).toNat = 2 * b.pathCap.toNat :=
      bv64_shl1 (c := b.pathCap) hclP
    refine jnz_f (bv64_ule_f (by rw [hnc]; omega)) ?_
    by_cases hbig : 16777216 < 2 * b.pathCap.toNat
    · exact jnz_t (bv64_ult_t (by rw [hnc]; exact hbig)) (hOom m hm)
    · refine jnz_f (bv64_ult_f (by rw [hnc]; exact hbig)) ?_
      have hlk := (allocMap4Can_lookup (c1 := b.stkRaw) (c2 := b.pathRaw)
        (c3 := b.atomRaw) (c4 := b.nameRaw) hf4).2.1
      have hsz : (BitVec.ofNat 64 (8 * (b.pathCap <<< (1 : Nat)).toNat)).toNat =
          8 * (b.pathCap <<< (1 : Nat)).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hnc]; omega)]
      refine lkTwoZoneExt_grow_realloc32_wp (stride := 8) (rawCap := b.pathRaw)
        (ws := b.pathRecs.map Prod.snd) (tail := b.pathTail) (ext := b.ext4 ext) hRealloc
        hf4.2.1 (by omega) hlk (by rw [List.length_map, hnc]; omega)
        (by rw [List.length_map]; exact htotP) hsz (by rw [hsz, hnc]; omega)
        (by unfold lkCanMemTz at hm; fperm hm)
        (fun m' hm' => hOom m' (by unfold lkCanMemTz; fperm hm'))
        (fun np newCap tail' m' hnp0 hnone' hnewGe hnewLt htot' hm' => ?_)
      obtain ⟨hf4', hext'⟩ := allocMap4Can_realloc_2 hf4 hnp0 hnone' (nc := newCap)
      let b' : LkCanBufSt :=
        { b with
          pathCap := b.pathCap <<< (1 : Nat), pathPtr := np, pathRaw := newCap,
          pathTail := tail' }
      have hRaw' : b'.RawInv ext :=
        ⟨hf4', hS1, hS2, hS3, hS4, hS5, hS6, hS7, by dsimp [b']; rw [hnc]; omega,
         by dsimp [b']; rw [hnc]; omega, by dsimp [b']; rw [hnc]; omega, hnewGe, hnewLt,
         by dsimp [b']; rw [List.length_map] at htot'; exact htot', hAN⟩
      refine hOk b' m' hRaw' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by dsimp [b']; rw [hnc]; omega)
        (by dsimp [b']; rw [hnc] at hnewGe; rw [List.length_map] at htot'; omega) ?_
      unfold lkCanMemTz LkCanBufSt.ext4; dsimp only [b']
      unfold LkCanBufSt.ext4 at hm'; rw [← hext']; fperm hm'
  · refine jnz_f (bv64_ult_f (by rw [hneed]; exact hgt)) ?_
    exact hOk b m hRawFull rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by omega) (by omega) hm

theorem lkCanGrowNames_tz_wp (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {pathLen nameLen : BitVec 64} {onOom : Expr Val Cont [i32]}
    {onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hplenEq : b.pathRecs.length = pathLen.toNat)
    (hnlenEq : b.nameRecs.length = nameLen.toNat)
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
      (nBin64 (OpCode.shl i64) (Arg.var pathLen) (Arg.imm 1) fun pl2 =>
       nBin64 (OpCode.add i64) (Arg.var pl2) (Arg.imm 1) fun extraN =>
       nBin64 (OpCode.sub i64) (Arg.imm 67108864) (Arg.var extraN) fun lim =>
       nCmp64 CmpOp.ugt (Arg.var nameLen) (Arg.var lim) fun cbig =>
       Expr.jnz (Arg.var cbig) onOom
         (nBin64 (OpCode.add i64) (Arg.var nameLen) (Arg.var extraN) fun needN =>
          nCmp64 CmpOp.ugt (Arg.var needN) (Arg.var b.nameCap) fun cgt =>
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
            (onOk b.nameCap b.namePtr))) m := by
  have hRawFull := hRaw
  rcases hRaw with ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
    hA1, hA2, hA3, hA4, hA5, hA6, hleN, hcpN, hclN, hrgN, hrlN, htotN⟩
  have hpl2 : (pathLen <<< (1 : Nat)).toNat = 2 * pathLen.toNat :=
    bv64_shl1 (c := pathLen) (by omega)
  have hextra : ((pathLen <<< (1 : Nat)) + (1 : BitVec 64)).toNat =
      2 * pathLen.toNat + 1 := by rw [bv64_add1 (by rw [hpl2]; omega), hpl2]
  have hlim : ((67108864 : BitVec 64) - ((pathLen <<< (1 : Nat)) + (1 : BitVec 64))).toNat =
      67108864 - (2 * pathLen.toNat + 1) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hextra]; change _ ≤ 67108864; omega)]
    rw [show (67108864 : BitVec 64).toNat = 67108864 from rfl, hextra]
  fsimp [wpCD]
  by_cases hlimGt : 67108864 - (2 * pathLen.toNat + 1) < nameLen.toNat
  · exact jnz_t (bv64_ult_t (by rw [hlim]; exact hlimGt)) (hOom m hm)
  · refine jnz_f (bv64_ult_f (by rw [hlim]; exact hlimGt)) ?_
    have hneed : (nameLen + ((pathLen <<< (1 : Nat)) + (1 : BitVec 64))).toNat =
        nameLen.toNat + (2 * pathLen.toNat + 1) := by
      rw [BitVec.toNat_add, hextra, Nat.mod_eq_of_lt (by omega)]
    by_cases hgt : b.nameCap.toNat < nameLen.toNat + (2 * pathLen.toNat + 1)
    · refine jnz_t (bv64_ult_t (by rw [hneed]; exact hgt)) ?_
      have hnc0 : (b.nameCap <<< (1 : Nat)).toNat = 2 * b.nameCap.toNat := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
      refine wp_join_state1 (t := i64) (α := BitVec 64) id
        (fun nc1 m1 => m1 = m ∧ nameLen.toNat + (2 * pathLen.toNat + 1) ≤ nc1.toNat ∧
          nc1.toNat ≤ 2 * 67108864)
        (fun _ nc1 m1 ⟨hm1, hge1, hle1⟩ => by
          subst hm1; dsimp only [id]; fsimp [wpCD]
          refine wp_join_state1 (t := i64) (α := BitVec 64) id
            (fun nc2 m2 => m2 = m1 ∧ nameLen.toNat + (2 * pathLen.toNat + 1) ≤ nc2.toNat ∧
              0 < nc2.toNat ∧ nc2.toNat ≤ 67108864)
            (fun _ nc2 m2 ⟨hm2, hge2, hpos2, hle2⟩ => by
              subst hm2; dsimp only [id]; fsimp [wpCD]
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
              · exact jnz_t (bv64_ult_t hcl)
                  (hJn2 67108864#64 m1 ⟨rfl,
                    by change nameLen.toNat + (2 * pathLen.toNat + 1) ≤
                         (67108864#64 : BitVec 64).toNat
                       rw [show (67108864#64 : BitVec 64).toNat = 67108864 from rfl]; omega,
                    by decide, by decide⟩)
              · exact jnz_f (bv64_ult_f hcl)
                  (hJn2 nc1 m1 ⟨rfl, hge1, by omega, by omega⟩))
        fun Jn1 hJn1 => by
          by_cases hlt1 : (b.nameCap <<< (1 : Nat)).toNat <
              (nameLen + ((pathLen <<< (1 : Nat)) + (1 : BitVec 64))).toNat
          · exact jnz_t (bv64_ult_t hlt1)
              (hJn1 (nameLen + ((pathLen <<< (1 : Nat)) + (1 : BitVec 64))) m
                ⟨rfl, by rw [hneed]; exact Nat.le_refl _, by rw [hneed]; omega⟩)
          · exact jnz_f (bv64_ult_f hlt1)
              (hJn1 (b.nameCap <<< (1 : Nat)) m
                ⟨rfl, by rw [hneed] at hlt1; omega, by rw [hnc0]; omega⟩)
    · refine jnz_f (bv64_ult_f (by rw [hneed]; exact hgt)) ?_
      exact hOk b m hRawFull rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by omega) (by omega) hm

theorem lkCanInPath_tz_wp (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hmpzB : LkHeapMpzBounded H) {pathLen nmPtr : BitVec 64} {nm : LkName}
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
    refine wpCall hNEq <| lkTwoZoneExt_name_eq hmpzB hmW hprR hnmR ?_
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

theorem lkCanCopyPath_tz_wp {pathLen nameLen : BitVec 64} {onDone : BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : lkCanNamesWfTz b H)
    (hplenEq : b.pathRecs.length = pathLen.toNat) (hnlenEq : b.nameRecs.length = nameLen.toNat)
    (hcapOk : nameLen.toNat + pathLen.toNat ≤ b.nameCap.toNat)
    (hm : lkCanMemTz b rt H ext F m)
    (hDone : ∀ m',
      let b' : LkCanBufSt :=
        { b with
          nameRecs := b.nameRecs ++ b.pathRecs
          nameTail := b.nameTail.drop (8 * pathLen.toNat) }
      b'.RawInv ext → lkCanNamesWfTz b' H → lkCanMemTz b' rt H ext F m' →
      wp Γ Q X (onDone (nameLen + pathLen)) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]]) (fun L => Blocks.cons (fun p =>
        nCmp64 CmpOp.ult (Arg.var p.2.1) (Arg.var pathLen) fun clt =>
        Expr.jnz (Arg.var clt)
          (nBin64 (OpCode.mul i64) (Arg.var p.1) (Arg.imm 8) fun offN =>
           nBin64 (OpCode.add i64) (Arg.var b.namePtr) (Arg.var offN) fun adN =>
           nLdIdx8 (Arg.var b.pathPtr) (Arg.var p.2.1) fun w =>
           Expr.store (t := i64) (Arg.var w) (Arg.var adN)
             (nBin64 (OpCode.add i64) (Arg.var p.1) (Arg.imm 1) fun nn =>
              nBin64 (OpCode.add i64) (Arg.var p.2.1) (Arg.imm 1) fun cn =>
              Expr.jump L.1 (Arg.var nn, Arg.var cn, ())))
          (onDone p.1)) Blocks.nil) fun L =>
       Expr.jump L.1 (Arg.var nameLen, Arg.imm 0, ())) m := by
  have hRawFull := hRaw
  rcases hRaw with ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
    hA1, hA2, hA3, hA4, hA5, hA6, hleN, hcpN, hclN, hrgN, hrlN, htotN⟩
  have hfitP : 8 * (b.pathRecs.map Prod.snd).length + b.pathTail.length < 2 ^ 64 := by
    rw [List.length_map]; omega
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun st => (st.1, st.2, ())) (fun st => pathLen.toNat - st.2.toNat)
    (fun st => st.2.toNat ≤ pathLen.toNat ∧ st.1.toNat = nameLen.toNat + st.2.toNat)
    (fun st =>
      lkCanMemTz
        ({ b with
          nameRecs := b.nameRecs ++ b.pathRecs.take st.2.toNat
          nameTail := b.nameTail.drop (8 * st.2.toNat) } : LkCanBufSt) rt H ext F) emp
    (fun _L hL => hL (nameLen, 0#64) m ⟨Nat.zero_le _, by simp⟩
      (by rw [sep_emp]; simpa using hm))
    fun _L ⟨nl, ci⟩ m1 ⟨hciLe, hnlEq⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only [Blocks.get] at hciLe hnlEq ⊢; fsimp [wpCD]
  by_cases hlt : ci.toNat < pathLen.toNat
  · refine jnz_t (bv64_ult_t hlt) ?_
    have hciLt : ci.toNat < (b.pathRecs.map Prod.snd).length := by rw [List.length_map]; omega
    have hPMem : (bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
         bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 ((b.nameRecs ++ b.pathRecs.take ci.toNat).map Prod.snd) ++
           b.nameTail.drop (8 * ci.toNat)) ⋆ F)) m1 := by
      unfold lkCanMemTz at hm1; unfold LkCanBufSt.ext4 at hm1 ⊢; fperm hm1
    refine lkU64LoadAt hciLt hfitP hPMem ?_
    rw [List.getElem_map]
    have hNMem : (bytes b.namePtr
        (bytes64 ((b.nameRecs ++ b.pathRecs.take ci.toNat).map Prod.snd) ++
        b.nameTail.drop (8 * ci.toNat)) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty (b.ext4 ext) ⋆
         bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆ F)) m1 := by
      unfold lkCanMemTz at hm1; unfold LkCanBufSt.ext4 at hm1 ⊢; fperm hm1
    have hnwLen : ((b.nameRecs ++ b.pathRecs.take ci.toNat).map Prod.snd).length = nl.toNat := by
      rw [List.length_map, List.length_append, List.length_take_of_le (by omega)]; omega
    refine lkU64Push1 hnwLen (by simp [List.length_drop]; omega)
      (by simp [List.length_drop]; omega) hNMem fun m2 hm2 => ?_
    have hnl1 : (nl + 1#64).toNat = nl.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine ih (nl + 1#64, ci + 1#64) m2 (by dsimp only; rw [hci1]; omega)
      ⟨by dsimp only; rw [hci1]; omega, by dsimp only; rw [hnl1, hci1]; omega⟩ ?_
    rw [sep_emp]; unfold lkCanMemTz LkCanBufSt.ext4; dsimp only
    have htk1 : b.pathRecs.take (ci + 1#64).toNat =
        b.pathRecs.take ci.toNat ++ [b.pathRecs[ci.toNat]'(by omega)] := by
      rw [hci1, List.take_succ_eq_append_getElem (by omega)]
    have hdrop1 : b.nameTail.drop (8 * (ci + 1#64).toNat) =
        (b.nameTail.drop (8 * ci.toNat)).drop 8 := by
      rw [hci1, List.drop_drop, show 8 * (ci.toNat + 1) = 8 * ci.toNat + 8 by omega]
    rw [htk1, hdrop1, ← List.append_assoc, List.map_append]
    unfold LkCanBufSt.ext4 at hm2
    simpa [List.map_cons, List.map_nil] using (by fperm hm2 :
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap4Can ext b.stkPtr b.stkRaw b.pathPtr
        b.pathRaw b.atomPtr b.atomRaw b.namePtr b.nameRaw) ⋆
       bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
       bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
       bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
       bytes b.namePtr (bytes64 ((b.nameRecs ++ b.pathRecs.take ci.toNat).map Prod.snd ++
         [(b.pathRecs[ci.toNat]'(by omega)).2]) ++ (b.nameTail.drop (8 * ci.toNat)).drop 8) ⋆ F) m2)
  · refine jnz_f (bv64_ult_f hlt) ?_
    have hciEq : ci.toNat = pathLen.toNat := by omega
    have hnlFinal : nl = nameLen + pathLen := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hnlFinal]
    let b' : LkCanBufSt :=
      { b with
        nameRecs := b.nameRecs ++ b.pathRecs,
        nameTail := b.nameTail.drop (8 * pathLen.toNat) }
    have hRaw' : b'.RawInv ext :=
      ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
       hA1, hA2, hA3, hA4, hA5, hA6, by simp [b', List.length_append]; omega,
       hcpN, hclN, hrgN, hrlN, by simp [b', List.length_append, List.length_drop]; omega⟩
    have hNWf' : lkCanNamesWfTz b' H :=
      ⟨hNWf.1, fun nr hnr => by
        rcases List.mem_append.mp hnr with h1 | h2
        · exact hNWf.2.1 nr h1
        · exact hNWf.1 nr h2,
       fun ar har => lkCanAtomWfTz_append_names (hNWf.2.2 ar har)⟩
    have hm1' : lkCanMemTz b' rt H ext F m1 := by
      have htkAll : b.pathRecs.take ci.toNat = b.pathRecs := by
        rw [hciEq, ← hplenEq, List.take_length]
      rw [htkAll, hciEq] at hm1; exact hm1
    exact hDone m1 hRaw' hNWf' hm1'

end GrowAndLeafTz

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 liveNameIn_ne_zero_tz
#assert_std3 lkCanAtomWfTz
#assert_std3 lkCanAtomWfTz_append_names
#assert_std3 lkCanMemTz
#assert_std3 lkCanNamesWfTz
#assert_std3 lkTwoZoneExt_grow_realloc32_wp
#assert_std3 lkCanFreeAll_tz_wp
#assert_std3 lkCanLoopP1_tz_wp
#assert_std3 lkCanLoopP2_tz_wp
#assert_std3 lkCanLoopAj_tz_wp
#assert_std3 lkCanLoopAi_tz_wp
#assert_std3 lkCanGrowStk_tz_wp
#assert_std3 lkCanGrowAtoms_tz_wp
#assert_std3 lkCanGrowPath_tz_wp
#assert_std3 lkCanGrowNames_tz_wp
#assert_std3 lkCanInPath_tz_wp
#assert_std3 lkCanCopyPath_tz_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpCanonDom
