/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpSpecs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Reachability-Preserving Core/Decl Constructors for `lk_env_add_quot`
(`SingleFile/UnivLeafQuotSafeCtors`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 shard
providing reach-preserving (`LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q))` on OOM and
`st.1 ⊆_heap st'.1` on success) total-safety specs and Layer-1 `sfCanonΓL1` lifters (`0` mocks,
`0` `Env.override`) for non-`Expr` primitive constructors called by `lkQuotBuild_fns`:
- `lk_alloc_string` (`lkAllocStringReachSpec`),
- `lk_list_cons`, `lk_name_mk_str`,
- `lk_level_mk_{param,succ,one}`. -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeCtors

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.Cert Runtime.ProofsLeanObj Runtime.ProofsLeanObj2
open Core.Name Core.Level Core.Expr Core.Abstract Core.Spec Core.ProofsTwoZone
open Core.ProofsData Core.ProofsNameLevel Core.ProofsNameLevelCtors Core.ProofsReplaceUpdaters
open Env.Decl Env.Spec Env.ProofsDecl Env.ProofsDeclCtors
open Kernel FullWpCanon FullWpEmbed FullWpL1Env FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs
open UnivArenaDriverWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivAddDeclLeafTotalSafeBase UnivLeafQuotSafeBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLeafQuotSafeCtors leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

/-! ## 1. Shared Reach-Preserving Constructor Specs & Helpers -/

@[expose] def lkAllocStringReachSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, sz, cap, utf8Len, ()) m Q _ =>
    ∃ (strBs : List UInt8) (st : DecodeSt) (roots : Bag) (R : Mem 64 → Prop),
      sz = BitVec.ofNat 64 (strBs.length + 1) ∧ cap = BitVec.ofNat 64 (strBs.length + 1) ∧
      utf8Len = BitVec.ofNat 64 (univUtf8Len strBs) ∧ strBs.length ≤ 65536 ∧
      (lkDecodeModel.inv rt st roots ⋆ R) m ∧
      (∀ (m' : Mem 64), (lkDecodeModel.inv rt st roots ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (s : BitVec 64) (P : Mem 64 → Prop) (m' : Mem 64),
        s ≠ 0#64 → (region (s + 32#64) (strBs.length + 1) ⋆ P ⋆ R) m' →
        (∀ (R2 : Mem 64 → Prop) (m'' : Mem 64),
          (bytes (s + 32#64) (strBs ++ [0]) ⋆ P ⋆ R2) m'' →
          ∃ st', lkDecodeModel.PreservesRoots st st' roots ∧ (st.1 ⊆_heap st'.1) ∧
            lkDecodeModel.denStr st' s strBs ∧
            (lkDecodeModel.inv rt st' (bagAdd (bagSingle s) roots) ⋆ R2) m'') →
        Q (s, ()) m')

@[expose] def lkCtor1ReachSpec (P : LkDecVal → LkDecVal → Prop) : Spec [i64, i64] [i64] :=
  fun (rt, a, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (va vb : LkDecVal) (R : Mem 64 → Prop),
      P va vb ∧ lkDecodeModel.den st a va ∧
      (lkDecodeModel.inv rt st (bagAdd (bagSingle a) rest) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → lkDecodeModel.PreservesRoots st st' rest → (st.1 ⊆_heap st'.1) →
        lkDecodeModel.den st' res vb →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkCtor2ReachSpec (P : LkDecVal → LkDecVal → LkDecVal → Prop) :
    Spec [i64, i64, i64] [i64] :=
  fun (rt, a, b, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (va vb vc : LkDecVal) (R : Mem 64 → Prop),
      P va vb vc ∧ lkDecodeModel.den st a va ∧ lkDecodeModel.den st b vb ∧
      (lkDecodeModel.inv rt st (bagAdd (bagSingle a) (bagAdd (bagSingle b) rest)) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → lkDecodeModel.PreservesRoots st st' rest → (st.1 ⊆_heap st'.1) →
        lkDecodeModel.den st' res vc →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkCtor3ReachSpec (P : LkDecVal → LkDecVal → LkDecVal → LkDecVal → Prop) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, a, b, c, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (va vb vc vd : LkDecVal) (R : Mem 64 → Prop),
      P va vb vc vd ∧ lkDecodeModel.den st a va ∧ lkDecodeModel.den st b vb ∧
      lkDecodeModel.den st c vc ∧
      (lkDecodeModel.inv rt st
        (bagAdd (bagSingle a) (bagAdd (bagSingle b) (bagAdd (bagSingle c) rest))) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → lkDecodeModel.PreservesRoots st st' rest → (st.1 ⊆_heap st'.1) →
        lkDecodeModel.den st' res vd →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkCtor1U32ReachSpec (P : LkDecVal → BitVec 32 → LkDecVal → Prop) :
    Spec [i64, i64, i32] [i64] :=
  fun (rt, a, k, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (va vb : LkDecVal) (R : Mem 64 → Prop),
      P va k vb ∧ lkDecodeModel.den st a va ∧
      (lkDecodeModel.inv rt st (bagAdd (bagSingle a) rest) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → lkDecodeModel.PreservesRoots st st' rest → (st.1 ⊆_heap st'.1) →
        lkDecodeModel.den st' res vb →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkCtor3U32ReachSpec
    (P : LkDecVal → LkDecVal → LkDecVal → BitVec 32 → LkDecVal → Prop) :
    Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, a, b, c, k, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (va vb vc vd : LkDecVal) (R : Mem 64 → Prop),
      P va vb vc k vd ∧ lkDecodeModel.den st a va ∧ lkDecodeModel.den st b vb ∧
      lkDecodeModel.den st c vc ∧
      (lkDecodeModel.inv rt st
        (bagAdd (bagSingle a) (bagAdd (bagSingle b) (bagAdd (bagSingle c) rest))) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → lkDecodeModel.PreservesRoots st st' rest → (st.1 ⊆_heap st'.1) →
        lkDecodeModel.den st' res vd →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkLevelMkOneReachSpec : Spec [i64] [i64] :=
  fun (rt, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (R : Mem 64 → Prop),
      (lkDecodeModel.inv rt st rest ⋆ R) m ∧
      (∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → lkDecodeModel.PreservesRoots st st' rest → (st.1 ⊆_heap st'.1) →
        lkDecodeModel.den st' res (.level (.succ .zero)) →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

theorem lkDecReach_1_wp {Γ : Env} {rt a : BitVec 64} {st : DecodeSt} {rest : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hm : (lkDecodeModel.inv rt st (bagAdd (bagSingle a) rest) ⋆ R) m)
    (hoom : ∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' rest →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
      (lkDecodeModel.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var a, ())
      fun _ => .ret (.imm 0, ())) m := by
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecReachSpec]
  exact ⟨st, rest, R, hm, fun _ st' ex m' hp hle hm' => hoom st' ex m' hp hle hm'⟩

theorem lkDecReach_2_wp {Γ : Env} {rt a b : BitVec 64} {st : DecodeSt} {rest : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hm : (lkDecodeModel.inv rt st (bagAdd (bagSingle a) (bagAdd (bagSingle b) rest)) ⋆ R) m)
    (hoom : ∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' rest →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
      (lkDecodeModel.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var a, ())
      fun _ => .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var b, ())
      fun _ => .ret (.imm 0, ())) m := by
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecReachSpec]
  refine ⟨st, bagAdd (bagSingle b) rest, R, hm, fun _ st1 ex1 m1 hp1 hle1 hm1 => ?_⟩
  have hbag1 : bagAdd ex1 (bagAdd (bagSingle b) rest) = bagAdd (bagSingle b) (bagAdd ex1 rest) := by
    funext q; simp only [bagAdd]; omega
  rw [hbag1] at hm1
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecReachSpec]
  refine ⟨st1, bagAdd ex1 rest, R, hm1, fun _ st2 ex2 m2 hp2 hle2 hm2 => ?_⟩
  have hbag2 : bagAdd ex2 (bagAdd ex1 rest) = bagAdd (bagAdd ex2 ex1) rest := by
    funext q; simp only [bagAdd]; omega
  rw [hbag2] at hm2
  have hp1' : lkDecodeModel.PreservesRoots st st1 rest :=
    ⟨fun q v hq hd => hp1.1 q v (bagAdd_pos_right hq) hd, hp1.2⟩
  have hp2' : lkDecodeModel.PreservesRoots st1 st2 rest :=
    ⟨fun q v hq hd => hp2.1 q v (bagAdd_pos_right hq) hd, hp2.2⟩
  have hle1' : LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st1.1 :=
    fun p o hp ho => hle1 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho
  have hle2' : LkHeapLeOn (HeapReach st1.1 (fun q => 0 < rest q)) st1.1 st2.1 :=
    fun p o hp ho => hle2 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho
  exact hoom st2 (bagAdd ex2 ex1) m2 (DecodeModel.PreservesRoots.trans hp1' hp2')
    (lkHeapLeOn_reach_trans hle1' hle2') hm2

theorem lkDecReach_3_wp {Γ : Env} {rt a b c : BitVec 64} {st : DecodeSt} {rest : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hm : (lkDecodeModel.inv rt st
      (bagAdd (bagSingle a) (bagAdd (bagSingle b) (bagAdd (bagSingle c) rest))) ⋆ R) m)
    (hoom : ∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' rest →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
      (lkDecodeModel.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var a, ())
      fun _ => .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var b, ())
      fun _ => .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var c, ())
      fun _ => .ret (.imm 0, ())) m := by
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecReachSpec]
  refine ⟨st, bagAdd (bagSingle b) (bagAdd (bagSingle c) rest), R, hm,
    fun _ st1 ex1 m1 hp1 hle1 hm1 => ?_⟩
  have hbag1 : bagAdd ex1 (bagAdd (bagSingle b) (bagAdd (bagSingle c) rest)) =
      bagAdd (bagSingle b) (bagAdd (bagSingle c) (bagAdd ex1 rest)) := by
    funext q; simp only [bagAdd]; omega
  rw [hbag1] at hm1
  refine lkDecReach_2_wp hDec hm1 fun st2 ex2 m2 hp2 hle2 hm2 => ?_
  have hbag2 : bagAdd ex2 (bagAdd ex1 rest) = bagAdd (bagAdd ex2 ex1) rest := by
    funext q; simp only [bagAdd]; omega
  rw [hbag2] at hm2
  have hp1' : lkDecodeModel.PreservesRoots st st1 rest :=
    ⟨fun q v hq hd => hp1.1 q v (bagAdd_pos_right (bagAdd_pos_right hq)) hd, hp1.2⟩
  have hp2' : lkDecodeModel.PreservesRoots st1 st2 rest :=
    ⟨fun q v hq hd => hp2.1 q v (bagAdd_pos_right hq) hd, hp2.2⟩
  have hle1' : LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st1.1 :=
    fun p o hp ho => hle1 p o (heapReach_mono_roots
      (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho
  have hle2' : LkHeapLeOn (HeapReach st1.1 (fun q => 0 < rest q)) st1.1 st2.1 :=
    fun p o hp ho => hle2 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho
  exact hoom st2 (bagAdd ex2 ex1) m2 (DecodeModel.PreservesRoots.trans hp1' hp2')
    (lkHeapLeOn_reach_trans hle1' hle2') hm2

theorem lkCtorRegion_split8_q {p : BitVec 64} {off cap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hle : off + 8 ≤ cap) (hcap : cap ≤ 2 ^ 64)
    (hm : (region (p + BitVec.ofNat 64 off) (cap - off) ⋆ F) m) :
    ∃ old : BitVec 64,
      (cell64 (p + BitVec.ofNat 64 off) old ⋆
        region (p + BitVec.ofNat 64 (off + 8)) (cap - (off + 8)) ⋆ F) m := by
  rw [(region_merge_eq (a := p + BitVec.ofNat 64 off) (n1 := 8) (n2 := cap - (off + 8))
    (n := cap - off) (by omega) (by omega)).symm] at hm
  obtain ⟨old, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (by framecalc using hm :
      (region (p + BitVec.ofNat 64 off) 8 ⋆
        (region (p + BitVec.ofNat 64 off + 8#64) (cap - (off + 8)) ⋆ F)) m))
  have haddr : p + BitVec.ofNat 64 off + 8#64 = p + BitVec.ofNat 64 (off + 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [haddr] at h1
  have h1' : (cell64 (p + BitVec.ofNat 64 off) old ⋆
      (region (p + BitVec.ofNat 64 (off + 8)) (cap - (off + 8)) ⋆ F)) m :=
    sep_mono (fun _ h => h) h1
  exact ⟨old, by framecalc using h1'⟩

theorem region_split_byte_q {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hpos : 1 ≤ n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ F) m) :
    ∃ old : BitVec 8, (cell (t := i8) p old ⋆ region (p + 1#64) (n - 1) ⋆ F) m := by
  rw [(region_merge_eq (a := p) (n1 := 1) (n2 := n - 1) (n := n) (by omega) hfit).symm] at hm
  obtain ⟨old, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
    (by framecalc using hm : (region p 1 ⋆ (region (p + 1#64) (n - 1) ⋆ F)) m))
  have h1' : (cell (t := i8) p old ⋆ (region (p + 1#64) (n - 1) ⋆ F)) m :=
    sep_mono (fun _ h => h) h1
  exact ⟨old, by framecalc using h1'⟩

theorem add_off_q (p : BitVec 64) (i : BitVec 32) (off : BitVec 64)
    (h : 8#64 + (i.setWidth 64 <<< 3) = off) :
    p + 8#64 + (i.setWidth 64 <<< 3) = p + off := by rw [BitVec.add_assoc, h]

theorem add_u8_q (p : BitVec 64) (off : BitVec 32) (tot : BitVec 64)
    (h : 8#64 + off.setWidth 64 = tot) :
    p + 8#64 + off.setWidth 64 = p + tot := by rw [BitVec.add_assoc, h]

theorem bv_add_q (p a b c : BitVec 64) (h : a + b = c) : p + a + b = p + c := by
  rw [BitVec.add_assoc, h]

theorem finish_alloc_ctor_reach {rt p : BitVec 64} {H H' : LkHeapMap} {raw : RawMap}
    {rest : Bag} {outV : LkDecVal} {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [i64]}
    (hok : ∀ (res : BitVec 64) (st' : DecodeSt) (m'' : Mem 64),
      res ≠ 0#64 → lkDecodeModel.PreservesRoots (H, raw) st' rest → ((H, raw).1 ⊆_heap st'.1) →
      lkDecodeModel.den st' res outV →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m'' → Q (res, ()) m'')
    (hp_ne : p ≠ 0#64) (hmono : H ⊆_heap H')
    (hden : lkDecodeDenNz (H', raw) p outV)
    (hinv : (lkDecodeInv rt (H', raw) (bagAdd (bagSingle p) rest) ⋆ R) m') :
    Q (p, ()) m' :=
  hok p (H', raw) m' hp_ne ⟨fun _ _ _ h => lkDecodeDenNz_mono hmono h, fun _ _ _ h => h⟩
    hmono hden hinv

theorem lkDecodeBridgeExtraFns_len_q : lkDecodeBridgeExtraFns.length = 141 := by
  t_kernel_rfl

theorem lkDecodeBridgeExtraSpecs_len_q : lkDecodeBridgeExtraSpecs.length = 141 := by
  t_kernel_rfl

theorem sfCanonΓL1_has_db_extra_q (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (k : Nat) (hk0 : k < 141) (f : Fn)
    (hf : lkDecodeBridgeExtraFns[k]'(lkDecodeBridgeExtraFns_len_q.symm ▸ hk0) = f)
    (hlive : sfIsLiveName f.name = true) {S : Spec f.as f.rs}
    (hspec : lkDecodeBridgeExtraSpecs[k]'(lkDecodeBridgeExtraSpecs_len_q.symm ▸ hk0) =
      ⟨f.name, f.as, f.rs, S, false⟩) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := fun xs m Q X hs =>
  sfCanonΓL1_embeds_decodeBridge ro hnd f
    (List.mem_append_right _ (hf ▸ List.getElem_mem (lkDecodeBridgeExtraFns_len_q.symm ▸ hk0)))
    hlive xs m Q X X
    (Env.Sat.has_of_noExit_false lkDecodeBridgeEnv_sat
      (List.mem_append_right _
        (hspec ▸ List.getElem_mem (lkDecodeBridgeExtraSpecs_len_q.symm ▸ hk0)))
      rfl xs m Q X hs)

/-! ## 2. `lk_alloc_string` Reach-Preserving Spec & Lifter -/

private theorem univUtf8Len_le_q : ∀ bs : List UInt8, univUtf8Len bs ≤ bs.length
  | [] => Nat.le_refl 0
  | b :: bs => by
    dsimp only [univUtf8Len]
    have h := univUtf8Len_le_q bs
    by_cases hc : (b.toBitVec.setWidth 32 &&& 0xC0#32) ≠ 0x80#32
    · rw [ite_eq_left hc]; simp; omega
    · rw [ite_eq_right hc]; simp; omega

theorem bytes_scalarToBytes_i64_q (p v : BitVec 64) :
    bytes p (scalarToBytes i64 v) = cell64 p v := by
  unfold bytes cell64 scalarToBytes toBits; rfl

theorem bv64_bit_and1_q (x : BitVec 64) (k : Nat) (_hk : k < 64) :
    ((((x >>> k) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) = x.getLsbD k := by
  have h1 : (((x >>> k) &&& 1#64).setWidth 32 &&& 1#32) =
      if x.getLsbD k then 1#32 else 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        Nat.lt_of_lt_of_le (by decide : 0 < 32) (by decide : 32 ≤ 64),
        BitVec.getLsbD_one, decide_true, Bool.and_true]
      cases x.getLsbD k <;> simp
    | succ j =>
      have hj : (1#32 : BitVec 32).getLsbD (j + 1) = false := by simp [BitVec.getLsbD_one]
      rw [BitVec.getLsbD_and, hj, Bool.and_false]
      cases x.getLsbD k <;> simp [hj]
  rw [h1]; cases x.getLsbD k <;> decide

private theorem lkLvlDataBit_eq_q (x : BitVec 64) (k : Nat) (_hk : k < 64) :
    ((x >>> k &&& 1#64) == 1#64) = x.getLsbD k := by
  have h1 : (x >>> k &&& 1#64) = if x.getLsbD k then 1#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero =>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_one, decide_true, Bool.and_true]
      cases x.getLsbD k <;> simp
    | succ j =>
      have hj : (1#64 : BitVec 64).getLsbD (j + 1) = false := by simp [BitVec.getLsbD_one]
      rw [BitVec.getLsbD_and, hj, Bool.and_false]
      cases x.getLsbD k <;> simp [hj]
  rw [h1]; cases x.getLsbD k <;> decide

private theorem lkLvlDataHasMVar_eq_q (x : BitVec 64) :
    lkLvlDataHasMVar x = x.getLsbD 32 := by
  unfold lkLvlDataHasMVar
  change ((x >>> (32 : Nat) &&& 1#64) == 1#64) = _
  exact lkLvlDataBit_eq_q x 32 (by decide)

private theorem lkLvlDataHasParam_eq_q (x : BitVec 64) :
    lkLvlDataHasParam x = x.getLsbD 33 := by
  unfold lkLvlDataHasParam
  change ((x >>> (33 : Nat) &&& 1#64) == 1#64) = _
  exact lkLvlDataBit_eq_q x 33 (by decide)

theorem lkLvlDataHasMVar_or_q (a b : BitVec 64) :
    ((((a ||| b) >>> (32 : Nat)) &&& 1#64).setWidth 32 &&& 1#32 == 1#32) =
      (lkLvlDataHasMVar a || lkLvlDataHasMVar b) := by
  rw [bv64_bit_and1_q (a ||| b) 32 (by decide), BitVec.getLsbD_or,
    lkLvlDataHasMVar_eq_q a, lkLvlDataHasMVar_eq_q b]

theorem lkLvlDataHasParam_or_q (a b : BitVec 64) :
    ((((a ||| b) >>> (33 : Nat)) &&& 1#64).setWidth 32 &&& 1#32 == 1#32) =
      (lkLvlDataHasParam a || lkLvlDataHasParam b) := by
  rw [bv64_bit_and1_q (a ||| b) 33 (by decide), BitVec.getLsbD_or,
    lkLvlDataHasParam_eq_q a, lkLvlDataHasParam_eq_q b]

theorem lkDecodeInv_alloc_string_reach {rt sz cap ul : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (hspec : lkAllocStringReachSpec (rt, sz, cap, ul, ()) m Q X) :
    lkAllocStringSpec (rt, sz, cap, ul, ()) m Q X := by
  rcases hspec with ⟨strBs, ⟨H, raw⟩, roots, R, hsz, hcap, hul, hlen, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  have hsz_nat : sz.toNat = strBs.length + 1 := by
    rw [hsz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap_nat : cap.toNat = strBs.length + 1 := by
    rw [hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hul_nat : ul.toNat = univUtf8Len strBs := by
    have hle := univUtf8Len_le_q strBs
    rw [hul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnotBad : ¬ (sz.toNat = 0 ∨ cap.toNat < sz.toNat ∨ 0x10000000 < cap.toNat) := by omega
  dsimp only [lkAllocStringSpec]; rw [ite_eq_right hnotBad]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun s m' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ |
    ⟨regs', allocCapN, _, hs_ne, hs_al, hs_sc, htot_le, _, _, _, hs_fit, hs_none, hm'⟩
  · refine hoom m' ?_
    have hm1' : (w.mem ⋆ R) m' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm'
    exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · let Pstr : Mem 64 → Prop :=
      MultiHeapInv rt regs' (AllocMap.insert w.live s allocCapN) ⋆
      lkRtMetaMem rt { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat } ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
      cell64 (s + 8#64) sz ⋆ cell64 (s + 16#64) cap ⋆ cell64 (s + 24#64) ul ⋆
      region (s + BitVec.ofNat 64 (32 + sz.toNat)) (allocCapN - (32 + sz.toNat)) ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []
    have hm_reg : (region (s + 32#64) (strBs.length + 1) ⋆ Pstr ⋆ R) m' := by
      have h0 : ((region (s + 32#64) (sz.toNat - 1) ⋆
          cell (t := i8) (s + 32#64 + BitVec.ofNat 64 (sz.toNat - 1)) 0#8) ⋆ (Pstr ⋆ R)) m' := by
        dsimp only [Pstr]; framecalc using hm'
      have h1 : (region (s + 32#64) (strBs.length + 1) ⋆ (Pstr ⋆ R)) m' :=
        sep_mono (fun _ hx => by
          have h2 : (region (s + 32#64) (sz.toNat - 1) ⋆
              region (s + 32#64 + BitVec.ofNat 64 (sz.toNat - 1)) 1) _ :=
            sep_mono_r (fun _ hc => ⟨Int.toBytes 1 (0#8 : BitVec 8).toInt,
              Int.toBytes_length 1 _, hc.symm⟩) hx
          rwa [region_merge_eq (by omega : (sz.toNat - 1) + 1 = strBs.length + 1) (by omega)] at h2)
          h0
      framecalc using h1
    refine hok s Pstr m' hs_ne hm_reg fun R2 m'' hm'' => ?_
    let eo : LkHeapObj :=
      { hdr := lkMkStringHdr, cap := allocCapN,
        pay := .string (strBs.length + 1) (strBs.length + 1) (univUtf8Len strBs) (strBs ++ [0]) }
    have heo_wf : eo.pay.Wf eo.hdr eo.cap := by
      dsimp only [eo, LkObjPayload.Wf, lkMkStringHdr, lkTagString]
      refine ⟨by decide, by omega, Nat.le_refl _, by simp, by omega, by omega⟩
    have heo_cs : LkObjCsSzWf eo := fun _ _ h => by cases h
    have hrl0 : ∀ q, 0 < bagAdd (bagOfPtrList []) roots q → LkDecodeLiveAt H q := by
      intro q hq; rw [bagOfPtrList, bagAdd_empty_left] at hq; exact hrl q hq
    have hrc0 : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList []) roots) := by
      rw [bagOfPtrList, bagAdd_empty_left]; exact hrc
    have hres := lkDecodeInv_insert_fresh (consumed := []) (eo := eo)
      (liveMpz' := w.rm.liveMpzLimbs) w hrl0 hnd hrc0 hs_ne hs_sc hs_al rfl heo_wf heo_cs
      (fun _ _ _ _ _ h => by simp [eo] at h) hs_none (fun _ _ _ => rfl)
      (fun _ hc => by simp [eo, LkObjPayload.children] at hc)
      (Or.inl ⟨rfl, rfl⟩) (by
        have hm1 : (MultiHeapInv rt regs' (AllocMap.insert w.live s allocCapN) ⋆
          lkRtMetaMem rt { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat } ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          eo.atPtr s ⋆ lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R2) m'' := by
          dsimp only [Pstr] at hm''
          rw [hsz_nat, hsz, hcap, hul] at hm''
          dsimp only [eo, LkHeapObj.atPtr, LkObjPayload.atPtr]
          rw [List.length_append, List.length_singleton]
          framecalc using hm''
        exact hm1)
    exact ⟨(H.insert s eo, raw),
      ⟨fun q v _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ h => h⟩, hres.2.1,
      ⟨hs_ne, hs_ne, hs_sc, by omega, Or.inl ⟨eo, strBs.length + 1, strBs.length + 1,
        univUtf8Len strBs, lkHeapMap_insert_self _ _ _,
        by dsimp only [eo, lkMkStringHdr, lkTagString]; decide, rfl, rfl⟩⟩,
      hres.2.2⟩

theorem sfCanonΓL1_has_alloc_string_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_alloc_string" lkAllocStringReachSpec := by
  have hStr : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_alloc_string" lkAllocStringSpec :=
    sfCanonΓL1_has_rtCore ro hnd (f := lk_alloc_string)
      (by simp [sfRtObjLive_fns, sfHmapPsetLive_fns]) rfl rfl rfl
      (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])
  exact fun xs m Q X hs => hStr xs m Q X (lkDecodeInv_alloc_string_reach hs)

/-! ## 3. Group-A Real-C0 Constructor Reach WPs (`list_cons`, `name_mk_str`, `level_mk_*`) -/

theorem lk_list_cons_reach_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkCtor2ReachSpec LkDecListConsStep xs m Q X →
      Func.wp Γ lk_list_cons.body xs m Q X := by
  dsimp [lk_list_cons]
  rintro ⟨rt, hd, tl, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, v1, v2, outV, R, hrel, hd1, hd2, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_list_cons_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
    rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
    refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
      by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
         dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
      fun p m1' hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, _, hnone, hm1⟩
    · sym => fsteps_nogrp; ftactic =>
        refine lkDecReach_2_wp hDec ?_ hoom
        have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
        exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
    · change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt _ ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
        region (p + 24#64) (cap - 24) ⋆ _) m1' at hm1
      simp only [array64, sep_emp, BitVec.add_assoc,
        show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm1
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [add_off_q p 0 8#64 (by decide)]; framecalc using hm1,
          fun m2' hm2 => ?_⟩
        rw [add_off_q p 0 8#64 (by decide)] at hm2
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [add_off_q p 1 16#64 (by decide)]; framecalc using hm2,
            fun m3' hm3 => ?_⟩
          rw [add_off_q p 1 16#64 (by decide)] at hm3
          have hbag : bagAdd (bagOfPtrList [hd, tl]) rest =
              bagAdd (bagSingle hd) (bagAdd (bagSingle tl) rest) := by
            funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
          have hres := lkDecodeInv_alloc_ctor (m' := m3') (consumed := [hd, tl]) (objs := [hd, tl])
            (sc := []) (tag := 1) (cap := cap) w (hbag ▸ hrl) hnd (hbag ▸ hrc)
            (by unfold lkMaxCtorTag; decide) (by simp [lkMaxCtorNumObjs])
            (by simp [lkMaxCtorScalarsSize]) hp_ne hp_ns hp_al hal_le hnone (fun _ _ _ => rfl)
            (fun c hc => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl
              · exact lkDecodeDen_liveAt hd1.2
              · exact lkDecodeDen_liveAt hd2.2)
            (by
              simp only [List.length_cons, List.length_nil, array64, sep_emp, bytes_nil,
                BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide]
              rw [show (0 : Nat) + 1 + 1 = 2 from rfl,
                show BitVec.ofNat 64 (8 + 2 * 8 + 0) = 24#64 by decide,
                show 8 + 2 * 8 + 0 = 24 by decide]
              framecalc using hm3)
          let H' := LkHeapMap.insert H p
            ({ hdr := lkMkCtorHdr 1 [hd, tl].length ([] : List UInt8).length, cap := cap,
               pay := .ctor [hd, tl] [] } : LkHeapObj)
          have hd1' : lkDecodeDenNz (H', raw) hd v1 := lkDecodeDenNz_mono hres.2.1 hd1
          have hd2' : lkDecodeDenNz (H', raw) tl v2 := lkDecodeDenNz_mono hres.2.1 hd2
          have hout : lkDecodeDenNz (H', raw) p outV := by
            cases hrel with
            | name _ _ => exact ⟨hp_ne, hd, tl, hres.2.2.1, hd1'.2, hd2'.2⟩
            | level _ _ => exact ⟨hp_ne, hd, tl, hres.2.2.1, hd1'.2, hd2'.2⟩
            | ctor _ _ => exact ⟨hp_ne, hd, tl, hres.2.2.1, hd1'.2, hd2'.2⟩
            | indType _ _ => exact ⟨hp_ne, hd, tl, hres.2.2.1, hd1'.2, hd2'.2⟩
          have hq := finish_alloc_ctor_reach hok hp_ne hres.2.1 hout hres.2.2.2
          clear hok hoom; sym => fsteps

theorem lk_name_mk_str_reach_wp (Γ : Env)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hSH : Γ.Has "lk_string_hash" lkStringHashSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor2ReachSpec (fun a b c =>
        ∃ nm s, a = .name nm ∧ b = .str s ∧ c = .name (.str nm s)) xs m Q X →
      Func.wp Γ lk_name_mk_str.body xs m Q X := by
  dsimp [lk_name_mk_str]
  rintro ⟨rt, pre, s, ⟨⟩⟩ m Q X
    ⟨⟨H, raw⟩, rest, _, _, _, R, ⟨nm, strBs, rfl, rfl, rfl⟩, hd1, hd2, hm, hoom, hok⟩
  have hNHAt := lkDecodeInv_nameHashAt hm hd1.2
  have hStrAt := lkDecodeInv_stringMemAt hm hd2.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_name_mk_str_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hNHAt ?_
  apply wp_call_of_spec; apply hSH; dsimp only [vals, Arg.val, lkStringHashSpec]
  refine ⟨strBs, hStrAt, ?_⟩
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun p m1' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      refine lkDecReach_2_wp hDec ?_ hoom
      have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
      exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · have hcap32 : 32 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆ lkRtMetaMem rt _ ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
      region (p + 24#64) (cap - 24) ⋆ _) m1' at hm1
    obtain ⟨wd, hm2⟩ := lkCtorRegion_split8_q (p := p) (off := 24) (cap := cap)
      (by omega) (by omega) (by framecalc using hm1 : (region (p + 24#64) (cap - 24) ⋆ _) m1')
    simp only [array64, sep_emp, BitVec.add_assoc,
      show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm2
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off_q p 0 8#64 (by decide)]; framecalc using hm2,
        fun m3 hm3 => ?_⟩
      rw [add_off_q p 0 8#64 (by decide)] at hm3
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [add_off_q p 1 16#64 (by decide)]; framecalc using hm3,
          fun m4 hm4 => ?_⟩
        rw [add_off_q p 1 16#64 (by decide)] at hm4
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
          refine ⟨wd, _, by rw [add_u8_q p 16 24#64 (by decide)]; framecalc using hm4,
            fun m5 hm5 => ?_⟩
          rw [add_u8_q p 16 24#64 (by decide)] at hm5
          have hbag : bagAdd (bagOfPtrList [pre, s]) rest =
              bagAdd (bagSingle pre) (bagAdd (bagSingle s) rest) := by
            funext q; simp only [bagOfPtrList, bagAdd, bagEmpty]; omega
          let hv : BitVec 64 := lkMixHash nm.hash (lkHashStrBytes strBs)
          have hhv : hv = (LkName.str nm strBs).hash := rfl
          have hscLen : (scalarToBytes i64 hv).length = 8 := scalarToBytes_length i64 _
          have hres := lkDecodeInv_alloc_ctor (m' := m5) (consumed := [pre, s]) (objs := [pre, s])
            (sc := scalarToBytes i64 hv) (tag := 1) (cap := cap) w (hbag ▸ hrl) hnd (hbag ▸ hrc)
            (by unfold lkMaxCtorTag; decide) (by simp [lkMaxCtorNumObjs])
            (by rw [hscLen]; unfold lkMaxCtorScalarsSize; decide)
            hp_ne hp_ns hp_al
            (by rw [List.length_cons, List.length_singleton, hscLen]; exact hal_le)
            hnone (fun _ _ _ => rfl)
            (fun c hc => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl
              · exact lkDecodeDen_liveAt hd1.2
              · exact lkDecodeDen_liveAt hd2.2)
            (by
              simp only [List.length_cons, List.length_nil, hscLen, array64, sep_emp,
                bytes_scalarToBytes_i64_q, BitVec.add_assoc,
                show (8#64 : BitVec 64) + 8 = 16#64 by decide]
              rw [show (0 : Nat) + 1 + 1 = 2 from rfl,
                show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 by decide,
                show BitVec.ofNat 64 (8 + 2 * 8 + 8) = 32#64 by decide,
                show 8 + 2 * 8 + 8 = 32 by decide]
              framecalc using hm5)
          have hq := finish_alloc_ctor_reach hok hp_ne hres.2.1
            ⟨hp_ne, pre, s, hhv ▸ hres.2.2.1, (lkDecodeDenNz_mono hres.2.1 hd1).2,
              (lkDecodeDenNz_mono hres.2.1 hd2).2⟩ hres.2.2.2
          clear hok hoom; sym => fsteps

theorem lk_level_mk_param_reach_wp (Γ : Env)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor1ReachSpec (fun a b =>
        ∃ nm, a = .name nm ∧ b = .level (.param nm)) xs m Q X →
      Func.wp Γ lk_level_mk_param.body xs m Q X := by
  dsimp [lk_level_mk_param]
  rintro ⟨rt, nmP, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, _, _, R, ⟨nm, rfl, rfl⟩, hd1, hm, hoom, hok⟩
  have hNHAt := lkDecodeInv_nameHashAt hm hd1.2
  obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  unfold Func.wp lk_level_mk_param_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hNHAt ?_
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkLevelMkDataSpec]
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
       dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun p m1' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      refine lkDecReach_1_wp hDec ?_ hoom
      have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
      exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · have hcap24 : 24 ≤ cap := hal_le
    obtain ⟨wd, hm2⟩ := lkCtorRegion_split8_q (p := p) (off := 16) (cap := cap)
      (by omega) (by omega) (by framecalc using hm1 : (region (p + 16#64) (cap - 16) ⋆ _) m1')
    simp only [show (1 : BitVec 32).toNat = 1 from rfl, List.replicate, array64, sep_emp] at hm2
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [add_off_q p 0 8#64 (by decide)]; framecalc using hm2,
        fun m3 hm3 => ?_⟩
      rw [add_off_q p 0 8#64 (by decide)] at hm3
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
        refine ⟨wd, _, by rw [add_u8_q p 8 16#64 (by decide)]; framecalc using hm3,
          fun m4 hm4 => ?_⟩
        rw [add_u8_q p 8 16#64 (by decide)] at hm4
        have hbag : bagAdd (bagOfPtrList [nmP]) rest = bagAdd (bagSingle nmP) rest := by
          funext q; simp [bagOfPtrList, bagAdd, bagSingle, bagEmpty]
        have hdv : lkLevelMkData (lkMixHash 2239#64 nm.hash) (0#64 : BitVec 64).toNat
            ((0#32 &&& 1#32) == 1#32) ((1#32 &&& 1#32) == 1#32) = (LkLevel.param nm).data := rfl
        have hscLen : (scalarToBytes i64 (LkLevel.param nm).data).length = 8 :=
          scalarToBytes_length i64 _
        have hres := lkDecodeInv_alloc_ctor (m' := m4) (consumed := [nmP]) (objs := [nmP])
          (sc := scalarToBytes i64 (LkLevel.param nm).data) (tag := 4) (cap := cap) w
          (hbag ▸ hrl) hnd (hbag ▸ hrc) (by unfold lkMaxCtorTag; decide)
          (by simp [lkMaxCtorNumObjs])
          (by rw [hscLen]; unfold lkMaxCtorScalarsSize; decide)
          hp_ne hp_ns hp_al (by rw [List.length_singleton, hscLen]; exact hal_le) hnone
          (fun _ _ _ => rfl)
          (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hd1.2)
          (by
            simp only [List.length_singleton, hscLen, array64, sep_emp, bytes_scalarToBytes_i64_q]
            rw [show BitVec.ofNat 64 (8 + 1 * 8) = 16#64 by decide,
              show BitVec.ofNat 64 (8 + 1 * 8 + 8) = 24#64 by decide,
              show 8 + 1 * 8 + 8 = 24 by decide]
            rw [← hdv]; framecalc using hm4)
        have hq := finish_alloc_ctor_reach hok hp_ne hres.2.1
          ⟨hp_ne, ⟨nmP, hres.2.2.1, (lkDecodeDenNz_mono hres.2.1 hd1).2⟩,
            by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩
          hres.2.2.2
        clear hok hoom; sym => fsteps

theorem lk_level_mk_succ_reach_wp (Γ : Env)
    (hLD : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkCtor1ReachSpec (fun a b =>
        ∃ u, a = .level u ∧ b = .level (.succ u)) xs m Q X →
      Func.wp Γ lk_level_mk_succ.body xs m Q X := by
  dsimp [lk_level_mk_succ]
  rintro ⟨rt, u, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, _, _, R, ⟨uM, rfl, rfl⟩, hd1, hm, hoom, hok⟩
  have hAtU := lkDecodeInv_levelDataAt hm hd1.2.1
  have hdepU : lkLvlDataDepth uM.data = uM.structDepth :=
    (lkLevel_data_invariant uM hd1.2.2).2.2
  have hdp_tn : ((uM.data >>> (40 : BitVec 64)) + 1#64).toNat = uM.structDepth + 1 := by
    have hlt : (uM.data >>> (40 : BitVec 64)).toNat < 2 ^ 24 := by
      change (uM.data >>> (40 : Nat)).toNat < 2 ^ 24
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := uM.data.isLt; omega
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]; exact congrArg (· + 1) hdepU
  unfold Func.wp lk_level_mk_succ_body
  apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
  refine lkLevelDataSpec_of_at hAtU ?_
  by_cases hgt : lkLevelMaxDepth < uM.structDepth + 1
  · have hult : (0xFFFFFF#64 : BitVec 64).ult ((uM.data >>> (40 : BitVec 64)) + 1#64) = true := by
      simp only [BitVec.ult, hdp_tn]; unfold lkLevelMaxDepth at hgt; simp [hgt]
    sym => fsteps_nogrp; ftactic => exact lkDecReach_1_wp hDec hm hoom
  · have hult : (0xFFFFFF#64 : BitVec 64).ult ((uM.data >>> (40 : BitVec 64)) + 1#64) = false := by
      simp only [BitVec.ult, hdp_tn]; unfold lkLevelMaxDepth at hgt; simp [hgt]
    have hdb' : (LkLevel.succ uM).DepthBounded := by
      unfold LkLevel.DepthBounded LkLevel.structDepth; omega
    obtain ⟨m1, m2, hu, hdS, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
    dsimp only at w hrl hnd hrc hwmem
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkLevelMkDataSpec]
        apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
        rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
        refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
          by have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdS, hwmem, hR⟩
             dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
          fun p m1' hres => ?_⟩
        rcases hres with ⟨rfl, _, hm1⟩ |
          ⟨regs', cap, _, hp_ne, hp_al, hp_ns, hal_le, _, _, _, hp_fit, hnone, hm1⟩
        · sym => fsteps_nogrp; ftactic =>
            refine lkDecReach_1_wp hDec ?_ hoom
            have hm1' : (w.mem ⋆ R) m1' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm1
            exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
        · have hcap24 : 24 ≤ cap := hal_le
          obtain ⟨wd, hm2⟩ := lkCtorRegion_split8_q (p := p) (off := 16) (cap := cap)
            (by omega) (by omega)
            (by framecalc using hm1 : (region (p + 16#64) (cap - 16) ⋆ _) m1')
          simp only [show (1 : BitVec 32).toNat = 1 from rfl, List.replicate, array64,
            sep_emp] at hm2
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [add_off_q p 0 8#64 (by decide)]; framecalc using hm2,
              fun m3 hm3 => ?_⟩
            rw [add_off_q p 0 8#64 (by decide)] at hm3
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
              refine ⟨wd, _, by rw [add_u8_q p 8 16#64 (by decide)]; framecalc using hm3,
                fun m4 hm4 => ?_⟩
              rw [add_u8_q p 8 16#64 (by decide)] at hm4
              have hbag : bagAdd (bagOfPtrList [u]) rest = bagAdd (bagSingle u) rest := by
                funext q; simp [bagOfPtrList, bagAdd, bagSingle, bagEmpty]
              have hdv : lkLevelMkData (lkMixHash 2243#64 (uM.data &&& 0xFFFFFFFF#64))
                  ((uM.data >>> (40 : BitVec 64)) + 1#64).toNat
                  ((((uM.data >>> (32 : BitVec 64)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32)
                  ((((uM.data >>> (33 : BitVec 64)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) =
                  (LkLevel.succ uM).data := by
                dsimp only [LkLevel.data]
                rw [hdp_tn, ← hdepU]
                change lkLevelMkData _ _
                  ((((uM.data >>> (32 : Nat)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32)
                  ((((uM.data >>> (33 : Nat)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) = _
                rw [bv64_bit_and1_q uM.data 32 (by decide), bv64_bit_and1_q uM.data 33 (by decide),
                  lkLvlDataHasMVar_eq_q uM.data, lkLvlDataHasParam_eq_q uM.data]
                rfl
              have hscLen : (scalarToBytes i64 (LkLevel.succ uM).data).length = 8 :=
                scalarToBytes_length i64 _
              have hres := lkDecodeInv_alloc_ctor (m' := m4) (consumed := [u]) (objs := [u])
                (sc := scalarToBytes i64 (LkLevel.succ uM).data) (tag := 1) (cap := cap) w
                (hbag ▸ hrl) hnd (hbag ▸ hrc) (by unfold lkMaxCtorTag; decide)
                (by simp [lkMaxCtorNumObjs]) (by rw [hscLen]; unfold lkMaxCtorScalarsSize; decide)
                hp_ne hp_ns hp_al (by rw [List.length_singleton, hscLen]; exact hal_le) hnone
                (fun _ _ _ => rfl)
                (fun c hc => by simp at hc; subst hc; exact lkDecodeDen_liveAt hd1.2)
                (by
                  simp only [List.length_singleton, hscLen, array64, sep_emp,
                    bytes_scalarToBytes_i64_q]
                  rw [show BitVec.ofNat 64 (8 + 1 * 8) = 16#64 by decide,
                    show BitVec.ofNat 64 (8 + 1 * 8 + 8) = 24#64 by decide,
                    show 8 + 1 * 8 + 8 = 24 by decide]
                  rw [← hdv]; framecalc using hm4)
              have hq := finish_alloc_ctor_reach hok hp_ne hres.2.1
                ⟨hp_ne, ⟨u, hres.2.2.1, (lkDecodeDenNz_mono hres.2.1 hd1).2.1⟩, hdb'⟩ hres.2.2.2
              clear hok hoom; sym => fsteps

theorem lk_level_mk_one_reach_wp (Γ : Env)
    (hSucc : Γ.Has "lk_level_mk_succ"
      (lkCtor1ReachSpec (fun a b => ∃ u, a = .level u ∧ b = .level (.succ u)))) :
    ∀ xs m Q X, lkLevelMkOneReachSpec xs m Q X → Func.wp Γ lk_level_mk_one.body xs m Q X := by
  dsimp [lk_level_mk_one]; rintro ⟨rt, ⟨⟩⟩ m Q X ⟨⟨H, raw⟩, rest, R, hm, hoom, hok⟩
  unfold Func.wp lk_level_mk_one_body
  apply wp_call_of_spec; apply hSucc; dsimp only [vals, Arg.val, lkCtor1ReachSpec]
  have hbag1 : (lkDecodeModel.inv rt (H, raw) (bagAdd (bagSingle 1#64) rest) ⋆ R) m := by
    obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
    refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w, fun q hq => ?_, hnd, fun q eo heo => ?_, hwmem⟩, hR⟩
    · dsimp only [bagAdd, bagSingle] at hq
      by_cases h1 : q = 1#64
      · subst h1; exact Or.inr (Or.inl (by decide))
      · rw [ite_eq_right h1, Nat.zero_add] at hq; exact hrl q hq
    · have hwq := w.objWf q eo (Or.inl heo)
      have hne : q ≠ 1#64 := fun h => by subst h; simp [isTaggedScalar] at hwq
      have hb : bagAdd (bagSingle 1#64) rest q = rest q := by
        simp only [bagAdd, bagSingle, ite_eq_right hne, Nat.zero_add]
      rw [hb]; exact hrc q eo heo
  have hden0 : lkDecodeModel.den (H, raw) 1#64 (.level .zero) :=
    ⟨by decide, rfl, by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩
  exact ⟨(H, raw), rest, .level .zero, .level (.succ .zero), R, ⟨.zero, rfl, rfl⟩,
    hden0, hbag1, hoom, hok⟩

/-! ## 4. Layer-1 `sfCanonΓL1` Lifters -/

theorem sfCanonΓL1_has_list_cons_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_list_cons" (lkCtor2ReachSpec LkDecListConsStep) := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" || f.name == "lk_ctor_set") rfl
  have hL : List.Sublist [lk_list_cons] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_list_cons") rfl
  have hCore : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set] ++ [lk_list_cons])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hL
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set])
    (f := lk_list_cons) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_list_cons_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_list_cons_reach_wp _ (sfCanonΓL1_has_alloc_ctor_region ro hnd)
      (sfCanonΓL1_has_dec_reach ro hnd) (sfCanonΓL1_has_ctor_set ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_string_hash_q (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_string_hash" lkStringHashSpec :=
  sfCanonΓL1_has_db_extra_q ro hnd 44 (by decide) lk_string_hash rfl (by t_kernel_rfl) rfl

theorem sfCanonΓL1_has_level_mk_data_q (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_mk_data" lkLevelMkDataSpec :=
  sfCanonΓL1_has_db_extra_q ro hnd 33 (by decide) lk_level_mk_data rfl (by t_kernel_rfl) rfl

theorem sfCanonΓL1_has_name_mk_str_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_mk_str"
      (lkCtor2ReachSpec (fun a b c =>
        ∃ nm s, a = .name nm ∧ b = .str s ∧ c = .name (.str nm s))) := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint64") rfl
  have hN : List.Sublist [lk_mix_hash, lk_string_hash, lk_name_hash, lk_name_mk_str] lkName_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_mix_hash" || f.name == "lk_string_hash" ||
      f.name == "lk_name_hash" || f.name == "lk_name_mk_str") rfl
  have hCore : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_string_hash, lk_name_hash] ++ [lk_name_mk_str]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_string_hash, lk_name_hash]) (f := lk_name_mk_str)
    (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_name_mk_str_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_name_mk_str_reach_wp _ (sfCanonΓL1_has_name_hash ro hnd)
      (sfCanonΓL1_has_string_hash_q ro hnd) (sfCanonΓL1_has_mix_hash ro hnd)
      (sfCanonΓL1_has_alloc_ctor_region ro hnd) (sfCanonΓL1_has_dec_reach ro hnd)
      (sfCanonΓL1_has_ctor_set ro hnd) (sfCanonΓL1_has_ctor_set_u64 ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_level_mk_param_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_mk_param"
      (lkCtor1ReachSpec (fun a b => ∃ nm, a = .name nm ∧ b = .level (.param nm))) := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint64") rfl
  have hN : List.Sublist [lk_mix_hash, lk_name_hash] lkName_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_mix_hash" || f.name == "lk_name_hash") rfl
  have hL : List.Sublist [lk_level_mk_data, lk_level_mk_param] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_level_mk_data" || f.name == "lk_level_mk_param") rfl
  have hCore : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_name_hash, lk_level_mk_data] ++ [lk_level_mk_param]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN hL
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_name_hash, lk_level_mk_data]) (f := lk_level_mk_param)
    (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_level_mk_param_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_level_mk_param_reach_wp _ (sfCanonΓL1_has_name_hash ro hnd)
      (sfCanonΓL1_has_mix_hash ro hnd) (sfCanonΓL1_has_level_mk_data_q ro hnd)
      (sfCanonΓL1_has_alloc_ctor_region ro hnd) (sfCanonΓL1_has_dec_reach ro hnd)
      (sfCanonΓL1_has_ctor_set ro hnd) (sfCanonΓL1_has_ctor_set_u64 ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_level_mk_succ_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_mk_succ"
      (lkCtor1ReachSpec (fun a b => ∃ u, a = .level u ∧ b = .level (.succ u))) := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" ||
      f.name == "lk_ctor_set" || f.name == "lk_ctor_set_uint64") rfl
  have hN : List.Sublist [lk_mix_hash] lkName_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_mix_hash") rfl
  have hL : List.Sublist [lk_level_mk_data, lk_level_data, lk_level_mk_succ] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_level_mk_data" || f.name == "lk_level_data" ||
      f.name == "lk_level_mk_succ") rfl
  have hCore : List.Sublist ([lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_level_mk_data, lk_level_data] ++ [lk_level_mk_succ]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN hL
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_level_mk_data, lk_level_data]) (f := lk_level_mk_succ)
    (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_level_mk_succ_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_level_mk_succ_reach_wp _ (sfCanonΓL1_has_level_data ro hnd)
      (sfCanonΓL1_has_dec_reach ro hnd) (sfCanonΓL1_has_mix_hash ro hnd)
      (sfCanonΓL1_has_level_mk_data_q ro hnd) (sfCanonΓL1_has_alloc_ctor_region ro hnd)
      (sfCanonΓL1_has_ctor_set ro hnd) (sfCanonΓL1_has_ctor_set_u64 ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_level_mk_one_reach (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_level_mk_one" lkLevelMkOneReachSpec := by
  have hL : List.Sublist [lk_level_mk_succ, lk_level_mk_one] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_level_mk_succ" || f.name == "lk_level_mk_one") rfl
  have hCore : List.Sublist ([lk_level_mk_succ] ++ [lk_level_mk_one]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
      hL (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_level_mk_succ]) (f := lk_level_mk_one)
    (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_level_mk_one_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_level_mk_one_reach_wp _ (sfCanonΓL1_has_level_mk_succ_reach ro hnd)
      xs m Q _ hs)

end

#assert_std3 lkAllocStringReachSpec
#assert_std3 lkCtor1ReachSpec
#assert_std3 lkCtor2ReachSpec
#assert_std3 lkCtor3ReachSpec
#assert_std3 lkCtor1U32ReachSpec
#assert_std3 lkCtor3U32ReachSpec
#assert_std3 lkLevelMkOneReachSpec
#assert_std3 lkDecReach_1_wp
#assert_std3 lkDecReach_2_wp
#assert_std3 lkDecReach_3_wp
#assert_std3 lkCtorRegion_split8_q
#assert_std3 region_split_byte_q
#assert_std3 add_off_q
#assert_std3 add_u8_q
#assert_std3 bv_add_q
#assert_std3 finish_alloc_ctor_reach
#assert_std3 lkDecodeBridgeExtraFns_len_q
#assert_std3 lkDecodeBridgeExtraSpecs_len_q
#assert_std3 sfCanonΓL1_has_db_extra_q
#assert_std3 bytes_scalarToBytes_i64_q
#assert_std3 bv64_bit_and1_q
#assert_std3 lkLvlDataHasMVar_or_q
#assert_std3 lkLvlDataHasParam_or_q
#assert_std3 lkDecodeInv_alloc_string_reach
#assert_std3 sfCanonΓL1_has_alloc_string_reach
#assert_std3 lk_list_cons_reach_wp
#assert_std3 lk_name_mk_str_reach_wp
#assert_std3 lk_level_mk_param_reach_wp
#assert_std3 lk_level_mk_succ_reach_wp
#assert_std3 lk_level_mk_one_reach_wp
#assert_std3 sfCanonΓL1_has_list_cons_reach
#assert_std3 sfCanonΓL1_has_string_hash_q
#assert_std3 sfCanonΓL1_has_level_mk_data_q
#assert_std3 sfCanonΓL1_has_name_mk_str_reach
#assert_std3 sfCanonΓL1_has_level_mk_param_reach
#assert_std3 sfCanonΓL1_has_level_mk_succ_reach
#assert_std3 sfCanonΓL1_has_level_mk_one_reach

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeCtors
