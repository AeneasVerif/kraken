module

import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.ProofKit
meta import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0
import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
meta import LeanQbe.T.PrintCpp
import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatInterp
import LeanQbe.T.LeanLCNF.Lower1Fast
meta import LeanQbe.T.LeanLCNF.Lower1Fast
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
meta import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
import LeanQbe.T.LeanLCNF.Sem.Perceus1
import LeanQbe.T.LeanLCNF.Sem.HPrimCore
import LeanQbe.T.LeanLCNF.Sem.P
meta import LeanQbe.T.LeanLCNF.Sem.P
import LeanQbe.T.Bootstrap0.Sound0
meta import LeanQbe.T.Bootstrap0.Sound0
import LeanQbe.T.Bootstrap0.Bridge0Sound
meta import LeanQbe.T.Bootstrap0.Bridge0Sound
import LeanQbe.T.Bootstrap0.Bridge0
meta import LeanQbe.T.Bootstrap0.Bridge0
import LeanQbe.T.Amd64.ScalarTarg
import LeanQbe.T.FlatLemmas
import LeanQbeTest.T.Common.C0TestKit

/-!
# Soundness-P0-7 Regression Suite (Frontend/C0, PrintC/PrintCpp, LeanLCNF, Bootstrap0)

M6 private-import leaf test verifying every Shard-3 CRITICAL/HIGH fix in this remediation:
1. `S3-13` (`Frontend/C0`): loop-body `goto` preserving loop-carried SSA variables.
2. `S3-26`, `S3-27`, `S3-48` (`PrintC` / `PrintCpp`): zero-width FP-to-int C99 cast and `N > 128`
   C++ `fptosi`/`fptoui` emission (paired with C/C++ UBSan runtime checks).
3. `S3-24` (`LeanLCNF` `MpzCanon`): relaxed `< 65536` header size and `csSz = 24` MPZ NV witness.
4. `S3-22` (`LeanLCNF` `outOfBounds._redArg`): lowering, `lcnf_oob` container spec, Tier-H prim.
5. `S3-21` (`LeanLCNF` `String.Pos.Raw.{get, next, extract}`): UTF-8 parity vs Lean 4.27.
6. `S3-23` (`LeanLCNF` `Perceus1.safeNonColdDec`): non-cold deallocation safety invariant.
7. `S3-10` (`Bootstrap0` `okGuardsFull`): multi-block `.group` and post-`.jnz` `.group` execution.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessP0FrontendLcnfBootTest

open LeanQbe.T

private def strContains (s pat : String) : Bool :=
  (s.splitOn pat).length > 1

/-! ## 1. S3-13: Frontend/C0 `goto` inside loop preserves loop-carried variables -/

section FrontendC0Goto

open LeanQbe.T.Frontend.C0

private def c0GotoLoopSrc : String := "
uint64_t c0_goto_inner_phi(uint64_t n, uint64_t a) {
  uint64_t i = 0;
  while (i < n) {
    if (i < n) {
      a = a + 10;
      i = i + 1;
      goto inner_join;
    }
    break;
  inner_join:
    a = a + 1;
  }
  return a;
}

uint64_t c0_goto_two_branch(uint64_t n, uint64_t x) {
  uint64_t i = 0;
  while (i < n) {
    if (i == 1) {
      x = x + 100;
      i = i + 1;
      goto step_join;
    }
    x = x + 10;
    i = i + 1;
  step_join:
    x = x + 1;
  }
  return x;
}
"

private def runC0Goto (entry : String) (n a : BitVec 64) : Bool :=
  match compileC0Source [] c0GotoLoopSrc with
  | .error _ => false
  | .ok tfs =>
    let M : Module := { fns := tflatFnsToFns tfs, externs := [], exits := [] }
    match interpModule M 400 entry [i64, i64] [i64] (n, a, ())
        (Std.ExtHashMap.emptyWithCapacity) with
    | .ok (res, ()) _ => decide (res = if entry == "c0_goto_inner_phi" then 38#64 else 123#64)
    | _ => false

#guard runC0Goto "c0_goto_inner_phi" 3#64 5#64
#guard runC0Goto "c0_goto_two_branch" 3#64 0#64

end FrontendC0Goto

/-! ## 2. S3-26 / S3-27 / S3-48: `PrintC` (`n == 0` cast) & `PrintCpp` (`N > 128`) -/

section PrintCCpp

private def printTestFns : List Fn :=
  [ { name := "fp_edge_fn"
      as := [.float .s, .float .d]
      rs := [.bits 64]
      body := fun _V _L (fs, fd, ()) =>
        .let_ (op1 (.fptosi .s 0) (.var fs)) fun (_z0, ()) =>
        .let_ (op1 (.fptoui .d 0) (.var fd)) fun (_z1, ()) =>
        .let_ (op1 (.fptosi .d 192) (.var fd)) fun (_s192, ()) =>
        .let_ (op1 (.fptoui .d 192) (.var fd)) fun (_u192, ()) =>
        .let_ (op1 (.fptosi .d 64) (.var fd)) fun (r64, ()) =>
        .let_ (op1 (.fptoui .s 64) (.var fs)) fun (_u64, ()) =>
          .ret (.var r64, ()) } ]

private def printCppWideFns : List Fn :=
  [ { name := "fp_wide_fn"
      as := [.float .d]
      rs := [.bits 64]
      body := fun _V _L (fd, ()) =>
        .let_ (op1 (.fptosi .d 192) (.var fd)) fun (_s192, ()) =>
        .let_ (op1 (.fptoui .d 192) (.var fd)) fun (_u192, ()) =>
        .let_ (op1 (.fptosi .d 64) (.var fd)) fun (r64, ()) =>
          .ret (.var r64, ()) } ]

private def checkPrintCBugs : Bool :=
  match PrintC.ppModule printTestFns with
  | .error _ => false
  | .ok code =>
    strContains code "(tqbe_bits_0_t){0}" &&
    !strContains code "(tqbe_bits_0_t)tqbe_" &&
    strContains code "tqbe_f64_to_bv_s" &&
    strContains code "tqbe_f64_to_bv_u"

private def checkPrintCppBugs : Bool :=
  match PrintCpp.ppModule printCppWideFns with
  | .error _ => false
  | .ok code =>
    strContains code "::tqbe::op_fptosi<::tqbe::Fmt::d, 192>" &&
    strContains code "::tqbe::op_fptoui<::tqbe::Fmt::d, 192>"

#guard checkPrintCBugs
#guard checkPrintCppBugs

end PrintCCpp

/-! ## 3. S3-24: `MpzCanon` accepts `csSz = 24` & `< 65536` header sizes -/

section MpzCanonSection

open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

private def mpz32CustomObj : LcnfObj :=
  { addr := nvMpz24Addr
    rc := 1#32
    csSz := 32
    other := 0
    tag := mpzTag
    cap := 2
    arrSize := 2
    limbs := [1#64, 2#64] }

/-- `nvMpz24Obj` has `csSz = 24` (`MpzCanon` accepts arbitrary `csSz < 65536`) and executes
`lcnf_nat_to_str` under `rtC0CoreEnv`. -/
theorem lcnf_mpz24_canon_and_nat_to_str_ok :
    nvMpz24Obj.csSz = 24 ∧ MpzCanon nvMpz24Obj ∧
    ∃ Q, Func.wp rtC0CoreEnv lcnf_nat_to_str.body (nvBnRtBase, nvMpz24Addr, ()) nvMpz24Mem
      Q (fun _ _ _ _ => False) :=
  ⟨rfl, nvMpz24Obj_canon, _, nv_full_nat_to_str_mpz24⟩

#assert_std3 lcnf_mpz24_canon_and_nat_to_str_ok
#assert_std3 LeanQbe.T.LeanLCNF.nv_full_nat_to_str_mpz24

/-- Multi-limb `MpzCanon` witness with `csSz = 32 < 65536` is accepted. -/
theorem lcnf_mpz32_canon_ok : MpzCanon mpz32CustomObj := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl, rfl, by decide, by decide⟩

#assert_std3 lcnf_mpz32_canon_ok

end MpzCanonSection

/-! ## 4. S3-22: `outOfBounds._redArg` lowering, `lcnf_oob` spec, and Tier-H prim -/

section OobSection

open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

private def oobLcMod : LcModule :=
  { name := "oobTest"
    roots := ["oob_id"]
    decls :=
      [ { name := "oob_id"
          params := [{ id := 0, ty := .object }]
          retTy := .object
          body := .let_ 1 .object (.fap "outOfBounds._redArg" [.var 0]) (.ret (.var 1)) } ]
    externs := [{ name := "outOfBounds._redArg", params := [.object], retTy := .object }]
    snaps := [] }

#guard (lowerModuleFast oobLcMod).isOk

/-- `rtC0CoreEnv` satisfies `lcnfOobSpec` on tagged values (`dv = 3#64`). -/
theorem lcnf_oob_spec_tagged_ok (m : Mem 64) :
    rtC0CoreEnv "lcnf_oob" [i64, i64] [i64] (0#64, 3#64, ()) m
      (fun r m' => r = (3#64, ()) ∧ m' = m) (fun _ _ _ _ => False) := by
  have h := has_lcnf_oob rtC0CoreEnv_sat_containers
  refine h (0#64, 3#64, ()) m (fun r m' => r = (3#64, ()) ∧ m' = m)
    (fun _ _ _ _ => False) ?_
  dsimp only [lcnfOobSpec]
  split
  · exact ⟨rfl, rfl⟩
  · rename_i hn
    exact False.elim (hn (Or.inr (by decide)))

#assert_std3 lcnf_oob_spec_tagged_ok

/-- Tier-H `HPrim.wp` models `"outOfBounds._redArg"` cleanly on tagged scalars. -/
theorem lcnf_oob_hprim_tagged_ok (st : RtC0State) :
    HPrim.wp 0#64 "outOfBounds._redArg" [Word.i64 3#64]
      (fun w _ => w = Word.i64 3#64) (fun _ _ => False)
      { st := st, objs := [], scr := 0#64, scrLimbs := [] } := by
  refine ⟨Or.inr (Or.inl (by decide)), ?_⟩
  rfl

#assert_std3 lcnf_oob_hprim_tagged_ok

end OobSection

/-! ## 5. S3-21: `String.Pos.Raw.{get, next, extract}` Lean 4.27 UTF-8 parity -/

section StringPosRawSection

open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

private def utf8SampleBytes : List UInt8 := [97, 0xc3, 0xa9, 98]
private def utf8SampleStr : String := "aéb"

private def taggedNat (n : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (2 * n + 1)

private def checkPosGetParity (idx : Nat) : Bool :=
  let h := strPosOpVal 0#64 utf8SampleBytes (taggedNat idx) 0#64
  match primStringP ["Pos", "Raw", "get"] [.str utf8SampleStr, .nat idx] with
  | some (.bits 32 ch) => h == BitVec.ofNat 64 ch.toNat
  | _ => false

private def checkPosNextParity (idx : Nat) : Bool :=
  let h := strPosOpVal 1#64 utf8SampleBytes (taggedNat idx) 0#64
  match primStringP ["Pos", "Raw", "next"] [.str utf8SampleStr, .nat idx] with
  | some (.nat nxt) => h == BitVec.ofNat 64 (2 * nxt + 1)
  | _ => false

#guard [0, 1, 2, 3, 4, 99].all checkPosGetParity
#guard [0, 1, 2, 3, 4, 99].all checkPosNextParity
#guard primStringP ["Pos", "Raw", "extract"] [.str utf8SampleStr, .nat 1, .nat 3] ==
  some (.str "é")
#guard primStringP ["Pos", "Raw", "extract"] [.str utf8SampleStr, .nat 3, .nat 1] ==
  some (.str "")

/-- `strPosOpVal` (`get` on `"aéb"`) decodes ASCII `'a'` (`97`), `'é'` (`233`), invalid
continuation offset `2` (`'A'` = `65`), and OOB cleanly. -/
theorem lcnf_str_pos_get_kernel_ok :
    strPosOpVal 0#64 [97, 0xc3, 0xa9, 98] (taggedNat 0) 0#64 = 97#64 ∧
    strPosOpVal 0#64 [97, 0xc3, 0xa9, 98] (taggedNat 1) 0#64 = 233#64 ∧
    strPosOpVal 0#64 [97, 0xc3, 0xa9, 98] (taggedNat 2) 0#64 = 65#64 ∧
    strPosOpVal 0#64 [97, 0xc3, 0xa9, 98] (taggedNat 3) 0#64 = 98#64 := by
  decide

#assert_std3 lcnf_str_pos_get_kernel_ok

/-- `strPosOpVal` (`next`) and `strPosExtractRange` advance by 1/2/1 UTF-8 bytes and clamp
invalid continuation offsets matching Lean 4.27. -/
theorem lcnf_str_pos_next_extract_kernel_ok :
    strPosOpVal 1#64 [97, 0xc3, 0xa9, 98] (taggedNat 0) 0#64 = taggedNat 1 ∧
    strPosOpVal 1#64 [97, 0xc3, 0xa9, 98] (taggedNat 1) 0#64 = taggedNat 3 ∧
    strPosOpVal 1#64 [97, 0xc3, 0xa9, 98] (taggedNat 2) 0#64 = taggedNat 3 ∧
    strPosExtractRange [97, 0xc3, 0xa9, 98] (taggedNat 1) (taggedNat 3) = (1, 3) ∧
    strPosExtractRange [97, 0xc3, 0xa9, 98] (taggedNat 3) (taggedNat 1) = (3, 1) := by
  decide

#assert_std3 lcnf_str_pos_next_extract_kernel_ok

end StringPosRawSection

/-! ## 6. S3-23: `Perceus1.safeNonColdDec` cold deallocation invariant -/

section PerceusColdDecSection

open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

private def nonColdBorrowedCtx : RcCtx :=
  { vars :=
      [ { id := 0, ty := .object, noRc := false, persistent := false,
          owned := 2, borrowed := true, excl := false } ]
    sharedPreds := [] }

private def coldBorrowedCtx : RcCtx :=
  { vars :=
      [ { id := 0, ty := .object, noRc := false, persistent := false,
          owned := 1, borrowed := true, excl := false } ]
    sharedPreds := [] }

private def coldZeroOwnedCtx : RcCtx :=
  { vars :=
      [ { id := 0, ty := .object, noRc := false, persistent := false,
          owned := 0, borrowed := false, excl := false } ]
    sharedPreds := [] }

private def heapStrRho : PValEnv :=
  PValEnv.empty.set 0 (.str "hello")

/-- Decrementing `n = 1` when `owned = 2` is strictly non-cold (`1 < 2`) even under borrow. -/
theorem lcnf_safe_non_cold_dec_positive :
    safeNonColdDec nonColdBorrowedCtx heapStrRho 0 1 := by
  simp [safeNonColdDec, nonColdBorrowedCtx, RcCtx.get?, heapStrRho, PValEnv.set, isTaggedPVal]

#assert_std3 lcnf_safe_non_cold_dec_positive

/-- Decrementing `n = 1` on a borrowed ref with `owned = 1` violates `safeNonColdDec`. -/
theorem lcnf_safe_non_cold_dec_rejects_borrowed_last :
    ¬ safeNonColdDec coldBorrowedCtx heapStrRho 0 1 := by
  simp [safeNonColdDec, coldBorrowedCtx, RcCtx.get?, heapStrRho, PValEnv.set, isTaggedPVal]

#assert_std3 lcnf_safe_non_cold_dec_rejects_borrowed_last

/-- Decrementing `n = 1` with `owned = 0` violates `safeNonColdDec`. -/
theorem lcnf_safe_non_cold_dec_rejects_zero_owned :
    ¬ safeNonColdDec coldZeroOwnedCtx heapStrRho 0 1 := by
  simp [safeNonColdDec, coldZeroOwnedCtx, RcCtx.get?, heapStrRho, PValEnv.set, isTaggedPVal]

#assert_std3 lcnf_safe_non_cold_dec_rejects_zero_owned

end PerceusColdDecSection

/-! ## 7. S3-10: `Bootstrap0` multi-block & post-`.jnz` `.group` (`okGuardsFull`) + execution -/

section Bootstrap0GroupSection

open LeanQbe.T.Bootstrap0
open LeanQbe.T.Amd64

private def postJnzMultiGroupTf : Frontend.C0.TFlatFn :=
  { name := "post_jnz_multi_group"
    as := [i64]
    rs := [i64]
    flat :=
      .let_ (op2 (.cmp .eq i64) (.var 0) (.imm 0#64))
        (.jnz (.var 0)
          (.group (sig := [[i64], [i64]])
            (.cons (.let_ (op2 (.add i64) (.var 0) (.imm 10#64)) (.ret (.var 0, ())))
              (.cons (.let_ (op2 (.add i64) (.var 0) (.imm 20#64)) (.ret (.var 0, ()))) .nil))
            (.jump (ts := [i64]) 1 (.var 1, ())))
          (.group (sig := [[i64], [i64]])
            (.cons (.let_ (op2 (.add i64) (.var 0) (.imm 100#64)) (.ret (.var 0, ())))
              (.cons (.let_ (op2 (.add i64) (.var 0) (.imm 200#64)) (.ret (.var 0, ()))) .nil))
            (.jump (ts := [i64]) 0 (.var 1, ())))) }

private def postJnzTfs : List Frontend.C0.TFlatFn := [postJnzMultiGroupTf]

private def postJnzMod : Module :=
  { fns := postJnzTfs.map Frontend.C0.TFlatFn.toFn, externs := [], exits := [] }

private def postJnzPair : TFlatModule0 × List (Sym × Sym0) :=
  match ofTFlatModule postJnzTfs [] [] with
  | .ok p => p
  | .error _ => ({ fns := [], externs := [], exits := [] }, [])

private def postJnzMod0 : TFlatModule0 := postJnzPair.1
private def postJnzTbl : List (Sym × Sym0) := postJnzPair.2

private def postJnzDirs : List Dir0 :=
  match leanqbe0Compile postJnzMod0 with
  | .ok dirs _ => dirs
  | .err _ _ => []

private def postJnzMaxSl : UInt32 :=
  match leanqbe0Compile postJnzMod0 with
  | .ok _ ms => ms
  | .err _ _ => 0

private def postJnzBounds : List (Sym0 × Nat) :=
  (postJnzMod0.computeBounds0 [] 0).getD []

private theorem postJnz_bridge_ok :
    ofTFlatModule postJnzTfs [] [] = .ok (postJnzMod0, postJnzTbl) := by
  t_kernel_rfl

#assert_std3 postJnz_bridge_ok

private theorem postJnz_compile_ok :
    leanqbe0Compile postJnzMod0 = .ok postJnzDirs postJnzMaxSl := by
  t_kernel_rfl

#assert_std3 postJnz_compile_ok

private theorem postJnz_guards_ok : postJnzMod0.okGuardsFull = true := by
  t_kernel_rfl

#assert_std3 postJnz_guards_ok

private theorem postJnz_bounds_ok : postJnzMod0.computeBounds0 [] 0 = some postJnzBounds := by
  t_kernel_rfl

#assert_std3 postJnz_bounds_ok

private theorem postJnz_small_ok :
    x64ScalarProgSmall (toAmd64Program (symNameOf postJnzTbl) postJnzDirs ++ []) = true := by
  t_kernel_rfl

#assert_std3 postJnz_small_ok

private def postJnzEnv : Env := fun nm as rs args m Q _ =>
  if nm = "post_jnz_multi_group" then
    match as, rs, args with
    | [.bits 64], [.bits 64], (x, ()) =>
      let res := if x = 0#64 then x + 10#64 else x + 200#64
      Q (res, ()) m
    | _, _, _ => False
  else False

private theorem postJnz_module_ok : ModuleOk postJnzEnv postJnzMod := by
  refine Module.moduleOk_of_checkAcyclic (by t_kernel_rfl) (fun fn hmem => ?_)
    (fun fn hmem => ?_) <;>
  · simp only [postJnzMod, postJnzTfs, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    subst hmem
    first
    | exact Frontend.C0.TFlatFn.toFn_wf _
    | (dsimp only [Frontend.C0.TFlatFn.toFn, postJnzMultiGroupTf]
       intro xs m Q X hΓ; rcases xs with ⟨x, ⟨⟩⟩
       dsimp only [Func.wp, denoteFunc, postJnzEnv, ↓reduceIte] at hΓ ⊢
       have himm : ∀ (vs : List ((t : Ty) × Val t)) {t : Ty} (c : Val t),
           denoteArg vs (Arg.imm c : Arg K t) = some (.imm c) := fun _ _ _ => rfl
       have harg0 : ∀ (tail : List ((t : Ty) × Val t)) (v : Val i64),
           denoteArg (⟨i64, v⟩ :: tail) (Arg.var 0 : Arg K i64) = some (.var v) := fun _ _ => by
         simp [denoteArg, lookupV, listGet?, castTy]
       have hargB0 : ∀ (tail : List ((t : Ty) × Val t)) (b : Bool),
           denoteArg (⟨.bool, b⟩ :: tail) (Arg.var 0 : Arg K .bool) = some (.var b) := fun _ _ => by
         simp [denoteArg, lookupV, listGet?, castTy]
       have harg1 : ∀ (b : Bool) (tail : List ((t : Ty) × Val t)) (v : Val i64),
           denoteArg (⟨.bool, b⟩ :: ⟨i64, v⟩ :: tail) (Arg.var 1 : Arg K i64) = some (.var v) :=
         fun _ _ _ => by simp [denoteArg, lookupV, listGet?, castTy]
       simp only [denote, op2, denoteArgs, pushTup, himm, harg0, hargB0, harg1]
       dsimp only [wp, Op.wp, vals, Ty.hasFloat, OpCode.wp, liftCmp, CmpOp.evalBits, Arg.val]
       by_cases hx : x = 0#64
       · subst hx
         simp only [↓reduceIte] at hΓ ⊢
         refine ⟨fun _ => ?_, fun h => by contradiction⟩
         intro Js hcl
         rcases Js with ⟨j0, j1, ⟨⟩⟩
         have hb1 := hcl.1 (0#64, ()) m
         simp only [denote, denoteArgs, pushTup, himm, harg0] at hb1
         dsimp only [wp, Op.wp, vals, Ty.hasFloat, OpCode.wp, lift2, Arg.val] at hb1
         exact hb1 (by simpa using hΓ)
       · simp only [hx, ↓reduceIte] at hΓ
         refine ⟨fun h => False.elim (hx (of_decide_eq_true h)), fun _ => ?_⟩
         intro Js hcl
         rcases Js with ⟨j0, j1, ⟨⟩⟩
         have hb2 := hcl.2.1 (x, ()) m
         simp only [denote, denoteArgs, pushTup, himm, harg0] at hb2
         dsimp only [wp, Op.wp, vals, Ty.hasFloat, OpCode.wp, lift2, Arg.val] at hb2
         exact hb2 (by simpa using hΓ))

#assert_std3 postJnz_module_ok

set_option warn.classDefReducibility false in
private def postJnzHost : x64ScalarMach.Host :=
  x64ScalarLayout.layoutOf (toAmd64Program (symNameOf postJnzTbl) postJnzDirs ++ [])
    postJnz_small_ok

/-- End-to-end verified `Bridge0.ofTFlatModule` + `leanqbe0Compile` host soundness for a
post-`.jnz` 2-block `.group` function (`S3-10`). -/
theorem postJnz_host_spec :
    x64ScalarTarget.FnSpec postJnzHost "post_jnz_multi_group"
      (Env.ofModule postJnzMod postJnzEnv "post_jnz_multi_group" [i64] [i64])
      ((lookupBound0 postJnzBounds (lookupSymId? postJnzTbl "post_jnz_multi_group").get!).getD 0)
      0 := by
  have hsnd := bridge_leanqbe0Compile_layout (Γ := postJnzEnv) postJnzTfs [] []
    postJnz_bridge_ok postJnz_compile_ok postJnz_guards_ok
    (of_decide_eq_true (by t_kernel_rfl))
    (List.all_eq_true.mp (by t_kernel_rfl :
      postJnzTfs.all (fun tf => tf.flat.wfCheck (pushTypes tf.as []) []) = true))
    (List.all_eq_true.mp (by t_kernel_rfl :
      postJnzTfs.all (fun tf => tflatIdxLtU32 tf.flat) = true))
    (by t_kernel_rfl : postJnzMod.checkAcyclic = true)
    List.nodup_nil (fun _ h => nomatch h)
    (List.all_eq_true.mp (by t_kernel_rfl :
      postJnzTfs.all (fun tf => symNoLocPrefix0 tf.name) = true))
    (fun _ h => nomatch h) postJnz_bounds_ok (fun _ h => nomatch h)
    postJnz_small_ok postJnz_module_ok rfl
  exact (hsnd.2.2 postJnzMultiGroupTf List.mem_cons_self).2

#assert_std3 postJnz_host_spec

/-- Closed machine execution of a post-`.jnz` 2-block `.group` function on both taken (`0 ↦ 10`)
and fallthrough (`5 ↦ 205`) branches (`S3-10`). -/
theorem postJnz_multi_group_exec_ok (x : BitVec 64) :
    Eventually (x64ScalarMach.step postJnzHost)
      (fun st => st.pc = 0x1234 ∧
        st.data.regs.get64 .rax = (if x = 0#64 then x + 10#64 else x + 200#64))
      (x64ScalarMach.mkState
        (x64ScalarInit.initState (as := [i64])
          ((lookupBound0 postJnzBounds
            (lookupSymId? postJnzTbl "post_jnz_multi_group").get!).getD 0) [] (x, ()))
        (x64ScalarMach.labelAddr postJnzHost "post_jnz_multi_group")) := by
  have hb : ((lookupBound0 postJnzBounds
      (lookupSymId? postJnzTbl "post_jnz_multi_group").get!).getD 0) ≤ 2048 :=
    of_decide_eq_true (by t_kernel_rfl)
  have hsig : ("post_jnz_multi_group", [i64], [i64]) ∈ postJnzMod.sigs := by
    simp [postJnzMod, postJnzTfs, postJnzMultiGroupTf, Module.sigs,
      Frontend.C0.TFlatFn.toFn, Fn.sig]
  have hspec : Env.ofModule postJnzMod postJnzEnv "post_jnz_multi_group" [i64] [i64]
      (x, ()) (([] : List UInt8).At 0x1000#64)
      (fun r _ => r = ((if x = 0#64 then x + 10#64 else x + 200#64), ()))
      (fun _ _ _ _ => False) := by
    exact ⟨hsig, by simp [postJnzEnv]⟩
  exact TargetInit.run_ret1_i64_of_fnSpec x64ScalarInit postJnzHost postJnz_host_spec [] (x, ())
    (if x = 0#64 then x + 10#64 else x + 200#64) hb (by decide) (by decide)
    (Q := fun r _ => r = ((if x = 0#64 then x + 10#64 else x + 200#64), ()))
    hspec (fun _ _ h => h)

#assert_std3 postJnz_multi_group_exec_ok

end Bootstrap0GroupSection

end LeanQbeTest.T.SoundnessP0FrontendLcnfBootTest
