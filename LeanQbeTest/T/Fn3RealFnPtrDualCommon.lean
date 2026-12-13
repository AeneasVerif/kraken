/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.Native.RealizeRoCommon
public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.Asm.EmitElf
public import LeanQbe.T.Frontend.C0.RodataModule
import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Asm.EmitElf
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Native.RoPortable
meta import LeanQbe.T.Frontend.C0.RodataModule
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Shared Arch-Free Phase `FN-3` C++0 Real 8-Byte FnPtr + `.data.rel.ro` Proofs
(`Fn3RealFnPtrDualCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken ISA imports, `0` hub imports, `<= std3`):
1. Compile-time dual arch-isolation guard (`checkEnvNoArmOrVll` + `checkEnvNoX64OrVll`).
2. Real C++0 `.data.rel.ro` + `fnAddr` + `callInd` module (`fn3_module`: `add7`, `add3`,
   `k_tag_val`, `k_vtable`, `dispatch_ind`) and constant-time indirect-call module
   (`fn3ct_module`: `ct_callee`, `ct_caller`), plus closed `NativeProc` witness `ctCalleeProc`.
3. Target-generic `DirectCertGen` builder (`mkFn3Cert`), `RoCodeImage` / ELF64 `.data.rel.ro`
   property checks & theorems (`fn3BuildOk`, `fn3ElfPropsOk`, `fn3_elf64_dataRelRo_props`), and
   `readelf` / dynamic `CC` verification helpers.
4. Stratified `wpRoInd` specification (`StratifiedFnsOk`, `StratifiedBodyOk`, `QbeCallSpecRoAt`)
   using reflective `fperm` and generic `RealizationRoAt` corollaries shared by
   `Fn3RealFnPtrX64Test` and `Fn3RealFnPtrArm64Test`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Fn3RealFnPtrDualCommon

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm LeanQbe.T.AsmV2.Elf64Sound
open LeanQbe.T.Frontend.C0

/-! ## 1. Compile-Time Dual Arch-Isolation Guard (`0` Arm64 / `0` X64 / `0` Vll Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArmOrVll "Fn3RealFnPtrDualCommon"
  checkEnvNoX64OrVll "Fn3RealFnPtrDualCommon"
end

/-! ## 2. Shared C++0 `.data.rel.ro` + `fnAddr` + `callInd` & CT Modules (`cpp0_rodata!`) -/

@[expose] public section

meta def fn3CppSrc : String := "
#include <stdint.h>

using UnaryFn = uint64_t (*)(uint64_t);
using TernaryFn = uint64_t (*)(uint64_t, uint64_t, uint64_t);

struct fn3_vtable_st {
  UnaryFn f_unary;
  TernaryFn f_ternary;
  const uint64_t *tag_ptr;
};

static const uint64_t k_tag_val[1] = { 5ULL };

extern \"C\" uint64_t add7(uint64_t x) {
  return x + 7ULL;
}

extern \"C\" uint64_t add3(uint64_t a, uint64_t b, uint64_t c) {
  return a + b + c;
}

static const fn3_vtable_st k_vtable = {
  &add7,
  &add3,
  &k_tag_val[0]
};

extern \"C\" uint64_t dispatch_ind(const uint8_t *buf, uint64_t len) {
  uint64_t x = static_cast<uint64_t>(buf[0]);
  UnaryFn fp1 = &add7;
  uint64_t y = fp1(x);
  TernaryFn fp2 = k_vtable.f_ternary;
  uint64_t tag = *(k_vtable.tag_ptr);
  return fp2(y, y, tag);
}
"

meta def fn3CtCppSrc : String := "
#include <stdint.h>
using UnaryFn = uint64_t (*)(uint64_t);
extern \"C\" uint64_t ct_callee(uint64_t secret_x) {
  return secret_x + 7ULL;
}
extern \"C\" uint64_t ct_caller(uint64_t secret_x, UnaryFn pub_cb) {
  return pub_cb(secret_x);
}
"

run_cmd do
  LeanQbe.T.Frontend.C0.Cpp.elabCpp0RodataModule (some `fn3) fn3CppSrc
    (forceExpose := true) (emitWf := true) (realFnPtr := true)

run_cmd do
  LeanQbe.T.Frontend.C0.Cpp.elabCpp0RodataModule (some `fn3ct) fn3CtCppSrc
    (forceExpose := true) (emitWf := true) (realFnPtr := true)

end

@[expose] public section

def expectedInd (b : UInt8) : BitVec 64 :=
  let y := b.toBitVec.setWidth 64 + 7#64
  y + y + 5#64

def indBudgetVal : Nat := 256

def fn3Ctx : CompileCtx :=
  CompileCtx.roInd [] ["k_tag_val", "k_vtable__ro_bytes"] ["add7", "add3"] indBudgetVal

def fn3Exports : List Sym := ["add7", "add3", "dispatch_ind"]

def ctCtx : CompileCtx :=
  CompileCtx.roInd [] [] ["ct_callee"] indBudgetVal

def ctExports : List Sym := ["ct_callee", "ct_caller"]

def indAbi : NativeAbi :=
  { args := #[.ptr 0, .len 0], scratch := #[], outs := #[] }

def indDom : NativeDom :=
  fun ins =>
    nativeArenaDom indAbi 64 ins &&
    decide (ins.size = 1) &&
    match ins[0]? with
    | some bs => decide (1 ≤ bs.length)
    | none => false

def indPost : NativePost :=
  fun ins obs =>
    match ins[0]? with
    | some (b :: _) => obs.rc = expectedInd b ∧ obs.outs = #[]
    | _ => False

/-- Target-generic single-chunk `DirectCertGen` builder (`maxBound = 2048`) for `fn3_module`. -/
def mkFn3Cert (T : Target) (hints : List T.toIsa.Hints)
    (code : List T.Directive) (bounds : List (Sym × Nat))
    (hdir : compileModuleGenDirectAux fn3Ctx T.toIsa T.frame.raBytes [] [] 0
      fn3_module.fns hints = .ok (code, bounds))
    (hble : bounds.all (fun q => Nat.ble q.2 2048) = true) :
    DirectCertGen T fn3Ctx fn3_module [] [] 0 2048 :=
  DirectCertGen.ofSingle hints code bounds hdir
    (fun p hp => Nat.le_of_ble_eq_true (List.all_eq_true.mp hble p hp))

/-- Shared `RoCodeImage` NX + relocation + `.data.rel.ro` layout check for `fn3_module`. -/
def fn3ImgOk (img : RoCodeImage) : Bool :=
  img.nxValid fn3Exports && img.relocsValid true &&
  checkRoImgConformsAt img fn3_module.rodata

/-- Shared ELF64 `.rodata` + `.data.rel.ro` structural & relocation property check. -/
def fn3ElfPropsOk (mach : ElfMach) (relocKind : RelocKind)
    (inp? : Except String Elf64Input) : Bool :=
  match inp? with
  | .ok inp =>
    inp.mach == mach &&
    inp.rodata.size == 8 &&
    inp.dataRelRo.size == 24 &&
    (inp.dataRelRoRelocs ==
      [ { offset := 0, sym := "add7", kind := relocKind, addend := 0 }
      , { offset := 8, sym := "add3", kind := relocKind, addend := 0 }
      , { offset := 16, sym := "k_tag_val", kind := relocKind, addend := 0 } ]) &&
    (serializeElf64 inp).isOk
  | .error _ => false

def ctCalleeMod : Module := { fns := [ct_callee] }

def ctCalleeEnv : Env :=
  fun f as bs xs m Q _ =>
    ∃ (h : f = "ct_callee" ∧ as = [i64] ∧ bs = [i64]),
      let (x, ()) := h.2.1 ▸ xs
      (h.2.2 ▸ Q) (x + 7#64, ()) m

def ctCalleeAbi : NativeAbi :=
  { args := #[.len 0], scratch := #[], outs := #[] }

def ctCalleeDom : NativeDom :=
  fun ins => nativeArenaDom ctCalleeAbi 64 ins && decide (ins.size = 1)

def ctCalleePost : NativePost :=
  fun ins obs =>
    match ins[0]? with
    | some bs => obs.rc = BitVec.ofNat 64 bs.length + 7#64 ∧ obs.outs = #[]
    | none => False

end

public theorem ctCalleeMod_ok : ModuleOk ctCalleeEnv ctCalleeMod := by
  refine Module.moduleOk_of_checkAcyclic (by decide) ?_ ?_
  · intro fn hfn
    simp only [ctCalleeMod, List.mem_singleton] at hfn
    subst hfn; exact ct_callee_wf
  · intro fn hfn xs m Q _ ⟨⟨_, _, _⟩, hs⟩
    simp only [ctCalleeMod, List.mem_singleton] at hfn
    subst hfn
    rcases xs with ⟨x, ⟨⟩⟩
    dsimp only [ct_callee, Func.wp, ct_callee_body, wp, Op.wp, OpCode.wp, op2, vals, Arg.val,
      i64, Ty.hasFloat, lift2]
    exact hs

@[expose] public def ctCalleeUnit : QbeUnit := ⟨ctCalleeMod, ctCalleeEnv, ctCalleeMod_ok⟩

public theorem ctCallee_callSpec :
    QbeCallSpec ctCalleeUnit "ct_callee" ctCalleeAbi ctCalleeDom ctCalleePost := by
  refine ⟨ct_callee_body, List.mem_singleton.mpr rfl, by decide, ?_, ?_⟩
  · intro ins hdom
    have h1 := ((Bool.and_eq_true _ _).mp hdom).1
    unfold nativeArenaDom NativeAbi.guardDom at h1 ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    exact ⟨h1.1, Nat.le_trans h1.2 (by unfold maxNativeArenaBytes; decide)⟩
  · intro ins hdom inBufs scrBufs hin hscr _ _ m _
    have hsize : ins.size = 1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hdom).2
    have h0lt : 0 < ins.size := by omega
    have hins0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem h0lt
    rcases hin with ⟨hinLen, hinElem⟩
    rcases hscr with ⟨hscrLen, _⟩
    cases inBufs with
    | nil => simp [hsize] at hinLen
    | cons ib0 ibRest =>
      cases ibRest with
      | cons _ _ => simp [hsize] at hinLen
      | nil =>
        cases scrBufs with
        | cons _ _ => simp [ctCalleeAbi] at hscrLen
        | nil =>
          have hbEq : ib0.2 = ins[0] := hinElem 0 h0lt
          dsimp only [Func.wp, ct_callee_body, wp, Op.wp, OpCode.wp, op2, vals, Arg.val,
            ctCalleeAbi, nativeArgs, evalNativeArg, i64, Ty.hasFloat, lift2]
          refine ⟨#[], ⟨rfl, fun _ hj => by simp at hj⟩, ?_⟩
          simp only [ctCalleePost, hins0, List.getD, List.getElem?_cons_zero, Option.getD_some,
            hbEq]
          exact ⟨rfl, trivial⟩

@[expose] public def ctCalleeProc : NativeProc :=
  ⟨ctCalleeUnit, "ct_callee", ctCalleeAbi, ctCalleeDom, ctCalleePost, ctCallee_callSpec⟩

/-! ## 3. Relocated `.data.rel.ro` + `wpRoInd` Specification & Stratified Proofs -/

private theorem div_mod_step (n k : Nat) :
    (n / 2 ^ (k + 8)) * 256 + (n / 2 ^ k) % 256 = n / 2 ^ k := by
  rw [Nat.pow_add, show (2 : Nat) ^ 8 = 256 from rfl, ← Nat.div_div_eq_div_mul, Nat.mul_comm,
    Nat.div_add_mod]

private theorem int_ofBytes_u64ToLeBytes (v : BitVec 64) :
    Int.ofBytes (u64ToLeBytes v) = (v.toNat : Int) := by
  have hlt : v.toNat < 2 ^ 64 := v.isLt
  have h255 : ∀ n : Nat, n &&& 0xFF = n % 256 := fun n => Nat.and_two_pow_sub_one_eq_mod n 8
  have hu8 : ∀ n : Nat, (UInt8.ofNat n).toNat = n % 256 := fun n => by simp
  have hnil : Int.ofBytes [] = 0 := rfl
  simp only [u64ToLeBytes, h255, Nat.shiftRight_eq_div_pow, Int.ofBytes_cons, hnil, hu8]
  generalize v.toNat = n at hlt ⊢
  have h8 : n / 2 ^ 56 % 256 = n / 2 ^ 56 := by
    apply Nat.mod_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 56)]
    have h64 : 256 * 2 ^ 56 = 2 ^ 64 := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]
    omega
  have h7 := div_mod_step n 48
  have h6 := div_mod_step n 40
  have h5 := div_mod_step n 32
  have h4 := div_mod_step n 24
  have h3 := div_mod_step n 16
  have h2 := div_mod_step n 8
  have h1 : n / 2 ^ 8 * 256 + n % 256 = n := by
    rw [show (2 : Nat) ^ 8 = 256 from rfl, Nat.mul_comm, Nat.div_add_mod]
  have hnat : ((((((((0 * 256 + n / 2 ^ 56 % 256 % 256) * 256 +
      n / 2 ^ 48 % 256 % 256) * 256 + n / 2 ^ 40 % 256 % 256) * 256 +
      n / 2 ^ 32 % 256 % 256) * 256 + n / 2 ^ 24 % 256 % 256) * 256 +
      n / 2 ^ 16 % 256 % 256) * 256 + n / 2 ^ 8 % 256 % 256) * 256 +
      n % 256 % 256) = n := by
    simp only [Nat.mod_mod, Nat.zero_mul, Nat.zero_add]
    rw [h8, h7, h6, h5, h4, h3, h2, h1]
  have hcast : ∀ a b : Nat, (a : Int) * 256 + (b : Int) = ((a * 256 + b : Nat) : Int) :=
    fun a b => by rw [Int.natCast_add, Int.natCast_mul]; rfl
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl]
  repeat rw [hcast]
  exact congrArg Int.ofNat hnat

private theorem loadVal_i64_u64ToLeBytes {p : BitVec 64} {v : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (Eq ((u64ToLeBytes v).At p) ⋆ R) m) :
    loadVal m i64 p = some v := by
  have hli : m.loadInt p 8 = some (Int.ofBytes (u64ToLeBytes v)) :=
    Mem.loadInt_sep (u64ToLeBytes v) p 8 R m h (u64ToLeBytes_length v) (by decide)
  unfold loadVal
  change (m.loadInt p 8).bind (fun i => some (BitVec.ofInt 64 i)) = some v
  rw [hli, Option.bind_some, int_ofBytes_u64ToLeBytes]
  congr 1
  exact BitVec.eq_of_toNat_eq (by simp)

private theorem loadVal_i8_at_cons {p : BitVec 64} {b : UInt8} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (Eq ((b :: bs).At p) ⋆ R) m)
    (hlen : (b :: bs).length ≤ 2 ^ 64) :
    loadVal m i8 p = some b.toBitVec := by
  have hsep : Eq ((b :: bs).At p) = Eq ([b].At p) ⋆ Eq (bs.At (p + 1#64)) := by
    simpa using Mem.At_append_sep [b] bs p
      (by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega)
  have h1 : (Eq ([b].At p) ⋆ (Eq (bs.At (p + 1#64)) ⋆ R)) m := by
    rw [hsep, sep_assoc] at h; exact h
  have hli : m.loadInt p 1 = some (Int.ofBytes [b]) :=
    Mem.loadInt_sep [b] p 1 (Eq (bs.At (p + 1#64)) ⋆ R) m h1 rfl (by decide)
  unfold loadVal
  change (m.loadInt p 1).bind (fun i => some (BitVec.ofInt 8 i)) = some b.toBitVec
  rw [hli, Option.bind_some]
  have hofb : Int.ofBytes [b] = (b.toNat : Int) := by simp [Int.ofBytes]
  rw [hofb]
  congr 1
  exact BitVec.eq_of_toNat_eq (by simp)

private def add7Spec : Spec [i64] [i64] :=
  fun (x, ()) m Q _ => Q (x + 7#64, ()) m

private def add3Spec : Spec [i64, i64, i64] [i64] :=
  fun (a, b, c, ()) m Q _ => Q (a + b + c, ()) m

private def fn3BaseEnv : Env :=
  fun f as bs xs m Q X =>
    (∃ (h : f = "add7" ∧ as = [i64] ∧ bs = [i64]),
      add7Spec (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X) ∨
    (∃ (h : f = "add3" ∧ as = [i64, i64, i64] ∧ bs = [i64]),
      add3Spec (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X)

private def preCalleeList (bounds : List (Sym × Nat)) : List (SigEntry × Nat) :=
  ([add7, add3].zipWith (fun g b => (g.sig, b))
    ((bounds.take 2).map Prod.snd)).reverse

private theorem preCalleeList_mem_add7 {bounds : List (Sym × Nat)}
    (hlen : bounds.length = 3)
    (hall : (bounds.take 2).all (fun p => Nat.ble p.2 indBudgetVal) = true) :
    ∃ b ≤ indBudgetVal, (add7.sig, b) ∈ preCalleeList bounds := by
  cases h0 : bounds with
  | nil => simp [h0] at hlen
  | cons p0 r0 =>
    cases r0 with
    | nil => simp [h0] at hlen
    | cons p1 r1 =>
      simp only [h0, List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true] at hall
      exact ⟨p0.2, Nat.le_of_ble_eq_true hall.1, by simp [preCalleeList]⟩

private theorem preCalleeList_mem_add3 {bounds : List (Sym × Nat)}
    (hlen : bounds.length = 3)
    (hall : (bounds.take 2).all (fun p => Nat.ble p.2 indBudgetVal) = true) :
    ∃ b ≤ indBudgetVal, (add3.sig, b) ∈ preCalleeList bounds := by
  cases h0 : bounds with
  | nil => simp [h0] at hlen
  | cons p0 r0 =>
    cases r0 with
    | nil => simp [h0] at hlen
    | cons p1 r1 =>
      simp only [h0, List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true] at hall
      exact ⟨p1.2, Nat.le_of_ble_eq_true hall.2, by simp [preCalleeList]⟩

public def fn3Env (bounds : List (Sym × Nat)) (ro : RoState) : Env :=
  fun f as bs xs m Q X =>
    fn3BaseEnv f as bs xs m Q X ∨
    (∃ (hd : f = "dispatch_ind" ∧ as = [i64, i64] ∧ bs = [i64]),
      Func.wpRoInd ro fn3BaseEnv
        (codeSpecOfBounds ro fn3BaseEnv indBudgetVal (preCalleeList bounds)
          (fun _ _ _ _ _ _ _ => False))
        dispatch_ind_body (hd.2.1 ▸ xs) m (hd.2.2 ▸ Q) X)

private theorem dispatchInd_wpRoInd_pre {bounds : List (Sym × Nat)}
    (hlenBounds : bounds.length = 3)
    (hallBounds : (bounds.take 2).all (fun p => Nat.ble p.2 indBudgetVal) = true)
    (ro : RoState) (hconf : RoConformsAt fn3_module ro)
    (buf len : BitVec 64) (b : UInt8) (bs : List UInt8) (m : Mem 64)
    (hm : (Eq ((b :: bs).At buf) ⋆ emp) m) (hlen : (b :: bs).length ≤ 2 ^ 64)
    (hdisjRoM : ro.mem.inter m = ∅) (Q : Post [i64])
    (hQ : Q (expectedInd b, ()) m) :
    Func.wpRoInd ro fn3BaseEnv
      (codeSpecOfBounds ro fn3BaseEnv indBudgetVal (preCalleeList bounds)
        (fun _ _ _ _ _ _ _ => False))
      dispatch_ind_body (buf, len, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨_, Rro, hroMem⟩ := hconf
  obtain ⟨mRo, mRro, hu0, hd0, hRo, _⟩ := sep_iff.mp hroMem
  simp only [fn3_module, fn3_rodata, rodataMemAt] at hRo
  obtain ⟨pTag, bsTag, hAddrTag, hEvTag, _, _, _, hSepTag⟩ := hRo
  obtain ⟨mTag, mVtEmp, hu1, hd1, hEqTag, ⟨pVt, bsVt, hAddrVt, hEvVt, _, _, _, hSepVt⟩⟩ :=
    sep_iff.mp hSepTag
  have hEqVt : bsVt.At pVt = mVtEmp := by simpa [sep_emp] using hSepVt
  have hTagBytes : bsTag = u64ToLeBytes 5#64 := by
    simp only [k_tag_val_rodata, RodataDef.evalBytesAt,
      RodataItem.listEvalBytesAt, RodataItem.evalBytesAt, bind, Option.bind, pure,
      Option.some.injEq] at hEvTag
    rw [← hEvTag]; decide
  simp only [k_vtable__ro_bytes_rodata, RodataDef.evalBytesAt, RodataItem.listEvalBytesAt,
    RodataItem.evalBytesAt, bind, Option.bind, pure] at hEvVt
  cases hAdd7 : ro.codeAddr "add7" with
  | none => simp [hAdd7] at hEvVt
  | some pAdd7 =>
    rw [hAdd7] at hEvVt; simp only [Option.map_some] at hEvVt
    cases hAdd3 : ro.codeAddr "add3" with
    | none => simp [hAdd3] at hEvVt
    | some pAdd3 =>
      rw [hAdd3] at hEvVt; simp only [Option.map_some] at hEvVt
      dsimp only [k_tag_val_rodata] at hAddrTag
      rw [hAddrTag] at hEvVt
      have hz0 : (Int64.ofInt 0).toBitVec = 0#64 := rfl
      simp only [Option.map_some, hz0, BitVec.add_zero, List.append_nil,
        Option.some.injEq] at hEvVt
      have hDisjM : m.inter ro.mem = ∅ := disjoint_symm hdisjRoM
      have hSepRo : (Eq (bsTag.At pTag) ⋆ (Eq (bsVt.At pVt) ⋆ Eq mRro)) ro.mem := by
        have h1 : ((Eq (bsTag.At pTag) ⋆ Eq (bsVt.At pVt)) ⋆ Eq mRro) ro.mem :=
          sep_iff.mpr ⟨mRo, mRro, hu0, hd0,
            sep_iff.mpr ⟨mTag, mVtEmp, hu1, hd1, hEqTag, hEqVt⟩, rfl⟩
        fperm h1
      have hSepTag' : (Eq ((u64ToLeBytes 5#64).At pTag) ⋆ (Eq (bsVt.At pVt) ⋆ Eq mRro)) ro.mem :=
        hTagBytes ▸ hSepRo
      have hSepVt' : (Eq (bsVt.At pVt) ⋆ (Eq (bsTag.At pTag) ⋆ Eq mRro)) ro.mem := by
        fperm hSepRo
      have hVtSplit1 : Eq (bsVt.At pVt) = Eq ((u64ToLeBytes pAdd7).At pVt) ⋆
          Eq ((u64ToLeBytes pAdd3 ++ u64ToLeBytes pTag).At (pVt + 8#64)) := by
        rw [← hEvVt]
        exact Mem.At_append_sep (u64ToLeBytes pAdd7)
          (u64ToLeBytes pAdd3 ++ u64ToLeBytes pTag) pVt (by simp [u64ToLeBytes_length])
      have hVtSplit2 : Eq ((u64ToLeBytes pAdd3 ++ u64ToLeBytes pTag).At (pVt + 8#64)) =
          Eq ((u64ToLeBytes pAdd3).At (pVt + 8#64)) ⋆
          Eq ((u64ToLeBytes pTag).At (pVt + 16#64)) := by
        have h16 : (pVt + 8#64) + BitVec.ofNat 64 (u64ToLeBytes pAdd3).length = pVt + 16#64 := by
          rw [u64ToLeBytes_length, BitVec.add_assoc]; rfl
        rw [← h16]
        exact Mem.At_append_sep (u64ToLeBytes pAdd3) (u64ToLeBytes pTag) (pVt + 8#64)
          (by simp [u64ToLeBytes_length])
      rw [hVtSplit1, hVtSplit2] at hSepVt'
      have hSepFp2 : (Eq ((u64ToLeBytes pAdd3).At (pVt + 8#64)) ⋆
          (Eq ((u64ToLeBytes pAdd7).At pVt) ⋆ Eq ((u64ToLeBytes pTag).At (pVt + 16#64)) ⋆
            (Eq (bsTag.At pTag) ⋆ Eq mRro))) ro.mem := by
        fperm hSepVt'
      have hSepTagPtr : (Eq ((u64ToLeBytes pTag).At (pVt + 16#64)) ⋆
          (Eq ((u64ToLeBytes pAdd7).At pVt) ⋆ Eq ((u64ToLeBytes pAdd3).At (pVt + 8#64)) ⋆
            (Eq (bsTag.At pTag) ⋆ Eq mRro))) ro.mem := by
        fperm hSepFp2
      have hLoadB0 : loadVal (roLoadMem ro.mem m) i8 (buf + BitVec.signExtend 64 0#32) =
          some b.toBitVec := by
        rw [show buf + BitVec.signExtend 64 0#32 = buf by simp]
        exact loadVal_roLoadMem_of_mem (loadVal_i8_at_cons hm hlen)
      have hLoadFp2 : loadVal (roLoadMem ro.mem m) i64 (pVt + 8#64) = some pAdd3 :=
        loadVal_roLoadMem_of_ro hDisjM (loadVal_i64_u64ToLeBytes hSepFp2)
      have hLoadTagPtr : loadVal (roLoadMem ro.mem m) i64 (pVt + 16#64) = some pTag :=
        loadVal_roLoadMem_of_ro hDisjM (loadVal_i64_u64ToLeBytes hSepTagPtr)
      have hLoadTagVal : loadVal (roLoadMem ro.mem m) i64 pTag = some 5#64 :=
        loadVal_roLoadMem_of_ro hDisjM (loadVal_i64_u64ToLeBytes hSepTag')
      obtain ⟨b7, hb7Le, hb7Mem⟩ := preCalleeList_mem_add7 hlenBounds hallBounds
      obtain ⟨b3, hb3Le, hb3Mem⟩ := preCalleeList_mem_add3 hlenBounds hallBounds
      dsimp only [Func.wpRoInd, dispatch_ind_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
        vals, Arg.val, i64, i8, lift1, lift2]
      refine ⟨b.toBitVec, hLoadB0, pAdd7, hAdd7,
        (fun (y, ()) m1 => y = b.toBitVec.setWidth 64 + 7#64 ∧ m1 = m),
        (fun _ _ _ _ => False),
        Or.inr ⟨(add7.sig, b7), hb7Mem, rfl, rfl, hb7Le, hAdd7,
          Or.inl ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩,
        ?_, fun _ _ _ _ h => h⟩
      rintro ⟨y, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
      refine ⟨pVt, hAddrVt, pAdd3, hLoadFp2, pVt, hAddrVt, pTag, hLoadTagPtr, 5#64, hLoadTagVal,
        (fun (z, ()) m2 => z = expectedInd b ∧ m2 = m1), (fun _ _ _ _ => False),
        Or.inr ⟨(add3.sig, b3), hb3Mem, rfl, rfl, hb3Le, hAdd3,
          Or.inr ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩,
        ?_, fun _ _ _ _ h => h⟩
      rintro ⟨z, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
      exact hQ

private theorem fn3BaseEnv_le_fn3Env (bounds : List (Sym × Nat)) (ro : RoState) :
    ∀ g as bs xs m Q X, fn3BaseEnv g as bs xs m Q X → fn3Env bounds ro g as bs xs m Q X :=
  fun _ _ _ _ _ _ _ => Or.inl

private theorem fn3Env_eq_base_of_ne (bounds : List (Sym × Nat)) (ro : RoState)
    {g : Sym} (hne : g ≠ "dispatch_ind") :
    ∀ as bs xs m Q X, fn3Env bounds ro g as bs xs m Q X → fn3BaseEnv g as bs xs m Q X := by
  rintro _ _ _ _ _ _ (hb | ⟨⟨h, _, _⟩, _⟩)
  · exact hb
  · exact absurd h hne

private theorem codeSpecAll_to_pre {bounds certBounds : List (Sym × Nat)}
    (hlen : bounds.length = 3) (hEqBounds : certBounds = bounds)
    (ro : RoState) {p : BitVec 64} {as bs : List Ty}
    (hne : as ≠ [i64, i64]) {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : stratifiedCodeSpec fn3_module (fn3Env bounds) indBudgetVal certBounds ro
      p as bs xs m Q X) :
    codeSpecOfBounds ro fn3BaseEnv indBudgetVal (preCalleeList bounds)
      (fun _ _ _ _ _ _ _ => False) p as bs xs m Q X := by
  rcases h with hf | ⟨e, heMem, has, hbs, hle, ha, hG⟩
  · exact False.elim hf
  · rw [hEqBounds] at heMem
    cases h0 : bounds with
    | nil => simp [h0] at hlen
    | cons p0 r0 =>
      cases r0 with
      | nil => simp [h0] at hlen
      | cons p1 r1 =>
        cases r1 with
        | nil => simp [h0] at hlen
        | cons p2 r2 =>
          simp only [h0, fn3_module, fn3_fns, List.map_cons, List.zipWith_cons_cons,
            List.zipWith_nil_left, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at heMem
          rcases heMem with rfl | rfl | rfl
          · exact absurd has.symm hne
          · refine Or.inr ⟨(add3.sig, p1.2), by simp [preCalleeList], has, hbs, hle, ha,
              fn3Env_eq_base_of_ne bounds ro
                (by show "add3" ≠ "dispatch_ind"; decide) _ _ _ _ _ _ hG⟩
          · refine Or.inr ⟨(add7.sig, p0.2), by simp [preCalleeList], has, hbs, hle, ha,
              fn3Env_eq_base_of_ne bounds ro
                (by show "add7" ≠ "dispatch_ind"; decide) _ _ _ _ _ _ hG⟩

/-! ## 4. Public Stratified Realization, ELF `.data.rel.ro`, & `readelf`/`CC` Helpers -/

public section

theorem fn3_realization_hfns {bounds certBounds : List (Sym × Nat)}
    (hEqBounds : certBounds = bounds) :
    StratifiedFnsOk fn3_module (fn3Env bounds) indBudgetVal certBounds := by
  intro ro _hconf pre f post hsp
  match pre with
  | [] =>
    simp only [fn3_module, fn3_fns, List.nil_append, List.cons.injEq] at hsp
    rcases hsp with ⟨rfl, _⟩
    refine ⟨add7_wf, fun (x, ()) m P E h => ?_⟩
    rcases h with (⟨⟨_, _, _⟩, hs⟩ | ⟨⟨h, _, _⟩, _⟩) | ⟨⟨h, _, _⟩, _⟩
    · exact hs
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  | [_] =>
    simp only [fn3_module, fn3_fns, List.cons_append, List.nil_append,
      List.cons.injEq] at hsp
    rcases hsp with ⟨rfl, rfl, _⟩
    refine ⟨add3_wf, fun (a, b, c, ()) m P E h => ?_⟩
    rcases h with (⟨⟨h, _, _⟩, _⟩ | ⟨⟨_, _, _⟩, hs⟩) | ⟨⟨h, _, _⟩, _⟩
    · exact absurd h (by decide)
    · exact hs
    · exact absurd h (by decide)
  | [_, _] =>
    simp only [fn3_module, fn3_fns, List.cons_append, List.nil_append,
      List.cons.injEq] at hsp
    rcases hsp with ⟨rfl, rfl, rfl, _⟩
    refine ⟨dispatch_ind_wf, fun xs m P E h => ?_⟩
    rcases h with (⟨⟨h, _, _⟩, _⟩ | ⟨⟨h, _, _⟩, _⟩) | ⟨⟨_, _, _⟩, hs⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · rw [hEqBounds]
      refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fn3BaseEnv_le_fn3Env bounds ro)
        (fun p as bs ys m' Q' X' hPsi => by
          rcases hPsi with hf | ⟨e, heMem, h1, h2, hle, ha, hG⟩
          · exact False.elim hf
          · exact Or.inr ⟨e, heMem, h1, h2, hle, ha,
              fn3BaseEnv_le_fn3Env bounds ro _ _ _ _ _ _ _ hG⟩)
        (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hs
  | _ :: _ :: _ :: _ =>
    have hlen := congrArg List.length hsp
    simp [fn3_module, fn3_fns] at hlen

theorem fn3_realization_hfnBody {bounds certBounds : List (Sym × Nat)}
    (hlen : bounds.length = 3) (hEqBounds : certBounds = bounds) :
    StratifiedBodyOk fn3_module (fn3Env bounds) indBudgetVal certBounds := by
  intro fn as body hmem ro _ xs m Q hwp
  simp only [fn3_module, fn3_fns, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h1 | h2 | h3
  · cases h1; exact Or.inl (Or.inl ⟨⟨rfl, rfl, rfl⟩, hwp⟩)
  · cases h2; exact Or.inl (Or.inr ⟨⟨rfl, rfl, rfl⟩, hwp⟩)
  · cases h3
    refine Or.inr ⟨⟨rfl, rfl, rfl⟩, ?_⟩
    dsimp only [Func.wpRoInd, dispatch_ind_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
      vals, Arg.val, i64, i8, lift1, lift2] at hwp ⊢
    rcases hwp with ⟨b0, hb0, fp1, hfp1, Q1, X1, hPsi1, hk1, hx1⟩
    refine ⟨b0, hb0, fp1, hfp1, Q1, X1,
      codeSpecAll_to_pre hlen hEqBounds ro (by decide) hPsi1, ?_, hx1⟩
    intro y m1 hy
    rcases hk1 y m1 hy with
      ⟨vt1, hvt1, fp2, hfp2, vt2, hvt2, tagPtr, htp, tagVal, htv, Q2, X2, hPsi2, hk2, hx2⟩
    exact ⟨vt1, hvt1, fp2, hfp2, vt2, hvt2, tagPtr, htp, tagVal, htv, Q2, X2,
      codeSpecAll_to_pre hlen hEqBounds ro (by decide) hPsi2, hk2, hx2⟩

theorem fn3_callSpec {bounds certBounds : List (Sym × Nat)}
    (hlenBounds : bounds.length = 3)
    (hallBounds : (bounds.take 2).all (fun p => Nat.ble p.2 indBudgetVal) = true)
    (hEqBounds : certBounds = bounds) :
    QbeCallSpecRoAt fn3_module (fn3Env bounds)
      (stratifiedCodeSpec fn3_module (fn3Env bounds) indBudgetVal certBounds)
      "dispatch_ind" indAbi indDom indPost := by
  refine ⟨dispatch_ind_body,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    by decide, ?_, ?_⟩
  · intro ins hdom
    have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hdom).1).1
    unfold nativeArenaDom NativeAbi.guardDom at h1 ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    exact ⟨h1.1, Nat.le_trans h1.2 (by unfold maxNativeArenaBytes; decide)⟩
  · intro ro hconf ins hdom inBufs scrBufs hin hscr hnwi _ m hm hdisj
    have hparts := (Bool.and_eq_true _ _).mp hdom
    have hsize : ins.size = 1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hparts.1).2
    have h0lt : 0 < ins.size := by omega
    have hins0 : ins[0]? = some ins[0] := Array.getElem?_eq_getElem h0lt
    have hlen1 : 1 ≤ ins[0].length := by
      have h2 := hparts.2; rw [hins0] at h2; exact of_decide_eq_true h2
    rcases hin with ⟨hinLen, hinElem⟩
    rcases hscr with ⟨hscrLen, _⟩
    cases inBufs with
    | nil => simp [hsize] at hinLen
    | cons ib0 ibRest =>
      cases ibRest with
      | cons _ _ => simp [hsize] at hinLen
      | nil =>
        cases scrBufs with
        | cons _ _ => simp [indAbi] at hscrLen
        | nil =>
          have hbEq : ib0.2 = ins[0] := hinElem 0 h0lt
          cases hbytes : ins[0] with
          | nil => rw [hbytes] at hlen1; simp at hlen1
          | cons b bs =>
            rw [hbytes] at hbEq
            have hnw0 : ib0.1.toNat + ib0.2.length < 2 ^ 64 := hnwi ib0 List.mem_cons_self
            have hlenLe : (b :: bs).length ≤ 2 ^ 64 := by rw [← hbEq]; omega
            have hm' : (Eq ((b :: bs).At ib0.1) ⋆ emp) m := by
              simpa [arenaMem, hbEq, sep_emp, emp_sep] using hm
            have hpre := dispatchInd_wpRoInd_pre hlenBounds hallBounds ro hconf ib0.1
              (BitVec.ofNat 64 ib0.2.length) b bs m hm' hlenLe hdisj
              (fun rets m' => ∃ outs : NativeOutputs,
                ArenaReadsOuts m' [] indAbi.outs outs ∧ indPost ins ⟨rets.1, outs⟩)
              ⟨#[], ⟨rfl, fun _ hj => by simp [indAbi] at hj⟩,
                by simp only [indPost, hins0, hbytes, true_and]⟩
            refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fn3BaseEnv_le_fn3Env bounds ro)
              (fun p as bs ys m' Q' X' hPsi => by
                rcases hPsi with hf | ⟨e, heMem, h1, h2, hle, ha, hG⟩
                · exact False.elim hf
                · refine Or.inr ⟨e, ?_, h1, h2, hle, ha,
                    fn3BaseEnv_le_fn3Env bounds ro _ _ _ _ _ _ _ hG⟩
                  rw [hEqBounds]
                  cases h0 : bounds with
                  | nil => simp [h0] at hlenBounds
                  | cons p0 r0 =>
                    cases r0 with
                    | nil => simp [h0] at hlenBounds
                    | cons p1 r1 =>
                      cases r1 with
                      | nil => simp [h0] at hlenBounds
                      | cons p2 r2 =>
                        simp only [preCalleeList, h0, fn3_module, fn3_fns,
                          List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
                          List.zipWith_cons_cons, List.zipWith_nil_left, List.reverse_cons,
                          List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons,
                          List.not_mem_nil, or_false] at heMem ⊢
                        rcases heMem with rfl | rfl
                        · exact Or.inr (Or.inl rfl)
                        · exact Or.inr (Or.inr rfl))
              (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hpre

theorem fn3_cpp0_byteSemRoRel_spec_of {sem : RoNativeSem} {bounds certBounds : List (Sym × Nat)}
    (R : RealizationRoAt sem fn3_module (fn3Env bounds)
      (stratifiedCodeSpec fn3_module (fn3Env bounds) indBudgetVal certBounds))
    (hExp : "dispatch_ind" ∈ R.exports)
    (hlenBounds : bounds.length = 3)
    (hallBounds : (bounds.take 2).all (fun p => Nat.ble p.2 indBudgetVal) = true)
    (hEqBounds : certBounds = bounds) :
    R.image.Spec sem indDom "dispatch_ind" indAbi indPost :=
  R.lift hExp (fn3_callSpec hlenBounds hallBounds hEqBounds)

theorem fn3_cpp0_returns_03_of {sem : RoNativeSem} {bounds certBounds : List (Sym × Nat)}
    (R : RealizationRoAt sem fn3_module (fn3Env bounds)
      (stratifiedCodeSpec fn3_module (fn3Env bounds) indBudgetVal certBounds))
    (hExp : "dispatch_ind" ∈ R.exports)
    (hlenBounds : bounds.length = 3)
    (hallBounds : (bounds.take 2).all (fun p => Nat.ble p.2 indBudgetVal) = true)
    (hEqBounds : certBounds = bounds) :
    ∃ obs, R.image.Returns sem "dispatch_ind" indAbi #[[0x03]] obs ∧
      obs.rc = 25#64 ∧ obs.outs = #[] :=
  R.exists_returns hExp (fn3_callSpec hlenBounds hallBounds hEqBounds)
    (ins := #[[0x03]]) (by decide)

theorem fn3_cpp0_returns_0a_of {sem : RoNativeSem} {bounds certBounds : List (Sym × Nat)}
    (R : RealizationRoAt sem fn3_module (fn3Env bounds)
      (stratifiedCodeSpec fn3_module (fn3Env bounds) indBudgetVal certBounds))
    (hExp : "dispatch_ind" ∈ R.exports)
    (hlenBounds : bounds.length = 3)
    (hallBounds : (bounds.take 2).all (fun p => Nat.ble p.2 indBudgetVal) = true)
    (hEqBounds : certBounds = bounds) :
    ∃ obs, R.image.Returns sem "dispatch_ind" indAbi #[[0x0a]] obs ∧
      obs.rc = 39#64 ∧ obs.outs = #[] :=
  R.exists_returns hExp (fn3_callSpec hlenBounds hallBounds hEqBounds)
    (ins := #[[0x0a]]) (by decide)

theorem fn3_elf64_dataRelRo_props :
    let pureDefs := fn3_module.rodata.filter (!·.hasRelocs)
    let relRoDefs := fn3_module.rodata.filter (·.hasRelocs)
    pureDefs.length = 1 ∧
    relRoDefs.length = 1 ∧
    (match packRodataImage pureDefs, packRodataImage relRoDefs with
     | .ok pRo, .ok pRel =>
       pRo.bytes.size == 8 &&
       pRel.bytes.size == 24 &&
       (pRel.relocs.map (fun r => (r.offset, r.target, r.addend)) ==
         [(0, "add7", 0), (8, "add3", 0), (16, "k_tag_val", 0)])
     | _, _ => false) = true := by
  decide

end

public meta section

def findTool (envVar : String) (cands : List String) : IO (Option String) := do
  if let some fromEnv ← IO.getEnv envVar then
    let t := fromEnv.trimAscii.toString
    if !t.isEmpty then return some t
  for c in cands do
    let out ← IO.Process.output { cmd := "which", args := #[c] }
    if out.exitCode == 0 then
      return some out.stdout.trimAscii.toString
  return none

def runCmdChecked (label : String) (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{label} failed (rc={out.exitCode}):\n{out.stderr}\n{out.stdout}"
  return out.stdout

def hasSub (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

def checkFn3ElfObjectReadelf (objP : System.FilePath) (relocTypeName : String) : IO Unit := do
  let secOut ← runCmdChecked "readelf -SW" "readelf" #["-SW", objP.toString]
  for pat in [".rodata", ".data.rel.ro", ".rela.data.rel.ro"] do
    if !hasSub secOut pat then
      throw <| IO.userError s!"readelf -SW missing '{pat}':\n{secOut}"
  let relOut ← runCmdChecked "readelf -rW" "readelf" #["-rW", objP.toString]
  for pat in [".rela.data.rel.ro", relocTypeName, "add7", "add3", "k_tag_val"] do
    if !hasSub relOut pat then
      throw <| IO.userError s!"readelf -rW missing '{pat}':\n{relOut}"

def verifyFn3ElfReadelfOnly (inp? : Except String Elf64Input) (objName relocTypeName : String) :
    IO Unit := do
  let inp ← match inp? with
    | .ok i => pure i
    | .error e => throw <| IO.userError s!"Elf64Input failed: {e}"
  let elf ← match serializeElf64 inp with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"serializeElf64 failed: {e}"
  IO.FS.withTempDir fun dir => do
    let objP := dir / objName
    IO.FS.writeBinFile objP elf
    checkFn3ElfObjectReadelf objP relocTypeName

def verifyFn3ElfReadelfAndHostExec (inp? : Except String Elf64Input)
    (objName relocTypeName : String) : IO Unit := do
  let inp ← match inp? with
    | .ok i => pure i
    | .error e => throw <| IO.userError s!"Elf64Input failed: {e}"
  let elf ← match serializeElf64 inp with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"serializeElf64 failed: {e}"
  let some cc ← findTool "CC" ["gcc", "clang", "cc"]
    | throw <| IO.userError "No C compiler found for ELF64 link test"
  IO.FS.withTempDir fun dir => do
    let objP := dir / objName
    IO.FS.writeBinFile objP elf
    checkFn3ElfObjectReadelf objP relocTypeName
    let cDrv := "#include <stdint.h>\n" ++
      "extern uint64_t dispatch_ind(const uint8_t *buf, uint64_t len);\n" ++
      "int main(void) {\n" ++
      "  uint8_t b1[1] = { 0x03 };\n" ++
      "  uint8_t b2[1] = { 0x0a };\n" ++
      "  if (dispatch_ind(b1, 1) != 25ULL) return 1;\n" ++
      "  if (dispatch_ind(b2, 1) != 39ULL) return 2;\n" ++
      "  return 0;\n" ++
      "}\n"
    let cP := dir / "drv.c"
    IO.FS.writeFile cP cDrv
    for (tag, pieFlags) in [("nopie", #["-no-pie"]), ("pie", #["-fPIE", "-pie"])] do
      let exeP := dir / s!"app_{tag}"
      let _ ← runCmdChecked s!"link ({tag})" cc
        (pieFlags ++ #["-O2", cP.toString, objP.toString, "-o", exeP.toString])
      let dynOut ← runCmdChecked s!"readelf -d ({tag})" "readelf" #["-d", exeP.toString]
      if hasSub dynOut "TEXTREL" then
        throw <| IO.userError s!"unexpected TEXTREL in {tag}:\n{dynOut}"
      let phOut ← runCmdChecked s!"readelf -lW ({tag})" "readelf" #["-lW", exeP.toString]
      if hasSub phOut "RWE" then
        throw <| IO.userError s!"unexpected RWE stack in {tag}:\n{phOut}"
      let _ ← runCmdChecked s!"exec ({tag})" exeP.toString #[]

end

#assert_std3 ctCallee_callSpec
#assert_std3 fn3_realization_hfns
#assert_std3 fn3_realization_hfnBody
#assert_std3 fn3_callSpec
#assert_std3 fn3_elf64_dataRelRo_props

end LeanQbeTest.T.Fn3RealFnPtrDualCommon
