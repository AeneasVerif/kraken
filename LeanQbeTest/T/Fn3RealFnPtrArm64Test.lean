/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainCertGen
import LeanQbe.T.Native.RoPortable
import LeanQbe.T.Arm64.Native.RealizeRo
import LeanQbe.T.Arm64.Native.CtCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Asm.EmitElf
import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Spill
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.RodataModule
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.Native.ByteSemRo
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Asm.EmitElf
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Native.RoPortable
meta import LeanQbe.T.Frontend.C0.RodataModule
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Phase `FN-3` End-to-End AArch64 C++0 Real 8-Byte FnPtr + `.data.rel.ro` Realization Suite

Strictly arch-isolated leaf test (`0` Amd64/X64 imports, private imports only, `<= std3`) verifying:
1. Compile-time arch-isolation guard (`checkEnvNoX64OrVll`).
2. Real C++0 source elaborated via `cpp0_rodata! (wf := true, real_fnptr := true)` containing:
   - leaf callees `add7(uint64_t)` and `add3(uint64_t, uint64_t, uint64_t)`,
   - plain `.rodata` constant `k_tag_val[1] = { 5ULL }`,
   - relocatable `.data.rel.ro` struct `k_vtable` (`fnPtr "add7"`, `fnPtr "add3"`,
     `roPtr "k_tag_val" 0`),
   - indirect caller `dispatch_ind(const uint8_t *buf, uint64_t len)` exercising both `&add7`
     (`Expr.fnAddr` + `Expr.callInd`) and `.data.rel.ro` vtable lookup (`k_vtable.f_ternary`,
     `*(k_vtable.tag_ptr)`).
3. Unified `FN-2` compilation (`compileModuleGenDirectAux` with `CompileCtx.roInd` +
   `DirectCertGen`), `assembleArm64RoCodeImage`, `RoImgConformsAt.of_check`, and closed host-free
   realization via `Arm64.Native.realizeGenStratified` onto `Arm64.Native.byteSemRoRel` with
   concrete witnesses (`#[[0x03]]` → `25#64`, `#[[0x0a]]` → `39#64`, `#assert_std3`).
4. ELF64 `.data.rel.ro` (`R_AARCH64_ABS64`) object emission directly from the compiled C++0
   AArch64 assembly via `Arm64.AsmV2.lowerDirectives` + `mkElf64InputPartitionedRodata` +
   `serializeElf64`, verified by kernel properties and `readelf -SW -sW -rW`.
5. Native AArch64 constant-time indirect-call verification (`Arm64.Native.ctCheckProgInd = true`
   for public target and `= false` for secret target, `#assert_std3`) on compiled C++0
   `ct_caller` + `ct_callee` AArch64 `BLR` assembly.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Fn3RealFnPtrArm64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm LeanQbe.T.AsmV2.Elf64Sound
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` X64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoX64OrVll "Fn3RealFnPtrArm64Test"
end

/-! ## 2. C++0 `.data.rel.ro` + `fnAddr` + `callInd` Module (`cpp0_rodata!`) -/

cpp0_rodata! (wf := true, real_fnptr := true) fn3arm "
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

private def expectedInd (b : UInt8) : BitVec 64 :=
  let y := b.toBitVec.setWidth 64 + 7#64
  y + y + 5#64

/-! ## 3. Unified `DirectCertGen` Compilation & AArch64 `RoCodeImage` Assembly -/

private def indBudgetVal : Nat := 256

private def fn3Ctx : CompileCtx :=
  CompileCtx.roInd [] ["k_tag_val", "k_vtable__ro_bytes"] ["add7", "add3"] indBudgetVal

private def armFn3Hints : List armIsa.Hints :=
  by_elab
    let hs := fn3arm_module.fns.map fun f => Spill.hints armIsa f []
    return Lean.toExpr hs

private def armFn3Raw : List _root_.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleGenDirectAux fn3Ctx armIsa armIsa.frame.raBytes [] [] 0
        fn3arm_module.fns armFn3Hints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "armFn3Raw compile failed: {e}"

private def armFn3Code : List _root_.Directive := armFn3Raw.1
private def armFn3Bounds : List (Sym × Nat) := armFn3Raw.2

private theorem armFn3_dir_isa :
    compileModuleGenDirectAux fn3Ctx armIsa armIsa.frame.raBytes [] [] 0
      fn3arm_module.fns armFn3Hints = .ok (armFn3Code, armFn3Bounds) := by
  t_kernel_rfl

private theorem armFn3_dir :
    compileModuleGenDirectAux fn3Ctx armTarget.toIsa armTarget.frame.raBytes [] [] 0
      fn3arm_module.fns armFn3Hints = .ok (armFn3Code, armFn3Bounds) :=
  armFn3_dir_isa

private theorem armFn3_bounds_le : ∀ p ∈ armFn3Bounds, p.2 ≤ 2048 := by
  intro p hp
  have hall : armFn3Bounds.all (fun q => Nat.ble q.2 2048) = true := by t_kernel_rfl
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hall p hp)

private def armFn3Cert :
    DirectCertGen armTarget fn3Ctx fn3arm_module [] [] 0 2048 :=
  DirectCertGen.ofSingle armFn3Hints armFn3Code armFn3Bounds armFn3_dir armFn3_bounds_le

private theorem armFn3Cert_code_eq : armFn3Cert.code = armFn3Code := by
  show armFn3Code ++ [] = armFn3Code
  exact List.append_nil _

private theorem armFn3Cert_bounds_eq : armFn3Cert.bounds = armFn3Bounds := by
  show armFn3Bounds ++ [] = armFn3Bounds
  exact List.append_nil _

private theorem armFn3_abiClean : abiClean armFn3Cert.code = true := by
  rw [armFn3Cert_code_eq]; t_kernel_rfl

private theorem armFn3_noLitAddr : noLitAddrProgRo armFn3Cert.code = true := by
  rw [armFn3Cert_code_eq]; t_kernel_rfl

private def armExports : List Sym := ["add7", "add3", "dispatch_ind"]

private def armFn3Built (img : RoCodeImage) : Prop :=
  (∃ ablob, assembleArm64RoCodeImage armExports armFn3Cert.code fn3arm_module.rodata =
    .ok (img, ablob)) ∧
  checkRoImgConformsAt img fn3arm_module.rodata = true

private def armFn3BuildOk : Bool :=
  match assembleArm64RoCodeImage armExports armFn3Code fn3arm_module.rodata with
  | .ok (img, _) =>
    img.nxValid armExports && img.relocsValid true &&
    checkRoImgConformsAt img fn3arm_module.rodata
  | .error _ => false

#guard armFn3BuildOk

/-! ## 4. Relocated `.data.rel.ro` + `wpRoInd` Specification & Stratified Proof -/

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
  fun f as bs =>
    match f, as, bs with
    | "add7", [.bits 64], [.bits 64] => add7Spec
    | "add3", [.bits 64, .bits 64, .bits 64], [.bits 64] => add3Spec
    | _, _, _ => fun _ _ _ _ => False

private def preCalleeList : List (SigEntry × Nat) :=
  ([add7, add3].zipWith (fun g b => (g.sig, b))
    ((armFn3Bounds.take 2).map Prod.snd)).reverse

private theorem preCalleeBounds_le :
    (armFn3Bounds.take 2).all (fun p => Nat.ble p.2 indBudgetVal) = true := by
  t_kernel_rfl

private theorem armFn3Bounds_len : armFn3Bounds.length = 3 := by t_kernel_rfl

private theorem preCalleeList_mem_add7 :
    ∃ b ≤ indBudgetVal, (add7.sig, b) ∈ preCalleeList := by
  have hall := preCalleeBounds_le
  have hlen := armFn3Bounds_len
  cases h0 : armFn3Bounds with
  | nil => simp [h0] at hlen
  | cons p0 r0 =>
    cases r0 with
    | nil => simp [h0] at hlen
    | cons p1 r1 =>
      simp only [h0, List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true] at hall
      refine ⟨p0.2, Nat.le_of_ble_eq_true hall.1, ?_⟩
      simp [preCalleeList, h0]

private theorem preCalleeList_mem_add3 :
    ∃ b ≤ indBudgetVal, (add3.sig, b) ∈ preCalleeList := by
  have hall := preCalleeBounds_le
  have hlen := armFn3Bounds_len
  cases h0 : armFn3Bounds with
  | nil => simp [h0] at hlen
  | cons p0 r0 =>
    cases r0 with
    | nil => simp [h0] at hlen
    | cons p1 r1 =>
      simp only [h0, List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true] at hall
      refine ⟨p1.2, Nat.le_of_ble_eq_true hall.2, ?_⟩
      simp [preCalleeList, h0]

private def fn3Env (ro : RoState) : Env :=
  fun f as bs =>
    match f, as, bs with
    | "add7", [.bits 64], [.bits 64] => add7Spec
    | "add3", [.bits 64, .bits 64, .bits 64], [.bits 64] => add3Spec
    | "dispatch_ind", [.bits 64, .bits 64], [.bits 64] =>
      fun xs m Q X =>
        Func.wpRoInd ro fn3BaseEnv
          (codeSpecOfBounds ro fn3BaseEnv indBudgetVal preCalleeList
            (fun _ _ _ _ _ _ _ => False))
          dispatch_ind_body xs m Q X
    | _, _, _ => fun _ _ _ _ => False

private def indAbi : NativeAbi :=
  { args := #[.ptr 0, .len 0], scratch := #[], outs := #[] }

private def indDom : NativeDom :=
  fun ins =>
    nativeArenaDom indAbi 64 ins &&
    decide (ins.size = 1) &&
    match ins[0]? with
    | some bs => decide (1 ≤ bs.length)
    | none => false

private def indPost : NativePost :=
  fun ins obs =>
    match ins[0]? with
    | some (b :: _) => obs.rc = expectedInd b ∧ obs.outs = #[]
    | _ => False

private theorem dispatchInd_wpRoInd_pre (ro : RoState)
    (hconf : RoConformsAt fn3arm_module ro)
    (buf len : BitVec 64) (b : UInt8) (bs : List UInt8) (m : Mem 64)
    (hm : (Eq ((b :: bs).At buf) ⋆ emp) m) (hlen : (b :: bs).length ≤ 2 ^ 64)
    (hdisjRoM : ro.mem.inter m = ∅) (Q : Post [i64])
    (hQ : Q (expectedInd b, ()) m) :
    Func.wpRoInd ro fn3BaseEnv
      (codeSpecOfBounds ro fn3BaseEnv indBudgetVal preCalleeList
        (fun _ _ _ _ _ _ _ => False))
      dispatch_ind_body (buf, len, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨_, Rro, hroMem⟩ := hconf
  obtain ⟨mRo, mRro, hu0, hd0, hRo, _⟩ := sep_iff.mp hroMem
  simp only [fn3arm_module, fn3arm_rodata, rodataMemAt] at hRo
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
        exact sep_cast h1 (by ac_rfl)
      have hSepTag' : (Eq ((u64ToLeBytes 5#64).At pTag) ⋆ (Eq (bsVt.At pVt) ⋆ Eq mRro)) ro.mem :=
        hTagBytes ▸ hSepRo
      have hSepVt' : (Eq (bsVt.At pVt) ⋆ (Eq (bsTag.At pTag) ⋆ Eq mRro)) ro.mem :=
        sep_cast hSepRo (by ac_rfl)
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
            (Eq (bsTag.At pTag) ⋆ Eq mRro))) ro.mem :=
        sep_cast hSepVt' (by ac_rfl)
      have hSepTagPtr : (Eq ((u64ToLeBytes pTag).At (pVt + 16#64)) ⋆
          (Eq ((u64ToLeBytes pAdd7).At pVt) ⋆ Eq ((u64ToLeBytes pAdd3).At (pVt + 8#64)) ⋆
            (Eq (bsTag.At pTag) ⋆ Eq mRro))) ro.mem :=
        sep_cast hSepFp2 (by ac_rfl)
      have hLoadB0 : loadVal (roLoadMem ro.mem m) i8 (buf + BitVec.signExtend 64 0#32) =
          some b.toBitVec := by
        have hz : buf + BitVec.signExtend 64 0#32 = buf := by simp
        rw [hz]
        exact loadVal_roLoadMem_of_mem (loadVal_i8_at_cons hm hlen)
      have hLoadFp2 : loadVal (roLoadMem ro.mem m) i64 (pVt + 8#64) = some pAdd3 :=
        loadVal_roLoadMem_of_ro hDisjM (loadVal_i64_u64ToLeBytes hSepFp2)
      have hLoadTagPtr : loadVal (roLoadMem ro.mem m) i64 (pVt + 16#64) = some pTag :=
        loadVal_roLoadMem_of_ro hDisjM (loadVal_i64_u64ToLeBytes hSepTagPtr)
      have hLoadTagVal : loadVal (roLoadMem ro.mem m) i64 pTag = some 5#64 :=
        loadVal_roLoadMem_of_ro hDisjM (loadVal_i64_u64ToLeBytes hSepTag')
      obtain ⟨b7, hb7Le, hb7Mem⟩ := preCalleeList_mem_add7
      obtain ⟨b3, hb3Le, hb3Mem⟩ := preCalleeList_mem_add3
      dsimp only [Func.wpRoInd, dispatch_ind_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
        vals, Arg.val, i64, i8, lift1, lift2]
      refine ⟨b.toBitVec, hLoadB0, pAdd7, hAdd7,
        (fun (y, ()) m1 => y = b.toBitVec.setWidth 64 + 7#64 ∧ m1 = m),
        (fun _ _ _ _ => False),
        Or.inr ⟨(add7.sig, b7), hb7Mem, rfl, rfl, hb7Le, hAdd7, ⟨rfl, rfl⟩⟩,
        ?_, fun _ _ _ _ h => h⟩
      rintro ⟨y, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
      refine ⟨pVt, hAddrVt, pAdd3, hLoadFp2, pVt, hAddrVt, pTag, hLoadTagPtr, 5#64, hLoadTagVal,
        (fun (z, ()) m2 => z = expectedInd b ∧ m2 = m1), (fun _ _ _ _ => False),
        Or.inr ⟨(add3.sig, b3), hb3Mem, rfl, rfl, hb3Le, hAdd3, ⟨rfl, rfl⟩⟩,
        ?_, fun _ _ _ _ h => h⟩
      rintro ⟨z, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
      exact hQ

private def armAllCallees : List (SigEntry × Nat) :=
  (fn3arm_module.fns.zipWith (fun g b => (g.sig, b)) (armFn3Cert.bounds.map Prod.snd)).reverse

private theorem fn3BaseEnv_le_fn3Env (ro : RoState) :
    ∀ g as bs xs m Q X, fn3BaseEnv g as bs xs m Q X → fn3Env ro g as bs xs m Q X := by
  intro g as bs xs m Q X h
  unfold fn3BaseEnv at h
  unfold fn3Env
  split at h
  · exact h
  · exact h
  · exact False.elim h

private theorem fn3Env_eq_base_of_ne (ro : RoState) {g : Sym} (hne : g ≠ "dispatch_ind") :
    ∀ as bs xs m Q X, fn3Env ro g as bs xs m Q X → fn3BaseEnv g as bs xs m Q X := by
  intro as bs xs m Q X h
  unfold fn3Env at h
  unfold fn3BaseEnv
  split at h
  · exact h
  · exact h
  · exact absurd rfl hne
  · exact False.elim h

private theorem armFn3_realization_hfns (ro : RoState) (_hconf : RoConformsAt fn3arm_module ro) :
    ∀ pre f post, fn3arm_module.fns = pre ++ f :: post →
      f.Wf ∧
      ∀ xs m P E, fn3Env ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (fn3Env ro)
          (codeSpecOfBounds ro (fn3Env ro) indBudgetVal
            (pre.zipWith (fun g b => (g.sig, b))
              (armFn3Cert.bounds.take pre.length |>.map Prod.snd)).reverse
            (fun _ _ _ _ _ _ _ => False))
          f.body xs m P E := by
  intro pre f post hsp
  match pre with
  | [] =>
    simp only [fn3arm_module, fn3arm_fns, List.nil_append, List.cons.injEq] at hsp
    rcases hsp with ⟨rfl, _⟩
    exact ⟨add7_wf, fun (x, ()) m P E h => h⟩
  | [_] =>
    simp only [fn3arm_module, fn3arm_fns, List.cons_append, List.nil_append,
      List.cons.injEq] at hsp
    rcases hsp with ⟨rfl, rfl, _⟩
    exact ⟨add3_wf, fun (a, b, c, ()) m P E h => h⟩
  | [_, _] =>
    simp only [fn3arm_module, fn3arm_fns, List.cons_append, List.nil_append,
      List.cons.injEq] at hsp
    rcases hsp with ⟨rfl, rfl, rfl, _⟩
    refine ⟨dispatch_ind_wf, fun xs m P E h => ?_⟩
    rw [armFn3Cert_bounds_eq]
    refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fn3BaseEnv_le_fn3Env ro)
      (fun p as bs ys m' Q' X' hPsi => by
        rcases hPsi with hf | ⟨e, heMem, h1, h2, hle, ha, hG⟩
        · exact False.elim hf
        · exact Or.inr ⟨e, heMem, h1, h2, hle, ha, fn3BaseEnv_le_fn3Env ro _ _ _ _ _ _ _ hG⟩)
      (fun _ _ h => h) (fun _ _ _ _ h => h) _ m h
  | _ :: _ :: _ :: _ =>
    have hlen := congrArg List.length hsp
    simp [fn3arm_module, fn3arm_fns] at hlen

private theorem codeSpecAll_to_pre (ro : RoState) {p : BitVec 64} {as bs : List Ty}
    (hne : as ≠ [i64, i64]) {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : codeSpecOfBounds ro (fn3Env ro) indBudgetVal armAllCallees
      (fun _ _ _ _ _ _ _ => False) p as bs xs m Q X) :
    codeSpecOfBounds ro fn3BaseEnv indBudgetVal preCalleeList
      (fun _ _ _ _ _ _ _ => False) p as bs xs m Q X := by
  rcases h with hf | ⟨e, heMem, has, hbs, hle, ha, hG⟩
  · exact False.elim hf
  · have hEqAll : armAllCallees =
        (fn3arm_module.fns.zipWith (fun g b => (g.sig, b))
          (armFn3Bounds.map Prod.snd)).reverse := by
      simp [armAllCallees, armFn3Cert_bounds_eq]
    rw [hEqAll] at heMem
    have hlen := armFn3Bounds_len
    cases h0 : armFn3Bounds with
    | nil => simp [h0] at hlen
    | cons p0 r0 =>
      cases r0 with
      | nil => simp [h0] at hlen
      | cons p1 r1 =>
        cases r1 with
        | nil => simp [h0] at hlen
        | cons p2 r2 =>
          simp only [h0, fn3arm_module, fn3arm_fns, List.map_cons, List.zipWith_cons_cons,
            List.zipWith_nil_left, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at heMem
          rcases heMem with rfl | rfl | rfl
          · exact absurd has.symm hne
          · refine Or.inr ⟨(add3.sig, p1.2), by simp [preCalleeList, h0], has, hbs, hle, ha,
              fn3Env_eq_base_of_ne ro (by show "add3" ≠ "dispatch_ind"; decide) _ _ _ _ _ _ hG⟩
          · refine Or.inr ⟨(add7.sig, p0.2), by simp [preCalleeList, h0], has, hbs, hle, ha,
              fn3Env_eq_base_of_ne ro (by show "add7" ≠ "dispatch_ind"; decide) _ _ _ _ _ _ hG⟩

private theorem armFn3_realization_hfnBody :
    ∀ {fn : Sym} {as : List Ty} {body : Func as [i64]},
      (⟨fn, as, [i64], body⟩ : Fn) ∈ fn3arm_module.fns →
      ∀ (ro : RoState), RoConformsAt fn3arm_module ro →
        ∀ xs m Q,
          Func.wpRoInd ro (fn3Env ro)
            (codeSpecOfBounds ro (fn3Env ro) indBudgetVal armAllCallees
              (fun _ _ _ _ _ _ _ => False))
            body xs m Q (fun _ _ _ _ => False) →
          fn3Env ro fn as [i64] xs m Q (fun _ _ _ _ => False) := by
  intro fn as body hmem ro _ xs m Q hwp
  simp only [fn3arm_module, fn3arm_fns, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h1 | h2 | h3
  · cases h1; exact hwp
  · cases h2; exact hwp
  · cases h3
    dsimp only [fn3Env, Func.wpRoInd, dispatch_ind_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
      vals, Arg.val, i64, i8, lift1, lift2] at hwp ⊢
    rcases hwp with ⟨b0, hb0, fp1, hfp1, Q1, X1, hPsi1, hk1, hx1⟩
    refine ⟨b0, hb0, fp1, hfp1, Q1, X1, codeSpecAll_to_pre ro (by decide) hPsi1, ?_, hx1⟩
    intro y m1 hy
    rcases hk1 y m1 hy with
      ⟨vt1, hvt1, fp2, hfp2, vt2, hvt2, tagPtr, htp, tagVal, htv, Q2, X2, hPsi2, hk2, hx2⟩
    exact ⟨vt1, hvt1, fp2, hfp2, vt2, hvt2, tagPtr, htp, tagVal, htv, Q2, X2,
      codeSpecAll_to_pre ro (by decide) hPsi2, hk2, hx2⟩

private theorem armFn3_callSpec :
    QbeCallSpecRoAt fn3arm_module fn3Env
      (fun ro => codeSpecOfBounds ro (fn3Env ro) indBudgetVal armAllCallees
        (fun _ _ _ _ _ _ _ => False))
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
            have hpre := dispatchInd_wpRoInd_pre ro hconf ib0.1
              (BitVec.ofNat 64 ib0.2.length) b bs m hm' hlenLe hdisj
              (fun rets m' => ∃ outs : NativeOutputs,
                ArenaReadsOuts m' [] indAbi.outs outs ∧ indPost ins ⟨rets.1, outs⟩)
              ⟨#[], ⟨rfl, fun _ hj => by simp [indAbi] at hj⟩,
                by simp only [indPost, hins0, hbytes, true_and]⟩
            refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fn3BaseEnv_le_fn3Env ro)
              (fun p as bs ys m' Q' X' hPsi => by
                rcases hPsi with hf | ⟨e, heMem, h1, h2, hle, ha, hG⟩
                · exact False.elim hf
                · refine Or.inr ⟨e, ?_, h1, h2, hle, ha,
                    fn3BaseEnv_le_fn3Env ro _ _ _ _ _ _ _ hG⟩
                  have hEqAll : armAllCallees =
                      (fn3arm_module.fns.zipWith (fun g b => (g.sig, b))
                        (armFn3Bounds.map Prod.snd)).reverse := by
                    simp [armAllCallees, armFn3Cert_bounds_eq]
                  rw [hEqAll]
                  have hlen := armFn3Bounds_len
                  cases h0 : armFn3Bounds with
                  | nil => simp [h0] at hlen
                  | cons p0 r0 =>
                    cases r0 with
                    | nil => simp [h0] at hlen
                    | cons p1 r1 =>
                      cases r1 with
                      | nil => simp [h0] at hlen
                      | cons p2 r2 =>
                        simp only [preCalleeList, h0, fn3arm_module, fn3arm_fns,
                          List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
                          List.zipWith_cons_cons, List.zipWith_nil_left, List.reverse_cons,
                          List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons,
                          List.not_mem_nil, or_false] at heMem ⊢
                        rcases heMem with rfl | rfl
                        · exact Or.inr (Or.inl rfl)
                        · exact Or.inr (Or.inr rfl))
              (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hpre

/-! ## 5. Closed Host-Free AArch64 `byteSemRoRel` Realization & Concrete Witnesses (`<= std3`) -/

private noncomputable def armFn3Realization {img : RoCodeImage} (hbuilt : armFn3Built img) :
    RealizationRoAt Arm64.Native.byteSemRoRel fn3arm_module fn3Env
      (fun ro => codeSpecOfBounds ro (fn3Env ro) indBudgetVal armAllCallees
        (fun _ _ _ _ _ _ _ => False)) :=
  Arm64.Native.realizeGenStratified fn3arm_module fn3Env armFn3Cert
    (by unfold maxNativeStack; decide)
    (by decide)
    (by decide)
    armExports img hbuilt.1.choose hbuilt.1.choose_spec
    (RoImgConformsAt.of_check hbuilt.2)
    armFn3_abiClean armFn3_noLitAddr
    armFn3_realization_hfns
    armFn3_realization_hfnBody

theorem arm64_fn3_cpp0_byteSemRoRel_spec {img : RoCodeImage} (hbuilt : armFn3Built img) :
    img.Spec Arm64.Native.byteSemRoRel indDom "dispatch_ind" indAbi indPost :=
  (armFn3Realization hbuilt).lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    armFn3_callSpec

/-- Concrete input `#[[0x03]]`: `add7(3) = 10`, `add3(10, 10, 5) = 25` (`0x19#64`). -/
theorem arm64_fn3_cpp0_returns_03 {img : RoCodeImage} (hbuilt : armFn3Built img) :
    ∃ obs, img.Returns Arm64.Native.byteSemRoRel "dispatch_ind" indAbi #[[0x03]] obs ∧
      obs.rc = 25#64 ∧ obs.outs = #[] :=
  (armFn3Realization hbuilt).exists_returns
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    armFn3_callSpec (ins := #[[0x03]]) (by decide)

/-- Concrete input `#[[0x0a]]`: `add7(10) = 17`, `add3(17, 17, 5) = 39` (`0x27#64`). -/
theorem arm64_fn3_cpp0_returns_0a {img : RoCodeImage} (hbuilt : armFn3Built img) :
    ∃ obs, img.Returns Arm64.Native.byteSemRoRel "dispatch_ind" indAbi #[[0x0a]] obs ∧
      obs.rc = 39#64 ∧ obs.outs = #[] :=
  (armFn3Realization hbuilt).exists_returns
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    armFn3_callSpec (ins := #[[0x0a]]) (by decide)

/-! ## 6. ELF64 `.data.rel.ro` (`R_AARCH64_ABS64`) Emission & `readelf` Verification -/

private def armFn3ElfInput? : Except String Elf64Input := do
  let lm ← Arm64.AsmV2.lowerDirectives armExports armFn3Code false false
  mkElf64InputPartitionedRodata .aarch64 lm.blob.bytes 16 lm.blob.codeEnd lm.labels lm.relocs
    fn3arm_module.rodata [{ name := "$x", textOff := 0 }] none

private def armFn3ElfInput : Elf64Input :=
  match armFn3ElfInput? with
  | .ok inp => inp
  | .error _ => { mach := .aarch64, text := ByteArray.empty, syms := [] }

private def armFn3ElfPropsOk : Bool :=
  armFn3ElfInput?.isOk &&
  armFn3ElfInput.mach == .aarch64 &&
  armFn3ElfInput.rodata.size == 8 &&
  armFn3ElfInput.dataRelRo.size == 24 &&
  (armFn3ElfInput.dataRelRoRelocs ==
    [ { offset := 0, sym := "add7", kind := .aarch64Abs64, addend := 0 }
    , { offset := 8, sym := "add3", kind := .aarch64Abs64, addend := 0 }
    , { offset := 16, sym := "k_tag_val", kind := .aarch64Abs64, addend := 0 } ]) &&
  (serializeElf64 armFn3ElfInput).isOk

#guard armFn3ElfPropsOk

theorem arm64_fn3_elf64_dataRelRo_props :
    let pureDefs := fn3arm_module.rodata.filter (!·.hasRelocs)
    let relRoDefs := fn3arm_module.rodata.filter (·.hasRelocs)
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

private def runCmdChecked (label : String) (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{label} failed (rc={out.exitCode}):\n{out.stderr}\n{out.stdout}"
  return out.stdout

private def hasSub (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

#eval show IO Unit from do
  let elf ← match serializeElf64 armFn3ElfInput with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"serializeElf64 (aarch64) failed: {e}"
  IO.FS.withTempDir fun dir => do
    let objP := dir / "fn3_arm64.o"
    IO.FS.writeBinFile objP elf
    let secOut ← runCmdChecked "readelf -SW" "readelf" #["-SW", objP.toString]
    for pat in [".rodata", ".data.rel.ro", ".rela.data.rel.ro"] do
      if !hasSub secOut pat then
        throw <| IO.userError s!"readelf -SW missing '{pat}':\n{secOut}"
    let relOut ← runCmdChecked "readelf -rW" "readelf" #["-rW", objP.toString]
    for pat in [".rela.data.rel.ro", "R_AARCH64_ABS64", "add7", "add3", "k_tag_val"] do
      if !hasSub relOut pat then
        throw <| IO.userError s!"readelf -rW missing '{pat}':\n{relOut}"

/-! ## 7. Native AArch64 Constant-Time `ctCheckProgInd` on Compiled C++0 Indirect Call (`BLR`) -/

cpp0_rodata! (wf := true, real_fnptr := true) fn3armct "
#include <stdint.h>
using UnaryFn = uint64_t (*)(uint64_t);
extern \"C\" uint64_t ct_callee(uint64_t secret_x) {
  return secret_x + 7ULL;
}
extern \"C\" uint64_t ct_caller(uint64_t secret_x, UnaryFn pub_cb) {
  return pub_cb(secret_x);
}
"

private def ctCtx : CompileCtx :=
  CompileCtx.roInd [] [] ["ct_callee"] 256

private def armCtHints : List armIsa.Hints :=
  by_elab
    let hs := fn3armct_module.fns.map fun f => Spill.hints armIsa f []
    return Lean.toExpr hs

private def armCtCode : List _root_.Directive :=
  by_elab
    match compileModuleGenDirectAux ctCtx armIsa armIsa.frame.raBytes [] [] 0
        fn3armct_module.fns armCtHints with
    | .ok p => return Lean.toExpr p.1
    | .error e => throwError "armCtCode compile failed: {e}"

private noncomputable def entrySecX0PubX1 : CtEnv :=
  { gpr := fun | .X0 => .sec | .X1 => .pub | .X30 => .retAddr | _ => .pub
    sp := .spRel 0
    flags := .sec
    slots := [] }

private noncomputable def entrySecAllCallee : CtEnv :=
  { gpr := fun
      | .X19 | .X20 | .X21 | .X22 | .X23 | .X24 | .X25 | .X26 | .X27 | .X28 | .X29 => .pub
      | .X30 => .retAddr
      | _ => .sec
    sp := .spRel 0
    flags := .sec
    slots := [] }

private noncomputable def entrySecX0SecX1 : CtEnv :=
  { gpr := fun | .X0 => .sec | .X1 => .sec | .X30 => .retAddr | _ => .pub
    sp := .spRel 0
    flags := .sec
    slots := [] }

private noncomputable def ctCalleeSpecArm64 : CtFnSpec :=
  { name := "ct_callee", entryEnv := entrySecAllCallee, postEnv := CtEnv.aapcsPostEnv,
    inv := [], frameBound := 16, indTargets := [] }

private noncomputable def ctCallerSpecArm64 : CtFnSpec :=
  { name := "ct_caller", entryEnv := entrySecX0PubX1, postEnv := CtEnv.aapcsPostEnv,
    inv := [], frameBound := 64, indTargets := ["ct_callee"] }

private noncomputable def ctCallerSecSpecArm64 : CtFnSpec :=
  { ctCallerSpecArm64 with entryEnv := entrySecX0SecX1 }

private noncomputable def armFn3CtCheckRes : Bool :=
  ctCheckProgInd [] [ctCalleeSpecArm64, ctCallerSpecArm64] armCtCode

private noncomputable def armFn3CtSecRejectRes : Bool :=
  ctCheckProgInd [] [ctCalleeSpecArm64, ctCallerSecSpecArm64] armCtCode

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check armCtImg := armCtCode exports ["ct_callee", "ct_caller"]

private theorem armCtCode_noLitAddr : noLitAddrProg armCtCode = true := by
  t_kernel_rfl

private theorem armCtImg_ok : ImageOk armCtImg.image ["ct_callee", "ct_caller"] :=
  ImageOk.of_checkValidNat (LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_validNat armCtImg.core)

private theorem armCtImg_caller_entry :
    ∃ off, armCtImg.image.entry? "ct_caller" = some off ∧ off < armCtImg.image.text.size :=
  armCtImg_ok.entry_ok "ct_caller" (by decide)

theorem arm64_fn3_ct_blr_accepted : armFn3CtCheckRes = true := by
  unfold armFn3CtCheckRes; t_kernel_rfl

theorem arm64_fn3_ct_sec_blr_rejected : armFn3CtSecRejectRes = false := by
  unfold armFn3CtSecRejectRes; t_kernel_rfl

/-- Concrete end-to-end AArch64 `byteSem` constant-time theorem directly on the kernel-verified
`armCtImg.image` (`arm64_image_check` of compiled C++0 `ct_callee` + `ct_caller`): discharges
`hpref`, `hload`, `hsz`, `noLitAddrProg`, and `img.entry?` constructively (`<= std3`), using
trace-step indirect-target discipline `StepsCTInd` (non-vacuous). -/
theorem arm64_fn3_ct_caller_byteSem_ct
    {baseAddr ra : Int64} (hfit : baseAddr.toUInt64.toNat + armCtImg.image.text.size < 2 ^ 64)
    (hraOut : RaOutsideImage baseAddr armCtImg.image.text.size ra)
    {sp₀ : BitVec 64} {off : Nat} (hent : armCtImg.image.entry? "ct_caller" = some off)
    {s₁ s₂ : MachineData} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hlow : CtLowEq sp₀ [] ra ctCallerSpecArm64.entryEnv s₁ s₂)
    (hsteps₁ : StepsCTInd arm64CtCheckCfg arm64CtCheckOps armCtImg.image baseAddr
      (LeanQbe.T.Arm64.AsmV2.ImageCheck.imageHostOf armCtImg.core baseAddr) armCtCode []
      [ctCalleeSpecArm64, ctCallerSpecArm64] ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁')
    (hsteps₂ : ByteStepsCT armCtImg.image baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂') :
    tr₁ = tr₂ := by
  have hprog := LeanQbe.T.Arm64.AsmV2.ImageCheck.imageHostOf_prog armCtImg.core baseAddr
  have hload := armCtImg.loaded baseAddr hfit
  have hpref : armCtCode <+:
      (LeanQbe.T.Arm64.AsmV2.ImageCheck.imageHostOf armCtImg.core baseAddr).prog :=
    ⟨armCtImg.poolTail, hprog.symm⟩
  have hno : noLitAddrProg
      (LeanQbe.T.Arm64.AsmV2.ImageCheck.imageHostOf armCtImg.core baseAddr).prog = true :=
    noLitAddrProg_imageHostOf armCtImg.core armCtCode_noLitAddr baseAddr
  exact arm64_byteSem_constantTime_of_ctCheckInd_prefix (scrBufs := [])
    hpref hload armCtImg_ok.size_lt hno hraOut (fun _ hi => nomatch hi)
    arm64_fn3_ct_blr_accepted
    (List.mem_cons_of_mem _ List.mem_cons_self) hent hlow hsteps₁ hsteps₂

#assert_std3 arm64_fn3_cpp0_byteSemRoRel_spec
#assert_std3 arm64_fn3_cpp0_returns_03
#assert_std3 arm64_fn3_cpp0_returns_0a
#assert_std3 arm64_fn3_elf64_dataRelRo_props
#assert_std3 armCtImg_caller_entry
#assert_std3 arm64_fn3_ct_blr_accepted
#assert_std3 arm64_fn3_ct_sec_blr_rejected
#assert_std3 arm64_fn3_ct_caller_byteSem_ct

end LeanQbeTest.T.Fn3RealFnPtrArm64Test
