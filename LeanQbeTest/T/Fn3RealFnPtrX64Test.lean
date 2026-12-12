/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainCertGen
import LeanQbe.T.Native.RoPortable
import LeanQbe.T.Amd64.Native.RealizeRo
import LeanQbe.T.Amd64.Native.CtCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.AsmV2.ElfLower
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
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.Native.ByteSemRo
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Asm.EmitElf
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Native.RoPortable
meta import LeanQbe.T.Frontend.C0.RodataModule
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Phase `FN-3` End-to-End x86-64 C++0 Real 8-Byte FnPtr + `.data.rel.ro` Realization Suite

Strictly arch-isolated leaf test (`0` Arm64 imports, private imports only, `<= std3`) verifying:
1. Compile-time arch-isolation guard (`checkEnvNoArmOrVll`).
2. Real C++0 source elaborated via `cpp0_rodata! (wf := true, real_fnptr := true)` containing:
   - leaf callees `add7(uint64_t)` and `add3(uint64_t, uint64_t, uint64_t)`,
   - plain `.rodata` constant `k_tag_val[1] = { 5ULL }`,
   - relocatable `.data.rel.ro` struct `k_vtable` (`fnPtr "add7"`, `fnPtr "add3"`,
     `roPtr "k_tag_val" 0`),
   - indirect caller `dispatch_ind(const uint8_t *buf, uint64_t len)` exercising both `&add7`
     (`Expr.fnAddr` + `Expr.callInd`) and `.data.rel.ro` vtable lookup (`k_vtable.f_ternary`,
     `*(k_vtable.tag_ptr)`).
3. Unified `FN-2` compilation (`compileModuleGenDirectAux` with `CompileCtx.roInd` +
   `DirectCertGen`), `assembleX64RoCodeImage`, `RoImgConformsAt.of_check`, and closed host-free
   realization via `Amd64.Native.realizeGenStratified` onto `Amd64.Native.byteSemRoRel` with
   concrete witnesses (`#[[0x03]]` → `25#64`, `#[[0x0a]]` → `39#64`, `#assert_std3`).
4. ELF64 `.data.rel.ro` (`R_X86_64_64`) object emission directly from the compiled C++0 assembly
   via `Amd64.AsmV2.lowerDirectives` + `rodataDefsToElf64Input` + `serializeElf64`, verified by
   `Elf64Sound`, `readelf -SW -sW -rW`, and live dynamic `CC` `-no-pie` & `-fPIE -pie` linking
   and execution (`0 TEXTREL`, NX stack).
5. Native x86-64 constant-time indirect-call verification (`Amd64.Native.ctCheckProgInd = true`,
   `#assert_std3`) on compiled C++0 `ct_apply_pub` + `add7` assembly.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Fn3RealFnPtrX64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Asm LeanQbe.T.AsmV2.Elf64Sound
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` Arm64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "Fn3RealFnPtrX64Test"
end

/-! ## 2. C++0 `.data.rel.ro` + `fnAddr` + `callInd` Module (`cpp0_rodata!`) -/

cpp0_rodata! (wf := true, real_fnptr := true) fn3x64 "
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

/-! ## 3. Unified `DirectCertGen` Compilation & x86-64 `RoCodeImage` Assembly -/

private def indBudgetVal : Nat := 256

private def fn3Ctx : CompileCtx :=
  CompileCtx.roInd [] ["k_tag_val", "k_vtable__ro_bytes"] ["add7", "add3"] indBudgetVal

private def x64Fn3Hints : List x64Isa.Hints :=
  by_elab
    let hs := fn3x64_module.fns.map fun f => Spill.hints x64Isa f []
    return Lean.toExpr hs

private def x64Fn3Raw : List _root_.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleGenDirectAux fn3Ctx x64Isa x64Isa.frame.raBytes [] [] 0
        fn3x64_module.fns x64Fn3Hints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "x64Fn3Raw compile failed: {e}"

private def x64Fn3Code : List _root_.Directive := x64Fn3Raw.1
private def x64Fn3Bounds : List (Sym × Nat) := x64Fn3Raw.2

private theorem x64Fn3_dir_isa :
    compileModuleGenDirectAux fn3Ctx x64Isa x64Isa.frame.raBytes [] [] 0
      fn3x64_module.fns x64Fn3Hints = .ok (x64Fn3Code, x64Fn3Bounds) := by
  t_kernel_rfl

private theorem x64Fn3_dir :
    compileModuleGenDirectAux fn3Ctx x64Target.toIsa x64Target.frame.raBytes [] [] 0
      fn3x64_module.fns x64Fn3Hints = .ok (x64Fn3Code, x64Fn3Bounds) :=
  x64Fn3_dir_isa

private theorem x64Fn3_bounds_le : ∀ p ∈ x64Fn3Bounds, p.2 ≤ 2048 := by
  intro p hp
  have hall : x64Fn3Bounds.all (fun q => Nat.ble q.2 2048) = true := by t_kernel_rfl
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hall p hp)

private def x64Fn3Cert :
    DirectCertGen x64Target fn3Ctx fn3x64_module [] [] 0 2048 :=
  DirectCertGen.ofSingle x64Fn3Hints x64Fn3Code x64Fn3Bounds x64Fn3_dir x64Fn3_bounds_le

private theorem x64Fn3Cert_code_eq : x64Fn3Cert.code = x64Fn3Code := by
  show x64Fn3Code ++ [] = x64Fn3Code
  exact List.append_nil _

private theorem x64Fn3Cert_bounds_eq : x64Fn3Cert.bounds = x64Fn3Bounds := by
  show x64Fn3Bounds ++ [] = x64Fn3Bounds
  exact List.append_nil _

private theorem x64Fn3_abiClean : abiClean x64Fn3Cert.code = true := by
  rw [x64Fn3Cert_code_eq]; t_kernel_rfl

private theorem x64Fn3_noBareRel : noBareRelLabelProg x64Fn3Cert.code = true := by
  rw [x64Fn3Cert_code_eq]; t_kernel_rfl

private def x64Exports : List Sym := ["add7", "add3", "dispatch_ind"]

private def x64Fn3Built (img : RoCodeImage) : Prop :=
  assembleX64RoCodeImage {} x64Exports x64Fn3Cert.code fn3x64_module.rodata = .ok img ∧
  checkRoImgConformsAt img fn3x64_module.rodata = true

private def x64Fn3BuildOk : Bool :=
  match assembleX64RoCodeImage {} x64Exports x64Fn3Code fn3x64_module.rodata with
  | .ok img =>
    img.nxValid x64Exports && img.relocsValid true &&
    checkRoImgConformsAt img fn3x64_module.rodata
  | .error _ => false

#guard x64Fn3BuildOk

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
    ((x64Fn3Bounds.take 2).map Prod.snd)).reverse

private theorem preCalleeBounds_le :
    (x64Fn3Bounds.take 2).all (fun p => Nat.ble p.2 indBudgetVal) = true := by
  t_kernel_rfl

private theorem x64Fn3Bounds_len : x64Fn3Bounds.length = 3 := by t_kernel_rfl

private theorem preCalleeList_mem_add7 :
    ∃ b ≤ indBudgetVal, (add7.sig, b) ∈ preCalleeList := by
  have hall := preCalleeBounds_le
  have hlen := x64Fn3Bounds_len
  cases h0 : x64Fn3Bounds with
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
  have hlen := x64Fn3Bounds_len
  cases h0 : x64Fn3Bounds with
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
    (hconf : RoConformsAt fn3x64_module ro)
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
  simp only [fn3x64_module, fn3x64_rodata, rodataMemAt] at hRo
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
      dsimp only [k_tag_val_rodata, RodataDef.ofBytes] at hAddrTag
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

private def x64AllCallees : List (SigEntry × Nat) :=
  (fn3x64_module.fns.zipWith (fun g b => (g.sig, b)) (x64Fn3Cert.bounds.map Prod.snd)).reverse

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

private theorem x64Fn3_realization_hfns' (ro : RoState) (_hconf : RoConformsAt fn3x64_module ro) :
    ∀ pre f post, fn3x64_module.fns = pre ++ f :: post →
      f.Wf ∧
      ∀ xs m P E, fn3Env ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (fn3Env ro)
          (codeSpecOfBounds ro (fn3Env ro) indBudgetVal
            (pre.zipWith (fun g b => (g.sig, b))
              (x64Fn3Cert.bounds.take pre.length |>.map Prod.snd)).reverse
            (fun _ _ _ _ _ _ _ => False))
          f.body xs m P E := by
  intro pre f post hsp
  match pre with
  | [] =>
    simp only [fn3x64_module, fn3x64_fns, List.nil_append, List.cons.injEq] at hsp
    rcases hsp with ⟨rfl, _⟩
    exact ⟨add7_wf, fun (x, ()) m P E h => h⟩
  | [_] =>
    simp only [fn3x64_module, fn3x64_fns, List.cons_append, List.nil_append,
      List.cons.injEq] at hsp
    rcases hsp with ⟨rfl, rfl, _⟩
    exact ⟨add3_wf, fun (a, b, c, ()) m P E h => h⟩
  | [_, _] =>
    simp only [fn3x64_module, fn3x64_fns, List.cons_append, List.nil_append,
      List.cons.injEq] at hsp
    rcases hsp with ⟨rfl, rfl, rfl, _⟩
    refine ⟨dispatch_ind_wf, fun xs m P E h => ?_⟩
    rw [x64Fn3Cert_bounds_eq]
    refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fn3BaseEnv_le_fn3Env ro)
      (fun p as bs ys m' Q' X' hPsi => by
        rcases hPsi with hf | ⟨e, heMem, h1, h2, hle, ha, hG⟩
        · exact False.elim hf
        · exact Or.inr ⟨e, heMem, h1, h2, hle, ha, fn3BaseEnv_le_fn3Env ro _ _ _ _ _ _ _ hG⟩)
      (fun _ _ h => h) (fun _ _ _ _ h => h) _ m h
  | _ :: _ :: _ :: _ =>
    have hlen := congrArg List.length hsp
    simp [fn3x64_module, fn3x64_fns] at hlen

private theorem codeSpecAll_to_pre (ro : RoState) {p : BitVec 64} {as bs : List Ty}
    (hne : as ≠ [i64, i64]) {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : codeSpecOfBounds ro (fn3Env ro) indBudgetVal x64AllCallees
      (fun _ _ _ _ _ _ _ => False) p as bs xs m Q X) :
    codeSpecOfBounds ro fn3BaseEnv indBudgetVal preCalleeList
      (fun _ _ _ _ _ _ _ => False) p as bs xs m Q X := by
  rcases h with hf | ⟨e, heMem, has, hbs, hle, ha, hG⟩
  · exact False.elim hf
  · have hEqAll : x64AllCallees =
        (fn3x64_module.fns.zipWith (fun g b => (g.sig, b))
          (x64Fn3Bounds.map Prod.snd)).reverse := by
      simp [x64AllCallees, x64Fn3Cert_bounds_eq]
    rw [hEqAll] at heMem
    have hlen := x64Fn3Bounds_len
    cases h0 : x64Fn3Bounds with
    | nil => simp [h0] at hlen
    | cons p0 r0 =>
      cases r0 with
      | nil => simp [h0] at hlen
      | cons p1 r1 =>
        cases r1 with
        | nil => simp [h0] at hlen
        | cons p2 r2 =>
          simp only [h0, fn3x64_module, fn3x64_fns, List.map_cons, List.zipWith_cons_cons,
            List.zipWith_nil_left, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at heMem
          rcases heMem with rfl | rfl | rfl
          · exact absurd has.symm hne
          · refine Or.inr ⟨(add3.sig, p1.2), by simp [preCalleeList, h0], has, hbs, hle, ha,
              fn3Env_eq_base_of_ne ro (by show "add3" ≠ "dispatch_ind"; decide) _ _ _ _ _ _ hG⟩
          · refine Or.inr ⟨(add7.sig, p0.2), by simp [preCalleeList, h0], has, hbs, hle, ha,
              fn3Env_eq_base_of_ne ro (by show "add7" ≠ "dispatch_ind"; decide) _ _ _ _ _ _ hG⟩

private theorem x64Fn3_realization_hfnBody :
    ∀ {fn : Sym} {as : List Ty} {body : Func as [i64]},
      (⟨fn, as, [i64], body⟩ : Fn) ∈ fn3x64_module.fns →
      ∀ (ro : RoState), RoConformsAt fn3x64_module ro →
        ∀ xs m Q,
          Func.wpRoInd ro (fn3Env ro)
            (codeSpecOfBounds ro (fn3Env ro) indBudgetVal x64AllCallees
              (fun _ _ _ _ _ _ _ => False))
            body xs m Q (fun _ _ _ _ => False) →
          fn3Env ro fn as [i64] xs m Q (fun _ _ _ _ => False) := by
  intro fn as body hmem ro _ xs m Q hwp
  simp only [fn3x64_module, fn3x64_fns, List.mem_cons, List.not_mem_nil, or_false] at hmem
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

private theorem x64Fn3_callSpec :
    QbeCallSpecRoAt fn3x64_module fn3Env
      (fun ro => codeSpecOfBounds ro (fn3Env ro) indBudgetVal x64AllCallees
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
                  have hEqAll : x64AllCallees =
                      (fn3x64_module.fns.zipWith (fun g b => (g.sig, b))
                        (x64Fn3Bounds.map Prod.snd)).reverse := by
                    simp [x64AllCallees, x64Fn3Cert_bounds_eq]
                  rw [hEqAll]
                  have hlen := x64Fn3Bounds_len
                  cases h0 : x64Fn3Bounds with
                  | nil => simp [h0] at hlen
                  | cons p0 r0 =>
                    cases r0 with
                    | nil => simp [h0] at hlen
                    | cons p1 r1 =>
                      cases r1 with
                      | nil => simp [h0] at hlen
                      | cons p2 r2 =>
                        simp only [preCalleeList, h0, fn3x64_module, fn3x64_fns,
                          List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
                          List.zipWith_cons_cons, List.zipWith_nil_left, List.reverse_cons,
                          List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons,
                          List.not_mem_nil, or_false] at heMem ⊢
                        rcases heMem with rfl | rfl
                        · exact Or.inr (Or.inl rfl)
                        · exact Or.inr (Or.inr rfl))
              (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hpre

/-! ## 5. Closed Host-Free x86-64 `byteSemRoRel` Realization & Concrete Witnesses (`<= std3`) -/

private def x64Fn3Realization {img : RoCodeImage} (hbuilt : x64Fn3Built img) :
    RealizationRoAt Amd64.Native.byteSemRoRel fn3x64_module fn3Env
      (fun ro => codeSpecOfBounds ro (fn3Env ro) indBudgetVal x64AllCallees
        (fun _ _ _ _ _ _ _ => False)) :=
  Amd64.Native.realizeGenStratified fn3x64_module fn3Env x64Fn3Cert
    (by unfold maxNativeStack; decide)
    (by decide)
    (by decide)
    x64Exports img hbuilt.1
    (RoImgConformsAt.of_check hbuilt.2)
    x64Fn3_abiClean x64Fn3_noBareRel
    (fun _ h => nomatch h)
    x64Fn3_realization_hfns'
    x64Fn3_realization_hfnBody

theorem x64_fn3_cpp0_byteSemRoRel_spec {img : RoCodeImage} (hbuilt : x64Fn3Built img) :
    img.Spec Amd64.Native.byteSemRoRel indDom "dispatch_ind" indAbi indPost :=
  (x64Fn3Realization hbuilt).lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    x64Fn3_callSpec

/-- Concrete input `#[[0x03]]`: `add7(3) = 10`, `add3(10, 10, 5) = 25` (`0x19#64`). -/
theorem x64_fn3_cpp0_returns_03 {img : RoCodeImage} (hbuilt : x64Fn3Built img) :
    ∃ obs, img.Returns Amd64.Native.byteSemRoRel "dispatch_ind" indAbi #[[0x03]] obs ∧
      obs.rc = 25#64 ∧ obs.outs = #[] :=
  (x64Fn3Realization hbuilt).exists_returns
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    x64Fn3_callSpec (ins := #[[0x03]]) (by decide)

/-- Concrete input `#[[0x0a]]`: `add7(10) = 17`, `add3(17, 17, 5) = 39` (`0x27#64`). -/
theorem x64_fn3_cpp0_returns_0a {img : RoCodeImage} (hbuilt : x64Fn3Built img) :
    ∃ obs, img.Returns Amd64.Native.byteSemRoRel "dispatch_ind" indAbi #[[0x0a]] obs ∧
      obs.rc = 39#64 ∧ obs.outs = #[] :=
  (x64Fn3Realization hbuilt).exists_returns
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    x64Fn3_callSpec (ins := #[[0x0a]]) (by decide)

/-! ## 6. ELF64 `.data.rel.ro` (`R_X86_64_64`) Emission, `readelf`, & Native Link/Exec -/

private def x64Fn3ElfInput? : Except String Elf64Input := do
  let lm ← Amd64.AsmV2.lowerDirectives x64Exports x64Fn3Code false false
  rodataDefsToElf64Input fn3x64_module.rodata .x86_64 lm.bytes lm.labels lm.relocs [] 16 none

private def x64Fn3ElfInput : Elf64Input :=
  match x64Fn3ElfInput? with
  | .ok inp => inp
  | .error _ => { mach := .x86_64, text := ByteArray.empty, syms := [] }

private def x64Fn3ElfPropsOk : Bool :=
  x64Fn3ElfInput?.isOk &&
  x64Fn3ElfInput.mach == .x86_64 &&
  x64Fn3ElfInput.rodata.size == 8 &&
  x64Fn3ElfInput.dataRelRo.size == 24 &&
  (x64Fn3ElfInput.dataRelRoRelocs ==
    [ { offset := 0, sym := "add7", kind := .x86_64Abs64, addend := 0 }
    , { offset := 8, sym := "add3", kind := .x86_64Abs64, addend := 0 }
    , { offset := 16, sym := "k_tag_val", kind := .x86_64Abs64, addend := 0 } ]) &&
  (serializeElf64 x64Fn3ElfInput).isOk

#guard x64Fn3ElfPropsOk

theorem x64_fn3_elf64_dataRelRo_props :
    let pureDefs := fn3x64_module.rodata.filter (!·.hasRelocs)
    let relRoDefs := fn3x64_module.rodata.filter (·.hasRelocs)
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

private def findTool (envVar : String) (cands : List String) : IO (Option String) := do
  if let some fromEnv ← IO.getEnv envVar then
    let t := fromEnv.trimAscii.toString
    if !t.isEmpty then return some t
  for c in cands do
    let out ← IO.Process.output { cmd := "which", args := #[c] }
    if out.exitCode == 0 then
      return some out.stdout.trimAscii.toString
  return none

private def runCmdChecked (label : String) (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{label} failed (rc={out.exitCode}):\n{out.stderr}\n{out.stdout}"
  return out.stdout

private def hasSub (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

#eval show IO Unit from do
  let elf ← match serializeElf64 x64Fn3ElfInput with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"serializeElf64 failed: {e}"
  let some cc ← findTool "CC" ["gcc", "clang", "cc"]
    | throw <| IO.userError "No C compiler found for x86-64 ELF64 link test"
  IO.FS.withTempDir fun dir => do
    let objP := dir / "fn3_x64.o"
    IO.FS.writeBinFile objP elf
    let secOut ← runCmdChecked "readelf -SW" "readelf" #["-SW", objP.toString]
    for pat in [".rodata", ".data.rel.ro", ".rela.data.rel.ro"] do
      if !hasSub secOut pat then
        throw <| IO.userError s!"readelf -SW missing '{pat}':\n{secOut}"
    let relOut ← runCmdChecked "readelf -rW" "readelf" #["-rW", objP.toString]
    for pat in [".rela.data.rel.ro", "R_X86_64_64", "add7", "add3", "k_tag_val"] do
      if !hasSub relOut pat then
        throw <| IO.userError s!"readelf -rW missing '{pat}':\n{relOut}"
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

/-! ## 7. Native x86-64 Constant-Time `ctCheckProgInd` on Compiled C++0 Indirect Call -/

cpp0_rodata! (wf := true, real_fnptr := true) fn3x64ct "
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

private def x64CtHints : List x64Isa.Hints :=
  by_elab
    let hs := fn3x64ct_module.fns.map fun f => Spill.hints x64Isa f []
    return Lean.toExpr hs

private def x64CtCode : List _root_.Directive :=
  by_elab
    match compileModuleGenDirectAux ctCtx x64Isa x64Isa.frame.raBytes [] [] 0
        fn3x64ct_module.fns x64CtHints with
    | .ok p => return Lean.toExpr p.1
    | .error e => throwError "x64CtCode compile failed: {e}"

private noncomputable def entrySecRdiPubRsi : CtEnv :=
  { gpr := fun | .rdi => .sec | .rsi => .pub | .rsp => .spRel 0 | _ => .pub
    zmm := fun _ => .sec
    flags := .sec
    slots := [(0, .retAddr)] }

private noncomputable def entrySecAllCallee : CtEnv :=
  { gpr := fun | .rsp => .spRel 0 | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => .pub | _ => .sec
    zmm := fun _ => .sec
    flags := .sec
    slots := [(0, .retAddr)] }

private noncomputable def entrySecRdiSecRsi : CtEnv :=
  { gpr := fun | .rdi => .sec | .rsi => .sec | .rsp => .spRel 0 | _ => .pub
    zmm := fun _ => .sec
    flags := .sec
    slots := [(0, .retAddr)] }

private noncomputable def ctCalleeSpecX64 : CtFnSpec :=
  { name := "ct_callee", entryEnv := entrySecAllCallee, postEnv := CtEnv.sysvPostEnv,
    inv := [], frameBound := 16, indTargets := [] }

private noncomputable def ctCallerSpecX64 : CtFnSpec :=
  { name := "ct_caller", entryEnv := entrySecRdiPubRsi, postEnv := CtEnv.sysvPostEnv,
    inv := [], frameBound := 64, indTargets := ["ct_callee"] }

private noncomputable def ctCallerSecSpecX64 : CtFnSpec :=
  { ctCallerSpecX64 with entryEnv := entrySecRdiSecRsi }

private noncomputable def x64Fn3CtCheckRes : Bool :=
  ctCheckProgInd [] [ctCalleeSpecX64, ctCallerSpecX64] x64CtCode

private noncomputable def x64Fn3CtSecRejectRes : Bool :=
  ctCheckProgInd [] [ctCalleeSpecX64, ctCallerSecSpecX64] x64CtCode

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image x64CtImg := x64CtCode exports ["ct_callee", "ct_caller"]

private theorem x64CtCode_noBareRel : noBareRelLabelProg x64CtCode = true := by
  t_kernel_rfl

private theorem x64CtImg_caller_entry :
    ∃ off, x64CtImg.entry? "ct_caller" = some off ∧ off < x64CtImg.text.size :=
  (ImageOk.of_checkValidNat x64CtImg.valid).entry_ok "ct_caller" (by decide)

theorem x64_fn3_ct_callInd_accepted : x64Fn3CtCheckRes = true := by
  unfold x64Fn3CtCheckRes; t_kernel_rfl

theorem x64_fn3_ct_sec_callInd_rejected : x64Fn3CtSecRejectRes = false := by
  unfold x64Fn3CtSecRejectRes; t_kernel_rfl

/-- Concrete end-to-end x86-64 `byteSem` constant-time theorem directly on the kernel-verified
`x64CtImg` (`x64_native_image` of compiled C++0 `ct_callee` + `ct_caller`): discharges `hpref`,
`hload`, `noBareRelLabelProg`, and `img.entry?` constructively (`<= std3`), using trace-step
indirect-target discipline `StepsCTInd` (non-vacuous). -/
theorem x64_fn3_ct_caller_byteSem_ct
    {baseAddr ra : Int64} (hfit : baseAddr.toUInt64.toNat + x64CtImg.text.size < 2 ^ 64)
    (hraOut : RaOutsideImage baseAddr x64CtImg.text.size ra)
    {sp₀ : BitVec 64} {off : Nat} (hent : x64CtImg.entry? "ct_caller" = some off)
    {s₁ s₂ : MachineData} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (hlow : CtLowEq sp₀ [] ra ctCallerSpecX64.entryEnv s₁ s₂)
    (hsteps₁ : StepsCTInd x64CtCheckCfg x64CtCheckOps x64CtImg baseAddr
      (x64CtImg.hostOf baseAddr) x64CtCode []
      [ctCalleeSpecX64, ctCallerSpecX64] ra ⟨s₁, baseAddr + Int64.ofNat off⟩ tr₁ st₁')
    (hsteps₂ : ByteStepsCT x64CtImg baseAddr ra ⟨s₂, baseAddr + Int64.ofNat off⟩ tr₂ st₂') :
    tr₁ = tr₂ := by
  obtain ⟨hprog, _, hload⟩ :=
    LeanQbe.T.Amd64.AsmV2.ImageCheck.checkImage_loaded x64CtImg.check baseAddr hfit
  have hpref : x64CtCode <+: (x64CtImg.hostOf baseAddr).prog := by
    change x64CtCode <+: (LeanQbe.T.Amd64.AsmV2.ImageCheck.x64V2HostOfCheck x64CtImg.check
      baseAddr).prog
    rw [hprog]; exact List.prefix_refl _
  have hno : noBareRelLabelProg (x64CtImg.hostOf baseAddr).prog = true := by
    change noBareRelLabelProg (LeanQbe.T.Amd64.AsmV2.ImageCheck.x64V2HostOfCheck x64CtImg.check
      baseAddr).prog = true
    rw [hprog]; exact x64CtCode_noBareRel
  exact x64_byteSem_constantTime_of_ctCheckInd_prefix (scrBufs := [])
    hpref hload hno hraOut
    (fun _ hi => nomatch hi) x64_fn3_ct_callInd_accepted
    (List.mem_cons_of_mem _ List.mem_cons_self) hent hlow hsteps₁ hsteps₂

#assert_std3 x64_fn3_cpp0_byteSemRoRel_spec
#assert_std3 x64_fn3_cpp0_returns_03
#assert_std3 x64_fn3_cpp0_returns_0a
#assert_std3 x64_fn3_elf64_dataRelRo_props
#assert_std3 x64CtImg_caller_entry
#assert_std3 x64_fn3_ct_callInd_accepted
#assert_std3 x64_fn3_ct_sec_callInd_rejected
#assert_std3 x64_fn3_ct_caller_byteSem_ct

end LeanQbeTest.T.Fn3RealFnPtrX64Test
