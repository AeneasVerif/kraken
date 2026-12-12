/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainCertGen
import LeanQbe.T.Native.RoPortable
import LeanQbe.T.Arm64.Native.RealizeRo
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Spill
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.Native.ByteSemRo
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Native.RoPortable
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End AArch64 `FN-2` `fnAddr` + `callInd` + `.data.rel.ro` Vtable Realization Test

Strictly arch-isolated leaf test (`0` Amd64/X64 imports, private imports only, `<= std3`)
exercising:
1. Compile-time arch-isolation guard (`checkEnvNoX64OrVll`).
2. Concrete module `fnIndMod` with:
   - leaf callees `add7 : [i64] → [i64]` (`x + 7`) and `add3 : [i64, i64, i64] → [i64]`
     (`a + b + c`),
   - plain `.rodata` constant `k_tag` (`5#64`),
   - relocatable `.data.rel.ro` vtable `k_vtable` containing `RodataItem.fnPtr "add7"`,
     `RodataItem.fnPtr "add3"`, and `RodataItem.roPtr "k_tag" 0`,
   - indirect caller `dispatch_ind` combining `Expr.fnAddr "add7"` + `Expr.callInd` AND loading
     both `fnPtr "add3"` and `roPtr "k_tag" 0` from `k_vtable` (`Expr.roAddr` + `Expr.load`)
     before invoking `add3` via `Expr.callInd`.
3. Unified compilation via `compileModuleGenDirectAux` (`CompileCtx.roInd`) + `DirectCertGen`,
   assembly via `assembleArm64RoCodeImage`, decidable `.data.rel.ro` conformance via
   `checkRoImgConformsAt` -> `RoImgConformsAt.of_check`, and closed host-free lifting via
   `Arm64.Native.realizeGenStratified` onto `Arm64.Native.byteSemRoRel`.
4. Concrete totality + functional correctness on `byteSemRoRel` (`#[[0x03]]` → `25#64`,
   `#[[0x0a]]` → `39#64`) with `#assert_std3` on every headline theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FnAddrCallIndArm64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native LeanQbe.T.Arm64.AsmV2

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` X64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoX64OrVll "FnAddrCallIndArm64Test"
end

/-! ## 2. Module: `add7`, `add3`, `.data.rel.ro` `k_vtable`, and `dispatch_ind` -/

private def kTagDef : RodataDef :=
  RodataDef.ofBytes "k_tag" (ByteArray.mk #[0x05, 0, 0, 0, 0, 0, 0, 0]) (align := 8)

private def kVtableDef : RodataDef :=
  { name := "k_vtable"
    align := 8
    items := [.fnPtr "add7", .fnPtr "add3", .roPtr "k_tag" 0]
    isGlobal := true }

private def add7Body : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .let_ (op2 (.add i64) (.var x) (.imm 7#64)) fun (r, ()) =>
    .ret (.var r, ())

private def add3Body : Func [i64, i64, i64] [i64] :=
  fun _ _ (a, b, c, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var b)) fun (ab, ()) =>
    .let_ (op2 (.add i64) (.var ab) (.var c)) fun (r, ()) =>
    .ret (.var r, ())

private def dispatchIndBody : Func [i64, i64] [i64] :=
  fun _ _ (buf, _len, ()) =>
    .load i8 (.var buf) fun b0 =>
    .let_ (op1 (.zext 8 64) (.var b0)) fun (x, ()) =>
    .fnAddr "add7" fun fp1 =>
    .callInd (.var fp1) (as := [i64]) (bs := [i64]) (.var x, ()) fun (y, ()) =>
    .roAddr "k_vtable" fun vt =>
    .let_ (op2 (.add i64) (.var vt) (.imm 8#64)) fun (fp2Slot, ()) =>
    .load i64 (.var fp2Slot) fun fp2 =>
    .let_ (op2 (.add i64) (.var vt) (.imm 16#64)) fun (tagPtrSlot, ()) =>
    .load i64 (.var tagPtrSlot) fun tagPtr =>
    .load i64 (.var tagPtr) fun tagVal =>
    .callInd (.var fp2) (as := [i64, i64, i64]) (bs := [i64])
      (.var y, .var y, .var tagVal, ()) fun (z, ()) =>
    .ret (.var z, ())

private def fnAdd7 : Fn := ⟨"add7", [i64], [i64], add7Body⟩
private def fnAdd3 : Fn := ⟨"add3", [i64, i64, i64], [i64], add3Body⟩
private def fnDispatchInd : Fn := ⟨"dispatch_ind", [i64, i64], [i64], dispatchIndBody⟩

private def fnIndMod : Module :=
  { fns := [fnAdd7, fnAdd3, fnDispatchInd]
    rodata := [kTagDef, kVtableDef] }

private def expectedInd (b : UInt8) : BitVec 64 :=
  let y := b.toBitVec.setWidth 64 + 7#64
  y + y + 5#64

private theorem fnAdd7_wf : fnAdd7.Wf := by t_wf_reify
private theorem fnAdd3_wf : fnAdd3.Wf := by t_wf_reify
private theorem fnDispatchInd_wf : fnDispatchInd.Wf := by t_wf_reify

/-! ## 3. Unified `DirectCertGen` Compilation & AArch64 `RoCodeImage` Assembly -/

private def indBudgetVal : Nat := 256

private def fnIndCtx : CompileCtx :=
  CompileCtx.roInd [] ["k_tag", "k_vtable"] ["add7", "add3"] indBudgetVal

private def armFnIndHints : List armIsa.Hints :=
  by_elab
    let h1 := Spill.hints armIsa fnAdd7 []
    let h2 := Spill.hints armIsa fnAdd3 []
    let h3 := Spill.hints armIsa fnDispatchInd []
    return Lean.toExpr [h1, h2, h3]

private def armFnIndRaw : List _root_.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleGenDirectAux fnIndCtx armIsa armIsa.frame.raBytes [] [] 0
        fnIndMod.fns armFnIndHints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "armFnIndRaw compile failed: {e}"

private def armFnIndCode : List _root_.Directive := armFnIndRaw.1
private def armFnIndBounds : List (Sym × Nat) := armFnIndRaw.2

private theorem armFnInd_dir_isa :
    compileModuleGenDirectAux fnIndCtx armIsa armIsa.frame.raBytes [] [] 0
      fnIndMod.fns armFnIndHints = .ok (armFnIndCode, armFnIndBounds) := by
  t_kernel_rfl

private theorem armFnInd_dir :
    compileModuleGenDirectAux fnIndCtx armTarget.toIsa armTarget.frame.raBytes [] [] 0
      fnIndMod.fns armFnIndHints = .ok (armFnIndCode, armFnIndBounds) :=
  armFnInd_dir_isa

private theorem armFnInd_bounds_le : ∀ p ∈ armFnIndBounds, p.2 ≤ 2048 := by
  intro p hp
  have hall : armFnIndBounds.all (fun q => Nat.ble q.2 2048) = true := by t_kernel_rfl
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hall p hp)

private def armFnIndCert :
    DirectCertGen armTarget fnIndCtx fnIndMod [] [] 0 2048 :=
  DirectCertGen.ofSingle armFnIndHints armFnIndCode armFnIndBounds armFnInd_dir armFnInd_bounds_le

private theorem armFnIndCert_code_eq : armFnIndCert.code = armFnIndCode := by
  show armFnIndCode ++ [] = armFnIndCode
  exact List.append_nil _

private theorem armFnIndCert_bounds_eq : armFnIndCert.bounds = armFnIndBounds := by
  show armFnIndBounds ++ [] = armFnIndBounds
  exact List.append_nil _

private theorem armFnInd_abiClean : abiClean armFnIndCert.code = true := by
  rw [armFnIndCert_code_eq]; t_kernel_rfl

private theorem armFnInd_noLitAddr : noLitAddrProgRo armFnIndCert.code = true := by
  rw [armFnIndCert_code_eq]; t_kernel_rfl

private def armExports : List Sym := ["add7", "add3", "dispatch_ind"]

private def armFnIndBuilt (img : RoCodeImage) : Prop :=
  (∃ ablob, assembleArm64RoCodeImage armExports armFnIndCert.code fnIndMod.rodata =
    .ok (img, ablob)) ∧
  checkRoImgConformsAt img fnIndMod.rodata = true

private def armFnIndBuildOk : Bool :=
  match assembleArm64RoCodeImage armExports armFnIndCode fnIndMod.rodata with
  | .ok (img, _) => img.nxValid armExports && checkRoImgConformsAt img fnIndMod.rodata
  | .error _ => false

#guard armFnIndBuildOk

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

private def fnIndBaseEnv : Env :=
  fun f as bs =>
    match f, as, bs with
    | "add7", [.bits 64], [.bits 64] => add7Spec
    | "add3", [.bits 64, .bits 64, .bits 64], [.bits 64] => add3Spec
    | _, _, _ => fun _ _ _ _ => False

private def preCalleeList : List (SigEntry × Nat) :=
  ([fnAdd7, fnAdd3].zipWith (fun g b => (g.sig, b))
    ((armFnIndBounds.take 2).map Prod.snd)).reverse

private theorem preCalleeBounds_le :
    (armFnIndBounds.take 2).all (fun p => Nat.ble p.2 indBudgetVal) = true := by
  t_kernel_rfl

private theorem armFnIndBounds_len : armFnIndBounds.length = 3 := by t_kernel_rfl

private theorem preCalleeList_mem_add7 :
    ∃ b ≤ indBudgetVal, (fnAdd7.sig, b) ∈ preCalleeList := by
  have hall := preCalleeBounds_le
  have hlen := armFnIndBounds_len
  cases h0 : armFnIndBounds with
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
    ∃ b ≤ indBudgetVal, (fnAdd3.sig, b) ∈ preCalleeList := by
  have hall := preCalleeBounds_le
  have hlen := armFnIndBounds_len
  cases h0 : armFnIndBounds with
  | nil => simp [h0] at hlen
  | cons p0 r0 =>
    cases r0 with
    | nil => simp [h0] at hlen
    | cons p1 r1 =>
      simp only [h0, List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true] at hall
      refine ⟨p1.2, Nat.le_of_ble_eq_true hall.2, ?_⟩
      simp [preCalleeList, h0]

private def fnIndEnv (ro : RoState) : Env :=
  fun f as bs =>
    match f, as, bs with
    | "add7", [.bits 64], [.bits 64] => add7Spec
    | "add3", [.bits 64, .bits 64, .bits 64], [.bits 64] => add3Spec
    | "dispatch_ind", [.bits 64, .bits 64], [.bits 64] =>
      fun xs m Q X =>
        Func.wpRoInd ro fnIndBaseEnv
          (codeSpecOfBounds ro fnIndBaseEnv indBudgetVal preCalleeList
            (fun _ _ _ _ _ _ _ => False))
          dispatchIndBody xs m Q X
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
    (hconf : RoConformsAt fnIndMod ro)
    (buf len : BitVec 64) (b : UInt8) (bs : List UInt8) (m : Mem 64)
    (hm : (Eq ((b :: bs).At buf) ⋆ emp) m) (hlen : (b :: bs).length ≤ 2 ^ 64)
    (hdisjRoM : ro.mem.inter m = ∅) (Q : Post [i64])
    (hQ : Q (expectedInd b, ()) m) :
    Func.wpRoInd ro fnIndBaseEnv
      (codeSpecOfBounds ro fnIndBaseEnv indBudgetVal preCalleeList
        (fun _ _ _ _ _ _ _ => False))
      dispatchIndBody (buf, len, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨_, Rro, hroMem⟩ := hconf
  obtain ⟨mRo, mRro, hu0, hd0, hRo, _⟩ := sep_iff.mp hroMem
  simp only [fnIndMod, rodataMemAt] at hRo
  obtain ⟨pTag, bsTag, hAddrTag, hEvTag, _, _, _, hSepTag⟩ := hRo
  obtain ⟨mTag, mVtEmp, hu1, hd1, hEqTag, ⟨pVt, bsVt, hAddrVt, hEvVt, _, _, _, hSepVt⟩⟩ :=
    sep_iff.mp hSepTag
  have hEqVt : bsVt.At pVt = mVtEmp := by simpa [sep_emp] using hSepVt
  have hTagBytes : bsTag = u64ToLeBytes 5#64 := by
    simp only [kTagDef, RodataDef.ofBytes, RodataDef.evalBytesAt, RodataItem.listEvalBytesAt,
      RodataItem.evalBytesAt, bind, Option.bind, pure, Option.some.injEq] at hEvTag
    rw [← hEvTag]; decide
  simp only [kVtableDef, RodataDef.evalBytesAt, RodataItem.listEvalBytesAt,
    RodataItem.evalBytesAt, bind, Option.bind, pure] at hEvVt
  cases hAdd7 : ro.codeAddr "add7" with
  | none => simp [hAdd7] at hEvVt
  | some pAdd7 =>
    rw [hAdd7] at hEvVt; simp only [Option.map_some] at hEvVt
    cases hAdd3 : ro.codeAddr "add3" with
    | none => simp [hAdd3] at hEvVt
    | some pAdd3 =>
      rw [hAdd3] at hEvVt; simp only [Option.map_some] at hEvVt
      dsimp only [kTagDef, RodataDef.ofBytes] at hAddrTag
      rw [hAddrTag] at hEvVt
      simp only [Option.map_some, Int64.toBitVec_zero, BitVec.add_zero, List.append_nil,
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
        exact Mem.At_append_sep (u64ToLeBytes pAdd7) (u64ToLeBytes pAdd3 ++ u64ToLeBytes pTag) pVt
          (by simp [u64ToLeBytes_length])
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
      have hLoadB0 : loadVal (roLoadMem ro.mem m) i8 buf = some b.toBitVec :=
        loadVal_roLoadMem_of_mem (loadVal_i8_at_cons hm hlen)
      have hLoadFp2 : loadVal (roLoadMem ro.mem m) i64 (pVt + 8#64) = some pAdd3 :=
        loadVal_roLoadMem_of_ro hDisjM (loadVal_i64_u64ToLeBytes hSepFp2)
      have hLoadTagPtr : loadVal (roLoadMem ro.mem m) i64 (pVt + 16#64) = some pTag :=
        loadVal_roLoadMem_of_ro hDisjM (loadVal_i64_u64ToLeBytes hSepTagPtr)
      have hLoadTagVal : loadVal (roLoadMem ro.mem m) i64 pTag = some 5#64 :=
        loadVal_roLoadMem_of_ro hDisjM (loadVal_i64_u64ToLeBytes hSepTag')
      obtain ⟨b7, hb7Le, hb7Mem⟩ := preCalleeList_mem_add7
      obtain ⟨b3, hb3Le, hb3Mem⟩ := preCalleeList_mem_add3
      dsimp only [Func.wpRoInd, dispatchIndBody, wpRoInd, op1, op2, Op.wp, OpCode.wp,
        vals, Arg.val, i64, i8, lift1, lift2]
      refine ⟨b.toBitVec, hLoadB0, pAdd7, hAdd7,
        (fun (y, ()) m1 => y = b.toBitVec.setWidth 64 + 7#64 ∧ m1 = m),
        (fun _ _ _ _ => False),
        Or.inr ⟨(fnAdd7.sig, b7), hb7Mem, rfl, rfl, hb7Le, hAdd7, ⟨rfl, rfl⟩⟩,
        ?_, fun _ _ _ _ h => h⟩
      rintro ⟨y, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
      refine ⟨pVt, hAddrVt, pAdd3, hLoadFp2, pTag, hLoadTagPtr, 5#64, hLoadTagVal,
        (fun (z, ()) m2 => z = expectedInd b ∧ m2 = m1), (fun _ _ _ _ => False),
        Or.inr ⟨(fnAdd3.sig, b3), hb3Mem, rfl, rfl, hb3Le, hAdd3, ⟨rfl, rfl⟩⟩,
        ?_, fun _ _ _ _ h => h⟩
      rintro ⟨z, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
      exact hQ

private def armAllCallees : List (SigEntry × Nat) :=
  (fnIndMod.fns.zipWith (fun g b => (g.sig, b)) (armFnIndCert.bounds.map Prod.snd)).reverse

private theorem fnIndBaseEnv_le_fnIndEnv (ro : RoState) :
    ∀ g as bs xs m Q X, fnIndBaseEnv g as bs xs m Q X → fnIndEnv ro g as bs xs m Q X := by
  intro g as bs xs m Q X h
  unfold fnIndBaseEnv at h
  unfold fnIndEnv
  split at h
  · exact h
  · exact h
  · exact False.elim h

private theorem fnIndEnv_eq_base_of_ne (ro : RoState) {g : Sym} (hne : g ≠ "dispatch_ind") :
    ∀ as bs xs m Q X, fnIndEnv ro g as bs xs m Q X → fnIndBaseEnv g as bs xs m Q X := by
  intro as bs xs m Q X h
  unfold fnIndEnv at h
  unfold fnIndBaseEnv
  split at h
  · exact h
  · exact h
  · exact absurd rfl hne
  · exact False.elim h

private theorem armFnInd_realization_hfns (ro : RoState) (_hconf : RoConformsAt fnIndMod ro) :
    ∀ pre f post, fnIndMod.fns = pre ++ f :: post →
      f.Wf ∧
      ∀ xs m P E, fnIndEnv ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (fnIndEnv ro)
          (codeSpecOfBounds ro (fnIndEnv ro) indBudgetVal
            (pre.zipWith (fun g b => (g.sig, b))
              (armFnIndCert.bounds.take pre.length |>.map Prod.snd)).reverse
            (fun _ _ _ _ _ _ _ => False))
          f.body xs m P E := by
  intro pre f post hsp
  match pre with
  | [] =>
    simp only [fnIndMod, List.nil_append, List.cons.injEq] at hsp
    rcases hsp with ⟨rfl, _⟩
    exact ⟨fnAdd7_wf, fun (x, ()) m P E h => h⟩
  | [_] =>
    simp only [fnIndMod, List.cons_append, List.nil_append, List.cons.injEq] at hsp
    rcases hsp with ⟨rfl, rfl, _⟩
    exact ⟨fnAdd3_wf, fun (a, b, c, ()) m P E h => h⟩
  | [_, _] =>
    simp only [fnIndMod, List.cons_append, List.nil_append, List.cons.injEq] at hsp
    rcases hsp with ⟨rfl, rfl, rfl, _⟩
    refine ⟨fnDispatchInd_wf, fun xs m P E h => ?_⟩
    rw [armFnIndCert_bounds_eq]
    refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fnIndBaseEnv_le_fnIndEnv ro)
      (fun p as bs ys m' Q' X' hPsi => by
        rcases hPsi with hf | ⟨e, heMem, h1, h2, hle, ha, hG⟩
        · exact False.elim hf
        · exact Or.inr ⟨e, heMem, h1, h2, hle, ha, fnIndBaseEnv_le_fnIndEnv ro _ _ _ _ _ _ _ hG⟩)
      (fun _ _ h => h) (fun _ _ _ _ h => h) _ m h
  | _ :: _ :: _ :: _ =>
    have hlen := congrArg List.length hsp
    simp [fnIndMod] at hlen

private theorem codeSpecAll_to_pre (ro : RoState) {p : BitVec 64} {as bs : List Ty}
    (hne : as ≠ [i64, i64]) {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : codeSpecOfBounds ro (fnIndEnv ro) indBudgetVal armAllCallees
      (fun _ _ _ _ _ _ _ => False) p as bs xs m Q X) :
    codeSpecOfBounds ro fnIndBaseEnv indBudgetVal preCalleeList
      (fun _ _ _ _ _ _ _ => False) p as bs xs m Q X := by
  rcases h with hf | ⟨e, heMem, has, hbs, hle, ha, hG⟩
  · exact False.elim hf
  · have hEqAll : armAllCallees =
        (fnIndMod.fns.zipWith (fun g b => (g.sig, b)) (armFnIndBounds.map Prod.snd)).reverse := by
      simp [armAllCallees, armFnIndCert_bounds_eq]
    rw [hEqAll] at heMem
    have hlen := armFnIndBounds_len
    cases h0 : armFnIndBounds with
    | nil => simp [h0] at hlen
    | cons p0 r0 =>
      cases r0 with
      | nil => simp [h0] at hlen
      | cons p1 r1 =>
        cases r1 with
        | nil => simp [h0] at hlen
        | cons p2 r2 =>
          simp only [h0, fnIndMod, List.map_cons, List.zipWith_cons_cons, List.zipWith_nil_left,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            List.mem_cons, List.not_mem_nil, or_false] at heMem
          rcases heMem with rfl | rfl | rfl
          · exact absurd has.symm hne
          · refine Or.inr ⟨(fnAdd3.sig, p1.2), by simp [preCalleeList, h0], has, hbs, hle, ha,
              fnIndEnv_eq_base_of_ne ro (by show "add3" ≠ "dispatch_ind"; decide) _ _ _ _ _ _ hG⟩
          · refine Or.inr ⟨(fnAdd7.sig, p0.2), by simp [preCalleeList, h0], has, hbs, hle, ha,
              fnIndEnv_eq_base_of_ne ro (by show "add7" ≠ "dispatch_ind"; decide) _ _ _ _ _ _ hG⟩

private theorem armFnInd_realization_hfnBody :
    ∀ {fn : Sym} {as : List Ty} {body : Func as [i64]},
      (⟨fn, as, [i64], body⟩ : Fn) ∈ fnIndMod.fns →
      ∀ (ro : RoState), RoConformsAt fnIndMod ro →
        ∀ xs m Q,
          Func.wpRoInd ro (fnIndEnv ro)
            (codeSpecOfBounds ro (fnIndEnv ro) indBudgetVal armAllCallees
              (fun _ _ _ _ _ _ _ => False))
            body xs m Q (fun _ _ _ _ => False) →
          fnIndEnv ro fn as [i64] xs m Q (fun _ _ _ _ => False) := by
  intro fn as body hmem ro _ xs m Q hwp
  simp only [fnIndMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h1 | h2 | h3
  · cases h1; exact hwp
  · cases h2; exact hwp
  · cases h3
    dsimp only [fnIndEnv, Func.wpRoInd, dispatchIndBody, wpRoInd, op1, op2, Op.wp, OpCode.wp,
      vals, Arg.val, i64, i8, lift1, lift2] at hwp ⊢
    rcases hwp with ⟨b0, hb0, fp1, hfp1, Q1, X1, hPsi1, hk1, hx1⟩
    refine ⟨b0, hb0, fp1, hfp1, Q1, X1, codeSpecAll_to_pre ro (by decide) hPsi1, ?_, hx1⟩
    intro y m1 hy
    rcases hk1 y m1 hy with ⟨vt, hvt, fp2, hfp2, tagPtr, htp, tagVal, htv, Q2, X2, hPsi2, hk2, hx2⟩
    exact ⟨vt, hvt, fp2, hfp2, tagPtr, htp, tagVal, htv, Q2, X2,
      codeSpecAll_to_pre ro (by decide) hPsi2, hk2, hx2⟩

private theorem armFnInd_callSpec :
    QbeCallSpecRoAt fnIndMod fnIndEnv
      (fun ro => codeSpecOfBounds ro (fnIndEnv ro) indBudgetVal armAllCallees
        (fun _ _ _ _ _ _ _ => False))
      "dispatch_ind" indAbi indDom indPost := by
  refine ⟨dispatchIndBody, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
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
            refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fnIndBaseEnv_le_fnIndEnv ro)
              (fun p as bs ys m' Q' X' hPsi => by
                rcases hPsi with hf | ⟨e, heMem, h1, h2, hle, ha, hG⟩
                · exact False.elim hf
                · refine Or.inr ⟨e, ?_, h1, h2, hle, ha,
                    fnIndBaseEnv_le_fnIndEnv ro _ _ _ _ _ _ _ hG⟩
                  have hEqAll : armAllCallees =
                      (fnIndMod.fns.zipWith (fun g b => (g.sig, b))
                        (armFnIndBounds.map Prod.snd)).reverse := by
                    simp [armAllCallees, armFnIndCert_bounds_eq]
                  rw [hEqAll]
                  have hlen := armFnIndBounds_len
                  cases h0 : armFnIndBounds with
                  | nil => simp [h0] at hlen
                  | cons p0 r0 =>
                    cases r0 with
                    | nil => simp [h0] at hlen
                    | cons p1 r1 =>
                      cases r1 with
                      | nil => simp [h0] at hlen
                      | cons p2 r2 =>
                        simp only [preCalleeList, h0, fnIndMod, List.take_succ_cons,
                          List.take_zero, List.map_cons, List.map_nil, List.zipWith_cons_cons,
                          List.zipWith_nil_left, List.reverse_cons, List.reverse_nil,
                          List.nil_append, List.cons_append, List.mem_cons,
                          List.not_mem_nil, or_false] at heMem ⊢
                        rcases heMem with rfl | rfl
                        · exact Or.inr (Or.inl rfl)
                        · exact Or.inr (Or.inr rfl))
              (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hpre

/-! ## 5. Closed Host-Free AArch64 `byteSemRoRel` Realization & Concrete Witnesses (`<= std3`) -/

private noncomputable def armFnIndRealization {img : RoCodeImage} (hbuilt : armFnIndBuilt img) :
    RealizationRoAt Arm64.Native.byteSemRoRel fnIndMod fnIndEnv
      (fun ro => codeSpecOfBounds ro (fnIndEnv ro) indBudgetVal armAllCallees
        (fun _ _ _ _ _ _ _ => False)) :=
  Arm64.Native.realizeGenStratified fnIndMod fnIndEnv armFnIndCert
    (by unfold maxNativeStack; decide)
    (by decide)
    (by decide)
    armExports img hbuilt.1.choose hbuilt.1.choose_spec
    (RoImgConformsAt.of_check hbuilt.2)
    armFnInd_abiClean armFnInd_noLitAddr
    armFnInd_realization_hfns
    armFnInd_realization_hfnBody

theorem arm64_fnAddr_callInd_byteSemRoRel_spec {img : RoCodeImage} (hbuilt : armFnIndBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel indDom "dispatch_ind" indAbi indPost :=
  (armFnIndRealization hbuilt).lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    armFnInd_callSpec

/-- Concrete input `#[[0x03]]`: `add7(3) = 10`, `add3(10, 10, 5) = 25` (`0x19#64`). -/
theorem arm64_fnAddr_callInd_returns_03 {img : RoCodeImage} (hbuilt : armFnIndBuilt img) :
    ∃ obs, img.Returns Arm64.Native.byteSemRoRel "dispatch_ind" indAbi #[[0x03]] obs ∧
      obs.rc = 25#64 ∧ obs.outs = #[] :=
  (armFnIndRealization hbuilt).exists_returns
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    armFnInd_callSpec (ins := #[[0x03]]) (by decide)

/-- Concrete input `#[[0x0a]]`: `add7(10) = 17`, `add3(17, 17, 5) = 39` (`0x27#64`). -/
theorem arm64_fnAddr_callInd_returns_0a {img : RoCodeImage} (hbuilt : armFnIndBuilt img) :
    ∃ obs, img.Returns Arm64.Native.byteSemRoRel "dispatch_ind" indAbi #[[0x0a]] obs ∧
      obs.rc = 39#64 ∧ obs.outs = #[] :=
  (armFnIndRealization hbuilt).exists_returns
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    armFnInd_callSpec (ins := #[[0x0a]]) (by decide)

#assert_std3 arm64_fnAddr_callInd_byteSemRoRel_spec
#assert_std3 arm64_fnAddr_callInd_returns_03
#assert_std3 arm64_fnAddr_callInd_returns_0a

end LeanQbeTest.T.FnAddrCallIndArm64Test
