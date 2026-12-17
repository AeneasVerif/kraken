/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Mix.RoLink
public import LeanQbe.T.Mix.CodeMap
public import LeanQbe.T.Xcap.BridgeRo
public import LeanQbe.T.Native.RoPortable
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Shared Arch-Free `MIX-1-2` SLRO `.rodata` + `CallTable` + `stackalloc` + `CodeMap` Proofs
(`RoLinkDualCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken ISA imports, `0` hub imports, `<= std3`):
1. Dual arch-isolation guard (`checkEnvNoArmOrVll` + `checkEnvNoX64OrVll`).
2. `Func.wp_frame_sep` unit verification (`bumpCellFn_wp_framed`).
3. C0 `static const` `.rodata` fixture (`c0_ro_lut`) and `fnStackRoUdivBody` proved via
   `FrameCalc` `wpRo` stepping (`sym => fsteps`, `WpRoHeadRules`).
4. Combined `.rodata` + `.callTable` + `.stackalloc` SLRO module (`roLinkMod`, `roLinkUnit`,
   `mixRo_callSpec`, `mixRoProc`) and open external-callee (`ext₀ ≠ []`) SLRO modules
   (`openAddUnit`, `openCallerUnit`, `openCaller_callSpec`).
5. Target-generic `LinkedCertTablesRo` builder, `ExecCertRo`, `Xcap.BridgeRo`, and Harvard
   multi-segment `RoCodeMap` / `WxStep.sealRX` / NX-fault theorems shared by `RoLinkX64Test`
   and `RoLinkArm64Test`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.RoLinkDualCommon

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Mix LeanQbe.T.Xcap LeanQbe.T.Native
open LeanQbe.T.Frontend.C0 LeanQbe.T.C0Grind
open FC.Head

/-! ## 1. Compile-Time Dual Arch-Isolation Guard (`0` Arm64 / `0` X64 / `0` Vll Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArmOrVll "RoLinkDualCommon"
  checkEnvNoX64OrVll "RoLinkDualCommon"
end

/-! ## 1b. General `Func.wp_frame` & `Func.wp_frame_sep` Unit Verification -/

public def bumpCellFn : Func [i64] [i64] :=
  fun _ _ (p, ()) =>
    .load i64 (.var p) fun v =>
    .let_ (op2 (.add i64) (.var v) (.imm 1#64)) fun (v1, ()) =>
    .store (.var v1) (.var p) <|
    .ret (.var v1, ())

private theorem bumpCellFn_wf : bumpCellFn.Wf := by t_wf_reify

public theorem bumpCellFn_wp_framed (Γ : Env) (p v : BitVec 64)
    (R : Mem 64 → Prop) (M : Mem 64) (hM : (cell64 p v ⋆ R) M) :
    Func.wp Γ bumpCellFn (p, ()) M
      (fun r m' => r.1 = v + 1#64 ∧ (cell64 p (v + 1#64) ⋆ R) m')
      (fun _ _ _ _ => False) := by
  obtain ⟨m₀, hm₀, hEqR⟩ := sep_extract_eq2 hM
  have hcore : Func.wp (fun _ _ _ _ _ _ _ => False) bumpCellFn (p, ()) m₀
      (fun r m' => r.1 = v + 1#64 ∧ cell64 p (v + 1#64) m') (fun _ _ _ _ => False) := by
    have hm₀' : (cell64 p v ⋆ emp) m₀ := by simpa [sep_emp] using hm₀
    have ⟨hok, hst⟩ := store_cell64 (v + 1#64) hm₀'
    exact ⟨v, loadVal_cell64 hm₀', hok, rfl, by simpa [sep_emp, lift2] using hst⟩
  refine wp_mono (fun _ _ h => sep_pure_l.mp h)
    (fun _ _ _ _ h => by rcases sep_iff.mp h with ⟨_, _, _, _, hf, _⟩; exact hf)
    _ _ (Func.wp_frame_sep (fun _ _ _ _ _ _ _ _ _ _ h => False.elim h) bumpCellFn_wf hEqR hcore)

/-! ## 2. C0 `static const` `.rodata` Function Proved with `FrameCalc` `wpRo` (`fsteps`) -/

c0_decl! (wf := true, rodata := true) c0MixRo "
static const u8 K_C0_LUT[16] = {
  0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
  0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f
};

u64 c0_ro_lut(const u8 *buf, u64 len) {
  u8 b = buf[0];
  u64 idx = (u64)(b & 15u);
  const u8 *p = &K_C0_LUT[0];
  u8 lut = p[idx];
  return (u64)lut + len;
}
"

private theorem u8_and15_u32_eq (b : UInt8) :
    (b.toBitVec.setWidth 32 &&& 15#32).setWidth 64 = BitVec.ofNat 64 (b.toNat % 16) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 256 := b.toFin.isLt
  have h15 : (15#32).toNat = 2 ^ 4 - 1 := rfl
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, h15, BitVec.toNat_ofNat,
    UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega),
    Nat.and_two_pow_sub_one_eq_mod]

private theorem u8_and15_u64_eq (b : UInt8) :
    (b.toBitVec.setWidth 64 &&& 15#64) = BitVec.ofNat 64 (b.toNat % 16) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 256 := b.toFin.isLt
  have h15 : (15#64).toNat = 2 ^ 4 - 1 := rfl
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, h15, BitVec.toNat_ofNat,
    UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega),
    Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem u8_and1_lt2 (b : UInt8) :
    (b.toBitVec.setWidth 32 &&& 1#32).toNat < 2 := by
  have hb : b.toNat < 256 := b.toFin.isLt
  have h1 : (1#32).toNat = 2 ^ 1 - 1 := rfl
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, h1, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega), Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem u8_and1_eq0_iff (b : UInt8) :
    ((b.toBitVec.setWidth 32 &&& 1#32).toNat = 0) ↔ (b.toNat % 2 = 0) := by
  have hb : b.toNat < 256 := b.toFin.isLt
  have h1 : (1#32).toNat = 2 ^ 1 - 1 := rfl
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, h1, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega), Nat.and_two_pow_sub_one_eq_mod]

private theorem toBytes1_u8 (b : UInt8) : Int.toBytes 1 b.toBitVec.toInt = [b] := by
  have hb : b.toBitVec.toNat < 256 := b.toBitVec.isLt
  simp only [Int.toBytes, List.cons.injEq, and_true]
  apply UInt8.toNat_inj.mp
  simp only [Int.take, Nat.toUInt8, BitVec.toInt_eq_toNat_cond,
    UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
  split <;> omega

private theorem bytes_cons_toBytes1 {p : BitVec 64} {b : UInt8} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes p (b :: bs) ⋆ R) m) (hlen : (b :: bs).length ≤ 2 ^ 64) :
    (bytes p (Int.toBytes 1 b.toBitVec.toInt) ⋆ (bytes (p + 1#64) bs ⋆ R)) m := by
  have hsep := Mem.At_append_sep [b] bs p
    (by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega)
  have h1 : (bytes p [b] ⋆ bytes (p + 1#64) bs) = bytes p (b :: bs) := by
    simpa [bytes] using hsep.symm
  rw [toBytes1_u8]; rw [← h1, sep_assoc] at hm; exact hm

public theorem c0_ro_lut_wpRo_framecalc (ro : RoState) (Γ : Env)
    (pLut ptr len : BitVec 64) (b : UInt8) (bs : List UInt8)
    (R_ro R_m : Mem 64 → Prop) (m : Mem 64)
    (hAddr : ro.addr "K_C0_LUT" = some pLut)
    (hRoMem : (bytes pLut K_C0_LUT_rodata.evalBytes ⋆ R_ro) ro.mem)
    (hM : (bytes ptr (b :: bs) ⋆ R_m) m) (hLen : (b :: bs).length ≤ 2 ^ 64)
    (hDisj : m.inter ro.mem = ∅) :
    Func.wpRo ro Γ c0_ro_lut_body (ptr, len, ()) m
      (fun r m' =>
        r.1 = (BitVec.ofNat 8 (K_C0_LUT_rodata.evalBytes.getD (b.toNat % 16) 0).toNat).setWidth 64
          + len ∧ m' = m)
      (fun _ _ _ _ => False) := by
  have hM1 := bytes_cons_toBytes1 hM hLen
  have hRoLoad :
      loadVal ro.mem i8
        (pLut + BitVec.signExtend 64 0#32 + (b.toBitVec.setWidth 32 &&& 15#32).setWidth 64) =
        some (BitVec.ofNat 8 (K_C0_LUT_rodata.evalBytes.getD (b.toNat % 16) 0).toNat) := by
    rw [show pLut + BitVec.signExtend 64 0#32 = pLut by simp, u8_and15_u32_eq]
    refine loadVal_of_sep_eq_at hRoMem ?_
    have hlt : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    have hLutLen : K_C0_LUT_rodata.evalBytes.length = 16 := rfl
    have hget : (K_C0_LUT_rodata.evalBytes.At pLut).get?
        (pLut + BitVec.ofNat 64 (b.toNat % 16) + BitVec.ofNat 64 0) =
        K_C0_LUT_rodata.evalBytes[b.toNat % 16]? := by
      simpa using get?_At_idx K_C0_LUT_rodata.evalBytes pLut (b.toNat % 16) (by omega) (by omega)
    unfold loadVal
    rw [mem_loadInt_def, mem_loadBytes_def, show List.range (Ty.bytes i8) = [0] from rfl]
    simp only [List.map_cons, List.map_nil, hget]
    have hcases : ∀ k : Fin 16,
        ((Option.map Int.ofBytes (List.mapM id [K_C0_LUT_rodata.evalBytes[k.val]?])).bind fun v =>
          some (ofBits (Ty.bits 8) (BitVec.ofInt 8 v))) =
        some (BitVec.ofNat 8 (K_C0_LUT_rodata.evalBytes.getD k.val 0).toNat) := by decide
    exact hcases ⟨b.toNat % 16, hlt⟩
  clear hM hLen
  unfold Func.wpRo c0_ro_lut_body
  sym =>
    fsteps
    ftactic => refine head_wpRo_load_ro hDisj hRoLoad ?_
    fsteps
    tactic => exact ⟨rfl, rfl⟩

public def fnStackRoUdivBody : Func [i64, i64] [i64] :=
  fun _ _ (x, d, ()) =>
    .stackalloc 16 16 (ts := [i64])
      (fun sp done =>
        .roAddr "K_MIX_LUT" fun pLut =>
        .load i8 (.var pLut) fun s0 =>
        .let_ (op1 (.zext 8 64) (.var s0)) fun (s0_64, ()) =>
        .let_ (op2 (.udiv 64) (.var x) (.var d)) fun (q, ()) =>
        .let_ (op2 (.add i64) (.var q) (.var s0_64)) fun (acc, ()) =>
        .store (.var acc) (.var sp) <|
        .let_ (op2 (.add i64) (.var pLut) (.imm 1#64)) fun (pLut1, ()) =>
        .load i8 (.var pLut1) fun s1 =>
        .let_ (op1 (.zext 8 64) (.var s1)) fun (s1_64, ()) =>
        .load i64 (.var sp) fun saved =>
        .let_ (op2 (.add i64) (.var saved) (.var s1_64)) fun (out, ()) =>
        .jump done (.var out, ()))
      (fun (res, ()) => .ret (.var res, ()))

private theorem load_one64_stack (v : BitVec 64) {bs pk : List UInt8}
    (hbs : bs.length = 16) (hpk : pk = Int.toBytes 8 v.toInt ++ List.drop 8 bs) :
    BitVec.ofInt 64 (Int.ofBytes (List.take 8 pk)) = v ∧ pk.length = 16 := by
  have hl : (Int.toBytes 8 v.toInt).length = 8 := Int.toBytes_length 8 v.toInt
  have hlen : pk.length = 16 := by rw [hpk, List.length_append, hl, List.length_drop, hbs]
  have ht : List.take 8 pk = Int.toBytes 8 v.toInt := by
    rw [hpk, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [ht]
  exact ⟨BitVec.ofInt_ofBytes_toBytes 64 8 rfl v, hlen⟩

public theorem fnStackRoUdiv_wpRo_framecalc (ro : RoState) (Γ : Env)
    (pLut x d : BitVec 64) (R_ro : Mem 64 → Prop) (m : Mem 64)
    (hAddr : ro.addr "K_MIX_LUT" = some pLut)
    (hRoMem : (bytes pLut K_C0_LUT_rodata.evalBytes ⋆ R_ro) ro.mem)
    (hDisjM : m.inter ro.mem = ∅) (hd : d ≠ 0#64) :
    Func.wpRo ro Γ fnStackRoUdivBody (x, d, ()) m
      (fun r m' => r.1 = x / d + 0x10#64 + 0x11#64 ∧ m' = m)
      (fun _ _ _ _ => False) := by
  have hRo0 : (bytes pLut (Int.toBytes 1 (0x10 : UInt8).toBitVec.toInt) ⋆
      (bytes (pLut + 1#64) (K_C0_LUT_rodata.evalBytes.drop 1) ⋆ R_ro)) ro.mem :=
    bytes_cons_toBytes1 (b := 0x10) (bs := K_C0_LUT_rodata.evalBytes.drop 1) hRoMem (by decide)
  have hRo1 : (bytes (pLut + 1#64) (Int.toBytes 1 (0x11 : UInt8).toBitVec.toInt) ⋆
      (bytes (pLut + 1#64 + 1#64) (K_C0_LUT_rodata.evalBytes.drop 2) ⋆
        (bytes pLut (Int.toBytes 1 (0x10 : UInt8).toBitVec.toInt) ⋆ R_ro))) ro.mem :=
    bytes_cons_toBytes1 (b := 0x11) (bs := K_C0_LUT_rodata.evalBytes.drop 2)
      (sep_cast hRo0 (by ac_rfl)) (by decide)
  clear hRoMem hRo0
  unfold Func.wpRo fnStackRoUdivBody
  sym =>
    fsteps
    tactic =>
      have hld := load_one64_stack (x / d + 0x10#64) ‹List.length _ = 16›
        ‹_ = Int.toBytes 8 (x / d + 0x10#64).toInt ++ List.drop 8 _›
      refine ⟨m, ?_, ?_, rfl⟩
      · refine Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun _ (hb : bytes _ _ _) => ⟨_, hld.2, Eq.symm hb⟩) ?_
        assumption
      · change BitVec.ofInt 64 (Int.ofBytes (List.take 8 _)) + 0x11#64 = _
        rw [hld.1]

/-! ## 3. Combined & Open SLRO Modules, WP Proofs, and Target-Generic Cert Builder -/

@[expose] public section

def kMixLutBytes : List UInt8 :=
  [ 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17
  , 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f ]

def kMixLutDef : RodataDef :=
  RodataDef.ofBytes "K_MIX_LUT" (ByteArray.mk kMixLutBytes.toArray) (align := 4)

def mixTbl : CallTable := { name := "mix_tbl", targets := ["mix_add", "mix_xor"] }

def fnMixAddBody : Func [i64, i64] [i64] :=
  fun _ _ (a, salt, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var salt)) fun (r, ()) => .ret (.var r, ())

def fnMixXorBody : Func [i64, i64] [i64] :=
  fun _ _ (a, salt, ()) =>
    .let_ (op2 (.xor i64) (.var a) (.var salt)) fun (r, ()) => .ret (.var r, ())

def fnMixDispatchBody : Func [i64, i64] [i64] :=
  fun _ _ (buf, _len, ()) =>
    .load i8 (.var buf) fun b0 =>
    .let_ (op1 (.zext 8 64) (.var b0)) fun (b64, ()) =>
    .let_ (op2 (.and i64) (.var b64) (.imm 15#64)) fun (idx, ()) =>
    .roAddr "K_MIX_LUT" fun pLut =>
    .let_ (op2 (.add i64) (.var pLut) (.var idx)) fun (elemPtr, ()) =>
    .load i8 (.var elemPtr) fun salt8 =>
    .let_ (op1 (.zext 8 64) (.var salt8)) fun (salt64, ()) =>
    .let_ (op1 (.zext 8 32) (.var b0)) fun (b32, ()) =>
    .let_ (op2 (.and i32) (.var b32) (.imm 1#32)) fun (sel, ()) =>
    .stackalloc 16 16 (ts := [i64])
      (fun sp done =>
        .store (.var b64) (.var sp) <|
        .let_ (op2 (.add i64) (.var sp) (.imm 8#64)) fun (sp8, ()) =>
        .store (.var salt64) (.var sp8) <|
        .load i64 (.var sp) fun v0 =>
        .load i64 (.var sp8) fun v1 =>
        .callTable mixTbl (as := [i64, i64]) (bs := [i64]) (.var sel)
          (.var v0, .var v1, ()) fun (res, ()) =>
        .jump done (.var res, ()))
      (fun (out, ()) => .ret (.var out, ()))

def fnMixAdd : Fn := ⟨"mix_add", [i64, i64], [i64], fnMixAddBody⟩
def fnMixXor : Fn := ⟨"mix_xor", [i64, i64], [i64], fnMixXorBody⟩
def fnMixDispatch : Fn := ⟨"mix_ro_dispatch", [i64, i64], [i64], fnMixDispatchBody⟩

def roLinkMod : Module :=
  { fns := [fnMixAdd, fnMixXor, fnMixDispatch], rodata := [kMixLutDef] }

def expectedMix (b : UInt8) : BitVec 64 :=
  let b64 : BitVec 64 := b.toBitVec.setWidth 64
  let salt : BitVec 64 := (BitVec.ofNat 8 (kMixLutBytes.getD (b.toNat % 16) 0).toNat).setWidth 64
  if b.toNat % 2 = 0 then b64 + salt else b64 ^^^ salt

def mixExports : List Sym := ["mix_add", "mix_xor", "mix_ro_dispatch"]

def mixRoAbi : NativeAbi := { args := #[.ptr 0, .len 0], scratch := #[], outs := #[] }

def mixRoDom : NativeDom :=
  fun ins =>
    nativeArenaDom mixRoAbi 64 ins && decide (ins.size = 1) &&
    match ins[0]? with
    | some bs => decide (1 ≤ bs.length)
    | none => false

def mixRoPost : NativePost :=
  fun ins obs =>
    match ins[0]? with
    | some (b :: _) => obs.rc = expectedMix b ∧ obs.outs = #[]
    | _ => False

def fnOpenCallBody : Func [i64, i64] [i64] :=
  fun _ _ (buf, _len, ()) =>
    .load i8 (.var buf) fun b0 =>
    .let_ (op1 (.zext 8 64) (.var b0)) fun (b64, ()) =>
    .let_ (op2 (.and i64) (.var b64) (.imm 15#64)) fun (idx, ()) =>
    .roAddr "K_MIX_LUT" fun pLut =>
    .let_ (op2 (.add i64) (.var pLut) (.var idx)) fun (elemPtr, ()) =>
    .load i8 (.var elemPtr) fun salt8 =>
    .let_ (op1 (.zext 8 64) (.var salt8)) fun (salt64, ()) =>
    .call "mix_add" (as := [i64, i64]) (bs := [i64]) (.var b64, .var salt64, ())
      fun (res, ()) => .ret (.var res, ())

def fnOpenCall : Fn := ⟨"open_ro_call", [i64, i64], [i64], fnOpenCallBody⟩

def openAddMod : Module := { fns := [fnMixAdd] }

def openCallerMod : Module :=
  { fns := [fnOpenCall], externs := [⟨"mix_add", [i64, i64], [i64]⟩], rodata := [kMixLutDef] }

def expectedOpenAdd (b : UInt8) : BitVec 64 :=
  b.toBitVec.setWidth 64 +
    (BitVec.ofNat 8 (kMixLutBytes.getD (b.toNat % 16) 0).toNat).setWidth 64

def openRoPost : NativePost :=
  fun ins obs =>
    match ins[0]? with
    | some (b :: _) => obs.rc = expectedOpenAdd b ∧ obs.outs = #[]
    | _ => False

def openExports : List Sym := ["mix_add", "open_ro_call"]

def openExt0Of (addBound : Nat) : List (SigEntry × Nat) :=
  [(("mix_add", [i64, i64], [i64]), addBound)]

/-- Target-generic single-chunk `LinkedCertTablesRo` builder (`maxBound = 2048`). -/
def mkSingleCertRo (T : Target) (mod : Module) (tables : List CallTable)
    (ext₀ : List (SigEntry × Nat)) (hints : List T.toIsa.Hints)
    (fnCode : List T.Directive) (bounds : List (Sym × Nat))
    (hcm : compileModuleRoAux T.toIsa T.frame.raBytes ext₀ [] 0 tables mod.fns hints =
      .ok (fnCode, bounds))
    (hmeta : (bounds.all (fun p => Nat.ble p.2 2048) &&
      (mod.fns.map Fn.name).all (fun nm => (lookupFnBound bounds nm).isSome)) = true)
    (hlink : checkLinkListRo (T := T) (tables := tables) (exits := []) (nX := 0) ext₀
      [⟨ext₀, mod.fns, hints, 2048,
        compileCheckedRoLit T ext₀ [] 0 tables mod.fns hints 2048 fnCode bounds hcm hmeta⟩] =
      true) :
    LinkedCertTablesRo T mod tables ext₀ [] 0 2048 :=
  LinkedCertTablesRo.ofSingle
    (compileCheckedRoLit T ext₀ [] 0 tables mod.fns hints 2048 fnCode bounds hcm hmeta) hlink

end

public theorem mkSingleCertRo_code_eq {T : Target} {mod : Module} {tables : List CallTable}
    {ext₀ : List (SigEntry × Nat)} {hints : List T.toIsa.Hints}
    {fnCode : List T.Directive} {bounds : List (Sym × Nat)}
    {hcm : compileModuleRoAux T.toIsa T.frame.raBytes ext₀ [] 0 tables mod.fns hints =
      .ok (fnCode, bounds)}
    {hmeta : (bounds.all (fun p => Nat.ble p.2 2048) &&
      (mod.fns.map Fn.name).all (fun nm => (lookupFnBound bounds nm).isSome)) = true}
    {hlink : checkLinkListRo (T := T) (tables := tables) (exits := []) (nX := 0) ext₀
      [⟨ext₀, mod.fns, hints, 2048,
        compileCheckedRoLit T ext₀ [] 0 tables mod.fns hints 2048 fnCode bounds hcm hmeta⟩] =
      true} :
    (mkSingleCertRo T mod tables ext₀ hints fnCode bounds hcm hmeta hlink).code =
      fnCode ++ emitTables T.toIsa tables := by
  simp [mkSingleCertRo, LinkedCertTablesRo.ofSingle, LinkedCertTablesRo.code,
    LinkedCertTablesRo.compiled, linkCompiledListRo, CompiledRo.code, chunksFnCodeRo,
    compileCheckedRoLit]

private def mixAddSpec : Spec [i64, i64] [i64] := fun (a, salt, ()) m Q _ => Q (a + salt, ()) m
private def mixXorSpec : Spec [i64, i64] [i64] := fun (a, salt, ()) m Q _ => Q (a ^^^ salt, ()) m

public def roLinkEnv : RoState → Env :=
  fun _ f as bs xs m Q X =>
    (∃ (h : f = "mix_add" ∧ as = [i64, i64] ∧ bs = [i64]),
      mixAddSpec (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X) ∨
    (∃ (h : f = "mix_xor" ∧ as = [i64, i64] ∧ bs = [i64]),
      mixXorSpec (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X)

private theorem fnMixAdd_wf : fnMixAdd.Wf := by t_wf_reify
private theorem fnMixXor_wf : fnMixXor.Wf := by t_wf_reify
private theorem fnMixDispatch_wf : fnMixDispatch.Wf := by t_wf_reify
private theorem fnOpenCall_wf : fnOpenCall.Wf := by t_wf_reify

private theorem roLinkEnv_hasTable (ro : RoState) :
    (roLinkEnv ro).HasTable mixTbl (as := [i64, i64]) (bs := [i64])
      (fun i (a, salt, ()) m Q _ => Q ((if i = 0 then a + salt else a ^^^ salt), ()) m) := by
  intro i f hf ⟨a, salt, ⟨⟩⟩ m Q X hs
  match i with
  | 0 =>
    simp [mixTbl] at hf; subst hf; exact Or.inl ⟨⟨rfl, rfl, rfl⟩, by simpa [mixAddSpec] using hs⟩
  | 1 =>
    simp [mixTbl] at hf; subst hf; exact Or.inr ⟨⟨rfl, rfl, rfl⟩, by simpa [mixXorSpec] using hs⟩
  | _ + 2 => simp [mixTbl] at hf

public theorem roLinkMod_ok : ModuleOkRo roLinkEnv roLinkMod := by
  refine Module.moduleOkRo_of_checkAcyclicRo (by decide) (fun _ _ _ _ _ _ _ _ _ _ h => h) ?_ ?_
  · intro fn hfn
    simp only [roLinkMod, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl
    · exact fnMixAdd_wf
    · exact fnMixXor_wf
    · exact fnMixDispatch_wf
  · intro _ _ fn hfn xs _ _ _ hΓ
    simp only [roLinkMod, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl
    · rcases hΓ with ⟨⟨_, _, _⟩, hs⟩ | ⟨⟨h, _, _⟩, _⟩
      · rcases xs with ⟨_, _, ⟨⟩⟩; exact hs
      · exact absurd h (by decide)
    · rcases hΓ with ⟨⟨h, _, _⟩, _⟩ | ⟨⟨_, _, _⟩, hs⟩
      · exact absurd h (by decide)
      · rcases xs with ⟨_, _, ⟨⟩⟩; exact hs
    · rcases hΓ with ⟨⟨h, _, _⟩, _⟩ | ⟨⟨h, _, _⟩, _⟩ <;> exact absurd h (by decide)

public theorem openAddMod_ok : ModuleOkRo roLinkEnv openAddMod := by
  refine Module.moduleOkRo_of_checkAcyclicRo (by decide) (fun _ _ _ _ _ _ _ _ _ _ h => h) ?_ ?_
  · intro fn hfn; simp only [openAddMod, List.mem_singleton] at hfn; subst hfn; exact fnMixAdd_wf
  · intro _ _ fn hfn xs _ _ _ hΓ
    simp only [openAddMod, List.mem_singleton] at hfn; subst hfn
    rcases hΓ with ⟨⟨_, _, _⟩, hs⟩ | ⟨⟨h, _, _⟩, _⟩
    · rcases xs with ⟨_, _, ⟨⟩⟩; exact hs
    · exact absurd h (by decide)

public theorem openCallerMod_ok : ModuleOkRo roLinkEnv openCallerMod := by
  refine Module.moduleOkRo_of_checkAcyclicRo (by decide) (fun _ _ _ _ _ _ _ _ _ _ h => h) ?_ ?_
  · intro fn hfn
    simp only [openCallerMod, List.mem_singleton] at hfn; subst hfn; exact fnOpenCall_wf
  · intro _ _ fn hfn _ _ _ _ hΓ
    simp only [openCallerMod, List.mem_singleton] at hfn; subst hfn
    rcases hΓ with ⟨⟨h, _, _⟩, _⟩ | ⟨⟨h, _, _⟩, _⟩ <;> exact absurd h (by decide)

@[expose] public section

def roLinkUnit : QbeUnitRo := ⟨roLinkMod, roLinkEnv, roLinkMod_ok⟩
def openAddUnit : QbeUnitRo := ⟨openAddMod, roLinkEnv, openAddMod_ok⟩
def openCallerUnit : QbeUnitRo := ⟨openCallerMod, roLinkEnv, openCallerMod_ok⟩

end

private theorem loadVal_mixLut (pLut : BitVec 64) {i : Nat} (hi : i < 16) :
    loadVal (kMixLutDef.evalBytes.At pLut) i8 (pLut + BitVec.ofNat 64 i) =
      some (BitVec.ofNat 8 (kMixLutBytes.getD i 0).toNat) := by
  have hlen : kMixLutDef.evalBytes.length ≤ 2 ^ 64 := by decide
  have h0 : (kMixLutDef.evalBytes.At pLut).get? (pLut + BitVec.ofNat 64 i + BitVec.ofNat 64 0) =
      kMixLutDef.evalBytes[i]? := by
    simpa using get?_At_idx kMixLutDef.evalBytes pLut i (by omega) hlen
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def, show List.range (Ty.bytes i8) = [0] from rfl]
  simp only [List.map_cons, List.map_nil, h0]
  have hcases : ∀ k : Fin 16,
      ((Option.map Int.ofBytes (List.mapM id [kMixLutDef.evalBytes[k.val]?])).bind fun v =>
        some (ofBits (Ty.bits 8) (BitVec.ofInt 8 v))) =
      some (BitVec.ofNat 8 (kMixLutBytes.getD k.val 0).toNat) := by decide
  exact hcases ⟨i, hi⟩

private theorem load_pair64_stack (v0 v1 : BitVec 64) {bs pk1 pk2 : List UInt8}
    (hbs : bs.length = 16) (hpk1 : pk1 = Int.toBytes 8 v0.toInt ++ List.drop 8 bs)
    (hpk2 : pk2 = List.take 8 pk1 ++ Int.toBytes 8 v1.toInt ++ List.drop (8 + 8) pk1) :
    BitVec.ofInt 64 (Int.ofBytes (List.take 8 pk2)) = v0 ∧
    BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 8 pk2))) = v1 ∧
    pk2.length = 16 := by
  have hl0 : (Int.toBytes 8 v0.toInt).length = 8 := Int.toBytes_length 8 v0.toInt
  have hl1 : (Int.toBytes 8 v1.toInt).length = 8 := Int.toBytes_length 8 v1.toInt
  have hpk1_len : pk1.length = 16 := by rw [hpk1, List.length_append, hl0, List.length_drop, hbs]
  have hpk2_len : pk2.length = 16 := by
    rw [hpk2, List.length_append, List.length_append, List.length_take, hpk1_len, hl1,
      List.length_drop, hpk1_len]; decide
  have ht1 : List.take 8 pk1 = Int.toBytes 8 v0.toInt := by
    rw [hpk1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have h1 : List.take 8 pk2 = Int.toBytes 8 v0.toInt := by
    rw [hpk2, ht1, List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  have h2 : List.take 8 (List.drop 8 pk2) = Int.toBytes 8 v1.toInt := by
    rw [hpk2, ht1, List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [h1, h2]
  exact ⟨BitVec.ofInt_ofBytes_toBytes 64 8 rfl v0,
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl v1, hpk2_len⟩

public theorem fnMixDispatch_wpRo_framecalc (ro : RoState) (hconf : RoState.Conforms roLinkMod ro)
    (buf len : BitVec 64) (b : UInt8) (bs : List UInt8) (R : Mem 64 → Prop)
    (m : Mem 64) (hm : (bytes buf (b :: bs) ⋆ R) m) (hlen : (b :: bs).length ≤ 2 ^ 64)
    (hDisjRoM : ro.mem.inter m = ∅) (Q : Post [i64]) (X : XPost)
    (hQ : Q (expectedMix b, ()) m) :
    Func.wpRo ro (roLinkEnv ro) fnMixDispatchBody (buf, len, ()) m Q X := by
  obtain ⟨pLut, R_ro, hAddr, _, _, _, hRoSep⟩ :=
    hconf.lookup (d := kMixLutDef) (by simp [roLinkMod])
  have hDisjM : m.inter ro.mem = ∅ := disjoint_symm hDisjRoM
  have hRoLoad :
      loadVal ro.mem i8 (pLut + (b.toBitVec.setWidth 64 &&& 15#64)) =
        some (BitVec.ofNat 8 (kMixLutBytes.getD (b.toNat % 16) 0).toNat) := by
    rw [u8_and15_u64_eq]
    exact loadVal_of_sep_eq_at hRoSep (loadVal_mixLut pLut (Nat.mod_lt _ (by decide)))
  have hTbl := roLinkEnv_hasTable ro
  have hSelLt : ((b.toBitVec.setWidth 32 &&& 1#32)).toNat < mixTbl.targets.length := u8_and1_lt2 b
  have hSelEq :
      (if (b.toBitVec.setWidth 32 &&& 1#32).toNat = 0 then
          b.toBitVec.setWidth 64 +
            (BitVec.ofNat 8 (kMixLutBytes.getD (b.toNat % 16) 0).toNat).setWidth 64
        else
          b.toBitVec.setWidth 64 ^^^
            (BitVec.ofNat 8 (kMixLutBytes.getD (b.toNat % 16) 0).toNat).setWidth 64) =
      expectedMix b := by
    unfold expectedMix; simp only [u8_and1_eq0_iff]
  have hm1 := bytes_cons_toBytes1 hm hlen
  clear hm hlen
  generalize hSaltDef :
      BitVec.ofNat 8 (kMixLutBytes.getD (b.toNat % 16) 0).toNat = saltV at hRoLoad hSelEq
  clear hSaltDef
  unfold Func.wpRo fnMixDispatchBody
  sym =>
    fsteps
    ftactic => refine head_wpRo_load_ro hDisjM hRoLoad ?_
    fsteps
    fcall_tbl hTbl
    fsteps
    tactic =>
      have hld := load_pair64_stack (b.toBitVec.setWidth 64) (saltV.setWidth 64)
        ‹List.length _ = 16›
        ‹_ = Int.toBytes 8 (b.toBitVec.setWidth 64).toInt ++ List.drop 8 _›
        ‹_ = List.take 8 _ ++ Int.toBytes 8 _ ++ List.drop (8 + 8) _›
      refine ⟨m, ?_, ?_⟩
      · refine Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun _ (hb : bytes _ _ _) => ⟨_, hld.2.2, Eq.symm hb⟩) ?_
        assumption
      · change Q ((if (b.toBitVec.setWidth 32 &&& 1#32).toNat = 0 then
            BitVec.ofInt 64 (Int.ofBytes (List.take 8 _)) +
              BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 8 _)))
          else
            BitVec.ofInt 64 (Int.ofBytes (List.take 8 _)) ^^^
              BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 8 _)))), ()) m
        rw [hld.1, hld.2.1, hSelEq]; exact hQ
    tactic => exact hSelLt

public theorem fnOpenCall_wpRo_framecalc (ro : RoState)
    (hconf : RoState.Conforms openCallerMod ro)
    (buf len : BitVec 64) (b : UInt8) (bs : List UInt8) (R : Mem 64 → Prop)
    (m : Mem 64) (hm : (bytes buf (b :: bs) ⋆ R) m) (hlen : (b :: bs).length ≤ 2 ^ 64)
    (hDisjRoM : ro.mem.inter m = ∅) (Q : Post [i64]) (X : XPost)
    (hQ : Q (expectedOpenAdd b, ()) m) :
    Func.wpRo ro (roLinkEnv ro) fnOpenCallBody (buf, len, ()) m Q X := by
  obtain ⟨pLut, R_ro, hAddr, _, _, _, hRoSep⟩ :=
    hconf.lookup (d := kMixLutDef) (by simp [openCallerMod])
  have hDisjM : m.inter ro.mem = ∅ := disjoint_symm hDisjRoM
  have hRoLoad :
      loadVal ro.mem i8 (pLut + (b.toBitVec.setWidth 64 &&& 15#64)) =
        some (BitVec.ofNat 8 (kMixLutBytes.getD (b.toNat % 16) 0).toNat) := by
    rw [u8_and15_u64_eq]
    exact loadVal_of_sep_eq_at hRoSep (loadVal_mixLut pLut (Nat.mod_lt _ (by decide)))
  have hm1 := bytes_cons_toBytes1 hm hlen
  clear hm hlen
  unfold Func.wpRo fnOpenCallBody
  sym =>
    fsteps
    ftactic => refine head_wpRo_load_ro hDisjM hRoLoad ?_
    fsteps
    ftactic => refine head_wpRo_call rfl (Or.inl ⟨⟨rfl, rfl, rfl⟩, ?_⟩)
    fsteps
    tactic => exact hQ

private theorem proveOneByteRoCallSpec (U : QbeUnitRo) (fn : Sym)
    (body : Func [i64, i64] [i64]) (hmem : (⟨fn, [i64, i64], [i64], body⟩ : Fn) ∈ U.mod.fns)
    (expected : UInt8 → BitVec 64)
    (hwp : ∀ (ro : RoState), RoState.Conforms U.mod ro →
      ∀ (buf len : BitVec 64) (b : UInt8) (bs : List UInt8) (m : Mem 64),
        (bytes buf (b :: bs) ⋆ emp) m → (b :: bs).length ≤ 2 ^ 64 →
        ro.mem.inter m = ∅ → ∀ (Q : Post [i64]) (X : XPost),
          Q (expected b, ()) m → Func.wpRo ro (U.env ro) body (buf, len, ()) m Q X) :
    QbeCallSpecRo U fn mixRoAbi mixRoDom
      (fun ins obs =>
        match ins[0]? with
        | some (b :: _) => obs.rc = expected b ∧ obs.outs = #[]
        | _ => False) := by
  refine ⟨body, hmem, by decide, ?_, ?_⟩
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
    rcases hin with ⟨hinLen, hinElem⟩; rcases hscr with ⟨hscrLen, _⟩
    cases inBufs with
    | nil => simp [hsize] at hinLen
    | cons ib0 ibRest =>
      cases ibRest with
      | cons _ _ => simp [hsize] at hinLen
      | nil =>
        cases scrBufs with
        | cons _ _ => simp [mixRoAbi] at hscrLen
        | nil =>
          have hbEq : ib0.2 = ins[0] := hinElem 0 h0lt
          cases hbytes : ins[0] with
          | nil => rw [hbytes] at hlen1; simp at hlen1
          | cons b bs =>
            rw [hbytes] at hbEq
            have hnw0 : ib0.1.toNat + ib0.2.length < 2 ^ 64 := hnwi ib0 List.mem_cons_self
            have hlenLe : (b :: bs).length ≤ 2 ^ 64 := by rw [← hbEq]; omega
            have hm' : (bytes ib0.1 (b :: bs) ⋆ emp) m := by
              simpa [arenaMem, bytes, hbEq, sep_emp, emp_sep] using hm
            refine hwp ro hconf ib0.1 (BitVec.ofNat 64 ib0.2.length) b bs m hm' hlenLe hdisj _ _ ?_
            exact ⟨#[], ⟨rfl, fun _ hj => by simp [mixRoAbi] at hj⟩,
              by simp only [hins0, hbytes, true_and]⟩

public theorem mixRo_callSpec :
    QbeCallSpecRo roLinkUnit "mix_ro_dispatch" mixRoAbi mixRoDom mixRoPost :=
  proveOneByteRoCallSpec roLinkUnit "mix_ro_dispatch" fnMixDispatchBody
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) expectedMix
    (fun ro hconf buf len b bs m hm hlen hdisj =>
      fnMixDispatch_wpRo_framecalc ro hconf buf len b bs emp m hm hlen hdisj)

public theorem openCaller_callSpec :
    QbeCallSpecRo openCallerUnit "open_ro_call" mixRoAbi mixRoDom openRoPost :=
  proveOneByteRoCallSpec openCallerUnit "open_ro_call" fnOpenCallBody List.mem_cons_self
    expectedOpenAdd
    (fun ro hconf buf len b bs m hm hlen hdisj =>
      fnOpenCall_wpRo_framecalc ro hconf buf len b bs emp m hm hlen hdisj)

@[expose] public section

def mixRoProc : NativeProcRo :=
  ⟨roLinkUnit, "mix_ro_dispatch", mixRoAbi, mixRoDom, mixRoPost, mixRo_callSpec⟩

/-- Target-generic statement of Harvard multi-segment `RoCodeMap` monotonicity. -/
def MixMultiBRoMonoProp {Data : Type} {addrW : Nat}
    (execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW) : Prop :=
  ∀ (seg₁ seg₂ : CodeSeg) (hDisj : seg₂.Disjoint seg₁) (ra : Int64),
    RaOutsideImage seg₁.base seg₁.img.text.size ra →
    RaOutsideImage seg₂.base seg₂.img.text.size ra →
    ∀ {P : Kraken.MachineState Data → Prop} {st₀ : Kraken.MachineState Data},
      Eventually
        (fun st post => (stepMultiBRoCore execCode
          (fun off => s!"nx:{off}") (RoCodeMap.singleton seg₁) st .done).All post)
        (fun st => st.pc = ra ∧ P st) st₀ →
      Eventually
        (fun st post => (stepMultiBRoCore execCode
          (fun off => s!"nx:{off}")
          ((RoCodeMap.singleton seg₁).cons seg₂
            (fun s hs => by
              simp only [RoCodeMap.singleton, List.mem_singleton] at hs; subst hs; exact hDisj))
          st .done).All post)
        (fun st => st.pc = ra ∧ P st) st₀

/-- Target-generic statement of `WxStep.sealRX` W^X + frame integrity + NX fault. -/
def MixWxSealRxProp {Data : Type} {addrW : Nat}
    (execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW)
    (dmemOf : Data → Mem 64) (setDmem : Data → Mem 64 → Data) : Prop :=
  ∀ {C : RoCodeMap} {st : Kraken.MachineState Data} {base ra : Int64} {img : RoCodeImage}
    {dataRet : Data} {m_rest dmem' : Mem 64} {sealPc : Int64}
    {parseSealArgs : Data → Option (Int64 × RoCodeImage × Int64 × Data)},
    st.pc = sealPc →
    parseSealArgs st.data = some (base, img, ra, dataRet) →
    (hAlign : base.toUInt64.toNat % 4096 = 0) →
    (hNoWrap : base.toUInt64.toNat + img.text.size < 2 ^ 64) →
    RaOutsideImage base img.text.size sealPc →
    (hValid : RoImageOk img (img.entries.map Prod.fst)) →
    (hDisj : ∀ s ∈ C.segs, CodeSeg.Disjoint ⟨base, img, hAlign, hNoWrap, hValid⟩ s) →
    (dmemOf st.data =⋆ bytes base.toBitVec img.text.data.toList ⋆ Eq m_rest) →
    (dmem' =⋆ Eq (img.roMemAt base) ⋆ Eq m_rest) →
    WxRoPreserved dmemOf C st.data →
    let newSeg : CodeSeg := ⟨base, img, hAlign, hNoWrap, hValid⟩
    let C' : RoCodeMap := C.cons newSeg hDisj
    let st' : Kraken.MachineState Data := ⟨setDmem dataRet dmem', ra⟩
    C.Sub C' ∧
    (∀ off < img.rodataOff, (base.toBitVec + BitVec.ofNat 64 off) ∉ dmemOf st'.data) ∧
    (∀ k, k ∉ img.text.data.toList.At base.toBitVec →
      (dmemOf st'.data)[k]? = (dmemOf st.data)[k]?) ∧
    WxRoPreserved dmemOf C' st'.data ∧
    (∀ (stNx stNx' : Kraken.MachineState Data) (C'' : RoCodeMap)
        (Q : Kraken.MachineState Data → Prop),
      base.toUInt64.toNat + img.codeSize ≤ stNx.pc.toUInt64.toNat →
      stNx.pc.toUInt64.toNat < base.toUInt64.toNat + img.text.size →
      ¬ (stepMultiBRoCore execCode (fun off => s!"nx:{off}") C' stNx .done).All Q ∧
      ¬ WxStep execCode (fun off => s!"nx:{off}") dmemOf setDmem sealPc parseSealArgs
          (C', stNx) (C'', stNx'))

/-- Target-generic statement of concrete `RoCodeMap` / `WxStep` / NX witness on assembled `img`. -/
def MixConcreteCodeMapProp {Data : Type} {addrW : Nat}
    (execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW)
    (dmemOf : Data → Mem 64) (setDmem : Data → Mem 64 → Data)
    (img : RoCodeImage) (d₀ : Data) (roExt : RoState) : Prop :=
  0 < img.codeSize ∧ img.codeSize ≤ img.rodataOff ∧ img.rodataOff < img.text.size ∧
  ∃ (seg₁ seg₂ : CodeSeg) (hDisj21 : ∀ s ∈ (RoCodeMap.singleton seg₁).segs, seg₂.Disjoint s)
    (st₀ st₁ : Kraken.MachineState Data) (sealPc : Int64)
    (parse : Data → Option (Int64 × RoCodeImage × Int64 × Data)),
    let C₁ := RoCodeMap.singleton seg₁
    let C₂ := C₁.cons seg₂ hDisj21
    WxStep execCode (fun off => s!"nx:{off}") dmemOf setDmem sealPc parse
      (RoCodeMap.empty, st₀) (C₁, st₁) ∧
    (seg₁.base.toBitVec + 0#64) ∉ dmemOf st₁.data ∧
    (dmemOf st₁.data)[0x2000#64]? = some (0x42 : UInt8) ∧
    WxRoPreserved dmemOf C₁ st₁.data ∧
    (∀ (stNx' : Kraken.MachineState Data) (C'' : RoCodeMap)
        (Q : Kraken.MachineState Data → Prop),
      let stNx : Kraken.MachineState Data := ⟨d₀, Int64.ofNat (0x10000 + img.rodataOff)⟩
      ¬ (stepMultiBRoCore execCode (fun off => s!"nx:{off}") C₁ stNx .done).All Q ∧
      ¬ WxStep execCode (fun off => s!"nx:{off}") dmemOf setDmem sealPc parse
          (C₁, stNx) (C'', stNx')) ∧
    (∀ sym p, C₁.entryAddr? sym = some p → C₂.entryAddr? sym = some p) ∧
    (C₁.roState roExt).Extends (C₂.roState roExt) ∧
    roExt.Extends (C₂.roState roExt)

end

/-! ## 4. Target-Generic `RealizationRo`, `Xcap.BridgeRo`, & `RoCodeMap` / `WxStep` Corollaries -/

public section

theorem mixTbl_nonempty : ∀ tbl ∈ ([mixTbl] : List CallTable), ∀ f ∈ tbl.targets,
    f.isEmpty = false := by
  intro tbl htbl f hf
  simp only [List.mem_singleton] at htbl; subst htbl
  simp only [mixTbl, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> rfl

theorem mix_byteSemRo_spec_of {sem : RoNativeSem} (R : RealizationRo sem roLinkUnit)
    (hExp : "mix_ro_dispatch" ∈ R.exports) :
    R.image.Spec sem mixRoDom "mix_ro_dispatch" mixRoAbi mixRoPost :=
  R.lift hExp mixRo_callSpec

theorem mix_execCertRo_exists_of {sem : RoNativeSem} (R : RealizationRo sem roLinkUnit)
    (hExp : "mix_ro_dispatch" ∈ R.exports) {ins : NativeInputs} (hdom : mixRoDom ins = true) :
    ∃ obs, (ExecCertRo.ofRealizationRo R).mayReturn
      "mix_ro_dispatch" mixRoAbi ins obs ∧ mixRoProc.post ins obs := by
  obtain ⟨obs, hrun, _, hpost⟩ :=
    (ExecCertRo.ofRealizationRo R).exists_post (P := mixRoProc) rfl hExp hdom
  exact ⟨obs, hrun, hpost⟩

theorem mix_execCertRo_even_00_of {sem : RoNativeSem} (R : RealizationRo sem roLinkUnit)
    (hExp : "mix_ro_dispatch" ∈ R.exports) :
    ∃ obs, (ExecCertRo.ofRealizationRo R).mayReturn
      "mix_ro_dispatch" mixRoAbi #[[0x00]] obs ∧ obs.rc = 0x10#64 ∧ obs.outs = #[] :=
  mix_execCertRo_exists_of R hExp (ins := #[[0x00]]) (by decide)

theorem mix_execCertRo_odd_01_of {sem : RoNativeSem} (R : RealizationRo sem roLinkUnit)
    (hExp : "mix_ro_dispatch" ∈ R.exports) :
    ∃ obs, (ExecCertRo.ofRealizationRo R).mayReturn
      "mix_ro_dispatch" mixRoAbi #[[0x01]] obs ∧ obs.rc = 0x10#64 ∧ obs.outs = #[] :=
  mix_execCertRo_exists_of R hExp (ins := #[[0x01]]) (by decide)

theorem mix_execCertRo_even_02_of {sem : RoNativeSem} (R : RealizationRo sem roLinkUnit)
    (hExp : "mix_ro_dispatch" ∈ R.exports) :
    ∃ obs, (ExecCertRo.ofRealizationRo R).mayReturn
      "mix_ro_dispatch" mixRoAbi #[[0x02]] obs ∧ obs.rc = 0x14#64 ∧ obs.outs = #[] :=
  mix_execCertRo_exists_of R hExp (ins := #[[0x02]]) (by decide)

theorem mix_xcapBridgeRo_roundtrip_of {T : Target} [PostPairOkTablesRo T]
    (codec : AddrCodec T) (cert : LinkedCertTablesRo T roLinkMod [mixTbl] [] [] 0 2048)
    (h : T.mach.Host) (ro : RoState)
    (hinf : cert.code.IsInfixAt (T.mach.prog h) 0)
    (huniq : T.LabelsUnique h) (htablesOk : T.TablesOk h [mixTbl])
    (hroOk : T.RoAddrOk h ro) (hconfRo : RoState.Conforms roLinkMod ro) :
    T.FnSpecRo h ro "mix_ro_dispatch"
      (roLinkUnit.bodyEnv ro "mix_ro_dispatch" [i64, i64] [i64])
      (cert.bound "mix_ro_dispatch") 0 := by
  refine cptr_to_fnSpecRo codec fun H => ?_
  exact (linkedCertTablesRo_moduleOkRo_to_cptr codec cert h ro roLinkUnit.bodyEnv
    roLinkUnit.bodyEnv_ok hconfRo 0 hinf huniq
    (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (fun _ hx => nomatch hx) htablesOk hroOk (f := fnMixDispatch) (by simp [roLinkMod])
    (TargetSafe.closed T codec h H)).2

theorem mix_multiBRo_mono_and_wx_of {Data : Type} {addrW : Nat}
    (execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW) :
    MixMultiBRoMonoProp execCode := fun seg₁ seg₂ hDisj _ hra₁ hra₂ _ _ hev =>
  eventually_multiBRo_mono (RoCodeMap.sub_cons seg₂ (RoCodeMap.singleton seg₁)
    (fun s hs => by
      simp only [RoCodeMap.singleton, List.mem_singleton] at hs; subst hs; exact hDisj))
    (fun s hs => by
      simp only [RoCodeMap.cons, RoCodeMap.singleton, List.mem_cons,
        List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hra₂
      · exact hra₁)
    hev

theorem mix_wxStep_sealRX_sub_and_nx_of {Data : Type} {addrW : Nat}
    (execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW)
    (dmemOf : Data → Mem 64) (setDmem : Data → Mem 64 → Data)
    (hdmem : ∀ d m, dmemOf (setDmem d m) = m) :
    MixWxSealRxProp execCode dmemOf setDmem := by
  intro C st base ra img dataRet m_rest dmem' sealPc parseSealArgs
    hpc hargs hAlign hNoWrap hSealOut hValid hDisj hPre hPost hRoInv
  intro newSeg C' st'
  have hstep : WxStep execCode (fun off => s!"nx:{off}") dmemOf setDmem sealPc parseSealArgs
      (C, st) (C', st') :=
    WxStep.sealRX hpc hargs hAlign hNoWrap hSealOut hValid hDisj hPre hPost
  refine ⟨WxStep.codeMap_sub hstep,
    fun off hoff => WxStep.wx_code_removed hdmem hstep hpc hargs hoff,
    fun k hk => WxStep.sealRX_frame_eq hdmem hstep hpc hargs hk,
    WxStep.roPreserved hdmem hstep hRoInv,
    fun stNx stNx' C'' Q hge hlt =>
      ⟨sealRX_nx_fault hAlign hNoWrap hValid hDisj hge hlt,
       WxStep.nx_fault (C := C') (seg := newSeg) List.mem_cons_self hSealOut hge hlt⟩⟩

theorem mix_concrete_codeMap_wx_nx_of {Data : Type} {addrW : Nat}
    (execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW)
    (dmemOf : Data → Mem 64) (setDmem : Data → Mem 64 → Data)
    (hdmem : ∀ d m, dmemOf (setDmem d m) = m)
    {img : RoCodeImage} (hcr : img.codeSize ≤ img.rodataOff)
    (hnx : img.nxValid mixExports = true)
    (hconf : checkRoImgConforms img roLinkMod.rodata = true)
    (hself : img.nxValid (img.entries.map Prod.fst) = true)
    (hsz32 : img.text.size < 2 ^ 32) (d₀ : Data) (roExt : RoState) :
    MixConcreteCodeMapProp execCode dmemOf setDmem img d₀ roExt := by
  have hokExp := RoImageOk.of_nxValid hnx
  have hokSelf := RoImageOk.of_nxValid hself
  obtain ⟨offD, _, hoffDLt⟩ := hokExp.entry_ok "mix_ro_dispatch" (by decide)
  have hCodePos : 0 < img.codeSize := by omega
  let base₁ : Int64 := Int64.ofNat 0x10000
  have hb₁Nat : base₁.toUInt64.toNat = 0x10000 := by decide
  have hAlign₁ : base₁.toUInt64.toNat % 4096 = 0 := by decide
  have hNoWrap₁ : base₁.toUInt64.toNat + img.text.size < 2 ^ 64 := by omega
  have hconf₁ := (RoImgConforms.of_check hconf) base₁ hAlign₁ hNoWrap₁
  obtain ⟨pLut, R_ro, _, _, _, _, hRoSep⟩ := hconf₁.lookup (d := kMixLutDef) (by simp [roLinkMod])
  have hRoLt : img.rodataOff < img.text.size := by
    obtain ⟨m1, m2, hu, _, hm1, _⟩ := sep_iff.mp hRoSep
    have hpIn1 : pLut ∈ kMixLutDef.evalBytes.At pLut := by
      rw [mem_At_iff]; exact ⟨0, by decide, by simp⟩
    have hpInRo : pLut ∈ img.roMemAt base₁ := by
      change pLut ∈ (img.roStateAt base₁).mem
      rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hm1 ▸ hpIn1)
    unfold RoCodeImage.roMemAt RoCodeImage.rodataList RoCodeImage.rodataBytes at hpInRo
    rw [mem_At_iff] at hpInRo; obtain ⟨i, hi, _⟩ := hpInRo
    have hlen : (img.text.extract img.rodataOff img.text.size).data.toList.length =
        img.text.size - img.rodataOff := by
      change (img.text.extract img.rodataOff img.text.size).size = img.text.size - img.rodataOff
      rw [ByteArray.size_extract]; omega
    omega
  let seg₁ : CodeSeg := ⟨base₁, img, hAlign₁, hNoWrap₁, hokSelf⟩
  let span₁ : Nat := ((img.text.size + 4095) / 4096) * 4096
  have hSpanGe : img.text.size ≤ span₁ := by dsimp only [span₁]; omega
  have hSpanMod : span₁ % 4096 = 0 := by dsimp only [span₁]; omega
  have hSpanLt : span₁ < img.text.size + 4096 := by dsimp only [span₁]; omega
  let base₂ : Int64 := Int64.ofNat (0x10000 + span₁)
  have hb₂Nat : base₂.toUInt64.toNat = 0x10000 + span₁ := by
    change (0x10000 + span₁) % 2 ^ 64 = 0x10000 + span₁; omega
  have hAlign₂ : base₂.toUInt64.toNat % 4096 = 0 := by omega
  have hNoWrap₂ : base₂.toUInt64.toNat + img.text.size < 2 ^ 64 := by omega
  let seg₂ : CodeSeg := ⟨base₂, img, hAlign₂, hNoWrap₂, hokSelf⟩
  have hDisj21 : ∀ s ∈ (RoCodeMap.singleton seg₁).segs, seg₂.Disjoint s := by
    intro s hs; simp only [RoCodeMap.singleton, List.mem_singleton] at hs; subst hs
    exact Or.inr (by dsimp only [seg₁, seg₂]; omega)
  let sealPc : Int64 := Int64.ofNat 0x1000
  have hSealOut₁ : RaOutsideImage base₁ img.text.size sealPc :=
    Or.inl (by change 0x1000 < base₁.toUInt64.toNat; omega)
  let m_rest : Mem 64 := ([(0x42 : UInt8)]).At 0x2000#64
  have hDisjTextRest : (img.text.data.toList.At base₁.toBitVec).inter m_rest = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    rw [mem_At_iff] at hk; obtain ⟨i, hi, heq1⟩ := hk.1
    rw [mem_At_iff] at hk; obtain ⟨j, hj, heq2⟩ := hk.2
    have hlen : img.text.data.toList.length = img.text.size := Array.length_toList
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    have hnat1 := congrArg BitVec.toNat heq1; have hnat2 := congrArg BitVec.toNat heq2
    have hb : base₁.toBitVec.toNat = 0x10000 := by decide
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat1 hnat2; omega
  have hDisjRoRest : (img.roMemAt base₁).inter m_rest = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    unfold RoCodeImage.roMemAt RoCodeImage.rodataList RoCodeImage.rodataBytes at hk
    rw [mem_At_iff] at hk; obtain ⟨i, hi, heq1⟩ := hk.1
    rw [mem_At_iff] at hk; obtain ⟨j, hj, heq2⟩ := hk.2
    have hlen : (img.text.extract img.rodataOff img.text.size).data.toList.length =
        img.text.size - img.rodataOff := by
      change (img.text.extract img.rodataOff img.text.size).size = img.text.size - img.rodataOff
      rw [ByteArray.size_extract]; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    have hnat1 := congrArg BitVec.toNat heq1; have hnat2 := congrArg BitVec.toNat heq2
    have hb : base₁.toBitVec.toNat = 0x10000 := by decide
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat1 hnat2; omega
  let dmem₀ : Mem 64 := (img.text.data.toList.At base₁.toBitVec).union m_rest
  let dmem₁ : Mem 64 := (img.roMemAt base₁).union m_rest
  let st₀ : Kraken.MachineState Data := ⟨setDmem d₀ dmem₀, sealPc⟩
  let st₁ : Kraken.MachineState Data := ⟨setDmem d₀ dmem₁, Int64.ofNat 0x3000⟩
  let parse : Data → Option (Int64 × RoCodeImage × Int64 × Data) :=
    fun _ => some (base₁, img, Int64.ofNat 0x3000, d₀)
  have hPre : dmemOf st₀.data =⋆ bytes base₁.toBitVec img.text.data.toList ⋆ Eq m_rest := by
    dsimp only [st₀]; rw [hdmem]
    exact sep_iff.mpr ⟨img.text.data.toList.At base₁.toBitVec, m_rest, rfl, hDisjTextRest, rfl, rfl⟩
  have hPost : dmem₁ =⋆ Eq (img.roMemAt base₁) ⋆ Eq m_rest :=
    sep_iff.mpr ⟨img.roMemAt base₁, m_rest, rfl, hDisjRoRest, rfl, rfl⟩
  have hstep : WxStep execCode (fun off => s!"nx:{off}") dmemOf setDmem sealPc parse
      (RoCodeMap.empty, st₀) (RoCodeMap.singleton seg₁, st₁) :=
    WxStep.sealRX (C := RoCodeMap.empty) (st := st₀) rfl rfl hAlign₁ hNoWrap₁ hSealOut₁ hokSelf
      (fun _ hs => nomatch hs) hPre hPost
  have hCodeRem : (seg₁.base.toBitVec + 0#64) ∉ dmemOf st₁.data :=
    WxStep.wx_code_removed hdmem hstep rfl rfl (off := 0) (by omega)
  have hOut2000 : (0x2000#64 : BitVec 64) ∉ img.text.data.toList.At base₁.toBitVec := by
    intro hm
    have hIn : (0x2000#64 : BitVec 64) ∈ m_rest := by rw [mem_At_iff]; exact ⟨0, by decide, by simp⟩
    exact (ExtHashMap.eq_empty_iff_forall_not_mem.mp hDisjTextRest _)
      (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hm, hIn⟩)
  have hFrame2000 : (dmemOf st₁.data)[0x2000#64]? = some (0x42 : UInt8) := by
    rw [WxStep.sealRX_frame_eq hdmem hstep rfl rfl hOut2000]
    dsimp only [st₀]; rw [hdmem]
    change ((img.text.data.toList.At base₁.toBitVec).union m_rest)[0x2000#64]? = some 0x42
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    have hget : m_rest[0x2000#64]? = some (0x42 : UInt8) := by
      have h0 := get?_At_idx [(0x42 : UInt8)] 0x2000#64 0 (by decide) (by decide)
      simpa [m_rest, ExtHashMap.get?_eq_getElem?] using h0
    rw [hget]; rfl
  have hRoPres : WxRoPreserved dmemOf (RoCodeMap.singleton seg₁) st₁.data :=
    WxStep.roPreserved hdmem hstep (fun _ hs => nomatch hs)
  have hPcNxNat : (Int64.ofNat (0x10000 + img.rodataOff)).toUInt64.toNat =
      0x10000 + img.rodataOff := by
    change (0x10000 + img.rodataOff) % 2 ^ 64 = 0x10000 + img.rodataOff; omega
  refine ⟨hCodePos, hcr, hRoLt, seg₁, seg₂, hDisj21, st₀, st₁, sealPc, parse, hstep,
    hCodeRem, hFrame2000, hRoPres, ?_, ?_, ?_, ?_⟩
  · intro stNx' C'' Q
    have hge : seg₁.base.toUInt64.toNat + seg₁.img.codeSize ≤
        (Int64.ofNat (0x10000 + img.rodataOff)).toUInt64.toNat := by dsimp only [seg₁]; omega
    have hlt : (Int64.ofNat (0x10000 + img.rodataOff)).toUInt64.toNat <
        seg₁.base.toUInt64.toNat + seg₁.img.text.size := by dsimp only [seg₁]; omega
    exact ⟨stepMultiBRoCore_nx_fault (C := RoCodeMap.singleton seg₁) (seg := seg₁)
        List.mem_cons_self hge hlt,
      WxStep.nx_fault (C := RoCodeMap.singleton seg₁) (seg := seg₁)
        List.mem_cons_self hSealOut₁ hge hlt⟩
  · intro sym p hp
    exact RoCodeMap.entryAddr?_cons_mono seg₂ (RoCodeMap.singleton seg₁) hDisj21 hp
  · exact RoCodeMap.roState_cons_extends seg₂ (RoCodeMap.singleton seg₁) hDisj21 roExt
  · exact RoCodeMap.roState_extends_ext ((RoCodeMap.singleton seg₁).cons seg₂ hDisj21) roExt

theorem openExt0_uniq (addBound : Nat) :
    (∀ p ∈ openExt0Of addBound, ∀ q ∈ openExt0Of addBound, p.1.1 = q.1.1 → p.2 = q.2) ∧
    (∀ p ∈ openExt0Of addBound, p.1.1 ∉ openCallerMod.fns.map Fn.name) :=
  ⟨fun p hp q hq _ => by
      simp only [openExt0Of, List.mem_singleton] at hp hq; subst hp hq; rfl,
   fun p hp => by
      simp only [openExt0Of, List.mem_singleton] at hp; subst hp; dsimp only; decide⟩

theorem open_add_fnSpecRo_of {T : Target} [PostPairOkTablesRo T]
    (addCert : LinkedCertTablesRo T openAddMod [] [] [] 0 2048)
    (h : T.mach.Host) (ro : RoState) (kAdd : Nat)
    (hinfAdd : addCert.code.IsInfixAt (T.mach.prog h) kAdd)
    (huniq : T.LabelsUnique h) (hroOk : T.RoAddrOk h ro) :
    T.FnSpecRo h ro "mix_add" (openCallerUnit.bodyEnv ro "mix_add" [i64, i64] [i64])
      (addCert.bound "mix_add") 0 := by
  have hconfEmpty : RoState.Conforms openAddMod ro :=
    ⟨List.nodup_nil, (fun _ h => nomatch h), Eq ro.mem, by simp [openAddMod, rodataMem, emp_sep]⟩
  have hAdd := (addCert.fnSpecRo_of_moduleOkRo h ro roLinkEnv openAddMod_ok hconfEmpty
    kAdd hinfAdd huniq (fun _ hx => nomatch hx)
    ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩ (fun _ hx => nomatch hx)
    (T.TablesOk_nil h) hroOk (f := fnMixAdd) List.mem_cons_self).2
  exact fnSpecRo_of_spec (fun args m Q X hspec => by
    rcases hspec with hEnv | ⟨body, hmem, _⟩
    · exact hEnv
    · simp [openCallerUnit, openCallerMod, fnOpenCall] at hmem) hAdd

theorem open_byteSemRo_spec_of {sem : RoNativeSem} (R : RealizationRo sem openCallerUnit)
    (hExp : "open_ro_call" ∈ R.exports) :
    R.image.Spec sem mixRoDom "open_ro_call" mixRoAbi openRoPost :=
  R.lift hExp openCaller_callSpec

theorem open_cptr_ext_and_fnSpecRoAt_of {T : Target} [PostPairOkTablesRo T]
    (codec : AddrCodec T) {addBound : Nat} {hints : List T.toIsa.Hints}
    (callerCompiled : CompiledRo T (openExt0Of addBound) [] 0 [] openCallerMod.fns hints 2048)
    (callerCert : LinkedCertTablesRo T openCallerMod [] (openExt0Of addBound) [] 0 2048)
    (h : T.mach.Host) (ro : RoState)
    (hinfComp : callerCompiled.code.IsInfixAt (T.mach.prog h) 0)
    (hinfCert : callerCert.code.IsInfixAt (T.mach.prog h) 0)
    (huniq : T.LabelsUnique h) (hroOk : T.RoAddrOk h ro)
    (hconfRo : RoState.Conforms openCallerMod ro)
    (hAddFn : T.FnSpecRo h ro "mix_add"
      (openCallerUnit.bodyEnv ro "mix_add" [i64, i64] [i64]) addBound 0) :
    let pc := codec.toBits (T.mach.labelAddr h "open_ro_call")
    T.FnSpecRo h ro "open_ro_call"
      (openCallerUnit.bodyEnv ro "open_ro_call" [i64, i64] [i64])
      (callerCompiled.bound "open_ro_call") 0 ∧
    FnSpecRoAt T codec h ro pc
      (openCallerUnit.bodyEnv ro "open_ro_call" [i64, i64] [i64])
      (callerCert.bound "open_ro_call") 0 := by
  intro pc
  have hwpMod : ∀ f ∈ openCallerMod.fns, ∀ xs m Q X,
      openCallerUnit.bodyEnv ro f.name f.as f.rs xs m Q X →
      Func.wpRo ro (openCallerUnit.bodyEnv ro) f.body xs m Q X := by
    intro f hf xs m Q X hspec
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hf
    exact (openCallerUnit.bodyEnv_ok.fnsOk ro hconfRo pre f post hsplit).2.2.2 xs m Q X hspec
  have hcptrs : ∀ p ∈ openExt0Of addBound, ∀ (H : T.mach.State → Prop),
      cptr (TargetSafe T codec h H)
        (codec.toBits (T.mach.labelAddr h p.1.1))
        (targetCallPreRo T codec h ro
          (openCallerUnit.bodyEnv ro p.1.1 p.1.2.1 p.1.2.2) p.2 0
          (TargetSafe T codec h H)) := by
    intro p hp H
    simp only [openExt0Of, List.mem_singleton] at hp; subst hp
    exact fnSpecRo_to_targetSafe_cptr codec hAddFn H
  have hextUniq := openExt0_uniq addBound
  have hwfMod : ∀ f ∈ openCallerMod.fns, f.Wf := fun f hf => by
    simp only [openCallerMod, List.mem_singleton] at hf; subst hf; exact fnOpenCall_wf
  have hComp := (compiledRo_fnSpecRo_of_cptr_ext codec callerCompiled
    openCallerMod rfl h ro (openCallerUnit.bodyEnv ro) 0 hinfComp huniq (by decide)
    hwfMod hwpMod hcptrs hextUniq (fun _ hx => nomatch hx) (T.TablesOk_nil h) hroOk
    (f := fnOpenCall) List.mem_cons_self).2
  have hLinked := (linkedCertTablesRo_fnSpecRo_of_cptr_ext codec callerCert
    h ro (openCallerUnit.bodyEnv ro) 0 hinfCert huniq (by decide)
    hwfMod hwpMod hcptrs hextUniq (fun _ hx => nomatch hx) (T.TablesOk_nil h) hroOk
    (f := fnOpenCall) List.mem_cons_self).2
  have hAt : FnSpecRoAt T codec h ro pc
      (openCallerUnit.bodyEnv ro "open_ro_call" [i64, i64] [i64])
      (callerCert.bound "open_ro_call") 0 :=
    cptr_to_fnSpecRoAt codec fun H => fnSpecRo_to_targetSafe_cptr codec hLinked H
  exact ⟨hComp, cptr_to_fnSpecRoAt codec fun H =>
    fnSpecRoAt_to_cptr codec hAt (TargetSafe.closed T codec h H)⟩

end

end LeanQbeTest.T.RoLinkDualCommon
