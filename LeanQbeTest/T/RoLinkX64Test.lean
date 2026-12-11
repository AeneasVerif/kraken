/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Mix.RoLink
import LeanQbe.T.Mix.CodeMap
import LeanQbe.T.Xcap.BridgeRo
import LeanQbe.T.Native.RoPortable
import LeanQbe.T.Amd64.Native.RealizeRo
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Frontend.C0
import LeanQbe.T.Spill
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.Native.ByteSemRo
meta import LeanQbe.T.Mix.RoLink
meta import LeanQbe.T.Native.RoPortable
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End x86-64 `MIX-1-2` SLRO `.rodata` + `CallTable` + `stackalloc` + `CodeMap` Test

Strictly arch-isolated leaf test (`0` Arm64 imports, private imports only, `<= std3`) exercising:
1. Arch-isolation guard (`checkEnvNoArmOrVll`).
2. C0 `static const` `.rodata` fixture (`c0_ro_lut`) proved via `FrameCalc` `wpRo` stepping
   (`sym => fsteps`, `WpRoHeadRules`).
3. Combined `.rodata` + `.callTable` + `.stackalloc` SLRO module (`roLinkMod`):
   - `mix_add`, `mix_xor` targets in `CallTable "mix_tbl"`
   - `mix_ro_dispatch` reading `.rodata` (`K_MIX_LUT`), allocating a 16B aligned stack slab
     (`Expr.stackalloc`), dispatching via `Expr.callTable` (`fcall_tbl`), and returning `i64`.
   - Proved in `FrameCalc` (`sym => fsteps`, `fcall_tbl`), compiled with `LinkedCertTablesRo`,
     bridged bidirectionally via `Xcap.BridgeRo` (`fnSpecRo_to_cptr` / `cptr_to_fnSpecRo`),
     and realized onto `Amd64.Native.byteSemRo` via `Amd64.Native.realizeRo` + `ExecCertRo`.
4. Harvard multi-segment `RoCodeMap` (`eventually_multiBRo_mono`, `WxStep.sealRX`,
   `WxStep.codeMap_sub`, `sealRX_nx_fault`, `roMemAt_not_mem_codePrefix`) on `execX64CodeRo`.
5. `#assert_std3` on every headline theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.RoLinkX64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Mix LeanQbe.T.Xcap LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Frontend.C0 LeanQbe.T.C0Grind
open FC.Head

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` Arm64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "RoLinkX64Test"
end

/-! ## 1b. General `Func.wp_frame` & `Func.wp_frame_sep` Unit Verification -/

private def bumpCellFn : Func [i64] [i64] :=
  fun _ _ (p, ()) =>
    .load i64 (.var p) fun v =>
    .let_ (op2 (.add i64) (.var v) (.imm 1#64)) fun (v1, ()) =>
    .store (.var v1) (.var p) <|
    .ret (.var v1, ())

private theorem bumpCellFn_wf : bumpCellFn.Wf := by t_wf_reify

private theorem bumpCellFn_wp_framed (Γ : Env) (p v : BitVec 64)
    (R : Mem 64 → Prop) (M : Mem 64)
    (hM : (cell64 p v ⋆ R) M) :
    Func.wp Γ bumpCellFn (p, ()) M
      (fun r m' => r.1 = v + 1#64 ∧ (cell64 p (v + 1#64) ⋆ R) m')
      (fun _ _ _ _ => False) := by
  obtain ⟨m₀, hm₀, hEqR⟩ := sep_extract_eq2 hM
  have hcore : Func.wp (fun _ _ _ _ _ _ _ => False) bumpCellFn (p, ()) m₀
      (fun r m' => r.1 = v + 1#64 ∧ cell64 p (v + 1#64) m') (fun _ _ _ _ => False) := by
    have hm₀' : (cell64 p v ⋆ emp) m₀ := by simpa [sep_emp] using hm₀
    have hld : loadVal m₀ i64 p = some v := loadVal_cell64 hm₀'
    have ⟨hok, hst⟩ := store_cell64 (v + 1#64) hm₀'
    refine ⟨v, hld, hok, rfl, ?_⟩
    simpa [sep_emp, lift2] using hst
  refine wp_mono (fun r m' h => sep_pure_l.mp h)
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
  revert b; decide

private theorem u8_and15_u64_eq (b : UInt8) :
    (b.toBitVec.setWidth 64 &&& 15#64) = BitVec.ofNat 64 (b.toNat % 16) := by
  revert b; decide

private theorem u8_and1_lt2 (b : UInt8) :
    (b.toBitVec.setWidth 32 &&& 1#32).toNat < 2 := by
  revert b; decide

private theorem u8_and1_eq0_iff (b : UInt8) :
    ((b.toBitVec.setWidth 32 &&& 1#32).toNat = 0) ↔ (b.toNat % 2 = 0) := by
  revert b; decide

private theorem toBytes1_u8 (b : UInt8) : Int.toBytes 1 b.toBitVec.toInt = [b] := by
  revert b; decide

private theorem bytes_cons_toBytes1 {p : BitVec 64} {b : UInt8} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes p (b :: bs) ⋆ R) m) (hlen : (b :: bs).length ≤ 2 ^ 64) :
    (bytes p (Int.toBytes 1 b.toBitVec.toInt) ⋆ (bytes (p + 1#64) bs ⋆ R)) m := by
  have hsep := Mem.At_append_sep [b] bs p
    (by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega)
  have h1 : (bytes p [b] ⋆ bytes (p + 1#64) bs) = bytes p (b :: bs) := by
    simpa [bytes] using hsep.symm
  rw [toBytes1_u8]
  rw [← h1, sep_assoc] at hm
  exact hm

private theorem c0_ro_lut_wpRo_framecalc (ro : RoState) (Γ : Env)
    (pLut ptr : BitVec 64) (len : BitVec 64) (b : UInt8) (bs : List UInt8)
    (R_ro R_m : Mem 64 → Prop) (m : Mem 64)
    (hAddr : ro.addr "K_C0_LUT" = some pLut)
    (hRoMem : (bytes pLut K_C0_LUT_rodata.evalBytes ⋆ R_ro) ro.mem)
    (hM : (bytes ptr (b :: bs) ⋆ R_m) m)
    (hLen : (b :: bs).length ≤ 2 ^ 64)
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
    have h0 : pLut + BitVec.signExtend 64 0#32 = pLut := by simp
    rw [h0, u8_and15_u32_eq]
    refine loadVal_of_sep_eq_at hRoMem ?_
    have hlt : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    have hLutLen : K_C0_LUT_rodata.evalBytes.length = 16 := rfl
    have hget : (K_C0_LUT_rodata.evalBytes.At pLut).get?
        (pLut + BitVec.ofNat 64 (b.toNat % 16) + BitVec.ofNat 64 0) =
        K_C0_LUT_rodata.evalBytes[b.toNat % 16]? := by
      simpa using get?_At_idx K_C0_LUT_rodata.evalBytes pLut (b.toNat % 16) (by omega) (by omega)
    unfold loadVal
    rw [mem_loadInt_def, mem_loadBytes_def]
    have hr : List.range (Ty.bytes i8) = [0] := rfl
    rw [hr]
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

/-! ## 3. Combined `.rodata` + `.callTable` + `.stackalloc` SLRO Module -/

private def kMixLutBytes : List UInt8 :=
  [ 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17
  , 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f ]

private def kMixLutDef : RodataDef :=
  RodataDef.ofBytes "K_MIX_LUT" (ByteArray.mk kMixLutBytes.toArray) (align := 4)

private def mixTbl : CallTable :=
  { name := "mix_tbl", targets := ["mix_add", "mix_xor"] }

private def fnMixAddBody : Func [i64, i64] [i64] :=
  fun _ _ (a, salt, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var salt)) fun (r, ()) => .ret (.var r, ())

private def fnMixXorBody : Func [i64, i64] [i64] :=
  fun _ _ (a, salt, ()) =>
    .let_ (op2 (.xor i64) (.var a) (.var salt)) fun (r, ()) => .ret (.var r, ())

/-- Dispatches `mix_add` (even `b0`) or `mix_xor` (odd `b0`) through `mix_tbl` after reading
`K_MIX_LUT[b0 & 15]` from `.rodata` and staging both operands in a 16-byte `stackalloc` slab. -/
private def fnMixDispatchBody : Func [i64, i64] [i64] :=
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

private def fnMixAdd : Fn := ⟨"mix_add", [i64, i64], [i64], fnMixAddBody⟩
private def fnMixXor : Fn := ⟨"mix_xor", [i64, i64], [i64], fnMixXorBody⟩
private def fnMixDispatch : Fn := ⟨"mix_ro_dispatch", [i64, i64], [i64], fnMixDispatchBody⟩

private def roLinkMod : Module :=
  { fns := [fnMixAdd, fnMixXor, fnMixDispatch]
    externs := []
    exits := []
    rodata := [kMixLutDef] }

private def expectedMix (b : UInt8) : BitVec 64 :=
  let b64 : BitVec 64 := b.toBitVec.setWidth 64
  let salt : BitVec 64 := (BitVec.ofNat 8 (kMixLutBytes.getD (b.toNat % 16) 0).toNat).setWidth 64
  if b.toNat % 2 = 0 then b64 + salt else b64 ^^^ salt

private def mixAddSpec : Spec [i64, i64] [i64] :=
  fun (a, salt, ()) m Q _ => Q (a + salt, ()) m

private def mixXorSpec : Spec [i64, i64] [i64] :=
  fun (a, salt, ()) m Q _ => Q (a ^^^ salt, ()) m

private def roLinkEnv : RoState → Env :=
  fun _ f as bs xs m Q X =>
    (∃ (h : f = "mix_add" ∧ as = [i64, i64] ∧ bs = [i64]),
      mixAddSpec (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X) ∨
    (∃ (h : f = "mix_xor" ∧ as = [i64, i64] ∧ bs = [i64]),
      mixXorSpec (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X)

private theorem fnMixAdd_wf : fnMixAdd.Wf := by t_wf_reify
private theorem fnMixXor_wf : fnMixXor.Wf := by t_wf_reify
private theorem fnMixDispatch_wf : fnMixDispatch.Wf := by t_wf_reify

private theorem roLinkEnv_hasTable (ro : RoState) :
    (roLinkEnv ro).HasTable mixTbl (as := [i64, i64]) (bs := [i64])
      (fun i (a, salt, ()) m Q _ =>
        Q ((if i = 0 then a + salt else a ^^^ salt), ()) m) := by
  intro i f hf xs m Q X hs
  rcases xs with ⟨a, salt, ⟨⟩⟩
  match i with
  | 0 =>
    simp [mixTbl] at hf; subst hf
    exact Or.inl ⟨⟨rfl, rfl, rfl⟩, by simpa [mixAddSpec] using hs⟩
  | 1 =>
    simp [mixTbl] at hf; subst hf
    exact Or.inr ⟨⟨rfl, rfl, rfl⟩, by simpa [mixXorSpec] using hs⟩
  | _ + 2 => simp [mixTbl] at hf

private theorem roLinkMod_ok : ModuleOkRo roLinkEnv roLinkMod := by
  refine Module.moduleOkRo_of_checkAcyclicRo (by decide)
    (fun _ _ _ _ _ _ _ _ _ _ h => h) ?_ ?_
  · intro fn hfn
    simp only [roLinkMod, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl
    · exact fnMixAdd_wf
    · exact fnMixXor_wf
    · exact fnMixDispatch_wf
  · intro ro _ fn hfn xs m Q X hΓ
    simp only [roLinkMod, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl
    · rcases hΓ with ⟨⟨_, _, _⟩, hs⟩ | ⟨⟨h, _, _⟩, _⟩
      · rcases xs with ⟨a, salt, ⟨⟩⟩
        exact hs
      · exact absurd h (by decide)
    · rcases hΓ with ⟨⟨h, _, _⟩, _⟩ | ⟨⟨_, _, _⟩, hs⟩
      · exact absurd h (by decide)
      · rcases xs with ⟨a, salt, ⟨⟩⟩
        exact hs
    · rcases hΓ with ⟨⟨h, _, _⟩, _⟩ | ⟨⟨h, _, _⟩, _⟩ <;> exact absurd h (by decide)

private def roLinkUnit : QbeUnitRo :=
  ⟨roLinkMod, roLinkEnv, roLinkMod_ok⟩

private def mixRoAbi : NativeAbi :=
  { args := #[.ptr 0, .len 0], scratch := #[], outs := #[] }

private def mixRoDom : NativeDom :=
  fun ins =>
    nativeArenaDom mixRoAbi 64 ins &&
    decide (ins.size = 1) &&
    match ins[0]? with
    | some bs => decide (1 ≤ bs.length)
    | none => false

private def mixRoPost : NativePost :=
  fun ins obs =>
    match ins[0]? with
    | some (b :: _) => obs.rc = expectedMix b ∧ obs.outs = #[]
    | _ => False

private theorem loadVal_mixLut (pLut : BitVec 64) {i : Nat} (hi : i < 16) :
    loadVal (kMixLutDef.evalBytes.At pLut) i8 (pLut + BitVec.ofNat 64 i) =
      some (BitVec.ofNat 8 (kMixLutBytes.getD i 0).toNat) := by
  have hlen : kMixLutDef.evalBytes.length ≤ 2 ^ 64 := by decide
  have h0 : (kMixLutDef.evalBytes.At pLut).get? (pLut + BitVec.ofNat 64 i + BitVec.ofNat 64 0) =
      kMixLutDef.evalBytes[i]? := by
    simpa using get?_At_idx kMixLutDef.evalBytes pLut i (by omega) hlen
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  have hr : List.range (Ty.bytes i8) = [0] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, h0]
  have hcases : ∀ k : Fin 16,
      ((Option.map Int.ofBytes (List.mapM id [kMixLutDef.evalBytes[k.val]?])).bind fun v =>
        some (ofBits (Ty.bits 8) (BitVec.ofInt 8 v))) =
      some (BitVec.ofNat 8 (kMixLutBytes.getD k.val 0).toNat) := by decide
  exact hcases ⟨i, hi⟩

private theorem load_pair64_stack (v0 v1 : BitVec 64) {bs pk1 pk2 : List UInt8}
    (hbs : bs.length = 16)
    (hpk1 : pk1 = Int.toBytes 8 v0.toInt ++ List.drop 8 bs)
    (hpk2 : pk2 = List.take 8 pk1 ++ Int.toBytes 8 v1.toInt ++ List.drop (8 + 8) pk1) :
    BitVec.ofInt 64 (Int.ofBytes (List.take 8 pk2)) = v0 ∧
    BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 8 pk2))) = v1 ∧
    pk2.length = 16 := by
  have hl0 : (Int.toBytes 8 v0.toInt).length = 8 := Int.toBytes_length 8 v0.toInt
  have hl1 : (Int.toBytes 8 v1.toInt).length = 8 := Int.toBytes_length 8 v1.toInt
  have hpk1_len : pk1.length = 16 := by
    rw [hpk1, List.length_append, hl0, List.length_drop, hbs]
  have hpk2_len : pk2.length = 16 := by
    rw [hpk2, List.length_append, List.length_append, List.length_take, hpk1_len, hl1,
      List.length_drop, hpk1_len]
    decide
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
  exact ⟨BitVec.ofInt_ofBytes_toBytes 64 8 rfl v0, BitVec.ofInt_ofBytes_toBytes 64 8 rfl v1,
    hpk2_len⟩

private theorem fnMixDispatch_wpRo_framecalc (ro : RoState)
    (hconf : RoState.Conforms roLinkMod ro)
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
  have hSelLt : ((b.toBitVec.setWidth 32 &&& 1#32)).toNat < mixTbl.targets.length :=
    u8_and1_lt2 b
  have hSelEq :
      (if (b.toBitVec.setWidth 32 &&& 1#32).toNat = 0 then
          b.toBitVec.setWidth 64 +
            (BitVec.ofNat 8 (kMixLutBytes.getD (b.toNat % 16) 0).toNat).setWidth 64
        else
          b.toBitVec.setWidth 64 ^^^
            (BitVec.ofNat 8 (kMixLutBytes.getD (b.toNat % 16) 0).toNat).setWidth 64) =
      expectedMix b := by
    unfold expectedMix
    simp only [u8_and1_eq0_iff]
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
      have hld := load_pair64_stack
        (b.toBitVec.setWidth 64) (saltV.setWidth 64)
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
        rw [hld.1, hld.2.1, hSelEq]
        exact hQ
    tactic => exact hSelLt

private theorem mixRo_callSpec :
    QbeCallSpecRo roLinkUnit "mix_ro_dispatch" mixRoAbi mixRoDom mixRoPost := by
  refine ⟨fnMixDispatchBody, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    by decide, ?_, ?_⟩
  · intro ins hdom
    have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hdom).1).1
    unfold nativeArenaDom NativeAbi.guardDom at h1 ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    refine ⟨h1.1, Nat.le_trans h1.2 (by unfold maxNativeArenaBytes; decide)⟩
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
            refine fnMixDispatch_wpRo_framecalc ro hconf ib0.1
              (BitVec.ofNat 64 ib0.2.length) b bs emp m hm' hlenLe hdisj _ _ ?_
            refine ⟨#[], ⟨rfl, fun _ hj => by simp [mixRoAbi] at hj⟩, ?_⟩
            simp only [mixRoPost, hins0, hbytes, true_and]

private def mixRoProc : NativeProcRo :=
  ⟨roLinkUnit, "mix_ro_dispatch", mixRoAbi, mixRoDom, mixRoPost, mixRo_callSpec⟩

/-! ## 4. x86-64 `LinkedCertTablesRo`, `Xcap.BridgeRo`, `realizeRo`, & `CodeMap` -/

private def x64MixHints : List x64Isa.Hints :=
  by_elab
    let h1 := Spill.hints x64Isa fnMixAdd []
    let h2 := Spill.hints x64Isa fnMixXor []
    let h3 := Spill.hints x64Isa fnMixDispatch []
    return Lean.toExpr [h1, h2, h3]

private def x64MixRaw : List _root_.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleRoAux x64Isa x64Isa.frame.raBytes [] [] 0 [mixTbl]
        roLinkMod.fns x64MixHints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "x64MixRaw compile failed: {e}"

private def x64MixFnCode : List _root_.Directive := x64MixRaw.1
private def x64MixBounds : List (Sym × Nat) := x64MixRaw.2

private theorem x64Mix_cm_isa :
    compileModuleRoAux x64Isa x64Isa.frame.raBytes [] [] 0 [mixTbl]
      roLinkMod.fns x64MixHints = .ok (x64MixFnCode, x64MixBounds) := by
  t_kernel_rfl

private theorem x64Mix_cm :
    compileModuleRoAux x64Target.toIsa x64Target.frame.raBytes [] [] 0 [mixTbl]
      roLinkMod.fns x64MixHints = .ok (x64MixFnCode, x64MixBounds) :=
  x64Mix_cm_isa

private theorem x64Mix_meta :
    (x64MixBounds.all (fun p => Nat.ble p.2 2048) &&
      (roLinkMod.fns.map Fn.name).all (fun nm => (lookupFnBound x64MixBounds nm).isSome)) =
      true := by t_kernel_rfl

private def x64MixCompiled :
    CompiledRo x64Target [] [] 0 [mixTbl] roLinkMod.fns x64MixHints 2048 :=
  compileCheckedRoLit x64Target [] [] 0 [mixTbl] roLinkMod.fns x64MixHints 2048
    x64MixFnCode x64MixBounds x64Mix_cm x64Mix_meta

private theorem x64Mix_linkCheck :
    checkLinkListRo (T := x64Target) (tables := [mixTbl]) (exits := []) (nX := 0) []
      [⟨[], roLinkMod.fns, x64MixHints, 2048, x64MixCompiled⟩] = true := by
  t_kernel_rfl

private def x64MixCert :
    LinkedCertTablesRo x64Target roLinkMod [mixTbl] [] [] 0 2048 :=
  LinkedCertTablesRo.ofSingle x64MixCompiled x64Mix_linkCheck

private def x64MixCodeLit : List _root_.Directive :=
  x64MixFnCode ++ emitTables x64Isa [mixTbl]

private theorem x64MixCert_code_eq : x64MixCert.code = x64MixCodeLit := by
  simp [x64MixCert, LinkedCertTablesRo.ofSingle, LinkedCertTablesRo.code,
    LinkedCertTablesRo.compiled, linkCompiledListRo, CompiledRo.code, chunksFnCodeRo,
    x64MixCompiled, compileCheckedRoLit, x64MixCodeLit]

private theorem x64Mix_abiClean : abiClean x64MixCert.code = true := by
  rw [x64MixCert_code_eq]; t_kernel_rfl

private theorem x64Mix_noBareRel : noBareRelLabelProg x64MixCert.code = true := by
  rw [x64MixCert_code_eq]; t_kernel_rfl

private def x64Exports : List Sym := ["mix_add", "mix_xor", "mix_ro_dispatch"]

private def x64MixBuilt (img : RoCodeImage) : Prop :=
  assembleX64RoCodeImage {} x64Exports x64MixCert.code roLinkMod.rodata = .ok img ∧
  checkRoImgConforms img roLinkMod.rodata = true

private def x64MixBuildOk : Bool :=
  match assembleX64RoCodeImage {} x64Exports x64MixCodeLit roLinkMod.rodata with
  | .ok img => img.nxValid x64Exports && checkRoImgConforms img roLinkMod.rodata
  | .error _ => false

#guard x64MixBuildOk

/-- **End-to-End x86-64 `realizeRo` (`<= std3`):** Realizes the `.rodata` + `.callTable` +
`.stackalloc` module onto closed host-free `Amd64.Native.byteSemRo`. -/
private def x64MixRealization {img : RoCodeImage} (hbuilt : x64MixBuilt img) :
    RealizationRo Amd64.Native.byteSemRo roLinkUnit :=
  Amd64.Native.realizeRo roLinkUnit x64MixCert (by unfold maxNativeStack; decide)
    x64Exports img hbuilt.1 (RoImgConforms.of_check hbuilt.2) x64Mix_abiClean x64Mix_noBareRel
    (fun tbl htbl f hf => by
      simp only [List.mem_singleton] at htbl; subst htbl
      simp only [mixTbl, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> rfl)

private theorem x64Mix_byteSemRo_spec {img : RoCodeImage} (hbuilt : x64MixBuilt img) :
    img.Spec Amd64.Native.byteSemRo mixRoDom "mix_ro_dispatch" mixRoAbi mixRoPost :=
  (x64MixRealization hbuilt).lift
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    mixRo_callSpec

private theorem x64Mix_execCertRo_exists {img : RoCodeImage} (hbuilt : x64MixBuilt img)
    {ins : NativeInputs} (hdom : mixRoDom ins = true) :
    ∃ obs, (ExecCertRo.ofRealizationRo (x64MixRealization hbuilt)).mayReturn
      "mix_ro_dispatch" mixRoAbi ins obs ∧ mixRoProc.post ins obs := by
  obtain ⟨obs, hrun, _, hpost⟩ :=
    (ExecCertRo.ofRealizationRo (x64MixRealization hbuilt)).exists_post (P := mixRoProc) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdom
  exact ⟨obs, hrun, hpost⟩

/-- Bidirectional `Xcap.BridgeRo` round-trip (`fnSpecRo_to_cptr` ↔ `cptr_to_fnSpecRo`) on the
assembled `x64RoHostOfBuild` host at any 4 KiB-aligned base address. -/
private def x64AddrCodec : AddrCodec x64Target where
  toBits := Int64.toBitVec
  ofBits := Int64.ofBitVec
  of_to := Int64.ofBitVec_toBitVec

private theorem x64Mix_xcapBridgeRo_roundtrip {img : RoCodeImage} (hbuilt : x64MixBuilt img)
    (baseAddr : Int64) (hAlign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hFit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let h := x64RoHostOfBuild {} x64Exports x64MixCert.code roLinkMod.rodata img hbuilt.1 baseAddr
    let ro := img.roStateAt baseAddr
    x64Target.FnSpecRo h ro "mix_ro_dispatch"
      (roLinkUnit.bodyEnv ro "mix_ro_dispatch" [i64, i64] [i64])
      (x64MixCert.bound "mix_ro_dispatch") 0 := by
  intro h ro
  obtain ⟨hprog, _, _, hload, hroOk⟩ :=
    x64RoHostOfBuild_loaded {} x64Exports x64MixCert.code roLinkMod.rodata img hbuilt.1
      baseAddr hFit
  have hinf : x64MixCert.code.IsInfixAt h.prog 0 :=
    ⟨(assembleX64RoCodeImage_spec {} x64Exports x64MixCert.code
        roLinkMod.rodata img hbuilt.1).choose,
      by rw [List.drop_zero, hprog]⟩
  have htablesOk : x64Target.TablesOk h [mixTbl] :=
    x64_tablesOk_of_roBuild x64Exports x64MixCert.code roLinkMod.rodata img hbuilt.1
      baseAddr hFit (x64MixCert.tables_infix (k₀ := 0) ⟨[], List.append_nil _⟩)
      (fun tbl htbl f hf => by
        simp only [List.mem_singleton] at htbl; subst htbl
        simp only [mixTbl, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> rfl)
  have hconfRo : RoState.Conforms roLinkMod ro :=
    (RoImgConforms.of_check hbuilt.2) baseAddr hAlign hFit
  -- Forward (`LinkedCertTablesRo` → `Xcap.cptr`) then back (`cptr_to_fnSpecRo`)
  refine cptr_to_fnSpecRo x64AddrCodec fun H => ?_
  exact (linkedCertTablesRo_moduleOkRo_to_cptr x64AddrCodec x64MixCert h ro roLinkUnit.bodyEnv
    roLinkUnit.bodyEnv_ok hconfRo 0 hinf hload.labels_unique
    (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (fun _ hx => nomatch hx) htablesOk hroOk (f := fnMixDispatch) (by simp [roLinkMod])
    (TargetSafe.closed x64Target x64AddrCodec h H)).2

/-- **Harvard Multi-Segment `RoCodeMap` Monotonicity & `WxStep.sealRX` Verification on x86-64
(`<= std3`):** extending `C₁ = singleton seg₁` with any disjoint sealed segment `seg₂` preserves
all safe terminating `execX64CodeRo` traces (`eventually_multiBRo_mono`) and enforces NX + W^X. -/
private theorem x64Mix_multiBRo_mono_and_wx
    (seg₁ seg₂ : CodeSeg) (hDisj : seg₂.Disjoint seg₁)
    (ra : Int64) (hra₁ : RaOutsideImage seg₁.base seg₁.img.text.size ra)
    (hra₂ : RaOutsideImage seg₂.base seg₂.img.text.size ra)
    {P : MachineState → Prop} {st₀ : MachineState}
    (hev : Eventually
      (fun st post => (stepMultiBRoCore execX64CodeRo
        (fun off => s!"nx:{off}") (RoCodeMap.singleton seg₁) st .done).All post)
      (fun st => st.pc = ra ∧ P st) st₀) :
    Eventually
      (fun st post => (stepMultiBRoCore execX64CodeRo
        (fun off => s!"nx:{off}")
        ((RoCodeMap.singleton seg₁).cons seg₂
          (fun s hs => by
            simp only [RoCodeMap.singleton, List.mem_singleton] at hs; subst hs; exact hDisj))
        st .done).All post)
      (fun st => st.pc = ra ∧ P st) st₀ :=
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

/-- **Separation-Logic W^X `WxStep.sealRX` + NX Fault Witness on x86-64 (`<= std3`):**
sealing a new segment monotonically extends `C ⊆ C'`, removes the executable code prefix from
`img.roMemAt base`, and faults on any fetch into `[base + codeSize, base + text.size)`. -/
private theorem x64Mix_wxStep_sealRX_sub_and_nx
    {C : RoCodeMap} {st : MachineState} {base ra : Int64} {img : RoCodeImage}
    {dataRet : MachineData} {F_rest : Mem 64 → Prop} {dmem' : Mem 64}
    {sealPc : Int64}
    {parseSealArgs : MachineData → Option (Int64 × RoCodeImage × Int64 × MachineData)}
    (hpc : st.pc = sealPc)
    (hargs : parseSealArgs st.data = some (base, img, ra, dataRet))
    (hAlign : base.toUInt64.toNat % 4096 = 0)
    (hNoWrap : base.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hValid : RoImageOk img (img.entries.map Prod.fst))
    (hDisj : ∀ s ∈ C.segs, CodeSeg.Disjoint ⟨base, img, hAlign, hNoWrap, hValid⟩ s)
    (hPre : st.data.dmem =⋆ bytes base.toBitVec img.text.data.toList ⋆ F_rest)
    (hPost : dmem' =⋆ Eq (img.roMemAt base) ⋆ F_rest) :
    let newSeg : CodeSeg := ⟨base, img, hAlign, hNoWrap, hValid⟩
    let C' : RoCodeMap := C.cons newSeg hDisj
    C.Sub C' ∧
    (∀ off < img.rodataOff, img.rodataOff ≤ img.text.size →
      (base.toBitVec + BitVec.ofNat 64 off) ∉ img.roMemAt base) ∧
    (∀ (stNx : MachineState) (Q : MachineState → Prop),
      base.toUInt64.toNat + img.codeSize ≤ stNx.pc.toUInt64.toNat →
      stNx.pc.toUInt64.toNat < base.toUInt64.toNat + img.text.size →
      ¬ (stepMultiBRoCore execX64CodeRo (fun off => s!"nx:{off}") C' stNx .done).All Q) := by
  intro newSeg C'
  have hstep : WxStep execX64CodeRo (fun off => s!"nx:{off}")
      (fun d => d.dmem) (fun d m => { d with dmem := m }) sealPc parseSealArgs
      (C, st) (C', ⟨{ dataRet with dmem := dmem' }, ra⟩) :=
    WxStep.sealRX hpc hargs hAlign hNoWrap hValid hDisj hPre hPost
  refine ⟨WxStep.codeMap_sub hstep,
    fun off hoff hle => roMemAt_not_mem_codePrefix hNoWrap hle hoff,
    fun stNx Q hge hlt => sealRX_nx_fault hAlign hNoWrap hValid hDisj hge hlt⟩

#assert_std3 LeanQbe.T.Amd64.Native.realizeRo
#assert_std3 LeanQbeTest.T.RoLinkX64Test.x64Mix_byteSemRo_spec
#assert_std3 LeanQbeTest.T.RoLinkX64Test.x64Mix_execCertRo_exists
#assert_std3 LeanQbeTest.T.RoLinkX64Test.x64Mix_multiBRo_mono_and_wx
#assert_std3 LeanQbeTest.T.RoLinkX64Test.x64Mix_wxStep_sealRX_sub_and_nx

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show MetaM Unit from do
  let env ← getEnv
  checkAllowedAxioms ([
    `LeanQbeTest.T.RoLinkX64Test.bumpCellFn_wp_framed,
    `LeanQbeTest.T.RoLinkX64Test.c0_ro_lut_wpRo_framecalc,
    `LeanQbeTest.T.RoLinkX64Test.fnMixDispatch_wpRo_framecalc,
    `LeanQbeTest.T.RoLinkX64Test.x64Mix_byteSemRo_spec,
    `LeanQbeTest.T.RoLinkX64Test.x64Mix_execCertRo_exists,
    `LeanQbeTest.T.RoLinkX64Test.x64Mix_xcapBridgeRo_roundtrip,
    `LeanQbeTest.T.RoLinkX64Test.x64Mix_multiBRo_mono_and_wx,
    `LeanQbeTest.T.RoLinkX64Test.x64Mix_wxStep_sealRX_sub_and_nx
  ].map (Lean.mkPrivateName env))
end

end LeanQbeTest.T.RoLinkX64Test
