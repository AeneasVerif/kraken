/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Program
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0ProofsRun
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0ProofsDriver
public import LeanQbe.T.Examples.LeanKernel.Accel.Proofs
import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Spec
import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsDecode
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.FlatLemmas

/-!
# Pass-2, Top-Level Emitter WP Proofs & `ModuleOk` (`JitX64.EmitC0ProofsEmit`)

Architecture-free (`0` ISA imports, `framecalc.check true`, `<= std3`):
1. Pass-2 byte-concatenation helpers and FrameCalc WP proof `jit_x64_pass2_wp`.
2. Top-level entrypoint WP proof `jit_x64_emit_lqb0_wp` and
   `emitC0Mod_ok : ModuleOk emitC0Env emitC0_module`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Pass-2 Helpers & `jit_x64_pass2_wp` -/

private theorem validHeaderMod_eq_coreVM'' (progBs : List UInt8) (m : FlatMod0) :
    ValidHeaderMod progBs m ↔ CoreVM.ValidModBytes progBs m := Iff.rfl

private theorem fnWordOffAux_eq_coreVM'' (fns : List FlatFn0) (acc i : Nat) :
    fnWordOffAux fns acc i = CoreVM.fnWordOffAux fns acc i := by
  induction fns generalizing acc i with
  | nil => cases i <;> rfl
  | cons fn rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (acc + 1 + fn.code.length) k

private theorem fnWordOff_eq_coreVM'' (fns : List FlatFn0) (i : Nat) :
    fnWordOff fns i = CoreVM.fnWordOff fns i :=
  fnWordOffAux_eq_coreVM'' fns 2 i

private theorem bytesToNats_eq_coreVM'' (bs : List UInt8) :
    CoreVM.bytesToNats bs = bytesToNats bs := rfl

private theorem opKind_of_gt22'' {op : Nat} (h : 22 < op) :
    opKind op =
      match op - 23 with
      | 0 => .jmp | 1 => .jnz | 2 => .call | 3 => .ret
      | 4 => .checkMem | 5 => .checkDepth | 6 => .trap | _ => .bad := by
  simp only [opKind, nat_ble_false'' (by omega : 2 < op), nat_ble_false'' (by omega : 16 < op),
    nat_ble_false'' (by omega : 19 < op), nat_ble_false'' h]
  rfl

private theorem opKind_load_or_store_of_mem'' {op : Nat} (h : 17 ≤ op ∧ op ≤ 22) :
    opKind op = .load ∨ opKind op = .store := by
  obtain ⟨hl, hs, _⟩ := opKind_cases_mem_call op
  rcases (by omega : op = 17 ∨ op = 18 ∨ op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (hl.mpr (Or.inl rfl))
  · exact Or.inl (hl.mpr (Or.inr (Or.inl rfl)))
  · exact Or.inl (hl.mpr (Or.inr (Or.inr rfl)))
  · exact Or.inr (hs.mpr (Or.inl rfl))
  · exact Or.inr (hs.mpr (Or.inr (Or.inl rfl)))
  · exact Or.inr (hs.mpr (Or.inr (Or.inr rfl)))

private theorem wp_emit_instr_splice {Γ : Env}
    (hEI : Γ.Has "jit_emit_instr" jitEmitInstrSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aOut aPos aW aJ aC : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (A C R : Mem 64 → Prop) (outBs pfx : List UInt8)
    (houtLen : outBs.length < 2 ^ 64)
    (hpos : aPos.val.toNat = pfx.length)
    (hfit : pfx.length +
      (specInstrBytes pfx.length (decodeInstr0 aW.val.toNat) aJ.val.toNat aC.val.toNat).length ≤
      outBs.length)
    (hm : (A ⋆ Eq ((spliceBytes outBs 0 pfx).At aOut.val) ⋆ C ⋆ R) m)
    (hk : ∀ m',
      (A ⋆ Eq ((spliceBytes outBs 0
        (pfx ++ specInstrBytes pfx.length (decodeInstr0 aW.val.toNat)
          aJ.val.toNat aC.val.toNat)).At aOut.val) ⋆ C ⋆ R) m' →
      wp Γ Q X (k (aPos.val + BitVec.ofNat 64
        (specInstrBytes pfx.length (decodeInstr0 aW.val.toNat)
          aJ.val.toNat aC.val.toNat).length, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64])
      "jit_emit_instr" (aOut, aPos, aW, aJ, aC, ()) k) m := by
  have hlenOut : (spliceBytes outBs 0 pfx).length = outBs.length :=
    spliceBytes_length (by omega)
  have hfit' : aPos.val.toNat +
      (specInstrBytes aPos.val.toNat (decodeInstr0 aW.val.toNat) aJ.val.toNat aC.val.toNat).length ≤
      (spliceBytes outBs 0 pfx).length := by
    rw [hlenOut, hpos]; exact hfit
  refine wp_call_jit_emit_instr hEI (spliceBytes outBs 0 pfx) _
    (by omega) hfit' (sep_focus_2_of_3 hm) fun m' hm' => ?_
  rw [hpos, ← Nat.zero_add pfx.length,
    spliceBytes_spliceBytes (by rw [Nat.zero_add]; exact hfit), Nat.zero_add] at hm'
  exact by rw [hpos]; exact hk m' (sep_unfocus_2_of_3 hm')

private theorem decodeInstr0_29 : decodeInstr0 29 = mkTrap := rfl
private theorem decodeInstr0_28 : decodeInstr0 28 = mkSfiCheckDepth := rfl

private theorem decodeInstr0_imm_bv64 (w : BitVec 64) :
    (w >>> 32).toNat = (decodeInstr0 w.toNat).imm := by
  rw [bv64_lshr32_toNat']; rfl

private theorem decodeInstr0_mkSfiCheckMem (w : BitVec 64) :
    decodeInstr0 ((27#64 ||| ((w >>> 16 &&& 0xFF#64) <<< 16#64) |||
      (BitVec.ofNat 64 (memOpWidth (w &&& 0xFF#64).toNat) <<< 32#64)).toNat) =
      mkSfiCheckMem (decodeInstr0 w.toNat).src1 (memOpWidth (decodeInstr0 w.toNat).op) := by
  let mw := memOpWidth (w &&& 0xFF#64).toNat
  have hmw : mw < 16 := by dsimp only [mw, memOpWidth]; split <;> decide
  let s1 := w >>> 16 &&& 0xFF#64
  have hs1Lt : s1.toNat < 256 := by
    dsimp only [s1]
    rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  let mwBv := BitVec.ofNat 64 mw
  have hmwBv : mwBv.toNat = mw := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h12 : (27#64 ||| (s1 <<< 16#64)).toNat = 27 + 2 ^ 16 * s1.toNat := by
    change (27#64 ||| (s1 <<< 16)).toNat = _
    rw [Wnf.toNat_or_shiftLeft 27#64 s1 16 (by decide) (by omega)]; rfl
  have h123 : ((27#64 ||| (s1 <<< 16#64)) ||| (mwBv <<< 32#64)).toNat =
      27 + 65536 * s1.toNat + 4294967296 * mw := by
    change (_ ||| (mwBv <<< 32)).toNat = _
    rw [Wnf.toNat_or_shiftLeft _ mwBv 32 (by rw [h12]; omega) (by rw [hmwBv]; omega), h12, hmwBv]
  have hs1Nat : s1.toNat = (Nat.shiftRight w.toNat 16) % 256 := bv64_shr16_u8_toNat' w
  have hmNat : mw = memOpWidth (w.toNat % 256) := by
    dsimp only [mw]; rw [show (w &&& 0xFF#64).toNat = w.toNat % 256 from bv64_and_u8_toNat' w]
  dsimp only [decodeInstr0, mkSfiCheckMem, mkInstr0, opSfiCheckMem]
  rw [h123, ← hs1Nat, ← hmNat]
  have hsr : ∀ x k, Nat.shiftRight x k = x / 2 ^ k := fun x k => Nat.shiftRight_eq_div_pow x k
  rw [hsr _ 8, hsr _ 16, hsr _ 24, hsr _ 32]
  have hf0 : (27 + 65536 * s1.toNat + 4294967296 * mw) % 256 = 27 := by omega
  have hf1 : (27 + 65536 * s1.toNat + 4294967296 * mw) / 2 ^ 8 % 256 = 0 := by
    rw [show (2 : Nat) ^ 8 = 256 from rfl]; omega
  have hf2 : (27 + 65536 * s1.toNat + 4294967296 * mw) / 2 ^ 16 % 256 = s1.toNat := by
    rw [show (2 : Nat) ^ 16 = 65536 from rfl]; omega
  have hf3 : (27 + 65536 * s1.toNat + 4294967296 * mw) / 2 ^ 24 % 256 = 0 := by
    rw [show (2 : Nat) ^ 24 = 16777216 from rfl]; omega
  have hf4 : (27 + 65536 * s1.toNat + 4294967296 * mw) / 2 ^ 32 % u32Mod = mw := by
    rw [show (2 : Nat) ^ 32 = 4294967296 from rfl]; dsimp only [u32Mod]; omega
  rw [hf0, hf1, hf2, hf3, hf4]

private theorem instrValidRaw_call_imm_lt {fns : List FlatFn0} {fn : FlatFn0} {ins : Instr0}
    (hv : instrValidRaw fns fn ins = true) (h25 : ins.op = 25) :
    ins.imm < fns.length := by
  have hk : opKind ins.op = .call := by rw [opKind_of_gt22'' (by omega), h25]; rfl
  rw [instrValidRaw, hk] at hv
  dsimp only at hv
  by_cases hble : Nat.ble (ins.dst + 1) fn.numRegs = true
  · simp only [hble, ↓reduceIte] at hv
    cases hget : getFn? fns ins.imm with
    | none => simp [hget] at hv
    | some _ => exact CoreVM.getFn?_lt_length hget
  · have hbf : Nat.ble (ins.dst + 1) fn.numRegs = false := Bool.eq_false_iff.mpr hble
    simp [hbf] at hv

private theorem instrValidRaw_jump_imm_lt' {fns : List FlatFn0} {fn : FlatFn0} {ins : Instr0}
    (hv : instrValidRaw fns fn ins = true) (hj : ins.op = 23 ∨ ins.op = 24) :
    ins.imm < fn.code.length := by
  rcases hj with h23 | h24
  · rw [instrValidRaw, opKind_of_gt22'' (by omega), h23] at hv
    exact Nat.ble_eq.mp hv
  · rw [instrValidRaw, opKind_of_gt22'' (by omega), h24] at hv
    have h' : Nat.ble (ins.src1 + 1) fn.numRegs = true ∧
        Nat.ble (ins.imm + 1) fn.code.length = true := by
      simpa [Bool.and_eq_true] using hv
    exact Nat.ble_eq.mp h'.2

private theorem codeOkAux_instrValidRaw {fns : List FlatFn0} {fn : FlatFn0} :
    ∀ (base : Nat) (code : List Instr0) (pc : Nat) (ins : Instr0),
      codeOkAux fns fn base code = true →
      code[pc]? = some ins → instrValidRaw fns fn ins = true
  | _, [], _, _, _, h => by simp at h
  | base, x :: rest, 0, ins, hok, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [codeOkAux, Bool.and_eq_true] at hok
    exact hok.1.1.1
  | base, _ :: rest, pc + 1, ins, hok, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [codeOkAux, Bool.and_eq_true] at hok
    exact codeOkAux_instrValidRaw (base + 1) rest pc ins hok.2 h

private theorem fnsOkBool_fnOkBool {allFns : List FlatFn0} :
    ∀ (fns : List FlatFn0), fnsOkBool allFns fns = true →
      ∀ fn, fn ∈ fns → fnOkBool allFns fn = true
  | [], _, fn, hmem => by simp at hmem
  | f :: rest, hok, fn, hmem => by
    simp only [fnsOkBool, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hok.1
    · exact fnsOkBool_fnOkBool rest hok.2 fn hmem'

private theorem moduleOkBool_instrValidRaw {p : FlatMod0} (hm : moduleOkBool p = true)
    {fi pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hfn : getFn? p.fns fi = some fn) (hins : getInstr? fn.code pc = some ins) :
    instrValidRaw p.fns fn ins = true := by
  simp only [moduleOkBool, Bool.and_eq_true] at hm
  have hfnEl : p.fns[fi]? = some fn := (getFn?_eq_getElem? p.fns fi).symm.trans hfn
  have hfnMem : fn ∈ p.fns := List.mem_of_getElem? hfnEl
  have hfnOk := fnsOkBool_fnOkBool p.fns hm.2 fn hfnMem
  simp only [fnOkBool, Bool.and_eq_true] at hfnOk
  have hinsEl : fn.code[pc]? = some ins := (getInstr?_eq_getElem? fn.code pc).symm.trans hins
  exact codeOkAux_instrValidRaw 0 fn.code pc ins hfnOk.2 hinsEl

private theorem opKind_eq_jmp_iff (op : Nat) : opKind op = .jmp ↔ op = 23 := by
  constructor
  · intro hk
    by_cases hgt : 22 < op
    · rw [opKind_of_gt22'' hgt] at hk
      rcases (by omega : op = 23 ∨ op = 24 ∨ op ≥ 25) with h | h | h
      · exact h
      · simp [h] at hk
      · obtain ⟨k, hk'⟩ : ∃ k, op - 23 = k + 2 := ⟨op - 25, by omega⟩
        rw [hk'] at hk; rcases k with _ | _ | _ | _ | _ | _ <;> simp at hk
    · rcases (by omega : op ≤ 2 ∨ (3 ≤ op ∧ op ≤ 16) ∨ (17 ≤ op ∧ op ≤ 22)) with h | h | h
      · rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2) with h | h | h <;> simp [opKind, h] at hk
      · simp [opKind, nat_ble_false'' (by omega : 2 < op), Nat.ble_eq.mpr h.2] at hk
      · exact absurd (opKind_load_or_store_of_mem'' h) (by simp [hk])
  · rintro rfl; rfl

private theorem opKind_eq_jnz_iff (op : Nat) : opKind op = .jnz ↔ op = 24 := by
  constructor
  · intro hk
    by_cases hgt : 22 < op
    · rw [opKind_of_gt22'' hgt] at hk
      rcases (by omega : op = 23 ∨ op = 24 ∨ op ≥ 25) with h | h | h
      · simp [h] at hk
      · exact h
      · obtain ⟨k, hk'⟩ : ∃ k, op - 23 = k + 2 := ⟨op - 25, by omega⟩
        rw [hk'] at hk; rcases k with _ | _ | _ | _ | _ | _ <;> simp at hk
    · rcases (by omega : op ≤ 2 ∨ (3 ≤ op ∧ op ≤ 16) ∨ (17 ≤ op ∧ op ≤ 22)) with h | h | h
      · rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2) with h | h | h <;> simp [opKind, h] at hk
      · simp [opKind, nat_ble_false'' (by omega : 2 < op), Nat.ble_eq.mpr h.2] at hk
      · exact absurd (opKind_load_or_store_of_mem'' h) (by simp [hk])
  · rintro rfl; rfl

private theorem specInstrBytes_congr_tgts (cur : Nat) (ins : Instr0)
    {j1 j2 c1 c2 : Nat}
    (hj : (ins.op = 23 ∨ ins.op = 24) → j1 = j2)
    (hc : ins.op = 25 → c1 = c2) :
    specInstrBytes cur ins j1 c1 = specInstrBytes cur ins j2 c2 := by
  dsimp only [specInstrBytes]
  by_cases h23 : ins.op = 23
  · rw [opKind_of_gt22'' (by omega), h23]; simp [hj (Or.inl h23)]
  · by_cases h24 : ins.op = 24
    · rw [opKind_of_gt22'' (by omega), h24]; simp [hj (Or.inr h24)]
    · by_cases h25 : ins.op = 25
      · rw [opKind_of_gt22'' (by omega), h25]; simp [hc h25]
      · obtain ⟨_, _, hcall⟩ := opKind_cases_mem_call ins.op
        cases hk : opKind ins.op with
        | jmp => exact absurd ((opKind_eq_jmp_iff ins.op).mp hk) h23
        | jnz => exact absurd ((opKind_eq_jnz_iff ins.op).mp hk) h24
        | call => exact absurd (hcall.mp hk) h25
        | _ => rfl

private theorem specLowerCodeBytes_append (m : FlatMod0) (fi cur : Nat)
    (c1 c2 : List Instr0) :
    specLowerCodeBytes m fi cur (c1 ++ c2) =
      specLowerCodeBytes m fi cur c1 ++
        specLowerCodeBytes m fi (cur + codeBytesSpec c1) c2 := by
  induction c1 generalizing cur with
  | nil => simp [specLowerCodeBytes, codeBytesSpec]
  | cons ins rest ih =>
    simp only [List.cons_append, specLowerCodeBytes, codeBytesSpec, ih,
      List.append_assoc, Nat.add_assoc]

private theorem pass2_take_fns_off (fns : List FlatFn0) (acc i : Nat) (hi : i ≤ fns.length) :
    acc + fnsBytesSpec (fns.take i) = fnStartOffAuxSpec acc fns i := by
  induction fns generalizing acc i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  | cons f r ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [List.take_succ_cons, fnsBytesSpec, fnStartOffAuxSpec]
      rw [← ih (acc + fnBytesSpec f) j (by simp at hi; omega)]; omega

private theorem specLowerFnsBytes_take_succ (m : FlatMod0) {fi : Nat} {fn : FlatFn0}
    (hfn : getFn? m.fns fi = some fn) :
    specLowerFnsBytes m 0 jitEntryStubBytesSpec (m.fns.take (fi + 1)) =
      specLowerFnsBytes m 0 jitEntryStubBytesSpec (m.fns.take fi) ++
        specLowerFnBytes m fi (fnStartOffSpec m fi) fn := by
  have hlt : fi < m.fns.length := CoreVM.getFn?_lt_length hfn
  have hel : m.fns[fi]? = some fn := (getFn?_eq_getElem? m.fns fi).symm.trans hfn
  have htake : m.fns.take (fi + 1) = m.fns.take fi ++ [fn] := by
    rw [List.take_succ_eq_append_getElem hlt, (List.getElem?_eq_some_iff.mp hel).2]
  rw [htake]
  have aux : ∀ (fns1 fns2 : List FlatFn0) (k cur : Nat),
      specLowerFnsBytes m k cur (fns1 ++ fns2) =
        specLowerFnsBytes m k cur fns1 ++
          specLowerFnsBytes m (k + fns1.length) (cur + fnsBytesSpec fns1) fns2 := by
    intro fns1 fns2 k cur
    induction fns1 generalizing k cur with
    | nil => simp [specLowerFnsBytes, fnsBytesSpec]
    | cons f r ih =>
      simp only [List.cons_append, specLowerFnsBytes, fnsBytesSpec, List.length_cons, ih,
        List.append_assoc, Nat.add_assoc, show k + (r.length + 1) = k + 1 + r.length by omega]
  rw [aux]
  have htakeLen : (m.fns.take fi).length = fi := List.length_take_of_le (Nat.le_of_lt hlt)
  rw [Nat.zero_add, htakeLen, pass2_take_fns_off m.fns jitEntryStubBytesSpec fi (Nat.le_of_lt hlt)]
  simp [specLowerFnsBytes, fnStartOffSpec]

private theorem specLowerCodeBytes_raw_take_succ (m : FlatMod0) {fi pc : Nat}
    {fn : FlatFn0} {ins : Instr0} (hpc : pc < fn.code.length)
    (hins : getInstr? fn.code pc = some ins) (cur0 : Nat) :
    specLowerCodeBytes m fi cur0 (fn.code.take (pc + 1)) =
      specLowerCodeBytes m fi cur0 (fn.code.take pc) ++
        specInstrBytes (cur0 + codeBytesSpec (fn.code.take pc)) ins
          (instrStartOffSpec m fi ins.imm) (fnStartOffSpec m ins.imm) := by
  have hel : fn.code[pc]? = some ins := (getInstr?_eq_getElem? fn.code pc).symm.trans hins
  rw [List.take_succ_eq_append_getElem hpc, (List.getElem?_eq_some_iff.mp hel).2,
    specLowerCodeBytes_append]
  simp [specLowerCodeBytes]

private theorem emitChunkSeq_singleton' (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat)
    (ins : Instr0) : emitChunkSeq fns fn pm [ins] = emitInstr fns fn pm ins := by
  have h1 := wrapCodeAux_eq_emitChunkSeq fns fn pm [ins]
  have h2 : wrapCodeAux fns fn pm [ins] = emitInstr fns fn pm ins ++ [mkTrap] := rfl
  exact List.append_cancel_right (h1.symm.trans h2)

private theorem specLowerCodeBytes_wrap_take_succ {p : FlatMod0} (hhdr : headerOk p = true)
    (hm : moduleOkBool p = false) {fi pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hfn : getFn? p.fns fi = some fn) (hpc : pc < fn.code.length)
    (hins : getInstr? fn.code pc = some ins) :
    let m := sfiWrap p
    let cur0 := fnStartOffSpec m fi + fnPrologueBytesSpec fn
    let pm := pcMap p.fns fn
    specLowerCodeBytes m fi cur0 (emitChunkSeq p.fns fn pm (fn.code.take (pc + 1))) =
      specLowerCodeBytes m fi cur0 (emitChunkSeq p.fns fn pm (fn.code.take pc)) ++
        specLowerCodeBytes m fi (instrStartOffSpec m fi (nthNat pm pc))
          (emitInstr p.fns fn pm ins) := by
  intro m cur0 pm
  have hel : fn.code[pc]? = some ins := (getInstr?_eq_getElem? fn.code pc).symm.trans hins
  have htake : fn.code.take (pc + 1) = fn.code.take pc ++ [ins] := by
    rw [List.take_succ_eq_append_getElem hpc, (List.getElem?_eq_some_iff.mp hel).2]
  rw [htake, emitChunkSeq_append, specLowerCodeBytes_append, emitChunkSeq_singleton']
  have hoff := pcOffsetAuxSpec_emitChunkSeq_take p.fns fn pm cur0 fn.code pc (Nat.le_of_lt hpc)
  have hfnW : getFn? m.fns fi = some (wrapFn p.fns fn) := by
    dsimp only [m]; rw [getFn?_sfiWrap hhdr, hfn]; simp [hm]
  have hoff' : instrStartOffSpec m fi (nthNat pm pc) =
      cur0 + codeBytesSpec (emitChunkSeq p.fns fn pm (fn.code.take pc)) := by
    dsimp only [instrStartOffSpec]
    rw [hfnW]
    exact hoff.trans (by simp [cur0, fnPrologueBytesSpec, pm])
  rw [hoff']

private theorem specLowerCodeBytes_wrap_end {p : FlatMod0} (hhdr : headerOk p = true)
    (hm : moduleOkBool p = false) {fi : Nat} {fn : FlatFn0}
    (hfn : getFn? p.fns fi = some fn) :
    let m := sfiWrap p
    let cur0 := fnStartOffSpec m fi + fnPrologueBytesSpec fn
    let pm := pcMap p.fns fn
    specLowerCodeBytes m fi cur0 (wrapFn p.fns fn).code =
      specLowerCodeBytes m fi cur0 (emitChunkSeq p.fns fn pm (fn.code.take fn.code.length)) ++
        specInstrBytes (instrStartOffSpec m fi (nthNat pm fn.code.length)) mkTrap 0 0 := by
  intro m cur0 pm
  dsimp only [wrapFn]
  rw [wrapCodeAux_eq_emitChunkSeq, specLowerCodeBytes_append]
  have hoff := pcOffsetAuxSpec_emitChunkSeq_take p.fns fn pm cur0 fn.code fn.code.length
    (Nat.le_refl _)
  rw [List.take_length] at hoff
  have hfnW : getFn? m.fns fi = some (wrapFn p.fns fn) := by
    dsimp only [m]; rw [getFn?_sfiWrap hhdr, hfn]; simp [hm]
  have hoff' : instrStartOffSpec m fi (nthNat pm fn.code.length) =
      cur0 + codeBytesSpec (emitChunkSeq p.fns fn pm fn.code) := by
    dsimp only [instrStartOffSpec]
    rw [hfnW]
    exact hoff.trans (by simp [cur0, fnPrologueBytesSpec, pm])
  rw [hoff']
  have hlhs : specLowerCodeBytes m fi cur0 (emitChunkSeq p.fns fn pm fn.code) =
      specLowerCodeBytes m fi cur0 (emitChunkSeq p.fns fn pm (fn.code.take fn.code.length)) := by
    rw [List.take_length]
  rw [hlhs]
  have htrp : specLowerCodeBytes m fi (cur0 + codeBytesSpec (emitChunkSeq p.fns fn pm fn.code))
      [mkTrap] =
      specInstrBytes (cur0 + codeBytesSpec (emitChunkSeq p.fns fn pm fn.code)) mkTrap 0 0 := rfl
  rw [htrp, ← hoff']

private theorem pass2_raw_step_bytes (p : FlatMod0) (fi cur : Nat) (wBv jtgt ctgt : BitVec 64)
    {ins : Instr0} (hdec : decodeInstr0 wBv.toNat = ins)
    (hj : (ins.op = 23 ∨ ins.op = 24) → jtgt.toNat = instrStartOffSpec (sfiWrap p) fi ins.imm)
    (hc : ins.op = 25 → ctgt.toNat = fnStartOffSpec (sfiWrap p) ins.imm) :
    specInstrBytes cur (decodeInstr0 wBv.toNat) jtgt.toNat ctgt.toNat =
      specInstrBytes cur ins (instrStartOffSpec (sfiWrap p) fi ins.imm)
        (fnStartOffSpec (sfiWrap p) ins.imm) := by
  rw [hdec]
  exact specInstrBytes_congr_tgts cur ins hj hc

private theorem pass2_call_target {progBs : List UInt8} {p : FlatMod0}
    {workWs : List (BitVec 64)} {totalW wBv : BitVec 64} {fn : FlatFn0} {ins : Instr0}
    (hv : ValidHeaderMod progBs p) (hp1 : Pass1WorkOk p (progBs.length / 8) workWs)
    (htwNat : totalW.toNat = progBs.length / 8)
    (htotLt : totalBytesSpec (sfiWrap p) < 2 ^ 40)
    (hImmEq : (wBv >>> 32).toNat = ins.imm)
    (hiv : instrValidRaw p.fns fn ins = true) (h25 : ins.op = 25) :
    1 + totalW.toNat + ins.imm < workWs.length ∧
    (1#64 + totalW + (wBv >>> 32)).toNat = 1 + totalW.toNat + ins.imm ∧
    (workWs[1 + totalW.toNat + ins.imm]?.getD 0#64).toNat =
      fnStartOffSpec (sfiWrap p) ins.imm := by
  have hltFn := instrValidRaw_call_imm_lt hiv h25
  have htwFn := fnsLen_le_totalW hv
  have hltW : 1 + totalW.toNat + ins.imm < workWs.length := by have := hp1.1; omega
  have hlenLt := ((validHeaderMod_eq_coreVM'' progBs p).mp hv |> CoreVM.validModBytes_props).1
  have htwLt : totalW.toNat < maxArenaLen := by
    rw [htwNat]; dsimp only [maxArenaLen] at hlenLt ⊢; omega
  have hidxTo : (1#64 + totalW + (wBv >>> 32)).toNat = 1 + totalW.toNat + ins.imm := by
    have ha : totalW.toNat < 2 ^ 64 := by dsimp only [maxArenaLen] at htwLt; omega
    have hm : 1 + totalW.toNat < 2 ^ 64 := by dsimp only [maxArenaLen] at htwLt; omega
    have hltWs : 1 + totalW.toNat + ins.imm < 2 ^ 64 := by dsimp only [maxArenaLen] at htwLt; omega
    rw [BitVec.toNat_add, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      hImmEq, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hltWs]
  have hwsEq := hp1.2.1 ins.imm hltFn
  rw [← htwNat] at hwsEq
  have hnat : (workWs[1 + totalW.toNat + ins.imm]?.getD 0#64).toNat =
      fnStartOffSpec (sfiWrap p) ins.imm := by
    rw [hwsEq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans
      (Nat.lt_of_le_of_lt (fnStartOffAuxSpec_le_total _ _ _)
        (by dsimp only [totalBytesSpec] at htotLt; omega)) (by decide))
  exact ⟨hltW, hidxTo, hnat⟩

private theorem pass2_jump_target {progBs : List UInt8} {p : FlatMod0}
    {workWs : List (BitVec 64)} {codeStart wBv : BitVec 64} {fi : Nat} {fn : FlatFn0}
    {ins : Instr0}
    (hv : ValidHeaderMod progBs p) (hp1 : Pass1WorkOk p (progBs.length / 8) workWs)
    (hfn : getFn? p.fns fi = some fn)
    (hcsEq : codeStart.toNat = fnWordOff p.fns fi + 1)
    (htotLt : totalBytesSpec (sfiWrap p) < 2 ^ 40)
    (hImmEq : (wBv >>> 32).toNat = ins.imm)
    (hiv : instrValidRaw p.fns fn ins = true) (hj : ins.op = 23 ∨ ins.op = 24) :
    1 + fnWordOff p.fns fi + 1 + ins.imm < workWs.length ∧
    (1#64 + codeStart + (wBv >>> 32)).toNat = 1 + fnWordOff p.fns fi + 1 + ins.imm ∧
    (workWs[1 + fnWordOff p.fns fi + 1 + ins.imm]?.getD 0#64).toNat =
      instrStartOffSpec (sfiWrap p) fi
        (if moduleOkBool p = true then ins.imm else nthNat (pcMap p.fns fn) ins.imm) := by
  have hv' := (validHeaderMod_eq_coreVM'' progBs p).mp hv
  have hoffLe := (CoreVM.validModBytes_fn_props hv' hfn).2.2.1
  rw [← fnWordOff_eq_coreVM''] at hoffLe
  have hlenLt := (CoreVM.validModBytes_props hv').1
  have hltTgt := instrValidRaw_jump_imm_lt' hiv hj
  obtain ⟨tIns, htIns⟩ := CoreVM.getInstr?_exists_of_lt hltTgt
  have hltW : 1 + fnWordOff p.fns fi + 1 + ins.imm < workWs.length := by
    have := hp1.1; omega
  have hidxTo : (1#64 + codeStart + (wBv >>> 32)).toNat =
      1 + fnWordOff p.fns fi + 1 + ins.imm := by
    have ha : 1 + (fnWordOff p.fns fi + 1) < 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
    have hb : 1 + fnWordOff p.fns fi + 1 + ins.imm < 2 ^ 64 := by
      dsimp only [maxArenaLen] at hlenLt; omega
    rw [BitVec.toNat_add, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      hcsEq, hImmEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]; omega
  have hwsEq := hp1.2.2 fi fn ins.imm tIns hfn htIns
  dsimp only at hwsEq
  have hltTot : instrStartOffSpec (sfiWrap p) fi
      (if moduleOkBool p = true then ins.imm else nthNat (pcMap p.fns fn) ins.imm) < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (instrStartOffSpec_le_total _ _ _) htotLt) (by decide)
  have hnat : (workWs[1 + fnWordOff p.fns fi + 1 + ins.imm]?.getD 0#64).toNat =
      instrStartOffSpec (sfiWrap p) fi
        (if moduleOkBool p = true then ins.imm else nthNat (pcMap p.fns fn) ins.imm) := by
    rw [hwsEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltTot]
  exact ⟨hltW, hidxTo, hnat⟩

private theorem pass2_wrap_call_bytes (p : FlatMod0) (fi pos : Nat)
    (fn : FlatFn0) (ins : Instr0) (hiv : instrValidRaw p.fns fn ins = true)
    (h25 : ins.op = 25) :
    specLowerCodeBytes (sfiWrap p) fi pos (emitInstr p.fns fn (pcMap p.fns fn) ins) =
      specInstrBytes pos mkSfiCheckDepth 0 0 ++
      specInstrBytes (pos + 10) ins 0 (fnStartOffSpec (sfiWrap p) ins.imm) := by
  have hk : opKind ins.op = .call := by rw [opKind_of_gt22'' (by omega), h25]; rfl
  simp only [emitInstr, hiv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk,
    specLowerCodeBytes, List.append_nil]
  have hl : instrBytesSpec mkSfiCheckDepth = 10 := rfl
  rw [hl]
  exact congrArg (specInstrBytes pos mkSfiCheckDepth 0 0 ++ ·)
    (specInstrBytes_congr_tgts _ ins (fun hj => by rcases hj with h | h <;> omega) (fun _ => rfl))

private theorem pass2_wrap_mem_bytes (p : FlatMod0) (fi pos : Nat)
    (fn : FlatFn0) (ins : Instr0) (hiv : instrValidRaw p.fns fn ins = true)
    (hMem : 17 ≤ ins.op ∧ ins.op ≤ 22) :
    let cm := mkSfiCheckMem ins.src1 (memOpWidth ins.op)
    specLowerCodeBytes (sfiWrap p) fi pos (emitInstr p.fns fn (pcMap p.fns fn) ins) =
      specInstrBytes pos cm 0 0 ++ specInstrBytes (pos + instrBytesSpec cm) ins 0 0 := by
  rcases opKind_load_or_store_of_mem'' hMem with hk | hk <;>
    simp only [emitInstr, hiv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk,
      specLowerCodeBytes, List.append_nil] <;>
    exact congrArg (_ ++ ·) (specInstrBytes_congr_tgts _ ins (fun hj => by
      rcases hj with h | h <;> omega) (fun hc => by omega))

private theorem pass2_wrap_other_bytes (p : FlatMod0) (fi pos : Nat)
    (fn : FlatFn0) (ins : Instr0) (jtgt : Nat)
    (hiv : instrValidRaw p.fns fn ins = true)
    (hNotMem : ¬ (17 ≤ ins.op ∧ ins.op ≤ 22)) (h25 : ins.op ≠ 25)
    (hj : (ins.op = 23 ∨ ins.op = 24) →
      jtgt = instrStartOffSpec (sfiWrap p) fi (nthNat (pcMap p.fns fn) ins.imm)) :
    specLowerCodeBytes (sfiWrap p) fi pos (emitInstr p.fns fn (pcMap p.fns fn) ins) =
      specInstrBytes pos ins jtgt 0 := by
  have hnotL : opKind ins.op ≠ .load := fun h =>
    hNotMem (by have := (opKind_cases_mem_call ins.op).1.mp h; omega)
  have hnotS : opKind ins.op ≠ .store := fun h =>
    hNotMem (by have := (opKind_cases_mem_call ins.op).2.1.mp h; omega)
  have hnotC : opKind ins.op ≠ .call := fun h =>
    h25 ((opKind_cases_mem_call ins.op).2.2.mp h)
  dsimp only [emitInstr]
  simp only [hiv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hk : opKind ins.op with
  | load => exact absurd hk hnotL
  | store => exact absurd hk hnotS
  | call => exact absurd hk hnotC
  | jmp =>
    have h23 := (opKind_eq_jmp_iff ins.op).mp hk
    simp only [specLowerCodeBytes, List.append_nil, specInstrBytes, hk, hj (Or.inl h23)]
  | jnz =>
    have h24 := (opKind_eq_jnz_iff ins.op).mp hk
    simp only [specLowerCodeBytes, List.append_nil, specInstrBytes, hk, hj (Or.inr h24)]
  | _ =>
    simp only [specLowerCodeBytes, List.append_nil]
    exact specInstrBytes_congr_tgts _ ins
      (fun hj' => by
        rcases hj' with h | h <;> rw [opKind_of_gt22'' (by omega), h] at hk <;> cases hk)
      (fun hc => absurd hc h25)

private theorem pass2_bv_add2 {pos : BitVec 64} {a b target bound : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hstep : pos.toNat + a + b = target) (hle : target ≤ bound) (hbd : bound < 2 ^ 40) :
    (pos + BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat = target := by
  have h1 : (pos + BitVec.ofNat 64 a).toNat = pos.toNat + a := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, hstep]
  exact Nat.mod_eq_of_lt (by omega)

private def pass2WrapPc (p : FlatMod0) (fn : FlatFn0) (pc : Nat) : Nat :=
  if moduleOkBool p = true then pc else nthNat (pcMap p.fns fn) pc

private def pass2OuterPfx (p : FlatMod0) (fi : Nat) : List UInt8 :=
  specEntryStubBytes (sfiWrap p).maxDepth ++
    specLowerFnsBytes (sfiWrap p) 0 jitEntryStubBytesSpec ((sfiWrap p).fns.take fi)

private def pass2InnerCode (p : FlatMod0) (fn : FlatFn0) (pc : Nat) : List Instr0 :=
  if moduleOkBool p = true then fn.code.take pc
  else emitChunkSeq p.fns fn (pcMap p.fns fn) (fn.code.take pc)

private def pass2InnerPfx (p : FlatMod0) (fi : Nat) (fn : FlatFn0) (pc : Nat) : List UInt8 :=
  pass2OuterPfx p fi ++ specFnPrologueBytes fn.numArgs fn.numRegs ++
    specLowerCodeBytes (sfiWrap p) fi
      (fnStartOffSpec (sfiWrap p) fi + fnPrologueBytesSpec fn) (pass2InnerCode p fn pc)

private theorem pass2OuterPfx_zero (p : FlatMod0) :
    pass2OuterPfx p 0 = specEntryStubBytes (sfiWrap p).maxDepth := by
  simp [pass2OuterPfx, specLowerFnsBytes]

private theorem pass2OuterPfx_len {p : FlatMod0} (hhdr : headerOk p = true)
    {fi : Nat} (hfi : fi ≤ p.fns.length) :
    (pass2OuterPfx p fi).length = fnStartOffSpec (sfiWrap p) fi := by
  dsimp only [pass2OuterPfx]
  rw [List.length_append, specEntryStubBytes_length, specLowerFnsBytes_length]
  exact pass2_take_fns_off (sfiWrap p).fns jitEntryStubBytesSpec fi
    (by rw [sfiWrap_fns_length hhdr]; exact hfi)

private theorem pass2OuterPfx_end {p : FlatMod0} (hhdr : headerOk p = true) :
    pass2OuterPfx p p.fns.length = specLowerModBytes (sfiWrap p) := by
  dsimp only [pass2OuterPfx, specLowerModBytes]
  rw [← sfiWrap_fns_length hhdr, List.take_length]

private theorem pass2InnerPfx_zero (p : FlatMod0) (fi : Nat) (fn : FlatFn0) :
    pass2InnerPfx p fi fn 0 = pass2OuterPfx p fi ++ specFnPrologueBytes fn.numArgs fn.numRegs := by
  have hnil : pass2InnerCode p fn 0 = [] := by
    by_cases hmod : moduleOkBool p = true
    · simp [pass2InnerCode, hmod]
    · simp only [pass2InnerCode, hmod, Bool.false_eq_true, ↓reduceIte, List.take_zero]
      exact List.append_cancel_right (wrapCodeAux_eq_emitChunkSeq p.fns fn (pcMap p.fns fn) []).symm
  simp [pass2InnerPfx, hnil, specLowerCodeBytes]

private theorem pass2InnerPfx_len {p : FlatMod0} (hhdr : headerOk p = true)
    {fi : Nat} (hfi : fi ≤ p.fns.length) {fn : FlatFn0} (hfn : getFn? p.fns fi = some fn)
    {pc : Nat} (hpc : pc ≤ fn.code.length) :
    (pass2InnerPfx p fi fn pc).length = instrStartOffSpec (sfiWrap p) fi (pass2WrapPc p fn pc) := by
  dsimp only [pass2InnerPfx, pass2InnerCode, pass2WrapPc]
  rw [List.length_append, List.length_append, pass2OuterPfx_len hhdr hfi,
    specFnPrologueBytes_length, specLowerCodeBytes_length]
  by_cases hmod : moduleOkBool p = true
  · simp only [hmod, ↓reduceIte]
    have hsw : sfiWrap p = p := by simp [sfiWrap, hmod]
    dsimp only [instrStartOffSpec]; rw [hsw, hfn]
    exact (pcOffsetAuxSpec_take _ fn.code pc hpc).symm
  · simp only [hmod]
    have hoff := pcOffsetAuxSpec_emitChunkSeq_take p.fns fn (pcMap p.fns fn)
      (fnStartOffSpec (sfiWrap p) fi + fnPrologueBytesSpec fn) fn.code pc hpc
    have hfnW : getFn? (sfiWrap p).fns fi = some (wrapFn p.fns fn) := by
      rw [getFn?_sfiWrap hhdr, hfn]; simp [hmod]
    dsimp only [instrStartOffSpec]; rw [hfnW]
    exact hoff.symm

private theorem pass2InnerPfx_step_raw {p : FlatMod0} (hmod : moduleOkBool p = true)
    {fi pc : Nat} {fn : FlatFn0} {ins : Instr0} (hpc : pc < fn.code.length)
    (hins : getInstr? fn.code pc = some ins) :
    pass2InnerPfx p fi fn pc ++
      specInstrBytes (fnStartOffSpec (sfiWrap p) fi + fnPrologueBytesSpec fn +
        codeBytesSpec (fn.code.take pc)) ins
        (instrStartOffSpec (sfiWrap p) fi ins.imm) (fnStartOffSpec (sfiWrap p) ins.imm) =
      pass2InnerPfx p fi fn (pc + 1) := by
  dsimp only [pass2InnerPfx, pass2InnerCode]
  simp only [hmod, ↓reduceIte, List.append_assoc]
  rw [← specLowerCodeBytes_raw_take_succ (sfiWrap p) hpc hins]

private theorem pass2InnerPfx_step_wrap {p : FlatMod0} (hhdr : headerOk p = true)
    (hmod : moduleOkBool p = false) {fi pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hfn : getFn? p.fns fi = some fn) (hpc : pc < fn.code.length)
    (hins : getInstr? fn.code pc = some ins) (chunk : List UInt8)
    (hch : chunk = specLowerCodeBytes (sfiWrap p) fi
      (instrStartOffSpec (sfiWrap p) fi (nthNat (pcMap p.fns fn) pc))
      (emitInstr p.fns fn (pcMap p.fns fn) ins)) :
    pass2InnerPfx p fi fn pc ++ chunk = pass2InnerPfx p fi fn (pc + 1) := by
  dsimp only [pass2InnerPfx, pass2InnerCode]
  simp only [hmod, Bool.false_eq_true, ↓reduceIte, hch, List.append_assoc]
  rw [← specLowerCodeBytes_wrap_take_succ hhdr hmod hfn hpc hins]

private theorem pass2OuterPfx_succ_raw {p : FlatMod0} (hhdr : headerOk p = true)
    (hmod : moduleOkBool p = true) {fi : Nat} {fn : FlatFn0}
    (hfn : getFn? p.fns fi = some fn) :
    pass2OuterPfx p (fi + 1) = pass2InnerPfx p fi fn fn.code.length := by
  dsimp only [pass2OuterPfx, pass2InnerPfx, pass2InnerCode]
  simp only [hmod, ↓reduceIte, List.take_length]
  have hfnW : getFn? (sfiWrap p).fns fi = some fn := by
    rw [getFn?_sfiWrap hhdr, hfn]; simp [hmod]
  rw [specLowerFnsBytes_take_succ (sfiWrap p) hfnW, List.append_assoc, specLowerFnBytes]
  simp [fnPrologueBytesSpec]

private theorem pass2OuterPfx_succ_wrap {p : FlatMod0} (hhdr : headerOk p = true)
    (hmod : moduleOkBool p = false) {fi : Nat} {fn : FlatFn0}
    (hfn : getFn? p.fns fi = some fn) :
    pass2OuterPfx p (fi + 1) = pass2InnerPfx p fi fn fn.code.length ++
      specInstrBytes (instrStartOffSpec (sfiWrap p) fi (nthNat (pcMap p.fns fn) fn.code.length))
        (decodeInstr0 29) 0 0 := by
  dsimp only [pass2OuterPfx, pass2InnerPfx, pass2InnerCode]
  simp only [hmod, Bool.false_eq_true, ↓reduceIte]
  have hfnW : getFn? (sfiWrap p).fns fi = some (wrapFn p.fns fn) := by
    rw [getFn?_sfiWrap hhdr, hfn]; simp [hmod]
  rw [specLowerFnsBytes_take_succ (sfiWrap p) hfnW, List.append_assoc, specLowerFnBytes,
    decodeInstr0_29, List.append_assoc, ← specLowerCodeBytes_wrap_end hhdr hmod hfn]
  simp [wrapFn, fnPrologueBytesSpec]

private theorem pass2_emit1_step {Γ : Env}
    (hEI : Γ.Has "jit_emit_instr" jitEmitInstrSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aOut aPos aW aJ aC : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (modPtr outPtr workPtr : BitVec 64)
    (progBs outBs pfx nextPfx : List UInt8) (workWs : List (BitVec 64)) (R : Mem 64 → Prop)
    (houtLen : outBs.length < 2 ^ 64)
    (hOutEq : aOut.val = outPtr) (hPos : aPos.val.toNat = pfx.length)
    (hNext : nextPfx = pfx ++
      specInstrBytes pfx.length (decodeInstr0 aW.val.toNat) aJ.val.toNat aC.val.toNat)
    (hfit : nextPfx.length ≤ outBs.length)
    (hm : (Eq (progBs.At modPtr) ⋆ Eq ((spliceBytes outBs 0 pfx).At outPtr) ⋆
      array64 workPtr workWs ⋆ R) m)
    (hk : ∀ (posNext : BitVec 64) m',
      posNext.toNat = nextPfx.length →
      (Eq (progBs.At modPtr) ⋆ Eq ((spliceBytes outBs 0 nextPfx).At outPtr) ⋆
        array64 workPtr workWs ⋆ R) m' →
      wp Γ Q X (k (posNext, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64])
      "jit_emit_instr" (aOut, aPos, aW, aJ, aC, ()) k) m := by
  have hlt1 : (specInstrBytes pfx.length (decodeInstr0 aW.val.toNat)
      aJ.val.toNat aC.val.toNat).length < 2 ^ 64 := by
    rw [specInstrBytes_length]
    exact Nat.lt_of_le_of_lt (instrBytesSpec_le_90 _) (by decide)
  have hfit' : pfx.length +
      (specInstrBytes pfx.length (decodeInstr0 aW.val.toNat) aJ.val.toNat aC.val.toNat).length ≤
      outBs.length := by
    have := congrArg List.length hNext; rw [List.length_append] at this; omega
  have hm0 : (Eq (progBs.At modPtr) ⋆ Eq ((spliceBytes outBs 0 pfx).At aOut.val) ⋆
      array64 workPtr workWs ⋆ R) m := by rwa [hOutEq]
  refine wp_emit_instr_splice hEI _ _ _ outBs pfx houtLen hPos hfit' hm0 fun m' hm' => ?_
  have hpN : (aPos.val + BitVec.ofNat 64 (specInstrBytes pfx.length
      (decodeInstr0 aW.val.toNat) aJ.val.toNat aC.val.toNat).length).toNat = nextPfx.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hPos, Nat.mod_eq_of_lt hlt1]
    have := congrArg List.length hNext; rw [List.length_append] at this
    rw [← this]; exact Nat.mod_eq_of_lt (by omega)
  refine hk _ m' hpN ?_
  rw [hOutEq, ← hNext] at hm'; exact hm'

private theorem pass2InnerPfx_le_out {p : FlatMod0} {fi pc : Nat} {fn : FlatFn0}
    (hhdr : headerOk p = true) (hfi : fi ≤ p.fns.length) (hfn : getFn? p.fns fi = some fn)
    (hpc : pc ≤ fn.code.length) {outLen : Nat}
    (hout : (specLowerModBytes (sfiWrap p)).length ≤ outLen) :
    (pass2InnerPfx p fi fn pc).length ≤ outLen := by
  rw [pass2InnerPfx_len hhdr hfi hfn hpc]
  rw [specLowerModBytes_length] at hout
  exact Nat.le_trans (instrStartOffSpec_le_total (sfiWrap p) fi _) hout

private theorem pass2_inner_init_pos {p : FlatMod0} {fi : Nat} {fn : FlatFn0}
    (hhdr : headerOk p = true) (hfn : getFn? p.fns fi = some fn)
    {pos : BitVec 64} (hposEq : pos.toNat = fnStartOffSpec (sfiWrap p) fi)
    (hproLe : fnStartOffSpec (sfiWrap p) fi + fnPrologueBytesSpec fn ≤ totalBytesSpec (sfiWrap p))
    (htotLt : totalBytesSpec (sfiWrap p) < 2 ^ 40) :
    (pos + BitVec.ofNat 64 (specFnPrologueBytes fn.numArgs fn.numRegs).length).toNat =
      instrStartOffSpec (sfiWrap p) fi (pass2WrapPc p fn 0) := by
  have h1 : 38 + slotDispBytesSpec fn.numArgs < 2 ^ 64 := by
    have := slotDispBytesSpec_le_4 fn.numArgs; omega
  rw [BitVec.toNat_add, hposEq, BitVec.toNat_ofNat, specFnPrologueBytes_length,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by dsimp only [fnPrologueBytesSpec] at hproLe ⊢; omega)]
  by_cases hmod : moduleOkBool p = true
  · simp only [pass2WrapPc, hmod, ↓reduceIte]
    exact (instrStartOffSpec_raw_zero hmod hfn).symm
  · have hmodF := Bool.eq_false_iff.mpr hmod
    simp only [pass2WrapPc, hmodF, Bool.false_eq_true, ↓reduceIte]
    exact (instrStartOffSpec_wrap_zero hhdr hmodF hfn).symm

private theorem pass2_instr_props (wBv : BitVec 64) {ins : Instr0}
    (hwDec : decodeInstr0 wBv.toNat = ins) :
    (wBv &&& 0xFF).toNat = ins.op ∧ (wBv >>> 32).toNat = ins.imm ∧
    ((wBv &&& 0xFF = 23#64) ∨ (wBv &&& 0xFF = 24#64) ↔ ins.op = 23 ∨ ins.op = 24) := by
  have hop : (wBv &&& 0xFF).toNat = ins.op := by rw [← hwDec]; exact bv64_and_u8_toNat' wBv
  refine ⟨hop, by rw [← hwDec]; exact decodeInstr0_imm_bv64 wBv, ?_⟩
  rw [← hop]; constructor <;> rintro (h | h)
  · exact Or.inl (by rw [h]; decide)
  · exact Or.inr (by rw [h]; decide)
  · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  · exact Or.inr (BitVec.eq_of_toNat_eq (by rw [h]; rfl))

private theorem pass2_raw_step_next {p : FlatMod0} (hmod : moduleOkBool p = true)
    {fi pc : Nat} (hfiLe : fi ≤ p.fns.length) {fn : FlatFn0} (hfn : getFn? p.fns fi = some fn)
    (hpcLe : pc ≤ fn.code.length) (hpcLt : pc < fn.code.length) {ins : Instr0}
    (hins : getInstr? fn.code pc = some ins) {posIn wBv jtgt ctgt : BitVec 64}
    (hwDec : decodeInstr0 wBv.toNat = ins)
    (hPfxLenEq : (pass2InnerPfx p fi fn pc).length = posIn.toNat)
    (hposInEq : posIn.toNat = instrStartOffSpec (sfiWrap p) fi (pass2WrapPc p fn pc))
    (hjEq : ins.op = 23 ∨ ins.op = 24 → jtgt.toNat = instrStartOffSpec (sfiWrap p) fi ins.imm)
    (hcEq : ins.op = 25 → ctgt.toNat = fnStartOffSpec (sfiWrap p) ins.imm) :
    pass2InnerPfx p fi fn (pc + 1) = pass2InnerPfx p fi fn pc ++
      specInstrBytes (pass2InnerPfx p fi fn pc).length (decodeInstr0 wBv.toNat)
        jtgt.toNat ctgt.toNat := by
  have _ := hfiLe
  have hposR : (pass2InnerPfx p fi fn pc).length =
      fnStartOffSpec (sfiWrap p) fi + fnPrologueBytesSpec fn + codeBytesSpec (fn.code.take pc) := by
    rw [hPfxLenEq, hposInEq]; dsimp only [pass2WrapPc]; simp only [hmod, ↓reduceIte]
    have hsw : sfiWrap p = p := by simp [sfiWrap, hmod]
    dsimp only [instrStartOffSpec]; rw [hsw, hfn]; exact pcOffsetAuxSpec_take _ fn.code pc hpcLe
  rw [hposR, pass2_raw_step_bytes p fi _ wBv jtgt ctgt hwDec hjEq hcEq]
  exact (pass2InnerPfx_step_raw hmod hpcLt hins).symm

private theorem pass2_mod_props {progBs outBs : List UInt8} {p : FlatMod0} {totalW : BitVec 64}
    (hv : ValidHeaderMod progBs p) (htw : totalW = BitVec.ofNat 64 (progBs.length / 8))
    (hfit : (specLowerModBytes (sfiWrap p)).length ≤ outBs.length) :
    progBs.length < maxArenaLen ∧ progBs.length ≤ 2 ^ 64 ∧ 2 ≤ progBs.length / 8 ∧
    p.fns.length < u32Mod ∧ totalW.toNat = progBs.length / 8 ∧
    (specLowerModBytes (sfiWrap p)).length = totalBytesSpec (sfiWrap p) ∧
    totalBytesSpec (sfiWrap p) < 2 ^ 40 ∧ (sfiWrap p).maxDepth = p.maxDepth ∧
    (sfiWrap p).fns.length = p.fns.length ∧ jitEntryStubBytesSpec ≤ outBs.length := by
  have hhdr : headerOk p = true := hv.2.2
  have hv' := (validHeaderMod_eq_coreVM'' progBs p).mp hv
  have hvp := CoreVM.validModBytes_props hv'
  have hlenLt : progBs.length < maxArenaLen := hvp.1
  have hfitProg : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  have htwLt : progBs.length / 8 < 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  have htwNat : totalW.toNat = progBs.length / 8 := by
    rw [htw, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt htwLt
  have hmodLen : (specLowerModBytes (sfiWrap p)).length = totalBytesSpec (sfiWrap p) :=
    specLowerModBytes_length (sfiWrap p)
  have hsfiMax : (sfiWrap p).maxDepth = p.maxDepth := by
    by_cases hmod : moduleOkBool p = true <;> simp [sfiWrap, hmod, hhdr, wrapMod0]
  have hstubFit : jitEntryStubBytesSpec ≤ outBs.length := by
    have : jitEntryStubBytesSpec ≤ totalBytesSpec (sfiWrap p) := by
      dsimp only [totalBytesSpec]; omega
    omega
  exact ⟨hlenLt, hfitProg, hvp.2.2.1, hvp.2.2.2.2.2.2.2.2.1, htwNat, hmodLen,
    totalBytesSpec_sfiWrap_lt_2_40 hv, hsfiMax, sfiWrap_fns_length hhdr, hstubFit⟩

private theorem pass2_fn_props {outBs : List UInt8} {p : FlatMod0} {fi w : Nat}
    {fn : FlatFn0} {hdrBv wordIdx : BitVec 64}
    (hhdr : headerOk p = true) (hfn : getFn? p.fns fi = some fn)
    (hhdrDef : hdrBv.toNat = w)
    (hna : w % 256 = fn.numArgs)
    (hnr : Nat.shiftRight w 8 % 256 = fn.numRegs)
    (hcl : Nat.shiftRight w 32 % u32Mod = fn.code.length)
    (hwiEq : wordIdx.toNat = fnWordOff p.fns fi)
    (hoffLt : fnWordOff p.fns fi + 1 < 2 ^ 64)
    (hfit : (specLowerModBytes (sfiWrap p)).length ≤ outBs.length)
    (hOuterPfxLen : (pass2OuterPfx p fi).length = fnStartOffSpec (sfiWrap p) fi) :
    (hdrBv &&& 0xFF).toNat = fn.numArgs ∧
    (hdrBv >>> 8 &&& 0xFF).toNat = fn.numRegs ∧
    (hdrBv >>> 32).toNat = fn.code.length ∧
    fnStartOffSpec (sfiWrap p) fi + fnPrologueBytesSpec fn ≤ totalBytesSpec (sfiWrap p) ∧
    0 + (pass2OuterPfx p fi).length + (specFnPrologueBytes fn.numArgs fn.numRegs).length ≤
      outBs.length ∧
    (wordIdx + 1#64).toNat = fnWordOff p.fns fi + 1 := by
  have hnaVal : (hdrBv &&& 0xFF).toNat = fn.numArgs := by
    rw [bv64_and_u8_toNat', hhdrDef]; exact hna
  have hnrVal : (hdrBv >>> 8 &&& 0xFF).toNat = fn.numRegs := by
    rw [bv64_shr8_u8_toNat', hhdrDef]; exact hnr
  have hclVal : (hdrBv >>> 32).toNat = fn.code.length := by
    rw [bv64_lshr32_toNat', hhdrDef]; exact hcl
  have hproLe := fnStartOffSpec_add_prologue_le_total hhdr hfn
  have hspFit : 0 + (pass2OuterPfx p fi).length +
      (specFnPrologueBytes fn.numArgs fn.numRegs).length ≤ outBs.length := by
    rw [Nat.zero_add, hOuterPfxLen, specFnPrologueBytes_length]
    rw [specLowerModBytes_length] at hfit
    dsimp only [fnPrologueBytesSpec] at hproLe; omega
  have hcsEq : (wordIdx + 1#64).toNat = fnWordOff p.fns fi + 1 := by
    rw [BitVec.toNat_add, hwiEq, show (1#64 : BitVec 64).toNat = 1 from rfl]
    exact Nat.mod_eq_of_lt hoffLt
  exact ⟨hnaVal, hnrVal, hclVal, hproLe, hspFit, hcsEq⟩

private theorem pass2_wrap_hfit1 {p : FlatMod0} {fi pc : Nat} {fn : FlatFn0} {ins : Instr0}
    {outBs pfx1 : List UInt8}
    (hhdr : headerOk p = true) (hmodF : moduleOkBool p = false)
    (hfiLe : fi ≤ p.fns.length) (hfn : getFn? p.fns fi = some fn)
    (hpcLt : pc < fn.code.length) (hins : getInstr? fn.code pc = some ins)
    (hfit : (specLowerModBytes (sfiWrap p)).length ≤ outBs.length)
    (hcurW : instrStartOffSpec (sfiWrap p) fi (nthNat (pcMap p.fns fn) pc) =
      (pass2InnerPfx p fi fn pc).length)
    (hle : pfx1.length ≤ (pass2InnerPfx p fi fn pc).length +
      (specLowerCodeBytes (sfiWrap p) fi (pass2InnerPfx p fi fn pc).length
        (emitInstr p.fns fn (pcMap p.fns fn) ins)).length) :
    pfx1.length ≤ outBs.length := by
  have hstep := pass2InnerPfx_step_wrap hhdr hmodF hfn hpcLt hins _ (by rw [hcurW])
  have hlen := congrArg List.length hstep
  rw [List.length_append] at hlen
  have hleOut := pass2InnerPfx_le_out hhdr hfiLe hfn (by omega : pc + 1 ≤ fn.code.length) hfit
  omega

private theorem pass2_wrap_call_next {p : FlatMod0} {fi pc : Nat} {fn : FlatFn0} {ins : Instr0}
    {wBv : BitVec 64} {ctgt : Nat}
    (hhdr : headerOk p = true) (hmodF : moduleOkBool p = false)
    (hfn : getFn? p.fns fi = some fn) (hpcLt : pc < fn.code.length)
    (hins : getInstr? fn.code pc = some ins) (hwDec : decodeInstr0 wBv.toNat = ins)
    (hvalid : instrValidRaw p.fns fn ins = true) (h25 : ins.op = 25)
    (hcurW : instrStartOffSpec (sfiWrap p) fi (nthNat (pcMap p.fns fn) pc) =
      (pass2InnerPfx p fi fn pc).length)
    (hctgt : ctgt = fnStartOffSpec (sfiWrap p) ins.imm) :
    pass2InnerPfx p fi fn (pc + 1) =
      (pass2InnerPfx p fi fn pc ++
        specInstrBytes (pass2InnerPfx p fi fn pc).length (decodeInstr0 28) 0 0) ++
      specInstrBytes (pass2InnerPfx p fi fn pc ++
        specInstrBytes (pass2InnerPfx p fi fn pc).length (decodeInstr0 28) 0 0).length
        (decodeInstr0 wBv.toNat) 0 ctgt := by
  have hemit := pass2_wrap_call_bytes p fi (pass2InnerPfx p fi fn pc).length fn ins hvalid h25
  rw [List.append_assoc]
  refine (pass2InnerPfx_step_wrap hhdr hmodF hfn hpcLt hins _ (by
    rw [hcurW, List.length_append, decodeInstr0_28, hwDec, hctgt, specInstrBytes_length,
      show instrBytesSpec mkSfiCheckDepth = 10 from rfl]
    exact hemit.symm)).symm

theorem jit_x64_pass2_wp (Γ : Env)
    (hLoad : Γ.Has "jit_load_le64" jitLoadLe64Spec)
    (hES : Γ.Has "jit_emit_entry_stub" jitEmitEntryStubSpec)
    (hFP : Γ.Has "jit_emit_fn_prologue" jitEmitFnPrologueSpec)
    (hEI : Γ.Has "jit_emit_instr" jitEmitInstrSpec)
    (hIV : Γ.Has "jit_instr_valid_raw" jitInstrValidRawSpec)
    (hMW : Γ.Has "jit_mem_width" jitMemWidthSpec) :
    ∀ xs m Q X, jitX64Pass2Spec xs m Q X →
      Func.wp Γ jit_x64_pass2_body xs m Q X := by
  rintro ⟨modPtr, totalW, wrapMode, outPtr, workPtr, ⟨⟩⟩ mem Q X
    ⟨progBs, p, outBs, workWs, R, hv, htw, hwm, hp1, htot, houtLen, hfit, hwBound, hm, hQ⟩
  unfold Func.wp jit_x64_pass2_body
  have hhdr : headerOk p = true := hv.2.2
  have hv' := (validHeaderMod_eq_coreVM'' progBs p).mp hv
  have hvp := CoreVM.validModBytes_props hv'
  obtain ⟨hlenLt, hfitProg, hge2, hnf32, htwNat, hmodLen, htotLt, hsfiMax, hsfiFnsLen, hstubFit⟩ :=
    pass2_mod_props hv htw hfit
  refine wp_call_jit_load_le64 hLoad progBs (Eq (outBs.At outPtr) ⋆ array64 workPtr workWs ⋆ R)
    modPtr 0 rfl (by simp) hfitProg (by omega) (sep_focus_1_of_3 hm) fun w0 hw0 => ?_
  c0_hfast_nogrp_nobound
  refine wp_call_jit_load_le64 hLoad progBs (Eq (outBs.At outPtr) ⋆ array64 workPtr workWs ⋆ R)
    modPtr 8 rfl (by decide) hfitProg (by omega) (sep_focus_1_of_3 hm) fun w1 hw1 => ?_
  c0_hfast_nogrp_nobound
  have hnfEq : (w0 >>> 32).toNat = p.fns.length := by
    rw [bv64_lshr32_toNat', hw0, ← bytesToNats_eq_coreVM'']; exact hvp.2.2.2.2.1
  have hmdEq : (w1 >>> 32).toNat = (sfiWrap p).maxDepth := by
    rw [bv64_lshr32_toNat', hw1, ← bytesToNats_eq_coreVM'', hsfiMax]; exact hvp.2.2.2.2.2.2.1
  refine wp_call_jit_emit_entry_stub hES outBs
    ((Eq (progBs.At modPtr) ⋆ array64 workPtr workWs) ⋆ R) houtLen hstubFit
    (sep_focus_2_of_3 hm) fun mStub hmStub => ?_
  c0_hfast_nogrp_nobound
  have hmStubUn := sep_unfocus_2_of_3 hmStub
  rw [Arg.val, hmdEq] at hmStubUn
  let InvOut : Tup Val [i64, i64, i64] → Mem 64 → Prop := fun (pos, wordIdx, fi, ()) m' =>
    fi.toNat ≤ p.fns.length ∧ wordIdx.toNat = fnWordOff p.fns fi.toNat ∧
    pos.toNat = fnStartOffSpec (sfiWrap p) fi.toNat ∧
    (Eq (progBs.At modPtr) ⋆ Eq ((spliceBytes outBs 0 (pass2OuterPfx p fi.toNat)).At outPtr) ⋆
      array64 workPtr workWs ⋆ R) m'
  refine wp_loop_inv InvOut (fun (_, _, fi, ()) _ => p.fns.length - fi.toNat)
    (fun J hJ => ?_) (fun J (pos, wordIdx, fi, ()) m' hInv ih => ?_)
  · apply hJ; refine ⟨Nat.zero_le _, ?_, ?_, ?_⟩
    · dsimp only [Arg.val]
      rw [show (2 : BitVec 64).toNat = 2 from rfl, show (0 : BitVec 64).toNat = 0 from rfl,
        fnWordOff_eq_coreVM'', CoreVM.fnWordOff_zero]
    · dsimp only [Arg.val]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), show (0 : BitVec 64).toNat = 0 from rfl]
      dsimp only [fnStartOffSpec]; cases (sfiWrap p).fns <;> rfl
    · simpa [pass2OuterPfx_zero] using hmStubUn
  · rcases hInv with ⟨hfiLe, hwiEq, hposEq, hm1⟩
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    · have hfiLt : fi.toNat < p.fns.length := by
        have hc : fi.toNat < (w0 >>> 32).toNat := by clear InvOut ih hposEq hwiEq; assumption
        omega
      obtain ⟨fn, hfn⟩ := CoreVM.getFn?_exists_of_lt hfiLt
      obtain ⟨hnaNr, hnrMax, hoffLe, hna, hnr, hcl, hcode⟩ := CoreVM.validModBytes_fn_props hv' hfn
      rw [← fnWordOff_eq_coreVM''] at hoffLe hna hnr hcl hcode
      rw [bytesToNats_eq_coreVM''] at hna hnr hcl hcode
      have hnr64 : fn.numRegs < 2 ^ 64 := by dsimp only [maxRegs] at hnrMax; omega
      have hcl64 : fn.code.length < 2 ^ 64 := by omega
      have hOuterPfxLen := pass2OuterPfx_len hhdr hfiLe
      have hbd8 : 8 * fnWordOff p.fns fi.toNat + 8 ≤ progBs.length := by omega
      refine wp_call_jit_load_le64 hLoad progBs
        (Eq ((spliceBytes outBs 0 (pass2OuterPfx p fi.toNat)).At outPtr) ⋆
          array64 workPtr workWs ⋆ R)
        modPtr (8 * fnWordOff p.fns fi.toNat) rfl (bv64_mul8_toNat hwiEq (by omega))
        hfitProg hbd8 (sep_focus_1_of_3 hm1) fun hdrBv hhdrDef => ?_
      c0_hfast_nogrp_nobound
      obtain ⟨hnaVal, hnrVal, hclVal, hproLe, hspFit, hcsEq⟩ :=
        pass2_fn_props hhdr hfn hhdrDef hna hnr hcl hwiEq (by omega) hfit hOuterPfxLen
      have hproFit : pos.toNat + (specFnPrologueBytes (hdrBv &&& 0xFF).toNat
          (hdrBv >>> 8 &&& 0xFF).toNat).length ≤
          (spliceBytes outBs 0 (pass2OuterPfx p fi.toNat)).length := by
        rw [spliceBytes_length (by omega), hposEq, specFnPrologueBytes_length, hnaVal]
        dsimp only [fnPrologueBytesSpec] at hproLe; omega
      refine wp_call_jit_emit_fn_prologue hFP (spliceBytes outBs 0 (pass2OuterPfx p fi.toNat))
        ((Eq (progBs.At modPtr) ⋆ array64 workPtr workWs) ⋆ R)
        (by rw [spliceBytes_length (by omega)]; exact houtLen) hproFit
        (sep_focus_2_of_3 hm1) fun mPro hmPro => ?_
      c0_hfast_nogrp_nobound
      have hmProUn := sep_unfocus_2_of_3 hmPro
      dsimp only [Arg.val] at hmProUn
      rw [hnaVal, hnrVal, hposEq, ← hOuterPfxLen,
        ← Nat.zero_add (pass2OuterPfx p fi.toNat).length,
        spliceBytes_spliceBytes hspFit] at hmProUn
      let codeStart := wordIdx + 1#64
      let InvIn : Tup Val [i64, i64] → Mem 64 → Prop := fun (posIn, pc, ()) mIn =>
        pc.toNat ≤ fn.code.length ∧
        posIn.toNat = instrStartOffSpec (sfiWrap p) fi.toNat (pass2WrapPc p fn pc.toNat) ∧
        (Eq (progBs.At modPtr) ⋆
          Eq ((spliceBytes outBs 0 (pass2InnerPfx p fi.toNat fn pc.toNat)).At outPtr) ⋆
          array64 workPtr workWs ⋆ R) mIn
      sym => fsteps; ftactic =>
      refine wp_loop_inv InvIn (fun (_, pc, ()) _ => fn.code.length - pc.toNat)
        (fun J2 hJ2 => ?_) (fun J2 (posIn, pc, ()) mIn hInvIn ihIn => ?_)
      · apply hJ2; have hpc0 : (0 : BitVec 64).toNat = 0 := rfl
        refine ⟨Nat.zero_le _, ?_, ?_⟩
        · dsimp only [Arg.val]; rw [hnaVal, hnrVal, hpc0]
          exact pass2_inner_init_pos hhdr hfn hposEq hproLe htotLt
        · simpa [hpc0, pass2InnerPfx_zero, Arg.val, hnaVal, hnrVal] using hmProUn
      · rcases hInvIn with ⟨hpcLe, hposInEq, hmIn⟩
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        · have hpcLt : pc.toNat < fn.code.length := by
            have hc : pc.toNat < (hdrBv >>> 32).toNat := by
              clear InvOut InvIn ih ihIn hposInEq; assumption
            omega
          obtain ⟨ins, hins⟩ := CoreVM.getInstr?_exists_of_lt hpcLt
          have hwiTo1 : (codeStart + pc).toNat = fnWordOff p.fns fi.toNat + 1 + pc.toNat := by
            rw [BitVec.toNat_add, hcsEq]; exact Nat.mod_eq_of_lt (by omega)
          have hbdW : 8 * (fnWordOff p.fns fi.toNat + 1 + pc.toNat) + 8 ≤ progBs.length := by omega
          refine wp_call_jit_load_le64 hLoad progBs
            (Eq ((spliceBytes outBs 0 (pass2InnerPfx p fi.toNat fn pc.toNat)).At outPtr) ⋆
              array64 workPtr workWs ⋆ R)
            modPtr (8 * (fnWordOff p.fns fi.toNat + 1 + pc.toNat)) rfl
            (bv64_mul8_toNat hwiTo1 (by omega)) hfitProg hbdW (sep_focus_1_of_3 hmIn)
            fun wBv hwDef => ?_
          c0_hfast_nogrp_nobound
          have hwDec : decodeInstr0 wBv.toNat = ins := by
            rw [hwDef]; exact (hcode pc.toNat ins hins).2
          obtain ⟨hOpEq, hImmEq, h23_24⟩ := pass2_instr_props wBv hwDec
          have hpcNext : (pc + 1).toNat = pc.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
            exact Nat.mod_eq_of_lt (by omega)
          have hPfxLenEq : (pass2InnerPfx p fi.toNat fn pc.toNat).length = posIn.toNat := by
            rw [pass2InnerPfx_len hhdr hfiLe hfn hpcLe, hposInEq]
          let PStep : Tup Val [i64] → Mem 64 → Prop := fun (posNext, ()) mNext =>
            posNext.toNat =
              instrStartOffSpec (sfiWrap p) fi.toNat (pass2WrapPc p fn (pc.toNat + 1)) ∧
            (Eq (progBs.At modPtr) ⋆
              Eq ((spliceBytes outBs 0 (pass2InnerPfx p fi.toNat fn (pc.toNat + 1))).At outPtr) ⋆
              array64 workPtr workWs ⋆ R) mNext
          refine wp_join_group PStep (fun Jg (posNext, ()) mNext hJg => ?_) (fun Jg hJg => ?_)
          · rcases hJg with ⟨hpN, hmN⟩; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
            exact ihIn _ _ (by dsimp only; rw [hpcNext]; omega)
              ⟨by rw [hpcNext]; omega, by rw [hpcNext]; exact hpN, by rw [hpcNext]; exact hmN⟩
          · by_cases hmod : moduleOkBool p = true
            · have hwm0 : wrapMode = 0#64 := by simp [hwm, hmod]
              c0_hfast_nogrp_nobound
              · have hiv := moduleOkBool_instrValidRaw hmod hfn hins
                let PJ : Tup Val [i64] → Mem 64 → Prop := fun (jtgt, ()) mJ =>
                  mJ = mIn ∧ ((ins.op = 23 ∨ ins.op = 24) →
                    jtgt.toNat = instrStartOffSpec (sfiWrap p) fi.toNat ins.imm)
                refine wp_join_group PJ (fun Jj (jtgt, ()) mJ hJj => ?_) (fun Jj hJj => ?_)
                · rcases hJj with ⟨hmJ, hjEq⟩; subst mJ; rw [Blocks.get_here]
                  let PC : Tup Val [i64] → Mem 64 → Prop := fun (ctgt, ()) mC =>
                    mC = mIn ∧ (ins.op = 25 → ctgt.toNat = fnStartOffSpec (sfiWrap p) ins.imm)
                  refine wp_join_group PC (fun Jc (ctgt, ()) mC hJc => ?_) (fun Jc hJc => ?_)
                  · rcases hJc with ⟨hmC, hcEq⟩; subst mC
                    rw [Blocks.get_here]; c0_hfast_nogrp_nobound
                    have hNext := pass2_raw_step_next hmod hfiLe hfn hpcLe hpcLt hins hwDec
                      hPfxLenEq hposInEq hjEq hcEq
                    have hfitC := pass2InnerPfx_le_out hhdr hfiLe hfn
                      (by omega : pc.toNat + 1 ≤ fn.code.length) hfit
                    refine pass2_emit1_step hEI modPtr outPtr workPtr progBs outBs
                      (pass2InnerPfx p fi.toNat fn pc.toNat)
                      (pass2InnerPfx p fi.toNat fn (pc.toNat + 1))
                      workWs R houtLen rfl hPfxLenEq.symm hNext hfitC hmIn
                      fun posNext m' hpN hm' => ?_
                    c0_hfast_nogrp_nobound; apply hJg
                    exact ⟨by rw [hpN, pass2InnerPfx_len hhdr hfiLe hfn (by omega)], hm'⟩
                  · by_cases h25 : ins.op = 25
                    · have h25Bv : wBv &&& 0xFF = (25 : BitVec 64) := by bv_omega
                      obtain ⟨hltW, hidxTo, hnat⟩ :=
                        pass2_call_target hv hp1 htwNat htotLt hImmEq hiv h25
                      c0_hfast_nogrp_nobound
                      · refine wp_load_array64_mid3 (bv64_mul8_addr hidxTo (by omega))
                          hltW hmIn ?_
                        c0_hfast_nogrp_nobound; apply hJc; refine ⟨rfl, fun _ => ?_⟩
                        rw [List.getElem?_eq_getElem hltW, Option.getD_some] at hnat; exact hnat
                      · exact absurd h25Bv (by assumption)
                    · have hne25Bv : wBv &&& 0xFF ≠ (25 : BitVec 64) := fun h =>
                        h25 (by rw [← hOpEq, h]; decide)
                      c0_hfast_nogrp_nobound
                      · exact absurd (by assumption : wBv &&& 0xFF = (25 : BitVec 64)) hne25Bv
                      · apply hJc; exact ⟨rfl, fun h => absurd h h25⟩
                · let POr : Tup Val [] → Mem 64 → Prop := fun _ mO =>
                    mO = mIn ∧ (ins.op = 23 ∨ ins.op = 24)
                  refine wp_join_group POr (fun J23 _ mO hO => ?_) (fun J23 hJ23 => ?_)
                  · rcases hO with ⟨rfl, hj⟩; rw [Blocks.get_here]
                    obtain ⟨hltW, hidxTo, hnat⟩ :=
                      pass2_jump_target hv hp1 hfn hcsEq htotLt hImmEq hiv hj
                    c0_hfast_nogrp_nobound
                    refine wp_load_array64_mid3 (bv64_mul8_addr hidxTo (by omega)) hltW hmIn ?_
                    c0_hfast_nogrp_nobound; apply hJj; refine ⟨rfl, fun _ => ?_⟩
                    simp only [hmod, ↓reduceIte] at hnat
                    rw [List.getElem?_eq_getElem hltW, Option.getD_some] at hnat; exact hnat
                  · c0_hfast_nogrp_nobound
                    · exact hJ23 () _ ⟨rfl, h23_24.mp (Or.inl (by assumption))⟩
                    · exact hJ23 () _ ⟨rfl, h23_24.mp (Or.inr (by assumption))⟩
                    · apply hJj; refine ⟨rfl, fun hj => ?_⟩; exfalso
                      rcases h23_24.mpr hj with h23 | h24 <;>
                        exact absurd (by assumption) (by assumption)
              · exact absurd (by assumption : wrapMode ≠ 0#64) (by simp [hwm0])
            · have hmodF := Bool.eq_false_iff.mpr hmod
              have hwm1 : wrapMode = 1#64 := by simp [hwm, hmodF]
              c0_hfast_nogrp_nobound
              · exact absurd (by assumption : wrapMode = 0#64) (by simp [hwm1])
              · refine wp_join_group PStep
                  (fun Js (posN, ()) mN hN => by
                    rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJg _ _ hN)
                  fun Js hJs => ?_
                refine wp_call_jit_instr_valid_raw hIV progBs p fn
                  (Eq ((spliceBytes outBs 0 (pass2InnerPfx p fi.toNat fn pc.toNat)).At outPtr) ⋆
                    array64 workPtr workWs ⋆ R) hv hnr64 hcl64 ?_ ?_ ?_ ?_ ?_
                · apply BitVec.eq_of_toNat_eq; unfold Arg.val; dsimp only
                  rw [hnfEq, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : p.fns.length < 2 ^ 64)]
                · apply BitVec.eq_of_toNat_eq; unfold Arg.val; dsimp only
                  rw [hnrVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnr64]
                · apply BitVec.eq_of_toNat_eq; unfold Arg.val; dsimp only
                  rw [hclVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl64]
                · simpa only [Arg.val] using sep_focus_1_of_3 hmIn
                have hcurW : instrStartOffSpec (sfiWrap p) fi.toNat
                    (nthNat (pcMap p.fns fn) pc.toNat) =
                    (pass2InnerPfx p fi.toNat fn pc.toNat).length := by
                  rw [hPfxLenEq, hposInEq]; simp [pass2WrapPc, hmodF]
                by_cases hvalid : instrValidRaw p.fns fn ins = true
                · have hvalidW : instrValidRaw p.fns fn (decodeInstr0 wBv.toNat) = true := by
                    rw [hwDec]; exact hvalid
                  unfold Arg.val; dsimp only; simp only [hvalidW, ↓reduceIte]
                  c0_hfast_nogrp_nobound
                  · exact absurd (by assumption : (1 : BitVec 64) = 0) (by decide)
                  · refine wp_join_group PStep
                      (fun JsM (posN, ()) mN hN => by
                        rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJs _ _ hN)
                      fun JsM hJsM => ?_
                    let PNotMem : Tup Val [] → Mem 64 → Prop := fun _ m3 =>
                      ¬ (17 ≤ ins.op ∧ ins.op ≤ 22) ∧ m3 = mIn
                    refine wp_join_group PNotMem (fun Js3 _ m3 h3 => ?_) (fun Js3 hJs3 => ?_)
                    · rcases h3 with ⟨hNotMem, hmEq3⟩; subst m3; rw [Blocks.get_here]
                      refine wp_join_group PStep
                        (fun JsC (posN, ()) mN hN => by
                          rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJsM _ _ hN)
                        fun JsC hJsC => ?_
                      by_cases h25 : ins.op = 25
                      · have h25Bv : wBv &&& 0xFF = (25 : BitVec 64) := by bv_omega
                        obtain ⟨hltW, hidxTo, hctgt⟩ :=
                          pass2_call_target hv hp1 htwNat htotLt hImmEq hvalid h25
                        c0_hfast_nogrp_nobound
                        · refine wp_load_array64_mid3 (bv64_mul8_addr hidxTo (by omega))
                            hltW hmIn ?_
                          c0_hfast_nogrp_nobound
                          rw [List.getElem?_eq_getElem hltW, Option.getD_some] at hctgt
                          have hemit := pass2_wrap_call_bytes p fi.toNat
                            (pass2InnerPfx p fi.toNat fn pc.toNat).length fn ins hvalid h25
                          let pfx1 := pass2InnerPfx p fi.toNat fn pc.toNat ++
                            specInstrBytes (pass2InnerPfx p fi.toNat fn pc.toNat).length
                              (decodeInstr0 28) 0 0
                          have hfit1 : pfx1.length ≤ outBs.length := by
                            refine pass2_wrap_hfit1 hhdr hmodF hfiLe hfn hpcLt hins hfit hcurW ?_
                            dsimp only [pfx1]; rw [List.length_append, decodeInstr0_28, hemit,
                              List.length_append]
                            omega
                          refine pass2_emit1_step hEI modPtr outPtr workPtr progBs outBs
                            (pass2InnerPfx p fi.toNat fn pc.toNat) pfx1 workWs R houtLen rfl
                            hPfxLenEq.symm rfl hfit1 hmIn fun pos1 m1 hp1Pos hm1 => ?_
                          c0_hfast_nogrp_nobound
                          have hNext2 := pass2_wrap_call_next hhdr hmodF hfn hpcLt hins hwDec hvalid
                            h25 hcurW hctgt
                          have hfit2 := pass2InnerPfx_le_out hhdr hfiLe hfn
                            (by omega : pc.toNat + 1 ≤ fn.code.length) hfit
                          refine pass2_emit1_step hEI modPtr outPtr workPtr progBs outBs pfx1
                            (pass2InnerPfx p fi.toNat fn (pc.toNat + 1)) workWs R houtLen rfl
                            hp1Pos hNext2 hfit2 hm1 fun pos2 m2 hp2Pos hm2 => ?_
                          c0_hfast_nogrp_nobound; apply hJsC
                          exact ⟨by rw [hp2Pos, pass2InnerPfx_len hhdr hfiLe hfn (by omega)], hm2⟩
                        · exact absurd h25Bv (by assumption)
                      · have hne25Bv : wBv &&& 0xFF ≠ (25 : BitVec 64) := fun h =>
                          h25 (by rw [← hOpEq, h]; decide)
                        c0_hfast_nogrp_nobound
                        · exact absurd (by assumption : wBv &&& 0xFF = (25 : BitVec 64)) hne25Bv
                        · let PJVal : Tup Val [i64] → Mem 64 → Prop := fun (jtgt, ()) mJ =>
                            mJ = mIn ∧ ((ins.op = 23 ∨ ins.op = 24) → jtgt.toNat =
                              instrStartOffSpec (sfiWrap p) fi.toNat
                                (nthNat (pcMap p.fns fn) ins.imm))
                          refine wp_join_group PJVal (fun Jj (jtgt, ()) mJ hJj => ?_)
                            (fun Jj hJj => ?_)
                          · rcases hJj with ⟨rfl, hjEq⟩
                            rw [Blocks.get_here]; c0_hfast_nogrp_nobound
                            have hNext : pass2InnerPfx p fi.toNat fn (pc.toNat + 1) =
                                pass2InnerPfx p fi.toNat fn pc.toNat ++
                                specInstrBytes (pass2InnerPfx p fi.toNat fn pc.toNat).length
                                  (decodeInstr0 wBv.toNat) jtgt.toNat 0 := by
                              refine (pass2InnerPfx_step_wrap hhdr hmodF hfn hpcLt hins _ (by
                                rw [hcurW, hwDec]
                                exact (pass2_wrap_other_bytes p fi.toNat
                                  (pass2InnerPfx p fi.toNat fn pc.toNat).length fn ins jtgt.toNat
                                  hvalid hNotMem h25 hjEq).symm)).symm
                            have hfitO := pass2InnerPfx_le_out hhdr hfiLe hfn
                              (by omega : pc.toNat + 1 ≤ fn.code.length) hfit
                            refine pass2_emit1_step hEI modPtr outPtr workPtr progBs outBs
                              (pass2InnerPfx p fi.toNat fn pc.toNat)
                              (pass2InnerPfx p fi.toNat fn (pc.toNat + 1)) workWs R houtLen rfl
                              hPfxLenEq.symm hNext hfitO hmIn fun pos1 m1 hp1Pos hm1 => ?_
                            c0_hfast_nogrp_nobound; apply hJsC
                            exact ⟨by rw [hp1Pos, pass2InnerPfx_len hhdr hfiLe hfn (by omega)], hm1⟩
                          · let POr : Tup Val [] → Mem 64 → Prop := fun _ mO =>
                              mO = mIn ∧ (ins.op = 23 ∨ ins.op = 24)
                            refine wp_join_group POr (fun J23 _ mO hO => ?_) (fun J23 hJ23 => ?_)
                            · rcases hO with ⟨rfl, hj⟩; rw [Blocks.get_here]
                              obtain ⟨hltW, hidxTo, hnat⟩ :=
                                pass2_jump_target hv hp1 hfn hcsEq htotLt hImmEq hvalid hj
                              c0_hfast_nogrp_nobound
                              refine wp_load_array64_mid3 (bv64_mul8_addr hidxTo (by omega))
                                hltW hmIn ?_
                              c0_hfast_nogrp_nobound; apply hJj; refine ⟨rfl, fun _ => ?_⟩
                              simp only [hmodF, Bool.false_eq_true, ↓reduceIte] at hnat
                              rw [List.getElem?_eq_getElem hltW, Option.getD_some] at hnat
                              exact hnat
                            · c0_hfast_nogrp_nobound
                              · exact hJ23 () _ ⟨rfl, h23_24.mp (Or.inl (by assumption))⟩
                              · exact hJ23 () _ ⟨rfl, h23_24.mp (Or.inr (by assumption))⟩
                              · apply hJj; refine ⟨rfl, fun hj => ?_⟩; exfalso
                                rcases h23_24.mpr hj with h23 | h24 <;>
                                  exact absurd (by assumption) (by assumption)
                    · c0_hfast_nogrp_nobound
                      · have hMem : 17 ≤ ins.op ∧ ins.op ≤ 22 := by
                          rw [← hOpEq]
                          have hle17 : (17 : BitVec 64) ≤ wBv &&& 0xFF := by assumption
                          have hle22 : wBv &&& 0xFF ≤ (22 : BitVec 64) := by assumption
                          bv_omega
                        refine wp_call_jit_mem_width hMW ?_; c0_hfast_nogrp_nobound
                        have hcmDec := decodeInstr0_mkSfiCheckMem wBv; rw [hwDec] at hcmDec
                        have hemit := pass2_wrap_mem_bytes p fi.toNat
                          (pass2InnerPfx p fi.toNat fn pc.toNat).length fn ins hvalid hMem
                        let mwBv := BitVec.ofNat 64 (memOpWidth (wBv &&& 0xFF#64).toNat)
                        let pfx1 := pass2InnerPfx p fi.toNat fn pc.toNat ++
                          specInstrBytes (pass2InnerPfx p fi.toNat fn pc.toNat).length
                            (decodeInstr0 (27#64 ||| (wBv >>> 16 &&& 0xFF#64) <<< 16#64 |||
                              mwBv <<< 32#64).toNat) 0 0
                        have hfit1 : pfx1.length ≤ outBs.length := by
                          refine pass2_wrap_hfit1 hhdr hmodF hfiLe hfn hpcLt hins hfit hcurW ?_
                          dsimp only [pfx1, mwBv]; rw [List.length_append, hcmDec, hemit,
                            List.length_append]
                          omega
                        refine pass2_emit1_step hEI modPtr outPtr workPtr progBs outBs
                          (pass2InnerPfx p fi.toNat fn pc.toNat) pfx1 workWs R houtLen rfl
                          hPfxLenEq.symm rfl hfit1 hmIn fun pos1 m1 hp1Pos hm1 => ?_
                        c0_hfast_nogrp_nobound
                        have hNext2 : pass2InnerPfx p fi.toNat fn (pc.toNat + 1) =
                            pfx1 ++ specInstrBytes pfx1.length (decodeInstr0 wBv.toNat) 0 0 := by
                          dsimp only [pfx1, mwBv]; rw [List.append_assoc]
                          refine (pass2InnerPfx_step_wrap hhdr hmodF hfn hpcLt hins _ (by
                            rw [hcurW, List.length_append, hcmDec, hwDec, specInstrBytes_length]
                            dsimp only at hemit; exact hemit.symm)).symm
                        have hfit2 := pass2InnerPfx_le_out hhdr hfiLe hfn
                          (by omega : pc.toNat + 1 ≤ fn.code.length) hfit
                        refine pass2_emit1_step hEI modPtr outPtr workPtr progBs outBs pfx1
                          (pass2InnerPfx p fi.toNat fn (pc.toNat + 1)) workWs R houtLen rfl
                          hp1Pos hNext2 hfit2 hm1 fun pos2 m2 hp2Pos hm2 => ?_
                        c0_hfast_nogrp_nobound; apply hJsM
                        exact ⟨by rw [hp2Pos, pass2InnerPfx_len hhdr hfiLe hfn (by omega)], hm2⟩
                      · have hneg : ¬ wBv &&& 0xFF ≤ (22 : BitVec 64) := by assumption
                        exact hJs3 () _ ⟨fun ⟨_, h2⟩ => absurd (by
                          rw [← hOpEq] at h2; bv_omega : wBv &&& 0xFF ≤ (22 : BitVec 64)) hneg, rfl⟩
                      · have hneg : ¬ (17 : BitVec 64) ≤ wBv &&& 0xFF := by assumption
                        exact hJs3 () _ ⟨fun ⟨h1, _⟩ => absurd (by
                          rw [← hOpEq] at h1; bv_omega : (17 : BitVec 64) ≤ wBv &&& 0xFF) hneg, rfl⟩
                · have hvalidF := Bool.eq_false_iff.mpr hvalid
                  have hvalidW : instrValidRaw p.fns fn (decodeInstr0 wBv.toNat) = false := by
                    rw [hwDec]; exact hvalidF
                  unfold Arg.val; dsimp only; simp only [hvalidW, Bool.false_eq_true, ↓reduceIte]
                  c0_hfast_nogrp_nobound
                  · have hNext : pass2InnerPfx p fi.toNat fn (pc.toNat + 1) =
                        pass2InnerPfx p fi.toNat fn pc.toNat ++
                        specInstrBytes (pass2InnerPfx p fi.toNat fn pc.toNat).length
                          (decodeInstr0 29) 0 0 := by
                      refine (pass2InnerPfx_step_wrap hhdr hmodF hfn hpcLt hins
                        (specInstrBytes (pass2InnerPfx p fi.toNat fn pc.toNat).length
                          (decodeInstr0 29) 0 0) (by
                        rw [hcurW, show emitInstr p.fns fn (pcMap p.fns fn) ins = [mkTrap]
                          by simp [emitInstr, hvalidF]]
                        rfl)).symm
                    have hfitI := pass2InnerPfx_le_out hhdr hfiLe hfn
                      (by omega : pc.toNat + 1 ≤ fn.code.length) hfit
                    refine pass2_emit1_step hEI modPtr outPtr workPtr progBs outBs
                      (pass2InnerPfx p fi.toNat fn pc.toNat)
                      (pass2InnerPfx p fi.toNat fn (pc.toNat + 1))
                      workWs R houtLen rfl hPfxLenEq.symm hNext hfitI hmIn
                      fun pos1 m1 hp1Pos hm1 => ?_
                    c0_hfast_nogrp_nobound; apply hJs
                    exact ⟨by rw [hp1Pos, pass2InnerPfx_len hhdr hfiLe hfn (by omega)], hm1⟩
                  · exact absurd (by assumption : (0 : BitVec 64) ≠ 0) (by decide)
        · have hpcEnd : pc.toNat = fn.code.length := by
            have hc : ¬ pc.toNat < (hdrBv >>> 32).toNat := by
              clear InvOut InvIn ih ihIn hposInEq; assumption
            omega
          have hwiNext : (codeStart + (hdrBv >>> 32)).toNat = fnWordOff p.fns (fi.toNat + 1) := by
            rw [BitVec.toNat_add, hcsEq, hclVal, Nat.mod_eq_of_lt (by omega)]
            simp only [fnWordOff_eq_coreVM'']
            exact (CoreVM.fnWordOff_succ p.fns fi.toNat fn hfn).symm
          have hfiNext : (fi + 1).toNat = fi.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
            exact Nat.mod_eq_of_lt (by omega)
          let PFnEnd : Tup Val [i64] → Mem 64 → Prop := fun (posEnd, ()) mEnd =>
            posEnd.toNat = fnStartOffSpec (sfiWrap p) (fi.toNat + 1) ∧
            (Eq (progBs.At modPtr) ⋆
              Eq ((spliceBytes outBs 0 (pass2OuterPfx p (fi.toNat + 1))).At outPtr) ⋆
              array64 workPtr workWs ⋆ R) mEnd
          refine wp_join_group PFnEnd (fun Jt (posEnd, ()) mEnd hJt => ?_) (fun Jt hJt => ?_)
          · rcases hJt with ⟨hpe, hmEnd⟩; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
            exact ih (posEnd, codeStart + (hdrBv >>> 32), fi + 1, ()) mEnd
              (by dsimp only; rw [hfiNext]; omega)
              ⟨by rw [hfiNext]; omega,
               by dsimp only [codeStart] at hwiNext ⊢; rw [hwiNext, hfiNext],
               by rw [hfiNext]; exact hpe, by rw [hfiNext]; exact hmEnd⟩
          · by_cases hmod : moduleOkBool p = true
            · have hwm0 : wrapMode = 0#64 := by simp [hwm, hmod]
              c0_hfast_nogrp_nobound
              · exact absurd (by assumption : wrapMode ≠ 0#64) (by simp [hwm0])
              · apply hJt; refine ⟨?_, ?_⟩
                · rw [hposInEq, hpcEnd]; dsimp only [pass2WrapPc]; simp [hmod]
                  exact instrStartOffSpec_end_raw hmod hfn
                · rw [pass2OuterPfx_succ_raw hhdr hmod hfn, ← hpcEnd]; exact hmIn
            · have hmodF := Bool.eq_false_iff.mpr hmod
              have hwm1 : wrapMode = 1#64 := by simp [hwm, hmodF]
              c0_hfast_nogrp_nobound
              · have hLenIn : posIn.toNat = (pass2InnerPfx p fi.toNat fn pc.toNat).length := by
                  rw [pass2InnerPfx_len hhdr hfiLe hfn hpcLe, hposInEq]
                have hNext : pass2OuterPfx p (fi.toNat + 1) =
                    pass2InnerPfx p fi.toNat fn pc.toNat ++
                    specInstrBytes (pass2InnerPfx p fi.toNat fn pc.toNat).length
                      (decodeInstr0 29) 0 0 := by
                  rw [pass2InnerPfx_len hhdr hfiLe hfn hpcLe, hpcEnd, pass2WrapPc]
                  simp only [hmodF, Bool.false_eq_true, ↓reduceIte]
                  exact pass2OuterPfx_succ_wrap hhdr hmodF hfn
                have hfitT : (pass2OuterPfx p (fi.toNat + 1)).length ≤ outBs.length := by
                  rw [pass2OuterPfx_len hhdr (by omega)]
                  exact Nat.le_trans (fnStartOffAuxSpec_le_total jitEntryStubBytesSpec
                    (sfiWrap p).fns _) (by
                      change totalBytesSpec (sfiWrap p) ≤ outBs.length
                      rw [← hmodLen]; exact hfit)
                refine pass2_emit1_step hEI modPtr outPtr workPtr progBs outBs
                  (pass2InnerPfx p fi.toNat fn pc.toNat) (pass2OuterPfx p (fi.toNat + 1))
                  workWs R houtLen rfl hLenIn hNext hfitT hmIn fun posEnd mEnd hpEnd hmEnd => ?_
                c0_hfast_nogrp_nobound; apply hJt
                exact ⟨by rw [hpEnd, pass2OuterPfx_len hhdr (by omega)], hmEnd⟩
              · exact absurd (by assumption : wrapMode = 0#64) (by simp [hwm1])
    · have hfiEnd : fi.toNat = p.fns.length := by
        have hc : ¬ fi.toNat < (w0 >>> 32).toNat := by clear InvOut ih hposEq hwiEq; assumption
        omega
      c0_hfast_nogrp_nobound
      have hposTarget : pos = BitVec.ofNat 64 (specLowerModBytes (sfiWrap p)).length := by
        apply BitVec.eq_of_toNat_eq
        rw [hposEq, hfiEnd, ← hsfiFnsLen, fnStartOffSpec_len, ← hmodLen, BitVec.toNat_ofNat]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [hposTarget]; apply hQ m'; rwa [hfiEnd, pass2OuterPfx_end hhdr] at hm1

/-! ## 2. Top-Level `jit_x64_emit_lqb0_wp`, `emitC0Env`, & `ModuleOk` -/

private theorem loadLE_cons_succ (x : Nat) (xs : List Nat) (i k : Nat) :
    loadLE (x :: xs) (i + 1) k = loadLE xs i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [loadLE, nthNat, ih]

private theorem loadLE_bytesToNats_u64LeBytes (k val : Nat) (hlt : val < 2 ^ (8 * k)) :
    loadLE (bytesToNats (u64LeBytes val k)) 0 k = val := by
  induction k generalizing val with
  | zero => simp [loadLE]; omega
  | succ k ih =>
    have hdiv : val / 256 < 2 ^ (8 * k) := by rw [Nat.mul_succ, Nat.pow_add] at hlt; omega
    simp only [u64LeBytes, bytesToNats, List.map_cons, loadLE, nthNat, UInt8.toNat_ofNat',
      Nat.mod_mod, loadLE_cons_succ]
    have ih' := ih (val / 256) hdiv
    dsimp only [bytesToNats] at ih'
    rw [ih']; omega

theorem decodeU64LE_u64LeBytes8 {val : Nat} (hlt : val < 2 ^ 64) :
    decodeU64LE (u64LeBytes val 8) = val :=
  loadLE_bytesToNats_u64LeBytes 8 val (by omega)

private theorem specLowerModBytes_trapMod0 :
    specLowerModBytes trapMod0 =
      specEntryStubBytes 0 ++ specFnPrologueBytes 6 6 ++
      specInstrBytes 198 (decodeInstr0 29) 0 0 := by
  have ht : specLowerModBytes trapMod0 =
      specEntryStubBytes 0 ++ (specFnPrologueBytes 6 6 ++
        specInstrBytes 198 mkTrap 0 0) := by rfl
  rw [ht, decodeInstr0_29, List.append_assoc]

private theorem trapMod0_spec_len :
    (specLowerModBytes trapMod0).length = jitTrapModBytesSpec := by
  rw [specLowerModBytes_trapMod0, List.length_append, List.length_append,
    specEntryStubBytes_length, specFnPrologueBytes_length]
  have hs : slotDispBytesSpec 6 = 1 := rfl
  have hl : (specInstrBytes 198 (decodeInstr0 29) 0 0).length = 5 := by
    rw [specInstrBytes_length]; rfl
  dsimp only [jitEntryStubBytesSpec, jitTrapModBytesSpec]; omega

private theorem emitC0Rel_bad_header_small {progBs outBs : List UInt8}
    {outCap workWords : Nat} {w0 : BitVec 64}
    (hBad : ∀ p, ¬ ValidHeaderMod progBs p)
    (hw : 1 ≤ workWords) (hoc : outBs.length = outCap)
    (hocLt : outCap < jitTrapModBytesSpec) :
    EmitC0Rel progBs outCap workWords emitC0StatusBufTooSmall outBs (u64LeBytes w0.toNat 8) := by
  have hwF : ¬ workWords < 1 := by omega
  dsimp only [EmitC0Rel]
  refine ⟨hoc, u64LeBytes_length _ 8, ?_⟩
  simp only [hwF, ↓reduceIte]
  split
  · simp [hocLt]
  · rename_i p hdec
    have hnb : (progBs.length < maxArenaLen && headerOk p) = false := by
      cases hh : progBs.length < maxArenaLen && headerOk p with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        exact absurd ⟨hh.1, hdec, hh.2⟩ (hBad p)
    simp [hnb, hocLt]

private theorem emitC0Rel_bad_header_ok {progBs outBs : List UInt8}
    {outCap workWords : Nat}
    (hBad : ∀ p, ¬ ValidHeaderMod progBs p)
    (hw : 1 ≤ workWords) (hoc : outBs.length = outCap)
    (hocGe : jitTrapModBytesSpec ≤ outCap) :
    EmitC0Rel progBs outCap workWords emitC0StatusOk
      (spliceBytes outBs 0 (specLowerModBytes trapMod0))
      (u64LeBytes jitTrapModBytesSpec 8) := by
  have hwF : ¬ workWords < 1 := by omega
  have hfit : (specLowerModBytes trapMod0).length ≤ outBs.length := by
    rw [trapMod0_spec_len, hoc]; exact hocGe
  have hlenOut : (spliceBytes outBs 0 (specLowerModBytes trapMod0)).length = outCap := by
    rw [spliceBytes_length (by simpa using hfit), hoc]
  have htake : (spliceBytes outBs 0 (specLowerModBytes trapMod0)).take jitTrapModBytesSpec =
      specLowerModBytes trapMod0 := by
    rw [← trapMod0_spec_len]; exact spliceBytes_take_zero hfit
  have hdecLen : decodeU64LE (u64LeBytes jitTrapModBytesSpec 8) = jitTrapModBytesSpec :=
    decodeU64LE_u64LeBytes8 (by dsimp only [jitTrapModBytesSpec]; decide)
  have hnotLt : ¬ outCap < jitTrapModBytesSpec := by omega
  unfold EmitC0Rel
  refine ⟨hlenOut, u64LeBytes_length _ 8, ?_⟩
  simp only [hwF, ↓reduceIte]
  split
  · simp [hnotLt, hdecLen, htake]
  · rename_i p hdec
    have hnb : (progBs.length < maxArenaLen && headerOk p) = false := by
      cases hh : progBs.length < maxArenaLen && headerOk p with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        exact absurd ⟨hh.1, hdec, hh.2⟩ (hBad p)
    simp [hnb, hnotLt, hdecLen, htake]

private theorem emitC0Rel_valid_work_small {progBs : List UInt8} {p : FlatMod0}
    {outCap workWords w0 : Nat} {outBs' : List UInt8}
    (hv : ValidHeaderMod progBs p) (hw : 1 ≤ workWords)
    (hLen : outBs'.length = outCap) (h1 : workWords < 1 + 2 * (progBs.length / 8)) :
    EmitC0Rel progBs outCap workWords emitC0StatusBufTooSmall outBs' (u64LeBytes w0 8) := by
  have hwF : ¬ workWords < 1 := by omega
  have hhdr : (progBs.length < maxArenaLen && headerOk p) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hv.1, hv.2.2⟩
  unfold EmitC0Rel
  refine ⟨hLen, u64LeBytes_length _ 8, ?_⟩
  simp only [hwF, hv.2.1, hhdr, h1, ↓reduceIte]

private theorem emitC0Rel_valid_too_large {progBs : List UInt8} {p : FlatMod0}
    {outCap workWords w0 : Nat} {outBs' : List UInt8}
    (hv : ValidHeaderMod progBs p) (hw : 1 ≤ workWords)
    (hLen : outBs'.length = outCap)
    (h1 : ¬ workWords < 1 + 2 * (progBs.length / 8))
    (h2 : jitMaxBytesSpec ≤ totalBytesSpec (sfiWrap p)) :
    EmitC0Rel progBs outCap workWords emitC0StatusTooLarge outBs' (u64LeBytes w0 8) := by
  have hwF : ¬ workWords < 1 := by omega
  have htm : targetModOfBytes progBs = sfiWrap p := by simp [targetModOfBytes, hv.2.1]
  have hhdr : (progBs.length < maxArenaLen && headerOk p) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hv.1, hv.2.2⟩
  unfold EmitC0Rel
  refine ⟨hLen, u64LeBytes_length _ 8, ?_⟩
  simp only [hwF, hv.2.1, hhdr, h1, htm, h2, ↓reduceIte]

private theorem emitC0Rel_valid_out_small {progBs : List UInt8} {p : FlatMod0}
    {outCap workWords w0 : Nat} {outBs' : List UInt8}
    (hv : ValidHeaderMod progBs p) (hw : 1 ≤ workWords)
    (hLen : outBs'.length = outCap)
    (h1 : ¬ workWords < 1 + 2 * (progBs.length / 8))
    (h2 : ¬ jitMaxBytesSpec ≤ totalBytesSpec (sfiWrap p))
    (h3 : outCap < totalBytesSpec (sfiWrap p)) :
    EmitC0Rel progBs outCap workWords emitC0StatusBufTooSmall outBs' (u64LeBytes w0 8) := by
  have hwF : ¬ workWords < 1 := by omega
  have htm : targetModOfBytes progBs = sfiWrap p := by simp [targetModOfBytes, hv.2.1]
  have hhdr : (progBs.length < maxArenaLen && headerOk p) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hv.1, hv.2.2⟩
  unfold EmitC0Rel
  refine ⟨hLen, u64LeBytes_length _ 8, ?_⟩
  simp only [hwF, hv.2.1, hhdr, h1, htm, h2, h3, ↓reduceIte]

private theorem emitC0Rel_valid_ok {progBs : List UInt8} {p : FlatMod0}
    {outCap workWords : Nat} {outBs' : List UInt8}
    (hv : ValidHeaderMod progBs p) (hw : 1 ≤ workWords)
    (hLen : outBs'.length = outCap)
    (h1 : ¬ workWords < 1 + 2 * (progBs.length / 8))
    (h2 : ¬ jitMaxBytesSpec ≤ totalBytesSpec (sfiWrap p))
    (h3 : ¬ outCap < totalBytesSpec (sfiWrap p))
    (hwLt : (specLowerModBytes (sfiWrap p)).length < 2 ^ 64)
    (htake : outBs'.take (specLowerModBytes (sfiWrap p)).length = specLowerModBytes (sfiWrap p)) :
    EmitC0Rel progBs outCap workWords emitC0StatusOk outBs'
      (u64LeBytes (specLowerModBytes (sfiWrap p)).length 8) := by
  have hwF : ¬ workWords < 1 := by omega
  have htm : targetModOfBytes progBs = sfiWrap p := by simp [targetModOfBytes, hv.2.1]
  have hhdr : (progBs.length < maxArenaLen && headerOk p) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hv.1, hv.2.2⟩
  unfold EmitC0Rel
  refine ⟨hLen, u64LeBytes_length _ 8, ?_⟩
  simp only [hwF, hv.2.1, hhdr, h1, htm, h2, h3, ↓reduceIte]
  exact ⟨trivial, decodeU64LE_u64LeBytes8 hwLt, htake⟩

private theorem sep_focus_13_of_4 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ C ⋆ (B ⋆ D)) m := by
  rw [sep_assoc A B C, sep_comm B C, ← sep_assoc A C B, sep_assoc (A ⋆ C) B D] at h
  exact h

private theorem sep_unfocus_13_of_4 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ C ⋆ (B ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m := by
  rw [← sep_assoc (A ⋆ C) B D, sep_assoc A C B, sep_comm C B, ← sep_assoc A B C] at h
  exact h

theorem jit_x64_emit_lqb0_wp (Γ : Env)
    (hVH : Γ.Has "jit_validate_header_mod" jitValidateHeaderModSpec)
    (hES : Γ.Has "jit_emit_entry_stub" jitEmitEntryStubSpec)
    (hFP : Γ.Has "jit_emit_fn_prologue" jitEmitFnPrologueSpec)
    (hEI : Γ.Has "jit_emit_instr" jitEmitInstrSpec)
    (hLoad : Γ.Has "jit_load_le64" jitLoadLe64Spec)
    (hMO : Γ.Has "jit_is_module_ok" jitIsModuleOkSpec)
    (hP1 : Γ.Has "jit_x64_pass1" jitX64Pass1Spec)
    (hP2 : Γ.Has "jit_x64_pass2" jitX64Pass2Spec) :
    ∀ xs m Q X, jitX64EmitLqb0Spec xs m Q X →
      Func.wp Γ jit_x64_emit_lqb0_body xs m Q X := by
  rintro ⟨modPtr, modLen, outPtr, outCap, workPtr, workWords, ⟨⟩⟩ mem Q X
    ⟨progBs, outBs, workWs, R, hml, hoc, hww, hmlLt, hocLt, hwwBound, hm, hQ⟩
  unfold Func.wp jit_x64_emit_lqb0_body
  c0_hfast_nogrp_nobound
  · have hwLt : workWords.toNat < 1 := by bv_omega
    refine hQ 2#64 outBs workWs mem rfl ?_ hm
    refine ⟨hoc, u64LeBytes_length _ 8, ?_⟩
    simp [hwLt, emitC0StatusBufTooSmall]
  · have hwGe1 : 1 ≤ workWords.toNat := by bv_omega
    have hwPos : 0 < workWs.length := by rw [hww]; omega
    refine wp_call_jit_validate_header_mod hVH progBs
      (Eq (outBs.At outPtr) ⋆ array64 workPtr workWs ⋆ R)
      ?_ (sep_focus_1_of_3 hm) (fun p hv => ?_) (fun hBad => ?_)
    · simpa only [Arg.val] using hml
    · have htwNat : (modLen >>> 3).toNat = progBs.length / 8 := by
        rw [bv64_lshr3_toNat', ← hml]
      have hv' := (validHeaderMod_eq_coreVM'' progBs p).mp hv
      have hvp := CoreVM.validModBytes_props hv'
      have hlenLt := hvp.1
      have htwBound : 1 + 2 * (progBs.length / 8) < 2 ^ 64 := by
        dsimp only [maxArenaLen] at hlenLt; omega
      have htwExpr : ((1 : BitVec 64).toNat + (2 : BitVec 64).toNat *
          (modLen >>> 3).toNat) % 2 ^ 64 = 1 + 2 * (progBs.length / 8) := by
        rw [htwNat, show (1 : BitVec 64).toNat = 1 from rfl,
          show (2 : BitVec 64).toNat = 2 from rfl]
        omega
      c0_hfast_nogrp_nobound <;>
        try exact absurd (by assumption : (1#64 : BitVec 64) = 0) (by decide)
      · have hwwLt : workWords.toNat < 1 + 2 * (progBs.length / 8) := by
          have hc : workWords.toNat < ((1 : BitVec 64).toNat + (2 : BitVec 64).toNat *
              (modLen >>> 3).toNat) % 2 ^ 64 := by assumption
          rwa [htwExpr] at hc
        refine hQ 2#64 outBs workWs mem rfl ?_ hm
        exact emitC0Rel_valid_work_small hv hwGe1 hoc hwwLt
      · have hwwGe : 1 + 2 * (progBs.length / 8) ≤ workWs.length := by
          have hnc : ¬ workWords.toNat < ((1 : BitVec 64).toNat + (2 : BitVec 64).toNat *
              (modLen >>> 3).toNat) % 2 ^ 64 := by assumption
          rw [htwExpr] at hnc; omega
        have hnotSmall : ¬ workWords.toNat < 1 + 2 * (progBs.length / 8) := by
          rw [← hww]; omega
        have hbd0 : 8 * 0 + 8 ≤ progBs.length := by have := hvp.2.2.1; omega
        refine wp_call_jit_load_le64 hLoad progBs
          (Eq (outBs.At outPtr) ⋆ array64 workPtr workWs ⋆ R)
          modPtr 0 rfl (by simp) (by dsimp only [maxArenaLen] at hlenLt; omega) hbd0
          (sep_focus_1_of_3 hm) fun w0 hw0 => ?_
        c0_hfast_nogrp_nobound
        have hnfEq : (w0 >>> 32).toNat = p.fns.length := by
          rw [bv64_lshr32_toNat', hw0, ← bytesToNats_eq_coreVM'']; exact hvp.2.2.2.2.1
        have hnf32 : p.fns.length < u32Mod := hvp.2.2.2.2.2.2.2.2.1
        have hnfBv : (w0 >>> 32) = BitVec.ofNat 64 p.fns.length :=
          BitVec.eq_of_toNat_eq (by rw [hnfEq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by dsimp only [u32Mod] at hnf32; omega)])
        let PWrap : Tup Val [i64] → Mem 64 → Prop := fun (wm, ()) mW =>
          mW = mem ∧ wm = (if moduleOkBool p = true then 0#64 else 1#64)
        refine wp_join_group PWrap (fun Jw (wm, ()) mW hJw => ?_) (fun Jw hJw => ?_)
        · rcases hJw with ⟨rfl, hwm⟩; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
          refine wp_call_jit_x64_pass1 hP1 progBs p workWs (Eq (outBs.At outPtr) ⋆ R) hv
            ?_ (by simp only [Arg.val]; exact hnfBv)
            hwm hwwGe hwwBound (sep_focus_13_of_4 hm)
            fun workWs' m1 hLen1 hp1' hm1 => ?_
          · apply BitVec.eq_of_toNat_eq; unfold Arg.val; dsimp only
            rw [htwNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega)]
          have hm1' := sep_unfocus_13_of_4 hm1
          have htot40 : totalBytesSpec (sfiWrap p) < 2 ^ 40 := totalBytesSpec_sfiWrap_lt_2_40 hv
          have htotEq : (BitVec.ofNat 64 (totalBytesSpec (sfiWrap p))).toNat =
              totalBytesSpec (sfiWrap p) := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have h1G : (1073741824#64 : BitVec 64).toNat = jitMaxBytesSpec := rfl
          c0_hfast_nogrp_nobound
          · have hge1G : jitMaxBytesSpec ≤ totalBytesSpec (sfiWrap p) := by
              rw [← h1G, ← htotEq]; bv_omega
            refine hQ 1#64 outBs workWs' m1 hLen1 ?_ hm1'
            exact emitC0Rel_valid_too_large hv hwGe1 hoc hnotSmall hge1G
          · have hlt1G : totalBytesSpec (sfiWrap p) < jitMaxBytesSpec := by
              rw [← h1G, ← htotEq]; bv_omega
            have hocSmall : outCap.toNat < totalBytesSpec (sfiWrap p) := by
              rw [← htotEq]; bv_omega
            refine hQ 2#64 outBs workWs' m1 hLen1 ?_ hm1'
            exact emitC0Rel_valid_out_small hv hwGe1 hoc hnotSmall
              (Nat.not_le_of_lt hlt1G) hocSmall
          · have hlt1G : totalBytesSpec (sfiWrap p) < jitMaxBytesSpec := by
              rw [← h1G, ← htotEq]; bv_omega
            have hnotBig : ¬ jitMaxBytesSpec ≤ totalBytesSpec (sfiWrap p) := by omega
            have hnotCap : ¬ outCap.toNat < totalBytesSpec (sfiWrap p) := by
              rw [← htotEq]; bv_omega
            have hmodLen : (specLowerModBytes (sfiWrap p)).length =
                totalBytesSpec (sfiWrap p) := specLowerModBytes_length (sfiWrap p)
            have hfit : (specLowerModBytes (sfiWrap p)).length ≤ outBs.length := by
              rw [hmodLen, hoc]; omega
            have hwBound1 : 8 * workWs'.length < 2 ^ 64 := by omega
            have htwEq' : (modLen >>> 3) = BitVec.ofNat 64 (progBs.length / 8) := by
              apply BitVec.eq_of_toNat_eq
              rw [htwNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega)]
            refine wp_call_jit_x64_pass2 hP2 progBs p outBs workWs' R hv htwEq' hwm hp1'
              hlt1G hocLt hfit hwBound1 hm1' fun m2 hm2 => ?_
            c0_hfast_nogrp_nobound
            have hwPos' : 0 < workWs'.length := by omega
            refine wp_store_array64_mid3 (base := workPtr) (xs := workWs') (i := 0)
              (by simp [Arg.val]) hwPos' hm2 fun m3 hm3 => ?_
            c0_hfast_nogrp_nobound
            have hLen3 : (workWs'.set 0 (BitVec.ofNat 64
                (specLowerModBytes (sfiWrap p)).length)).length = workWs.length := by
              simp [hLen1]
            have hOutLen3 : (spliceBytes outBs 0 (specLowerModBytes (sfiWrap p))).length =
                outCap.toNat := by
              rw [spliceBytes_length (by simpa using hfit), hoc]
            have hSlot0 : ((workWs'.set 0 (BitVec.ofNat 64
                (specLowerModBytes (sfiWrap p)).length))[0]?.getD 0#64).toNat =
                (specLowerModBytes (sfiWrap p)).length := by
              rw [List.getElem?_eq_getElem (by simp; exact hwPos'),
                List.getElem_set_self (by simpa using hwPos'), Option.getD_some, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]
            refine hQ 0#64 (spliceBytes outBs 0 (specLowerModBytes (sfiWrap p)))
              (workWs'.set 0 (BitVec.ofNat 64 (specLowerModBytes (sfiWrap p)).length))
              m3 hLen3 ?_ hm3
            rw [hSlot0]
            exact emitC0Rel_valid_ok hv hwGe1 hOutLen3 hnotSmall hnotBig hnotCap
              (by omega) (spliceBytes_take_zero hfit)
        · refine wp_call_jit_is_module_ok hMO progBs p (Eq (outBs.At outPtr) ⋆
              array64 workPtr workWs ⋆ R) hv hnfBv (sep_focus_1_of_3 hm) ?_
          by_cases hmod : moduleOkBool p = true
          · simp only [hmod, ↓reduceIte]; c0_hfast_nogrp_nobound
            · exact hJw (0#64, ()) mem ⟨rfl, by simp [hmod]⟩
            · exact absurd (by assumption : (1#64 : BitVec 64) = 0) (by decide)
          · have hmodF := Bool.eq_false_iff.mpr hmod
            simp only [hmodF, Bool.false_eq_true, ↓reduceIte]; c0_hfast_nogrp_nobound
            · exact absurd (by assumption : (0#64 : BitVec 64) ≠ 0) (by decide)
            · exact hJw (1#64, ()) mem ⟨rfl, by simp [hmodF]⟩
    · c0_hfast_nogrp_nobound <;>
        try exact absurd (by assumption : (0#64 : BitVec 64) ≠ 0) (by decide)
      · have hocLt203 : outCap.toNat < jitTrapModBytesSpec := by
          dsimp only [jitTrapModBytesSpec]; bv_omega
        refine hQ 2#64 outBs workWs mem rfl ?_ hm
        exact emitC0Rel_bad_header_small hBad hwGe1 hoc hocLt203
      · have hocGe203 : jitTrapModBytesSpec ≤ outCap.toNat := by
          dsimp only [jitTrapModBytesSpec]; bv_omega
        have hfitStub : jitEntryStubBytesSpec ≤ outBs.length := by
          rw [hoc]; dsimp only [jitEntryStubBytesSpec, jitTrapModBytesSpec] at *; omega
        refine wp_call_jit_emit_entry_stub hES outBs
          ((Eq (progBs.At modPtr) ⋆ array64 workPtr workWs) ⋆ R) hocLt hfitStub
          (sep_focus_2_of_3 hm) fun m1 hm1 => ?_
        c0_hfast_nogrp_nobound
        have hstubLen : (specEntryStubBytes 0).length = jitEntryStubBytesSpec :=
          specEntryStubBytes_length 0
        have hproLen : (specFnPrologueBytes 6 6).length = 39 := by
          rw [specFnPrologueBytes_length]; rfl
        have hfitPro1 : (BitVec.ofNat 64 jitEntryStubBytesSpec).toNat +
            (specFnPrologueBytes 6 6).length ≤
            (spliceBytes outBs 0 (specEntryStubBytes 0)).length := by
          rw [spliceBytes_length (by simpa [hstubLen] using hfitStub), hoc, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by dsimp only [jitEntryStubBytesSpec]; decide), hproLen]
          dsimp only [jitEntryStubBytesSpec, jitTrapModBytesSpec] at *; omega
        refine wp_call_jit_emit_fn_prologue hFP (spliceBytes outBs 0 (specEntryStubBytes 0))
          ((Eq (progBs.At modPtr) ⋆ array64 workPtr workWs) ⋆ R)
          (by rw [spliceBytes_length (by simpa [hstubLen] using hfitStub)]; exact hocLt)
          hfitPro1 hm1 fun m2 hm2 => ?_
        c0_hfast_nogrp_nobound
        let pfx2 := specEntryStubBytes 0 ++ specFnPrologueBytes 6 6
        have hpfx2Len : pfx2.length = 198 := by
          dsimp only [pfx2]; rw [List.length_append, hstubLen, hproLen]
        have hfitSp2 : 0 + (specEntryStubBytes 0).length + (specFnPrologueBytes 6 6).length ≤
            outBs.length := by
          rw [Nat.zero_add, hstubLen, hproLen, hoc]
          dsimp only [jitEntryStubBytesSpec, jitTrapModBytesSpec] at *; omega
        have hm2Un := sep_unfocus_2_of_3 hm2
        dsimp only [Arg.val] at hm2Un
        have hpos2Eq : (BitVec.ofNat 64 jitEntryStubBytesSpec + BitVec.ofNat 64
            (specFnPrologueBytes (6 : BitVec 64).toNat (6 : BitVec 64).toNat).length).toNat =
            198 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show (6 : BitVec 64).toNat = 6 from rfl, hproLen]
          rfl
        have hm2' : (Eq (progBs.At modPtr) ⋆ Eq ((spliceBytes outBs 0 pfx2).At outPtr) ⋆
            array64 workPtr workWs ⋆ R) m2 := by
          dsimp only [pfx2]
          rw [show (BitVec.ofNat 64 jitEntryStubBytesSpec).toNat = (specEntryStubBytes 0).length
            by rw [BitVec.toNat_ofNat, hstubLen]; decide,
            show (6 : BitVec 64).toNat = 6 from rfl,
            ← Nat.zero_add (specEntryStubBytes 0).length,
            spliceBytes_spliceBytes hfitSp2] at hm2Un
          exact hm2Un
        have hfit3 : pfx2.length + (specInstrBytes pfx2.length (decodeInstr0 29) 0 0).length ≤
            outBs.length := by
          rw [hpfx2Len, show (specInstrBytes 198 (decodeInstr0 29) 0 0).length = 5 by
            rw [specInstrBytes_length]; rfl]
          dsimp only [jitTrapModBytesSpec] at hocGe203; rw [hoc]; exact hocGe203
        refine wp_emit_instr_splice hEI (Eq (progBs.At modPtr)) (array64 workPtr workWs) R
          outBs pfx2 hocLt (by dsimp only [Arg.val]; rw [hpfx2Len]; exact hpos2Eq) hfit3 hm2'
          fun m3 hm3 => ?_
        c0_hfast_nogrp_nobound
        dsimp only [Arg.val] at hm3
        have htrapEq : pfx2 ++ specInstrBytes pfx2.length (decodeInstr0 29) 0 0 =
            specLowerModBytes trapMod0 := by
          dsimp only [pfx2]; rw [hpfx2Len, ← specLowerModBytes_trapMod0]
        rw [show (29 : BitVec 64).toNat = 29 from rfl,
          show (0 : BitVec 64).toNat = 0 from rfl, htrapEq] at hm3
        refine wp_store_array64_mid3 (base := workPtr) (xs := workWs) (i := 0)
          (by simp [Arg.val]) hwPos hm3 fun m4 hm4 => ?_
        c0_hfast_nogrp_nobound
        let wVal : BitVec 64 := BitVec.ofNat 64 jitEntryStubBytesSpec + BitVec.ofNat 64
          (specFnPrologueBytes (6 : BitVec 64).toNat (6 : BitVec 64).toNat).length +
          BitVec.ofNat 64 (specInstrBytes pfx2.length (decodeInstr0 29) 0 0).length
        have hLen4 : (workWs.set 0 wVal).length = workWs.length := List.length_set
        have hSlot4 : ((workWs.set 0 wVal)[0]?.getD 0#64).toNat = jitTrapModBytesSpec := by
          dsimp only [wVal]
          rw [List.getElem?_eq_getElem (by simp; exact hwPos),
            List.getElem_set_self (by simpa using hwPos), Option.getD_some, BitVec.toNat_add,
            hpos2Eq, BitVec.toNat_ofNat, hpfx2Len,
            show (specInstrBytes 198 (decodeInstr0 29) 0 0).length = 5 by
              rw [specInstrBytes_length]; rfl]
        refine hQ 0#64 (spliceBytes outBs 0 (specLowerModBytes trapMod0))
          (workWs.set 0 wVal) m4 hLen4 ?_ hm4
        rw [hSlot4]
        exact emitC0Rel_bad_header_ok hBad hwGe1 hoc hocGe203

theorem emitC0Specs_nodup : (emitC0Specs.map SpecEntry.name).Nodup := by
  decide

private theorem emitC0Env_has_load_le64 : emitC0Env.Has "jit_load_le64" jitLoadLe64Spec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"jit_load_le64", _, _, jitLoadLe64Spec, true⟩)
    (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_emit_le : emitC0Env.Has "jit_emit_le" jitEmitLeSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"jit_emit_le", _, _, jitEmitLeSpec, true⟩)
    (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_slot_disp_bytes :
    emitC0Env.Has "jit_slot_disp_bytes" jitSlotDispBytesSpec :=
  fun _ _ _ _ h =>
    Env.ofTable_of_mem (e := ⟨"jit_slot_disp_bytes", _, _, jitSlotDispBytesSpec, true⟩)
      (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_emit_r15_op : emitC0Env.Has "jit_emit_r15_op" jitEmitR15OpSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"jit_emit_r15_op", _, _, jitEmitR15OpSpec, true⟩)
    (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_emit_rel32 : emitC0Env.Has "jit_emit_rel32" jitEmitRel32Spec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"jit_emit_rel32", _, _, jitEmitRel32Spec, true⟩)
    (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_emit_entry_stub :
    emitC0Env.Has "jit_emit_entry_stub" jitEmitEntryStubSpec :=
  fun _ _ _ _ h =>
    Env.ofTable_of_mem (e := ⟨"jit_emit_entry_stub", _, _, jitEmitEntryStubSpec, true⟩)
      (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_emit_fn_prologue :
    emitC0Env.Has "jit_emit_fn_prologue" jitEmitFnPrologueSpec :=
  fun _ _ _ _ h =>
    Env.ofTable_of_mem (e := ⟨"jit_emit_fn_prologue", _, _, jitEmitFnPrologueSpec, true⟩)
      (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_binop_bytes :
    emitC0Env.Has "jit_binop_bytes" jitBinopBytesSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"jit_binop_bytes", _, _, jitBinopBytesSpec, true⟩)
    (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_instr_bytes :
    emitC0Env.Has "jit_instr_bytes" jitInstrBytesSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"jit_instr_bytes", _, _, jitInstrBytesSpec, true⟩)
    (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_emit_binop :
    emitC0Env.Has "jit_emit_binop" jitEmitBinopSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"jit_emit_binop", _, _, jitEmitBinopSpec, true⟩)
    (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_emit_call : emitC0Env.Has "jit_emit_call" jitEmitCallSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"jit_emit_call", _, _, jitEmitCallSpec, true⟩)
    (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_emit_instr : emitC0Env.Has "jit_emit_instr" jitEmitInstrSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"jit_emit_instr", _, _, jitEmitInstrSpec, true⟩)
    (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_validate_header_mod :
    emitC0Env.Has "jit_validate_header_mod" jitValidateHeaderModSpec :=
  fun _ _ _ _ h =>
    Env.ofTable_of_mem (e := ⟨"jit_validate_header_mod", _, _, jitValidateHeaderModSpec, true⟩)
      (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_find_fn : emitC0Env.Has "jit_find_fn" jitFindFnSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"jit_find_fn", _, _, jitFindFnSpec, true⟩)
    (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_instr_valid_raw :
    emitC0Env.Has "jit_instr_valid_raw" jitInstrValidRawSpec :=
  fun _ _ _ _ h =>
    Env.ofTable_of_mem (e := ⟨"jit_instr_valid_raw", _, _, jitInstrValidRawSpec, true⟩)
      (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_is_guarded_op :
    emitC0Env.Has "jit_is_guarded_op" jitIsGuardedOpSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"jit_is_guarded_op", _, _, jitIsGuardedOpSpec, true⟩)
    (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_mem_width : emitC0Env.Has "jit_mem_width" jitMemWidthSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"jit_mem_width", _, _, jitMemWidthSpec, true⟩)
    (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_is_module_ok :
    emitC0Env.Has "jit_is_module_ok" jitIsModuleOkSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"jit_is_module_ok", _, _, jitIsModuleOkSpec, true⟩)
    (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_pass1 : emitC0Env.Has "jit_x64_pass1" jitX64Pass1Spec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"jit_x64_pass1", _, _, jitX64Pass1Spec, true⟩)
    (by simp [emitC0Specs]) emitC0Specs_nodup h
private theorem emitC0Env_has_pass2 : emitC0Env.Has "jit_x64_pass2" jitX64Pass2Spec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"jit_x64_pass2", _, _, jitX64Pass2Spec, true⟩)
    (by simp [emitC0Specs]) emitC0Specs_nodup h

theorem emitC0Mod_acyclic : emitC0_module.checkAcyclic = true := by t_kernel_rfl

theorem emitC0Mod_ok : LeanQbe.T.ModuleOk emitC0Env emitC0_module :=
  Env.ofTable_moduleOk emitC0Mod_acyclic
    ⟨ jit_load_le64_wf, jit_emit_le_wf, jit_slot_disp_bytes_wf, jit_emit_r15_op_wf,
      jit_emit_rel32_wf, jit_emit_entry_stub_wf, jit_emit_fn_prologue_wf, jit_binop_bytes_wf,
      jit_instr_bytes_wf, jit_emit_binop_wf, jit_emit_call_wf, jit_emit_instr_wf,
      jit_validate_header_mod_wf, jit_find_fn_wf, jit_instr_valid_raw_wf,
      jit_is_guarded_op_wf, jit_mem_width_wf, jit_is_module_ok_wf,
      jit_x64_pass1_wf, jit_x64_pass2_wf, jit_x64_emit_lqb0_wf, trivial ⟩
    ⟨ .of (jit_load_le64_wp _),
      .of (jit_emit_le_wp _),
      .of (jit_slot_disp_bytes_wp _),
      .of (jit_emit_r15_op_wp _ emitC0Env_has_emit_le),
      .of (jit_emit_rel32_wp _ emitC0Env_has_emit_le),
      .of (jit_emit_entry_stub_wp _ emitC0Env_has_emit_le),
      .of (jit_emit_fn_prologue_wp _ emitC0Env_has_emit_le emitC0Env_has_emit_r15_op),
      .of (jit_binop_bytes_wp _ emitC0Env_has_slot_disp_bytes),
      .of (jit_instr_bytes_wp _ emitC0Env_has_slot_disp_bytes emitC0Env_has_binop_bytes),
      .of (jit_emit_binop_wp _ emitC0Env_has_emit_le emitC0Env_has_slot_disp_bytes
        emitC0Env_has_emit_r15_op),
      .of (jit_emit_call_wp _ emitC0Env_has_emit_le emitC0Env_has_slot_disp_bytes
        emitC0Env_has_emit_r15_op emitC0Env_has_emit_rel32),
      .of (jit_emit_instr_wp _ emitC0Env_has_emit_le emitC0Env_has_slot_disp_bytes
        emitC0Env_has_emit_r15_op emitC0Env_has_emit_rel32 emitC0Env_has_emit_binop
        emitC0Env_has_emit_call),
      .of (jit_validate_header_mod_wp _ emitC0Env_has_load_le64),
      .of (jit_find_fn_wp _ emitC0Env_has_load_le64),
      .of (jit_instr_valid_raw_wp _ emitC0Env_has_find_fn emitC0Env_has_load_le64),
      .of (jit_is_guarded_op_wp _),
      .of (jit_mem_width_wp _),
      .of (jit_is_module_ok_wp _ emitC0Env_has_load_le64 emitC0Env_has_instr_valid_raw
        emitC0Env_has_is_guarded_op emitC0Env_has_mem_width),
      .of (jit_x64_pass1_wp _ emitC0Env_has_load_le64 emitC0Env_has_slot_disp_bytes
        emitC0Env_has_instr_bytes emitC0Env_has_instr_valid_raw),
      .of (jit_x64_pass2_wp _ emitC0Env_has_load_le64 emitC0Env_has_emit_entry_stub
        emitC0Env_has_emit_fn_prologue emitC0Env_has_emit_instr emitC0Env_has_instr_valid_raw
        emitC0Env_has_mem_width),
      .of (jit_x64_emit_lqb0_wp _ emitC0Env_has_validate_header_mod emitC0Env_has_emit_entry_stub
        emitC0Env_has_emit_fn_prologue emitC0Env_has_emit_instr emitC0Env_has_load_le64
        emitC0Env_has_is_module_ok emitC0Env_has_pass1 emitC0Env_has_pass2),
      trivial ⟩

#assert_std3 emitC0Mod_ok

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0
