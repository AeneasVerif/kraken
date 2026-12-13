/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Program
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0.Proofs
import LeanQbe.T.FlatLemmas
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

/-!
# Pass-1, Pass-2, Top-Level `jit_x64_emit_lqb0` WP Proofs & `ModuleOk` (`JitX64.EmitC0ProofsDriver`)

Architecture-free (`0` ISA imports, `framecalc.check true`, `<= std3`):
1. Pure `WsHolds`, `ModFits`, `JitModOk`, `Pass1WorkOk`, and `specLowerModBytes` lemmas.
2. FrameCalc WP proofs for strictly linear `jit_x64_pass1`, `jit_x64_pass2`, and unified 6-arg
   Stage T2 `jit_x64_emit_lqb0` (composed directly with `SfiWrapC0.sfi_materialize_mod`).
3. Closed 31-function module soundness `emitC0Mod_ok : ModuleOk emitC0Env emitC0_module`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure `WsHolds`, `ModFits`, `JitModOk`, & Layout Lemmas -/

private theorem bv64_and_u8_toNat (w : BitVec 64) : (w &&& 0xFF#64).toNat = w.toNat % 256 := by
  rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_shr_u8_toNat (w : BitVec 64) (k : Nat) :
    ((w >>> k) &&& 0xFF#64).toNat = (w.toNat / 2 ^ k) % 256 := by
  rw [bv64_and_u8_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_shr32_toNat (w : BitVec 64) : (w >>> (32 : Nat)).toNat = w.toNat / 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_mul8_addr {base idx : BitVec 64} {n : Nat}
    (hi : idx.toNat = n) (_hbd : 8 * n < 2 ^ 64) :
    base + idx * 8#64 = base + BitVec.ofNat 64 (8 * n) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hi]
  omega

private theorem fnWordOffAux_acc' (fns : List FlatFn0) (acc i : Nat) :
    fnWordOffAux fns acc i = acc + fnWordOffAux fns 0 i := by
  induction fns generalizing acc i with
  | nil => cases i <;> simp [fnWordOffAux]
  | cons f rest ih =>
    cases i with
    | zero => simp [fnWordOffAux]
    | succ k =>
      simp only [fnWordOffAux]
      rw [ih, ih (0 + 1 + f.code.length)]
      omega

private theorem encodeFnsWords_drop' (fns : List FlatFn0) (i : Nat) (fn : FlatFn0)
    (hfn : getFn? fns i = some fn) :
    ∃ rest, (encodeFnsWords fns).drop (fnWordOffAux fns 0 i) = encodeFn0Words fn ++ rest := by
  induction fns generalizing i with
  | nil => cases hfn
  | cons f fs ih =>
    cases i with
    | zero =>
      simp only [getFn?, Option.some.injEq] at hfn
      subst hfn
      exact ⟨encodeFnsWords fs, by simp [fnWordOffAux, encodeFnsWords]⟩
    | succ k =>
      simp only [getFn?] at hfn
      obtain ⟨r, hr⟩ := ih k hfn
      refine ⟨r, ?_⟩
      simp only [fnWordOffAux, encodeFnsWords]
      rw [fnWordOffAux_acc', show 0 + 1 + f.code.length + fnWordOffAux fs 0 k =
        (encodeFn0Words f).length + fnWordOffAux fs 0 k by simp [encodeFn0Words]; omega,
        List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left, hr]

private theorem ws_fn_word {ws : List (BitVec 64)} {M : FlatMod0} {fi : Nat} {fn : FlatFn0}
    (hws : WsHolds ws M) (hfn : getFn? M.fns fi = some fn) {j : Nat}
    (hj : j < (encodeFn0Words fn).length) :
    fnWordOff M.fns fi + j < ws.length ∧
    fnWordOff M.fns fi + j < (encodeMod0Words M).length ∧
    ws[fnWordOff M.fns fi + j]?.getD 0#64 = BitVec.ofNat 64 ((encodeFn0Words fn)[j]'hj) := by
  obtain ⟨r, hr⟩ := encodeFnsWords_drop' M.fns fi fn hfn
  have hE : (encodeMod0Words M).drop (fnWordOff M.fns fi) = encodeFn0Words fn ++ r := by
    simp only [encodeMod0Words, fnWordOff]
    rw [fnWordOffAux_acc', show 2 + fnWordOffAux M.fns 0 fi = fnWordOffAux M.fns 0 fi + 1 + 1 by
      omega]
    simpa using hr
  have hget : (encodeMod0Words M)[fnWordOff M.fns fi + j]? =
      some ((encodeFn0Words fn)[j]'hj) := by
    rw [← List.getElem?_drop, hE, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  have hlt : fnWordOff M.fns fi + j < (encodeMod0Words M).length :=
    (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨t, ht⟩ := hws
  have hlt' : fnWordOff M.fns fi + j < ws.length := by rw [← ht]; simp; omega
  refine ⟨hlt', hlt, ?_⟩
  rw [← ht, List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hget]
  rfl

private theorem ws_hdr_01 {ws : List (BitVec 64)} {M : FlatMod0} (hW : WsHolds ws M)
    (hF : ModFits M) :
    (ws[0]?.getD 0#64) >>> (32 : Nat) = BitVec.ofNat 64 M.fns.length ∧
    (ws[1]?.getD 0#64) &&& (4294967295 : BitVec 64) = BitVec.ofNat 64 M.outLen ∧
    (ws[1]?.getD 0#64) >>> (32 : Nat) = BitVec.ofNat 64 M.maxDepth ∧
    2 ≤ ws.length := by
  obtain ⟨t, ht⟩ := hW
  obtain ⟨hout, hmd, hnf, _, _⟩ := hF
  rw [← ht]
  simp only [encodeMod0Words, List.map_cons, List.cons_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.length_cons]
  refine ⟨?_, ?_, ?_, by omega⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    dsimp only [u32Mod, lqb0Magic] at *; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have hmask : (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
    dsimp only [u32Mod] at *; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    dsimp only [u32Mod] at *; omega

private theorem ws_hdr_word {ws : List (BitVec 64)} {M : FlatMod0} {fi : Nat} {fn : FlatFn0}
    (hws : WsHolds ws M) (hfits : ModFits M) (hfn : getFn? M.fns fi = some fn) :
    fnWordOff M.fns fi < ws.length ∧
    fnWordOff M.fns fi + 1 + fn.code.length ≤ (encodeMod0Words M).length ∧
    let h := ws[fnWordOff M.fns fi]?.getD 0#64
    (h &&& 255).toNat = fn.numArgs ∧
    ((h >>> (8 : Nat)) &&& 255).toNat = fn.numRegs ∧
    (h >>> (32 : Nat)).toNat = fn.code.length := by
  have hj0 : 0 < (encodeFn0Words fn).length := by simp [encodeFn0Words]
  obtain ⟨h1, _, h3⟩ := ws_fn_word hws hfn hj0
  have hjEnd : fn.code.length < (encodeFn0Words fn).length := by simp [encodeFn0Words]
  have hend := (ws_fn_word hws hfn hjEnd).2.1
  have hf := hfits.2.2.2.2 fn (getFn?_mem hfn)
  have hlenE := hfits.2.2.2.1
  refine ⟨by simpa using h1, by omega, ?_⟩
  simp only [Nat.add_zero] at h3
  rw [h3]
  have hto : (BitVec.ofNat 64 ((encodeFn0Words fn)[0]'hj0)).toNat =
      fn.numArgs + 256 * fn.numRegs + 4294967296 * fn.code.length := by
    simp only [encodeFn0Words, List.getElem_cons_zero, BitVec.toNat_ofNat]
    dsimp only [u32Mod] at hlenE ⊢; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [show (255 : BitVec 64) = 0xFF#64 from rfl, bv64_and_u8_toNat, hto]; omega
  · rw [show (255 : BitVec 64) = 0xFF#64 from rfl, bv64_shr_u8_toNat, hto]; omega
  · rw [bv64_shr32_toNat, hto]; omega

private theorem ws_instr_word {ws : List (BitVec 64)} {M : FlatMod0} {fi : Nat} {fn : FlatFn0}
    (hws : WsHolds ws M) (hfits : ModFits M) (hfn : getFn? M.fns fi = some fn) {pc : Nat}
    (hpc : pc < fn.code.length) :
    fnWordOff M.fns fi + 1 + pc < ws.length ∧
    fnWordOff M.fns fi + 1 + pc < (encodeMod0Words M).length ∧
    let ins := fn.code[pc]'hpc
    let w := ws[fnWordOff M.fns fi + 1 + pc]?.getD 0#64
    (w &&& 255).toNat = ins.op ∧
    ((w >>> (8 : Nat)) &&& 255).toNat = ins.dst ∧
    ((w >>> (16 : Nat)) &&& 255).toNat = ins.src1 ∧
    ((w >>> (24 : Nat)) &&& 255).toNat = ins.src2 ∧
    (w >>> (32 : Nat)).toNat = ins.imm ∧
    decodeInstr0 w.toNat = ins := by
  have hj : pc + 1 < (encodeFn0Words fn).length := by simp [encodeFn0Words]; omega
  obtain ⟨h1, h2, h3⟩ := ws_fn_word hws hfn hj
  have hfit := (hfits.2.2.2.2 fn (getFn?_mem hfn)).2.2 _ (List.getElem_mem hpc)
  have hidx : fnWordOff M.fns fi + 1 + pc = fnWordOff M.fns fi + (pc + 1) := by omega
  refine ⟨hidx ▸ h1, hidx ▸ h2, ?_⟩
  rw [hidx, h3]
  simp only [encodeFn0Words, List.getElem_cons_succ, List.getElem_map]
  rcases hfit with ⟨h0, hd, hs1, hs2, him⟩
  have hv : (BitVec.ofNat 64 (encodeInstr0 (fn.code[pc]'hpc))).toNat =
      (fn.code[pc]'hpc).op + 256 * (fn.code[pc]'hpc).dst + 65536 * (fn.code[pc]'hpc).src1 +
        16777216 * (fn.code[pc]'hpc).src2 + 4294967296 * (fn.code[pc]'hpc).imm := by
    simp only [encodeInstr0, BitVec.toNat_ofNat]
    dsimp only [u32Mod] at him ⊢; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (255 : BitVec 64) = 0xFF#64 from rfl, bv64_and_u8_toNat, hv]; omega
  · rw [show (255 : BitVec 64) = 0xFF#64 from rfl, bv64_shr_u8_toNat, hv]; omega
  · rw [show (255 : BitVec 64) = 0xFF#64 from rfl, bv64_shr_u8_toNat, hv]; omega
  · rw [show (255 : BitVec 64) = 0xFF#64 from rfl, bv64_shr_u8_toNat, hv]; omega
  · rw [bv64_shr32_toNat, hv]; omega
  · rw [decodeInstr0_eq, hv]
    cases hins : fn.code[pc]'hpc with
    | mk op dst src1 src2 imm =>
      simp only [hins] at h0 hd hs1 hs2 him ⊢
      dsimp only [u32Mod] at him
      simp only [Instr0.mk.injEq]; omega

private theorem wsHolds_of_eq_prefix {ws1 ws2 : List (BitVec 64)} {M : FlatMod0}
    (hW : WsHolds ws1 M) (hlen : ws2.length = ws1.length)
    (heq : ∀ i, i < (encodeMod0Words M).length → ws2[i]? = ws1[i]?) :
    WsHolds ws2 M := by
  obtain ⟨t, ht⟩ := hW
  refine ⟨ws2.drop (encodeMod0Words M).length, ?_⟩
  have hprefLen : ((encodeMod0Words M).map (BitVec.ofNat 64)).length = (encodeMod0Words M).length :=
    List.length_map _
  have hle : (encodeMod0Words M).length ≤ ws2.length := by rw [hlen, ← ht]; simp
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2
  by_cases hlt : i < (encodeMod0Words M).length
  · rw [List.getElem_append_left (by omega)]
    have h1 : ws2[i]? = some (ws2[i]'hi2) := List.getElem?_eq_getElem hi2
    have h2 : ws1[i]? = some (((encodeMod0Words M).map (BitVec.ofNat 64))[i]'(by omega)) := by
      rw [← ht, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
    have h3 := (heq i hlt).symm.trans h1
    rw [h2] at h3; exact Option.some.inj h3
  · rw [List.getElem_append_right (by omega), List.getElem_drop]
    congr 1; rw [hprefLen]; omega

private theorem wsHolds_set_ge {ws : List (BitVec 64)} {M : FlatMod0} {idx : Nat} {v : BitVec 64}
    (hW : WsHolds ws M) (hge : (encodeMod0Words M).length ≤ idx) :
    WsHolds (ws.set idx v) M :=
  wsHolds_of_eq_prefix hW (List.length_set) (fun i hi => List.getElem?_set_ne (by omega))

private theorem fnWordOff_lt_of_lt {fns : List FlatFn0} {fi' fi : Nat} {fn' : FlatFn0} {pc' : Nat}
    (hlt : fi' < fi) (hfn' : getFn? fns fi' = some fn') (hpc' : pc' < fn'.code.length) :
    fnWordOff fns fi' + 1 + pc' < fnWordOff fns fi := by
  have h1 : fnWordOff fns fi' + 1 + fn'.code.length = fnWordOff fns (fi' + 1) :=
    (fnWordOff_succ fns fi' fn' hfn').symm
  have hmono : ∀ (xs : List FlatFn0) (acc a b : Nat),
      a ≤ b → fnWordOffAux xs acc a ≤ fnWordOffAux xs acc b := by
    intro xs
    induction xs with
    | nil => intro acc a b _; simp [fnWordOffAux]
    | cons f rest ih =>
      intro acc a b hab
      cases a with
      | zero =>
        cases b with
        | zero => exact Nat.le_refl _
        | succ k =>
          simp only [fnWordOffAux]
          have := ih (acc + 1 + f.code.length) 0 k (Nat.zero_le _)
          cases rest <;> simp only [fnWordOffAux] at this ⊢ <;> omega
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' => exact ih _ a' b' (by omega)
  have h2 : fnWordOff fns (fi' + 1) ≤ fnWordOff fns fi := hmono fns 2 (fi' + 1) fi hlt
  omega

private theorem instrBytesSpec_le_108 (ins : Instr0) : instrBytesSpec ins ≤ 108 := by
  have h1 := slotDispBytesSpec_le_4 ins.dst
  have h2 := slotDispBytesSpec_le_4 ins.src1
  have h3 := slotDispBytesSpec_le_4 ins.src2
  unfold instrBytesSpec instrBodyBytesSpec jitFuelPrefixBytesSpec
  cases opKind ins.op
  all_goals dsimp only [binOpBytesSpec]
  all_goals repeat (split <;> try omega)
  all_goals omega

private theorem codeBytesSpec_le_mul (code : List Instr0) :
    codeBytesSpec code ≤ 108 * code.length := by
  induction code with
  | nil => simp [codeBytesSpec]
  | cons x rest ih =>
    have := instrBytesSpec_le_108 x
    simp only [codeBytesSpec, List.length_cons]; omega

private theorem fnsBytesSpec_le_words (fns : List FlatFn0) :
    fnsBytesSpec fns ≤ 108 * (encodeFnsWords fns).length := by
  induction fns with
  | nil => simp [fnsBytesSpec]
  | cons fn rest ih =>
    have hc := codeBytesSpec_le_mul fn.code
    have hp := slotDispBytesSpec_le_4 fn.numArgs
    simp only [fnsBytesSpec, fnBytesSpec, fnPrologueBytesSpec, encodeFnsWords, encodeFn0Words,
      List.length_append, List.length_cons, List.length_map]
    omega

private theorem totalBytesSpec_lt_pow64 {M : FlatMod0} (hF : ModFits M) :
    totalBytesSpec M < 2 ^ 64 := by
  have h1 := fnsBytesSpec_le_words M.fns
  have h2 := hF.2.2.2.1
  simp only [encodeMod0Words, List.length_cons] at h2
  simp only [totalBytesSpec, jitEntryStubBytesSpec]
  dsimp only [u32Mod] at h2
  omega

private theorem fnStartOffAuxSpec_add (acc d : Nat) (fns : List FlatFn0) (i : Nat) :
    fnStartOffAuxSpec (acc + d) fns i = fnStartOffAuxSpec acc fns i + d := by
  induction fns generalizing acc i with
  | nil => cases i <;> rfl
  | cons fn rest ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [fnStartOffAuxSpec]
      rw [show acc + d + fnBytesSpec fn = (acc + fnBytesSpec fn) + d by omega]
      exact ih (acc + fnBytesSpec fn) k

private theorem fnStartOffAuxSpec_succ (acc : Nat) (fns : List FlatFn0) (fi : Nat) (fn : FlatFn0)
    (hfn : getFn? fns fi = some fn) :
    fnStartOffAuxSpec acc fns (fi + 1) = fnStartOffAuxSpec acc fns fi + fnBytesSpec fn := by
  induction fns generalizing acc fi with
  | nil => cases hfn
  | cons f rest ih =>
    cases fi with
    | zero =>
      simp only [getFn?, Option.some.injEq] at hfn; subst hfn
      simp only [fnStartOffAuxSpec, fnStartOffAuxSpec_add]
      cases rest <;> simp [fnStartOffAuxSpec]
    | succ k => exact ih (acc + fnBytesSpec f) k hfn

private theorem fnStartOffSpec_succ {M : FlatMod0} {fi : Nat} {fn : FlatFn0}
    (hfn : getFn? M.fns fi = some fn) :
    fnStartOffSpec M (fi + 1) = fnStartOffSpec M fi + fnBytesSpec fn :=
  fnStartOffAuxSpec_succ jitEntryStubBytesSpec M.fns fi fn hfn

private theorem fnStartOffAuxSpec_len (acc : Nat) (fns : List FlatFn0) :
    fnStartOffAuxSpec acc fns fns.length = acc + fnsBytesSpec fns := by
  induction fns generalizing acc with
  | nil => rfl
  | cons fn rest ih =>
    simp only [List.length_cons, fnStartOffAuxSpec, fnsBytesSpec]
    rw [ih (acc + fnBytesSpec fn)]; omega

theorem fnStartOffSpec_len (M : FlatMod0) :
    fnStartOffSpec M M.fns.length = totalBytesSpec M :=
  fnStartOffAuxSpec_len jitEntryStubBytesSpec M.fns

private theorem fnStartOffAuxSpec_le_total (acc : Nat) (fns : List FlatFn0) (i : Nat) :
    fnStartOffAuxSpec acc fns i ≤ acc + fnsBytesSpec fns := by
  induction fns generalizing acc i with
  | nil => simp [fnStartOffAuxSpec, fnsBytesSpec]
  | cons fn rest ih =>
    cases i with
    | zero => simp [fnStartOffAuxSpec, fnsBytesSpec]
    | succ k =>
      simp only [fnStartOffAuxSpec, fnsBytesSpec]
      have := ih (acc + fnBytesSpec fn) k; omega

private theorem fnStartOffSpec_le_total (M : FlatMod0) (fi : Nat) :
    fnStartOffSpec M fi ≤ totalBytesSpec M :=
  fnStartOffAuxSpec_le_total jitEntryStubBytesSpec M.fns fi

private theorem pcOffsetAuxSpec_add (acc d : Nat) (code : List Instr0) (pc : Nat) :
    pcOffsetAuxSpec (acc + d) code pc = pcOffsetAuxSpec acc code pc + d := by
  induction code generalizing acc pc with
  | nil => cases pc <;> rfl
  | cons ins rest ih =>
    cases pc with
    | zero => rfl
    | succ k =>
      simp only [pcOffsetAuxSpec]
      rw [show acc + d + instrBytesSpec ins = (acc + instrBytesSpec ins) + d by omega]
      exact ih (acc + instrBytesSpec ins) k

private theorem pcOffsetAuxSpec_succ (acc : Nat) (code : List Instr0) (pc : Nat) (ins : Instr0)
    (h : getInstr? code pc = some ins) :
    pcOffsetAuxSpec acc code (pc + 1) = pcOffsetAuxSpec acc code pc + instrBytesSpec ins := by
  induction code generalizing acc pc with
  | nil => cases h
  | cons i0 rest ih =>
    cases pc with
    | zero =>
      simp only [getInstr?, Option.some.injEq] at h; subst h
      simp only [pcOffsetAuxSpec, pcOffsetAuxSpec_add]
      cases rest <;> simp [pcOffsetAuxSpec]
    | succ k => exact ih (acc + instrBytesSpec i0) k h

private theorem pcOffsetAuxSpec_len (acc : Nat) (code : List Instr0) :
    pcOffsetAuxSpec acc code code.length = acc + codeBytesSpec code := by
  induction code generalizing acc with
  | nil => rfl
  | cons ins rest ih =>
    simp only [List.length_cons, pcOffsetAuxSpec, codeBytesSpec]
    rw [ih (acc + instrBytesSpec ins)]; omega

private theorem pcOffsetAuxSpec_le_total (acc : Nat) (code : List Instr0) (pc : Nat) :
    pcOffsetAuxSpec acc code pc ≤ acc + codeBytesSpec code := by
  induction code generalizing acc pc with
  | nil => simp [pcOffsetAuxSpec, codeBytesSpec]
  | cons ins rest ih =>
    cases pc with
    | zero => simp [pcOffsetAuxSpec, codeBytesSpec]
    | succ k =>
      simp only [pcOffsetAuxSpec, codeBytesSpec]
      have := ih (acc + instrBytesSpec ins) k; omega

private theorem instrStartOffSpec_zero {M : FlatMod0} {fi : Nat} {fn : FlatFn0}
    (hfn : getFn? M.fns fi = some fn) :
    instrStartOffSpec M fi 0 = fnStartOffSpec M fi + fnPrologueBytesSpec fn := by
  simp only [instrStartOffSpec, hfn]
  cases fn.code <;> rfl

private theorem instrStartOffSpec_succ {M : FlatMod0} {fi : Nat} {fn : FlatFn0}
    {pc : Nat} {ins : Instr0} (hfn : getFn? M.fns fi = some fn)
    (hins : getInstr? fn.code pc = some ins) :
    instrStartOffSpec M fi (pc + 1) = instrStartOffSpec M fi pc + instrBytesSpec ins := by
  simp only [instrStartOffSpec, hfn]
  exact pcOffsetAuxSpec_succ _ fn.code pc ins hins

private theorem instrStartOffSpec_end {M : FlatMod0} {fi : Nat} {fn : FlatFn0}
    (hfn : getFn? M.fns fi = some fn) :
    instrStartOffSpec M fi fn.code.length = fnStartOffSpec M (fi + 1) := by
  simp only [instrStartOffSpec, hfn, pcOffsetAuxSpec_len, fnStartOffSpec_succ hfn, fnBytesSpec]
  omega

private theorem instrStartOffSpec_le_total (M : FlatMod0) (fi pc : Nat) :
    instrStartOffSpec M fi pc ≤ totalBytesSpec M := by
  unfold instrStartOffSpec
  cases hfn : getFn? M.fns fi with
  | none => exact fnStartOffSpec_le_total M fi
  | some fn =>
    dsimp only
    have h1 := pcOffsetAuxSpec_le_total (fnStartOffSpec M fi + fnPrologueBytesSpec fn) fn.code pc
    have h2 : fnStartOffSpec M fi + fnBytesSpec fn = fnStartOffSpec M (fi + 1) :=
      (fnStartOffSpec_succ hfn).symm
    have h3 := fnStartOffSpec_le_total M (fi + 1)
    dsimp only [fnBytesSpec] at h2; omega

private theorem moduleOk_instrValidRaw {M : FlatMod0} (hOk : ModuleOk M)
    {fi : Nat} {fn : FlatFn0} (hfn : getFn? M.fns fi = some fn)
    {pc : Nat} {ins : Instr0} (hins : getInstr? fn.code pc = some ins) :
    instrValidRaw M.fns fn ins = true := by
  have hm : moduleOkBool M = true := hOk
  unfold moduleOkBool at hm
  have hfok := (Bool.and_eq_true _ _).mp hm |>.2
  have hfnMem : fn ∈ M.fns := getFn?_mem hfn
  have hfnOk : fnOkBool M.fns fn = true := by
    have hgo : ∀ xs, fnsOkBool M.fns xs = true → ∀ f ∈ xs, fnOkBool M.fns f = true := by
      intro xs hc f hf
      induction xs with
      | nil => cases hf
      | cons y ys ih =>
        simp only [fnsOkBool, Bool.and_eq_true] at hc
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact hc.1
        · exact ih hc.2 hf'
    exact hgo M.fns hfok fn hfnMem
  unfold fnOkBool at hfnOk
  have hcodeOk := (Bool.and_eq_true _ _).mp hfnOk |>.2
  have hinsMem : ins ∈ fn.code := by
    have hgo : ∀ code k, getInstr? code k = some ins → ins ∈ code := by
      intro code
      induction code with
      | nil => intro k hk; cases hk
      | cons c cs ih =>
        intro k hk
        cases k with
        | zero => simp only [getInstr?, Option.some.injEq] at hk; subst hk; simp
        | succ k' => exact List.mem_cons_of_mem _ (ih k' hk)
    exact hgo fn.code pc hins
  have hgo2 : ∀ code k, codeOkAux M.fns fn k code = true →
      ∀ i ∈ code, instrValidRaw M.fns fn i = true := by
    intro code k hc i hi
    induction code generalizing k with
    | nil => cases hi
    | cons c cs ih =>
      simp only [codeOkAux, Bool.and_eq_true] at hc
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact hc.1.1.1
      · exact ih (k + 1) hc.2 hi'
  exact hgo2 fn.code 0 hcodeOk ins hinsMem

private theorem getInstr?_of_lt {code : List Instr0} {k : Nat} (hk : k < code.length) :
    getInstr? code k = some (code[k]'hk) := by
  induction code generalizing k with
  | nil => simp at hk
  | cons c cs ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih (by simpa using hk)

private theorem jmp_imm_lt_of_moduleOk {M : FlatMod0} (hOk : ModuleOk M)
    {fi : Nat} {fn : FlatFn0} (hfn : getFn? M.fns fi = some fn)
    {pc : Nat} {ins : Instr0} (hins : getInstr? fn.code pc = some ins)
    (hop : ins.op = 23 ∨ ins.op = 24) :
    ins.imm < fn.code.length := by
  have hv := moduleOk_instrValidRaw hOk hfn hins
  rw [instrValidRaw_char] at hv
  rcases hop with h23 | h24
  · rw [h23] at hv; simp at hv; exact hv
  · rw [h24] at hv; simp at hv; exact hv.2

private theorem call_imm_lt_of_moduleOk {M : FlatMod0} (hOk : ModuleOk M)
    {fi : Nat} {fn : FlatFn0} (hfn : getFn? M.fns fi = some fn)
    {pc : Nat} {ins : Instr0} (hins : getInstr? fn.code pc = some ins)
    (hop : ins.op = 25) :
    ins.imm < M.fns.length := by
  have hv := moduleOk_instrValidRaw hOk hfn hins
  rw [instrValidRaw_char, hop] at hv
  simp only [show ¬ (25 ≤ 1) by decide, show ¬ (25 = 2) by decide, show ¬ (25 ≤ 16) by decide,
    show ¬ (25 ≤ 19) by decide, show ¬ (25 ≤ 22) by decide, show ¬ (25 = 23) by decide,
    show ¬ (25 = 24) by decide, ↓reduceIte] at hv
  split at hv
  · cases hgf : getFn? M.fns ins.imm with
    | none => rw [hgf] at hv; cases hv
    | some _ => exact getFn?_lt_length hgf
  · cases hv

private theorem opKind_jmp_jnz_call (op : Nat) :
    (opKind op = .jmp → op = 23) ∧
    (opKind op = .jnz → op = 24) ∧
    (opKind op = .call → op = 25) := by
  by_cases hlt : op < 30
  · iterate 30
      rcases op with _ | op
      · simp [opKind]
    omega
  · have hbad : opKind op = .bad := opKind_lt30 op (by omega)
    rw [hbad]; exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩

private theorem specInstrBytes_irrel (cur : Nat) (ins : Instr0) (j1 j2 c1 c2 : Nat)
    (hj : ins.op = 23 ∨ ins.op = 24 → j1 = j2) (hc : ins.op = 25 → c1 = c2) :
    specInstrBytes cur ins j1 c1 = specInstrBytes cur ins j2 c2 := by
  unfold specInstrBytes
  congr 1
  unfold specInstrBodyBytes
  obtain ⟨h23, h24, h25⟩ := opKind_jmp_jnz_call ins.op
  generalize hk : opKind ins.op = k
  cases k with
  | jmp => rw [hj (Or.inl (h23 hk))]
  | jnz => rw [hj (Or.inr (h24 hk))]
  | call => rw [hc (h25 hk)]
  | _ => rfl

private theorem drop_getFn?_cons {fns : List FlatFn0} {fi : Nat} {fn : FlatFn0}
    (hfn : getFn? fns fi = some fn) :
    fns.drop fi = fn :: fns.drop (fi + 1) := by
  induction fns generalizing fi with
  | nil => cases hfn
  | cons f rest ih =>
    cases fi with
    | zero => simp only [getFn?, Option.some.injEq] at hfn; subst hfn; rfl
    | succ k => exact ih hfn

private theorem drop_getInstr?_cons {code : List Instr0} {pc : Nat} {ins : Instr0}
    (hins : getInstr? code pc = some ins) :
    code.drop pc = ins :: code.drop (pc + 1) := by
  induction code generalizing pc with
  | nil => cases hins
  | cons c rest ih =>
    cases pc with
    | zero => simp only [getInstr?, Option.some.injEq] at hins; subst hins; rfl
    | succ k => exact ih hins

private theorem metaOfWords_set4 (ws : List (BitVec 64)) (hlen : 4 ≤ ws.length)
    (a0 a1 a2 a3 : BitVec 64) :
    metaOfWords ((((ws.set 0 a0).set 1 a1).set 2 a2).set 3 a3) =
      ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat != 0⟩ := by
  match ws, hlen with
  | _ :: _ :: _ :: _ :: _, _ => rfl

private theorem emitMod_valid_caps {progBs : List UInt8} (hlen : progBs.length < maxArenaLen)
    (hwh : wireHeaderOk progBs = true) :
    let M := emitMod progBs
    (encodeMod0Words M).length ≤ 2 * (progBs.length / 8) ∧
    M.fns.length ≤ progBs.length / 8 := by
  obtain ⟨m0, hv⟩ := (wireHeaderOk_iff_validModBytes hlen).mp hwh
  have hw := valid_words_length hv
  have hwrap := encodeFnsWords_wrap_le m0.fns m0.fns
  have hflen : m0.fns.length ≤ (encodeFnsWords m0.fns).length := by
    have hgo : ∀ xs : List FlatFn0, xs.length ≤ (encodeFnsWords xs).length := by
      intro xs; induction xs with
      | nil => simp [encodeFnsWords]
      | cons f rs ih =>
        simp only [encodeFnsWords, encodeFn0Words, List.length_append, List.length_cons,
          List.length_map]; omega
    exact hgo m0.fns
  dsimp only
  rw [emitMod_of_valid hv]
  simp only [encodeMod0Words, List.length_cons] at hw
  split
  · simp only [encodeMod0Words, List.length_cons]; omega
  · simp only [encodeMod0Words, wrapMod0, List.length_cons, List.length_map]; omega

/-! ## 2. FrameCalc WP Proof for `jit_x64_pass1` (Strictly Linear `O(m_words)`) -/

theorem jit_x64_pass1_wp (Γ : Env)
    (hDisp : Γ.Has "jit_slot_disp_bytes" jitSlotDispBytesSpec)
    (hIB : Γ.Has "jit_instr_bytes" jitInstrBytesSpec) :
    ∀ xs m Q X, jitX64Pass1Spec xs m Q X → Func.wp Γ jit_x64_pass1_body xs m Q X := by
  rintro ⟨workPtr, mCap, numFns, ⟨⟩⟩ m Q X
    ⟨M, workWs, R, hW0, hM, hmCapGe, hnfEq, hwLen, hw64, hm, hPost⟩
  have hFits := hM.2
  have htot64 := totalBytesSpec_lt_pow64 hFits
  have hnfLt : M.fns.length < 2 ^ 64 := by
    have := hFits.2.2.1; dsimp only [u32Mod] at this; omega
  have hnfNat : numFns.toNat = M.fns.length := by
    rw [hnfEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnfLt]
  unfold Func.wp jit_x64_pass1_body
  let InvOut : Tup Val [i64, i64, i64] → Mem 64 → Prop := fun (cur, wi, fi, ()) m1 =>
    ∃ ws1,
      ws1.length = workWs.length ∧
      WsHolds ws1 M ∧
      fi.toNat ≤ M.fns.length ∧
      wi.toNat = fnWordOff M.fns fi.toNat ∧
      cur.toNat = fnStartOffSpec M fi.toNat ∧
      (∀ fi', fi' < fi.toNat →
        ws1[2 * mCap.toNat + fi']?.getD 0#64 = BitVec.ofNat 64 (fnStartOffSpec M fi')) ∧
      (∀ fi' fn' pc' ins', fi' < fi.toNat →
        getFn? M.fns fi' = some fn' → getInstr? fn'.code pc' = some ins' →
        ws1[mCap.toNat + fnWordOff M.fns fi' + 1 + pc']?.getD 0#64 =
          BitVec.ofNat 64 (instrStartOffSpec M fi' pc')) ∧
      (array64 workPtr ws1 ⋆ R) m1
  c0_hfast_nogrp_nobound
  refine wp_loop_inv InvOut (fun (_, _, fi, ()) _ => M.fns.length - fi.toNat)
    (fun J hJ => ?_) (fun J (cur, wi, fi, ()) m1 hInv ih => ?_)
  · apply hJ
    refine ⟨workWs, rfl, hW0, Nat.zero_le _, ?_, ?_,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), hm⟩
    · dsimp only [Arg.val]
      rw [show (2 : BitVec 64).toNat = 2 from rfl, show (0 : BitVec 64).toNat = 0 from rfl,
        fnWordOff_zero]
    · dsimp only [Arg.val]
      rw [show (227 : BitVec 64).toNat = 227 from rfl,
        show (0 : BitVec 64).toNat = 0 from rfl]
      unfold fnStartOffSpec; cases M.fns <;> rfl
  · rcases hInv with ⟨ws1, hLen1, hW1, hfiLe, hwiEq, hcurEq, hFns1, hCode1, hm1⟩
    rw [Blocks.get_here]
    c0_hfast_nogrp_nobound
    · have hfiLt : fi.toNat < M.fns.length := by
        have hc : fi.toNat < numFns.toNat := by clear InvOut ih hFns1 hCode1; assumption
        omega
      obtain ⟨fn, hfn⟩ := getFn?_exists_of_lt hfiLt
      have hidxFTo : (2#64 * mCap + fi).toNat = 2 * mCap.toNat + fi.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hidxFLt : 2 * mCap.toNat + fi.toNat < ws1.length := by omega
      refine wp_store_vm (2 * mCap.toNat + fi.toNat)
        (bv64_mul8_addr hidxFTo (by omega)) hidxFLt hm1 fun m2 hm2 => ?_
      let ws2 := ws1.set (2 * mCap.toNat + fi.toNat) cur
      have hLen2 : ws2.length = workWs.length := by simp [ws2, hLen1]
      have hW2 : WsHolds ws2 M := wsHolds_set_ge hW1 (by omega)
      obtain ⟨hwiLt, hendLe, hna, _, hcl⟩ := ws_hdr_word hW2 hFits hfn
      c0_hfast_nogrp_nobound
      refine wp_load_vm (fnWordOff M.fns fi.toNat) (bv64_mul8_addr hwiEq (by omega)) hwiLt hm2
        fun hdrBv hhdr => ?_
      subst hhdr
      c0_hfast_nogrp_nobound
      refine wp_call_jit_slot_disp hDisp ?_
      dsimp only [Arg.val]
      rw [hna]
      let curStart := cur + 38 + BitVec.ofNat 64 (slotDispBytesSpec fn.numArgs)
      have hCurStart : curStart.toNat = instrStartOffSpec M fi.toNat 0 := by
        have hd4 := slotDispBytesSpec_le_4 fn.numArgs
        have hle := instrStartOffSpec_le_total M fi.toNat 0
        rw [instrStartOffSpec_zero hfn] at hle ⊢
        dsimp only [curStart, fnPrologueBytesSpec] at *
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          show (38 : BitVec 64).toNat = 38 from rfl, hcurEq]
        omega
      let codeStart := wi + 1#64
      have hcsEq : codeStart.toNat = fnWordOff M.fns fi.toNat + 1 := by
        dsimp only [codeStart]
        rw [BitVec.toNat_add, hwiEq, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      let InvIn : Tup Val [i64, i64] → Mem 64 → Prop := fun (curIn, pc, ()) mIn =>
        ∃ wsIn,
          wsIn.length = workWs.length ∧
          pc.toNat ≤ fn.code.length ∧
          curIn.toNat = instrStartOffSpec M fi.toNat pc.toNat ∧
          (∀ idx, idx < mCap.toNat + fnWordOff M.fns fi.toNat + 1 → wsIn[idx]? = ws2[idx]?) ∧
          (∀ idx, 2 * mCap.toNat ≤ idx → wsIn[idx]? = ws2[idx]?) ∧
          (∀ pc' ins', pc' < pc.toNat → getInstr? fn.code pc' = some ins' →
            wsIn[mCap.toNat + fnWordOff M.fns fi.toNat + 1 + pc']?.getD 0#64 =
              BitVec.ofNat 64 (instrStartOffSpec M fi.toNat pc')) ∧
          (array64 workPtr wsIn ⋆ R) mIn
      c0_hfast_nogrp_nobound
      refine wp_loop_inv InvIn (fun (_, pc, ()) _ => fn.code.length - pc.toNat)
        (fun J2 hJ2 => ?_) (fun J2 (curIn, pc, ()) mIn hInvIn ihIn => ?_)
      · apply hJ2
        refine ⟨ws2, hLen2, Nat.zero_le _, ?_, fun _ _ => rfl, fun _ _ => rfl,
          fun _ _ h => absurd h (Nat.not_lt_zero _), hm2⟩
        change curStart.toNat = instrStartOffSpec M fi.toNat (0#64 : BitVec 64).toNat
        simpa using hCurStart
      · rcases hInvIn with ⟨wsIn, hLenIn, hpcLe, hcurInEq, hPresLo, hPresHi, hCodeIn, hmIn⟩
        rw [Blocks.get_here]
        c0_hfast_nogrp_nobound
        · have hpcLt : pc.toNat < fn.code.length := by
            have hc : pc.toNat < (ws2[fnWordOff M.fns fi.toNat]?.getD 0#64 >>> 32).toNat := by
              clear InvOut InvIn ih ihIn hFns1 hCode1 hPresLo hPresHi hCodeIn; assumption
            omega
          have hWIn : WsHolds wsIn M :=
            wsHolds_of_eq_prefix hW2 (by omega) (fun i hi => hPresLo i (by omega))
          let wiIn := codeStart + pc
          have hwiInTo : wiIn.toNat = fnWordOff M.fns fi.toNat + 1 + pc.toNat := by
            dsimp only [wiIn]
            rw [BitVec.toNat_add, hcsEq, Nat.mod_eq_of_lt (by omega)]
          have hmWiTo : (mCap + wiIn).toNat =
              mCap.toNat + fnWordOff M.fns fi.toNat + 1 + pc.toNat := by
            rw [BitVec.toNat_add, hwiInTo, Nat.mod_eq_of_lt (by omega)]; omega
          have hmWiLt : mCap.toNat + fnWordOff M.fns fi.toNat + 1 + pc.toNat < wsIn.length := by
            omega
          refine wp_store_vm (mCap.toNat + fnWordOff M.fns fi.toNat + 1 + pc.toNat)
            (bv64_mul8_addr hmWiTo (by omega)) hmWiLt hmIn fun mIn2 hmIn2 => ?_
          let wsIn2 := wsIn.set (mCap.toNat + fnWordOff M.fns fi.toNat + 1 + pc.toNat) curIn
          have hWIn2 : WsHolds wsIn2 M := wsHolds_set_ge hWIn (by omega)
          obtain ⟨hwiInLt, _, hop, hdst, hs1, hs2, _, _⟩ := ws_instr_word hWIn2 hFits hfn hpcLt
          c0_hfast_nogrp_nobound
          refine wp_load_vm (fnWordOff M.fns fi.toNat + 1 + pc.toNat)
            (bv64_mul8_addr hwiInTo (by omega)) hwiInLt hmIn2 fun wBv hwBv => ?_
          subst hwBv
          c0_hfast_nogrp_nobound
          refine wp_call_jit_instr_bytes hIB ?_
          dsimp only [Arg.val]
          rw [hop, hdst, hs1, hs2]
          c0_hfast_nogrp_nobound
          have hpcNext : (pc + 1).toNat = pc.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hinsGet : getInstr? fn.code pc.toNat = some (fn.code[pc.toNat]'hpcLt) :=
            getInstr?_of_lt hpcLt
          have hstep := instrStartOffSpec_succ hfn hinsGet
          have hleNext := instrStartOffSpec_le_total M fi.toNat (pc.toNat + 1)
          have hcurNext : (curIn + BitVec.ofNat 64 (instrBytesSpec
              { op := (fn.code[pc.toNat]'hpcLt).op, dst := (fn.code[pc.toNat]'hpcLt).dst,
                src1 := (fn.code[pc.toNat]'hpcLt).src1, src2 := (fn.code[pc.toNat]'hpcLt).src2,
                imm := 0 })).toNat = instrStartOffSpec M fi.toNat (pc.toNat + 1) := by
            have hmk : instrBytesSpec
                { op := (fn.code[pc.toNat]'hpcLt).op, dst := (fn.code[pc.toNat]'hpcLt).dst,
                  src1 := (fn.code[pc.toNat]'hpcLt).src1, src2 := (fn.code[pc.toNat]'hpcLt).src2,
                  imm := 0 } = instrBytesSpec (fn.code[pc.toNat]'hpcLt) := rfl
            have h108 := instrBytesSpec_le_108 (fn.code[pc.toNat]'hpcLt)
            simp only [hmk, BitVec.toNat_add, BitVec.toNat_ofNat, hcurInEq]
            rw [Nat.mod_eq_of_lt (by omega : instrBytesSpec (fn.code[pc.toNat]'hpcLt) < 2 ^ 64),
              ← hstep, Nat.mod_eq_of_lt (by omega)]
          refine ihIn _ mIn2 (by dsimp only; rw [hpcNext]; omega)
            ⟨wsIn2, by simp [wsIn2, hLenIn], by rw [hpcNext]; omega,
              by rw [hpcNext]; exact hcurNext,
              fun idx hidx => by
                dsimp only [wsIn2]
                rw [List.getElem?_set_ne (by omega)]; exact hPresLo idx hidx,
              fun idx hidx => by
                dsimp only [wsIn2]
                rw [List.getElem?_set_ne (by omega)]; exact hPresHi idx hidx,
              fun pc' ins' hpc' hins' => by
                rw [hpcNext] at hpc'
                by_cases heq : pc' = pc.toNat
                · subst heq
                  dsimp only [wsIn2]
                  rw [List.getElem?_set_self (by omega)]
                  simp only [Option.getD_some]
                  exact BitVec.eq_of_toNat_eq
                    (by rw [hcurInEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                      (Nat.lt_of_le_of_lt (instrStartOffSpec_le_total M fi.toNat pc.toNat) htot64)])
                · dsimp only [wsIn2]
                  rw [List.getElem?_set_ne (by omega)]
                  exact hCodeIn pc' ins' (by omega) hins',
              hmIn2⟩
        · have hpcEnd : pc.toNat = fn.code.length := by
            have hc : ¬ pc.toNat < (ws2[fnWordOff M.fns fi.toNat]?.getD 0#64 >>> 32).toNat := by
              clear InvOut InvIn ih ihIn hFns1 hCode1 hPresLo hPresHi hCodeIn; assumption
            omega
          c0_hfast_nogrp_nobound
          have hfiNext : (fi + 1).toNat = fi.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hwiNext : (codeStart + (ws2[fnWordOff M.fns fi.toNat]?.getD 0#64 >>> 32)).toNat =
              fnWordOff M.fns (fi.toNat + 1) := by
            rw [BitVec.toNat_add, hcsEq, hcl, Nat.mod_eq_of_lt (by omega)]
            exact (fnWordOff_succ M.fns fi.toNat fn hfn).symm
          have hWIn : WsHolds wsIn M :=
            wsHolds_of_eq_prefix hW2 (by omega) (fun i hi => hPresLo i (by omega))
          refine ih _ mIn (by dsimp only; rw [hfiNext]; omega)
            ⟨wsIn, hLenIn, hWIn, by rw [hfiNext]; omega,
              by rw [hfiNext]; exact hwiNext,
              by rw [hfiNext, hcurInEq, hpcEnd, instrStartOffSpec_end hfn],
              fun fi' hfi' => by
                rw [hfiNext] at hfi'
                rw [hPresHi _ (by omega)]
                dsimp only [ws2]
                by_cases heq : fi' = fi.toNat
                · subst heq
                  rw [List.getElem?_set_self (by omega)]
                  simp only [Option.getD_some]
                  exact BitVec.eq_of_toNat_eq
                    (by rw [hcurEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                      (Nat.lt_of_le_of_lt (fnStartOffSpec_le_total M fi.toNat) htot64)])
                · rw [List.getElem?_set_ne (by omega)]
                  exact hFns1 fi' (by omega),
              fun fi' fn' pc' ins' hfi' hfn' hins' => by
                rw [hfiNext] at hfi'
                by_cases heq : fi' = fi.toNat
                · subst heq
                  have hfnEq : fn' = fn := Option.some.inj (hfn'.symm.trans hfn)
                  subst hfnEq
                  have hpc'Lt : pc' < fn'.code.length := by
                    have hgo : ∀ code k, getInstr? code k = some ins' → k < code.length := by
                      intro code; induction code with
                      | nil => intro k hk; cases hk
                      | cons _ _ ihk =>
                        intro k hk; cases k with
                        | zero => simp
                        | succ k' => simp; exact ihk k' hk
                    exact hgo fn'.code pc' hins'
                  exact hCodeIn pc' ins' (by omega) hins'
                · have hpc'Lt : pc' < fn'.code.length := by
                    have hgo : ∀ code k, getInstr? code k = some ins' → k < code.length := by
                      intro code; induction code with
                      | nil => intro k hk; cases hk
                      | cons _ _ ihk =>
                        intro k hk; cases k with
                        | zero => simp
                        | succ k' => simp; exact ihk k' hk
                    exact hgo fn'.code pc' hins'
                  have hltW := fnWordOff_lt_of_lt (by omega : fi' < fi.toNat) hfn' hpc'Lt
                  rw [hPresLo _ (by omega)]
                  dsimp only [ws2]
                  have hbdW : fnWordOff M.fns fi' + 1 + pc' < (encodeMod0Words M).length :=
                    (ws_instr_word hW1 hFits hfn' hpc'Lt).2.1
                  rw [List.getElem?_set_ne (by omega)]
                  exact hCode1 fi' fn' pc' ins' (by omega) hfn' hins',
              hmIn⟩
    · have hfiEnd : fi.toNat = M.fns.length := by
        have hc : ¬ fi.toNat < numFns.toNat := by clear InvOut ih hFns1 hCode1; assumption
        omega
      have hcurTot : cur = BitVec.ofNat 64 (totalBytesSpec M) :=
        BitVec.eq_of_toNat_eq (by
          rw [hcurEq, hfiEnd, fnStartOffSpec_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64])
      rw [hcurTot]
      refine hPost ws1 m1 hLen1 ⟨hW1, hmCapGe, by omega,
        fun fi' hfi' => hFns1 fi' (by omega),
        fun fi' fn' pc' ins' hfn' hins' => hCode1 fi' fn' pc' ins'
          (by rw [hfiEnd]; exact getFn?_lt_length hfn') hfn' hins'⟩ hm1

/-! ## 3. FrameCalc WP Proof for `jit_x64_pass2` (Strictly Linear `O(m_words)`) -/

theorem jit_x64_pass2_wp (Γ : Env)
    (hES : Γ.Has "jit_emit_entry_stub" jitEmitEntryStubSpec)
    (hFP : Γ.Has "jit_emit_fn_prologue" jitEmitFnPrologueSpec)
    (hEI : Γ.Has "jit_emit_instr" jitEmitInstrSpec) :
    ∀ xs m Q X, jitX64Pass2Spec xs m Q X → Func.wp Γ jit_x64_pass2_body xs m Q X := by
  rintro ⟨workPtr, mCap, outPtr, ⟨⟩⟩ m Q X
    ⟨M, outBs, workWs, R, hM, hP1, htotMax, hout64, hfitOut, hw64, hm, hPost⟩
  rcases hP1 with ⟨hW, hmCapGe, h2mCap, hFnTab, hInTab⟩
  have hFits := hM.2
  have htotLen : (specLowerModBytes M).length = totalBytesSpec M := specLowerModBytes_length M
  have htot64 : totalBytesSpec M < 2 ^ 64 := by dsimp only [jitMaxBytesSpec] at htotMax; omega
  obtain ⟨h0Hi, h1Lo, h1Hi, hws2⟩ := ws_hdr_01 hW hFits
  have hnfLt : M.fns.length < 2 ^ 64 := by
    have := hFits.2.2.1; dsimp only [u32Mod] at this; omega
  have hout32 : M.outLen < 2 ^ 64 := by
    have := hFits.1; dsimp only [u32Mod] at this; omega
  have hmd32 : M.maxDepth < 2 ^ 64 := by
    have := hFits.2.1; dsimp only [u32Mod] at this; omega
  unfold Func.wp jit_x64_pass2_body
  c0_hfast_nogrp_nobound
  refine wp_load_vm_sep2 0 (by simp) (by omega) hm fun w0 hw0 => ?_
  subst hw0
  c0_hfast_nogrp_nobound
  refine wp_load_vm_sep2 1 (by simp <;> decide) (by omega) hm fun w1 hw1 => ?_
  subst hw1
  c0_hfast_nogrp_nobound
  rw [h0Hi, h1Lo, h1Hi]
  have h227Le : jitEntryStubBytesSpec ≤ outBs.length := by
    have : jitEntryStubBytesSpec ≤ totalBytesSpec M := by unfold totalBytesSpec; omega
    omega
  refine ⟨_, X, hES _ m _ X ⟨outBs, array64 workPtr workWs ⋆ R, hout64, h227Le,
    by dsimp only [Arg.val]; framecalc using hm, fun m0 hm0 => ?_⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
  dsimp only [Arg.val] at hm0 ⊢
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hout32,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmd32] at hm0
  let InvOut : Tup Val [i64, i64, i64] → Mem 64 → Prop := fun (pos, wi, fi, ()) m1 =>
    ∃ bs : List UInt8,
      fi.toNat ≤ M.fns.length ∧
      wi.toNat = fnWordOff M.fns fi.toNat ∧
      pos.toNat = fnStartOffSpec M fi.toNat ∧
      bs.length = pos.toNat ∧
      specLowerModBytes M = bs ++ specLowerFnsBytes M fi.toNat pos.toNat (M.fns.drop fi.toNat) ∧
      (Eq ((spliceBytes outBs 0 bs).At outPtr) ⋆ array64 workPtr workWs ⋆ R) m1
  c0_hfast_nogrp_nobound
  refine wp_loop_inv InvOut (fun (_, _, fi, ()) _ => M.fns.length - fi.toNat)
    (fun J hJ => ?_) (fun J (pos, wi, fi, ()) m1 hInv ih => ?_)
  · apply hJ
    have h227Nat : (BitVec.ofNat 64 jitEntryStubBytesSpec).toNat = 227 := by decide
    refine ⟨specEntryStubBytes M.outLen M.maxDepth, Nat.zero_le _,
      by dsimp only [Arg.val]
         rw [show (2 : BitVec 64).toNat = 2 from rfl,
          show (0 : BitVec 64).toNat = 0 from rfl, fnWordOff_zero],
      by dsimp only [Arg.val]
         rw [h227Nat, show (0 : BitVec 64).toNat = 0 from rfl]
         unfold fnStartOffSpec; cases M.fns <;> rfl,
      by dsimp only [Arg.val]
         rw [specEntryStubBytes_length, h227Nat],
      by dsimp only [Arg.val]
         rw [show (0 : BitVec 64).toNat = 0 from rfl, h227Nat, List.drop_zero]; rfl,
      by framecalc using hm0⟩
  · rcases hInv with ⟨bs, hfiLe, hwiEq, hposEq, hbsLen, hsplit, hm1⟩
    rw [Blocks.get_here]
    c0_hfast_nogrp_nobound
    · have hfiLt : fi.toNat < M.fns.length := by
        have hc : fi.toNat < (BitVec.ofNat 64 M.fns.length).toNat := by
          clear InvOut ih hsplit; assumption
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnfLt] at hc; exact hc
      obtain ⟨fn, hfn⟩ := getFn?_exists_of_lt hfiLt
      obtain ⟨hwiLt, hendLe, hna, hnr, hcl⟩ := ws_hdr_word hW hFits hfn
      refine wp_load_vm_sep2 (fnWordOff M.fns fi.toNat) (bv64_mul8_addr hwiEq (by omega)) hwiLt hm1
        fun hdrBv hhdr => ?_
      subst hhdr
      c0_hfast_nogrp_nobound
      have hdropFn : M.fns.drop fi.toNat = fn :: M.fns.drop (fi.toNat + 1) :=
        drop_getFn?_cons hfn
      rw [hdropFn] at hsplit
      simp only [specLowerFnsBytes, specLowerFnBytes, ← List.append_assoc] at hsplit
      have hproLen : (specFnPrologueBytes fn.numArgs fn.numRegs).length = fnPrologueBytesSpec fn :=
        specFnPrologueBytes_length fn.numArgs fn.numRegs
      have hsp1Len : (spliceBytes outBs 0 bs).length = outBs.length :=
        spliceBytes_length (by
          rw [Nat.zero_add, hbsLen, hposEq]
          have := fnStartOffSpec_le_total M fi.toNat
          omega)
      have hproFit : pos.toNat + (specFnPrologueBytes fn.numArgs fn.numRegs).length ≤
          (spliceBytes outBs 0 bs).length := by
        rw [hsp1Len, hposEq, hproLen]
        have := instrStartOffSpec_le_total M fi.toNat 0
        rw [instrStartOffSpec_zero hfn] at this; omega
      refine ⟨_, X, hFP _ m1 _ X ⟨spliceBytes outBs 0 bs, array64 workPtr workWs ⋆ R,
        by omega, by dsimp only [Arg.val]; rw [hna, hnr]; exact hproFit,
        by dsimp only [Arg.val]; framecalc using hm1, fun m2 hm2 => ?_⟩,
        fun _ _ h => h, fun _ _ _ _ h => h⟩
      dsimp only [Arg.val] at hm2 ⊢
      rw [hna, hnr] at hm2 ⊢
      let bs1 := bs ++ specFnPrologueBytes fn.numArgs fn.numRegs
      have hsp2 : spliceBytes (spliceBytes outBs 0 bs) pos.toNat
          (specFnPrologueBytes fn.numArgs fn.numRegs) = spliceBytes outBs 0 bs1 := by
        rw [← hbsLen, show bs.length = 0 + bs.length from (Nat.zero_add _).symm]
        exact spliceBytes_spliceBytes (by rw [Nat.zero_add, hbsLen, ← hsp1Len]; exact hproFit)
      rw [hsp2] at hm2
      let posStart := pos + BitVec.ofNat 64 (specFnPrologueBytes fn.numArgs fn.numRegs).length
      have hposStart : posStart.toNat = instrStartOffSpec M fi.toNat 0 := by
        have hd4 := slotDispBytesSpec_le_4 fn.numArgs
        have hle := instrStartOffSpec_le_total M fi.toNat 0
        rw [instrStartOffSpec_zero hfn] at hle ⊢
        dsimp only [posStart, fnPrologueBytesSpec] at *
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hposEq, hproLen]
        omega
      let codeStart := wi + 1
      have hcsEq : codeStart.toNat = fnWordOff M.fns fi.toNat + 1 := by
        dsimp only [codeStart]
        rw [BitVec.toNat_add, hwiEq, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      let InvIn : Tup Val [i64, i64] → Mem 64 → Prop := fun (posIn, pc, ()) mIn =>
        ∃ bsIn : List UInt8,
          pc.toNat ≤ fn.code.length ∧
          posIn.toNat = instrStartOffSpec M fi.toNat pc.toNat ∧
          bsIn.length = posIn.toNat ∧
          specLowerModBytes M =
            bsIn ++ specLowerCodeBytes M fi.toNat posIn.toNat (fn.code.drop pc.toNat) ++
              specLowerFnsBytes M (fi.toNat + 1) (fnStartOffSpec M (fi.toNat + 1))
                (M.fns.drop (fi.toNat + 1)) ∧
          (Eq ((spliceBytes outBs 0 bsIn).At outPtr) ⋆ array64 workPtr workWs ⋆ R) mIn
      c0_hfast_nogrp_nobound
      refine wp_loop_inv InvIn (fun (_, pc, ()) _ => fn.code.length - pc.toNat)
        (fun J2 hJ2 => ?_) (fun J2 (posIn, pc, ()) mIn hInvIn ihIn => ?_)
      · apply hJ2
        refine ⟨bs1, Nat.zero_le _,
          by change posStart.toNat = instrStartOffSpec M fi.toNat (0 : BitVec 64).toNat
             simpa using hposStart,
          by change bs1.length = posStart.toNat
             rw [hposStart, instrStartOffSpec_zero hfn]
             simp only [bs1, List.length_append, hbsLen, hposEq, hproLen],
          by change specLowerModBytes M = bs1 ++ specLowerCodeBytes M fi.toNat posStart.toNat
               (fn.code.drop (0 : BitVec 64).toNat) ++ _
             rw [show (0 : BitVec 64).toNat = 0 from rfl, List.drop_zero, hposStart,
               instrStartOffSpec_zero hfn, fnStartOffSpec_succ hfn, ← hposEq]
             exact hsplit,
          by framecalc using hm2⟩
      · rcases hInvIn with ⟨bsIn, hpcLe, hposInEq, hbsInLen, hsplitIn, hmIn⟩
        rw [Blocks.get_here]
        c0_hfast_nogrp_nobound
        · have hpcLt : pc.toNat < fn.code.length := by
            have hc : pc.toNat < (workWs[fnWordOff M.fns fi.toNat]?.getD 0#64 >>> 32).toNat := by
              clear InvOut InvIn ih ihIn hsplit hsplitIn; assumption
            omega
          let wiIn := codeStart + pc
          have hwiInTo : wiIn.toNat = fnWordOff M.fns fi.toNat + 1 + pc.toNat := by
            dsimp only [wiIn]; rw [BitVec.toNat_add, hcsEq, Nat.mod_eq_of_lt (by omega)]
          obtain ⟨hwiInLt, _, hop, _, _, _, himm, hdecW⟩ := ws_instr_word hW hFits hfn hpcLt
          refine wp_load_vm_sep2 (fnWordOff M.fns fi.toNat + 1 + pc.toNat)
            (bv64_mul8_addr hwiInTo (by omega)) hwiInLt hmIn fun wBv hwBv => ?_
          subst hwBv
          let ins := fn.code[pc.toNat]'hpcLt
          have hinsGet : getInstr? fn.code pc.toNat = some ins := getInstr?_of_lt hpcLt
          c0_hfast_nogrp_nobound
          let PJump : Tup Val [i64] → Mem 64 → Prop := fun (jtgt, ()) m' =>
            (ins.op = 23 ∨ ins.op = 24 → jtgt.toNat = instrStartOffSpec M fi.toNat ins.imm) ∧
            m' = mIn
          refine wp_join_group PJump (fun Jj (jtgt, ()) mj hJj => ?_) (fun Jj hJj => ?_)
          · rcases hJj with ⟨hjtgt, hmj⟩
            subst mj
            rw [Blocks.get_here]
            c0_hfast_nogrp_nobound
            let PCall : Tup Val [i64] → Mem 64 → Prop := fun (ctgt, ()) m' =>
              (ins.op = 25 → ctgt.toNat = fnStartOffSpec M ins.imm) ∧ m' = mIn
            refine wp_join_group PCall (fun Jc (ctgt, ()) mc hJc => ?_) (fun Jc hJc => ?_)
            · rcases hJc with ⟨hctgt, hmc⟩
              subst mc
              rw [Blocks.get_here]
              c0_hfast_nogrp_nobound
              have hinsEq : specInstrBytes posIn.toNat ins jtgt.toNat ctgt.toNat =
                  specInstrBytes posIn.toNat ins (instrStartOffSpec M fi.toNat ins.imm)
                    (fnStartOffSpec M ins.imm) :=
                specInstrBytes_irrel posIn.toNat ins _ _ _ _ hjtgt hctgt
              have hdropIns : fn.code.drop pc.toNat = ins :: fn.code.drop (pc.toNat + 1) :=
                drop_getInstr?_cons hinsGet
              rw [hdropIns] at hsplitIn
              simp only [specLowerCodeBytes, ← List.append_assoc] at hsplitIn
              have hinsLen : (specInstrBytes posIn.toNat ins jtgt.toNat ctgt.toNat).length =
                  instrBytesSpec ins := by
                rw [hinsEq, specInstrBytes_length]
              have hspInLen : (spliceBytes outBs 0 bsIn).length = outBs.length :=
                spliceBytes_length (by
                  rw [Nat.zero_add, hbsInLen, hposInEq]
                  have := instrStartOffSpec_le_total M fi.toNat pc.toNat
                  omega)
              have hstep := instrStartOffSpec_succ hfn hinsGet
              have hleNext := instrStartOffSpec_le_total M fi.toNat (pc.toNat + 1)
              have hinsFit : posIn.toNat +
                  (specInstrBytes posIn.toNat (decodeInstr0
                    (workWs[fnWordOff M.fns fi.toNat + 1 + pc.toNat]?.getD 0#64).toNat)
                    jtgt.toNat ctgt.toNat).length ≤ (spliceBytes outBs 0 bsIn).length := by
                rw [hdecW, hinsLen, hspInLen, hposInEq]; omega
              refine ⟨_, X, hEI _ mIn _ X ⟨spliceBytes outBs 0 bsIn, array64 workPtr workWs ⋆ R,
                by omega, by dsimp only [Arg.val]; exact hinsFit,
                by dsimp only [Arg.val]; framecalc using hmIn, fun mIn2 hmIn2 => ?_⟩,
                fun _ _ h => h, fun _ _ _ _ h => h⟩
              dsimp only [Arg.val] at hmIn2 ⊢
              rw [hdecW, hinsEq] at hmIn2 ⊢
              let bsIn2 := bsIn ++ specInstrBytes posIn.toNat ins
                (instrStartOffSpec M fi.toNat ins.imm) (fnStartOffSpec M ins.imm)
              have hspIn2 : spliceBytes (spliceBytes outBs 0 bsIn) posIn.toNat
                  (specInstrBytes posIn.toNat ins (instrStartOffSpec M fi.toNat ins.imm)
                    (fnStartOffSpec M ins.imm)) = spliceBytes outBs 0 bsIn2 := by
                have h := spliceBytes_spliceBytes (outBs := outBs) (pos := 0) (bs1 := bsIn)
                  (bs2 := specInstrBytes posIn.toNat ins (instrStartOffSpec M fi.toNat ins.imm)
                    (fnStartOffSpec M ins.imm))
                  (by rw [Nat.zero_add, hbsInLen, specInstrBytes_length, hposInEq, ← hstep]; omega)
                simpa only [Nat.zero_add, hbsInLen] using h
              rw [hspIn2] at hmIn2
              c0_hfast_nogrp_nobound
              have hpcNext : (pc + 1).toNat = pc.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hposNext : (posIn + BitVec.ofNat 64 (specInstrBytes posIn.toNat ins
                  (instrStartOffSpec M fi.toNat ins.imm) (fnStartOffSpec M ins.imm)).length).toNat =
                  instrStartOffSpec M fi.toNat (pc.toNat + 1) := by
                have h108 := instrBytesSpec_le_108 ins
                simp only [specInstrBytes_length, BitVec.toNat_add, BitVec.toNat_ofNat, hposInEq]
                rw [Nat.mod_eq_of_lt (by omega : instrBytesSpec ins < 2 ^ 64),
                  ← hstep, Nat.mod_eq_of_lt (by omega)]
              refine ihIn _ mIn2 (by dsimp only; rw [hpcNext]; omega)
                ⟨bsIn2, by rw [hpcNext]; omega, by rw [hpcNext]; exact hposNext,
                  by rw [hposNext, hstep]; simp only [bsIn2, List.length_append, hbsInLen,
                    hposInEq, specInstrBytes_length],
                  by rw [hpcNext, hposNext, hstep, ← hposInEq]; exact hsplitIn,
                  by framecalc using hmIn2⟩
            · -- `if (op == 25)`
              c0_hfast_nogrp_nobound
              · have h25 : ins.op = 25 := by
                  have hc : (workWs[fnWordOff M.fns fi.toNat + 1 + pc.toNat]?.getD 0#64 &&&
                      255) = 25 := by clear InvOut InvIn ih ihIn hsplit hsplitIn; assumption
                  have := congrArg BitVec.toNat hc
                  rw [hop] at this; exact this
                have himmLt : ins.imm < M.fns.length := call_imm_lt_of_moduleOk hM.1 hfn hinsGet h25
                have hidxCTo : (2 * mCap +
                    (workWs[fnWordOff M.fns fi.toNat + 1 + pc.toNat]?.getD 0#64 >>> 32)).toNat =
                    2 * mCap.toNat + ins.imm := by
                  dsimp only [ins] at himmLt ⊢
                  change (2#64 * mCap + _).toNat = _
                  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, himm]
                  omega
                refine wp_load_vm_sep2 (2 * mCap.toNat + ins.imm)
                  (bv64_mul8_addr hidxCTo (by dsimp only [ins] at himmLt ⊢; omega))
                  (by dsimp only [ins] at himmLt ⊢; omega) hmIn fun cv hcv => ?_
                subst hcv
                c0_hfast_nogrp_nobound
                apply hJc
                refine ⟨fun _ => ?_, rfl⟩
                rw [hFnTab ins.imm himmLt, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (fnStartOffSpec_le_total M ins.imm) htot64)]
              · apply hJc
                refine ⟨fun h25 => ?_, rfl⟩
                exfalso
                have hc : (workWs[fnWordOff M.fns fi.toNat + 1 + pc.toNat]?.getD 0#64 &&&
                    255) ≠ 25 := by clear InvOut InvIn ih ihIn hsplit hsplitIn; assumption
                exact hc (BitVec.eq_of_toNat_eq (by rw [hop, h25]; rfl))
          · -- `if (op == 23 || op == 24)` (inner short-circuit join `Jt`)
            refine wp_join_group (fun _ m' => (ins.op = 23 ∨ ins.op = 24) ∧ m' = mIn)
              (fun Jt _ mt ⟨hop2324, hmt⟩ => ?_) (fun Jt hJt => ?_)
            · subst mt
              rw [Blocks.get_here]
              c0_hfast_nogrp_nobound
              have himmLt : ins.imm < fn.code.length :=
                jmp_imm_lt_of_moduleOk hM.1 hfn hinsGet hop2324
              have hidxJTo : (mCap + codeStart +
                  (workWs[fnWordOff M.fns fi.toNat + 1 + pc.toNat]?.getD 0#64 >>> 32)).toNat =
                  mCap.toNat + fnWordOff M.fns fi.toNat + 1 + ins.imm := by
                dsimp only [ins] at himmLt ⊢
                simp only [BitVec.toNat_add, hcsEq, himm]
                omega
              refine wp_load_vm_sep2 (mCap.toNat + fnWordOff M.fns fi.toNat + 1 + ins.imm)
                (bv64_mul8_addr hidxJTo (by dsimp only [ins] at himmLt ⊢; omega))
                (by dsimp only [ins] at himmLt ⊢; omega) hmIn fun jv hjv => ?_
              subst hjv
              c0_hfast_nogrp_nobound
              apply hJj
              refine ⟨fun _ => ?_, rfl⟩
              rw [hInTab fi.toNat fn ins.imm _ hfn (getInstr?_of_lt himmLt), BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt
                  (Nat.lt_of_le_of_lt (instrStartOffSpec_le_total M fi.toNat ins.imm) htot64)]
            · c0_hfast_nogrp_nobound
              · have h23 : ins.op = 23 := by
                  have hc : (workWs[fnWordOff M.fns fi.toNat + 1 + pc.toNat]?.getD 0#64 &&&
                      255) = 23 := by clear InvOut InvIn ih ihIn hsplit hsplitIn; assumption
                  have := congrArg BitVec.toNat hc; rw [hop] at this; exact this
                exact hJt () mIn ⟨Or.inl h23, rfl⟩
              · have h24 : ins.op = 24 := by
                  have hc : (workWs[fnWordOff M.fns fi.toNat + 1 + pc.toNat]?.getD 0#64 &&&
                      255) = 24 := by clear InvOut InvIn ih ihIn hsplit hsplitIn; assumption
                  have := congrArg BitVec.toNat hc; rw [hop] at this; exact this
                exact hJt () mIn ⟨Or.inr h24, rfl⟩
              · apply hJj
                refine ⟨fun h2324 => ?_, rfl⟩
                exfalso
                rcases h2324 with h23 | h24
                · have hc : (workWs[fnWordOff M.fns fi.toNat + 1 + pc.toNat]?.getD 0#64 &&&
                      255) ≠ 23 := by clear InvOut InvIn ih ihIn hsplit hsplitIn; assumption
                  exact hc (BitVec.eq_of_toNat_eq (by rw [hop, h23]; rfl))
                · have hc : (workWs[fnWordOff M.fns fi.toNat + 1 + pc.toNat]?.getD 0#64 &&&
                      255) ≠ 24 := by clear InvOut InvIn ih ihIn hsplit hsplitIn; assumption
                  exact hc (BitVec.eq_of_toNat_eq (by rw [hop, h24]; rfl))
        · have hpcEnd : pc.toNat = fn.code.length := by
            have hc : ¬ pc.toNat < (workWs[fnWordOff M.fns fi.toNat]?.getD 0#64 >>> 32).toNat := by
              clear InvOut InvIn ih ihIn hsplit hsplitIn; assumption
            omega
          c0_hfast_nogrp_nobound
          have hfiNext : (fi + 1).toNat = fi.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hwiNext : (codeStart + (workWs[fnWordOff M.fns fi.toNat]?.getD 0#64 >>> 32)).toNat =
              fnWordOff M.fns (fi.toNat + 1) := by
            rw [BitVec.toNat_add, hcsEq, hcl, Nat.mod_eq_of_lt (by omega)]
            exact (fnWordOff_succ M.fns fi.toNat fn hfn).symm
          have hposEnd : posIn.toNat = fnStartOffSpec M (fi.toNat + 1) := by
            rw [hposInEq, hpcEnd, instrStartOffSpec_end hfn]
          rw [hpcEnd, List.drop_length, specLowerCodeBytes, List.append_nil] at hsplitIn
          refine ih _ mIn (by dsimp only; rw [hfiNext]; omega)
            ⟨bsIn, by rw [hfiNext]; omega, by rw [hfiNext]; exact hwiNext,
              by rw [hfiNext]; exact hposEnd, hbsInLen,
              by rw [hfiNext, hposEnd]; exact hsplitIn, hmIn⟩
    · have hfiEnd : fi.toNat = M.fns.length := by
        have hc : ¬ fi.toNat < (BitVec.ofNat 64 M.fns.length).toNat := by
          clear InvOut ih hsplit; assumption
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnfLt] at hc; omega
      rw [hfiEnd, List.drop_length, specLowerFnsBytes, List.append_nil] at hsplit
      have hposEnd : pos = BitVec.ofNat 64 (specLowerModBytes M).length :=
        BitVec.eq_of_toNat_eq (by
          rw [htotLen, hposEq, hfiEnd, fnStartOffSpec_len, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt htot64])
      rw [← hsplit] at hm1
      rw [hposEnd]
      exact hPost m1 hm1

/-! ## 4. Top-Level Stage T2 6-Arg `jit_x64_emit_lqb0` WP Proof -/

theorem jit_x64_emit_lqb0_wp (Γ : Env)
    (hMat : Γ.Has "sfi_materialize_mod" sfiMaterializeModSpec)
    (hP1 : Γ.Has "jit_x64_pass1" jitX64Pass1Spec)
    (hP2 : Γ.Has "jit_x64_pass2" jitX64Pass2Spec) :
    ∀ xs m Q X, jitX64EmitLqb0Spec xs m Q X → Func.wp Γ jit_x64_emit_lqb0_body xs m Q X := by
  rintro ⟨modPtr, modLen, outPtr, outCap, workPtr, workCapBytes, ⟨⟩⟩ m Q X
    ⟨progBs, outBs, ws, R, hmodL, hlenLt, houtL, hout64, hws4, hcapB, hws64, hm, hPost⟩
  have hww : (workCapBytes >>> (3 : Nat)).toNat = ws.length := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hcapB]; omega
  have htw : (modLen >>> (3 : Nat)).toNat = progBs.length / 8 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hmodL]
  have htwLt : progBs.length / 8 < 2 ^ 25 := by dsimp only [maxArenaLen] at hlenLt; omega
  unfold Func.wp jit_x64_emit_lqb0_body
  c0_hfast_nogrp_nobound
  refine ⟨_, X, hMat _ m _ X ⟨progBs, ws, Eq (outBs.At outPtr) ⋆ R, hmodL.symm, hlenLt, hww,
    by omega, by dsimp only [Arg.val]; framecalc using hm, ?_, ?_⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
  · -- Branch `st == 0` (`WORK_TOO_SMALL`)
    intro m0 hsmall hm0
    have hnotReq : ¬ jitX64EmitWsWords progBs.length ≤ ws.length := by
      unfold jitX64EmitWsWords
      rcases hsmall with ⟨_, h4⟩ | ⟨_, h3⟩ <;> omega
    c0_hfast_nogrp_nobound
    · refine wp_join_group
        (fun _ m' => ∃ ws', ws'.length = ws.length ∧ metaOfWords ws' = ⟨0, 0, 0, false⟩ ∧
          (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ array64 workPtr ws' ⋆ R) m')
        (fun J _ m' ⟨ws0, hlen0, hmeta0, hm0'⟩ => by
          rw [Blocks.get_here]; c0_hfast_nogrp_nobound
          refine hPost 3#64 outBs ws0 m' rfl hlen0 ?_ hm0'
          unfold SpecEmitWorkRel; rw [ite_eq_right hnotReq]; exact Or.inl ⟨rfl, hmeta0⟩)
        (fun J hJ => ?_)
      c0_hfast_nogrp_nobound
      · have hm0' : (array64 workPtr ws ⋆
            (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ R)) m0 := by
          dsimp only [Arg.val] at hm0; framecalc using hm0
        refine wp_store_vm 0 (by simp) (by omega) hm0' fun m1 hm1 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_vm 1 (by simp <;> decide) (by simp; omega) hm1 fun m2 hm2 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_vm 2 (by simp <;> decide) (by simp; omega) hm2 fun m3 hm3 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_vm 3 (by simp <;> decide) (by simp; omega) hm3 fun m4 hm4 => ?_
        c0_hfast_nogrp_nobound
        let wsZ := (((ws.set 0 0#64).set 1 0#64).set 2 0#64).set 3 0#64
        refine hJ () m4 ⟨wsZ, by simp [wsZ], ?_,
          by dsimp only [Arg.val] at hm4; framecalc using hm4⟩
        dsimp only [wsZ]; rw [metaOfWords_set4 ws hws4]; rfl
      · exfalso; change ¬ 4 ≤ (workCapBytes >>> (3 : Nat)).toNat at hc; omega
    · exact absurd rfl hc
  · -- Branch `st ∈ {1, 2}` (materialized `M := emitMod progBs`)
    intro ws' m1 hws'Len hW hm1
    let M := emitMod progBs
    have hM : JitModOk M := emitMod_jitModOk hlenLt
    obtain ⟨h0Hi, h1Lo, h1Hi, _⟩ := ws_hdr_01 hW hM.2
    have htot64 := totalBytesSpec_lt_pow64 hM.2
    have hnfLt : M.fns.length < 2 ^ 64 := by
      have := hM.2.2.2.1; dsimp only [u32Mod] at this; omega
    have hout32 : M.outLen < 2 ^ 64 := by
      have := hM.2.1; dsimp only [u32Mod] at this; omega
    have hmd32 : M.maxDepth < 2 ^ 64 := by
      have := hM.2.2.1; dsimp only [u32Mod] at this; omega
    refine ⟨fun hwh _ => ?_, fun hwh _ => ?_⟩
    all_goals
      c0_hfast_nogrp_nobound
      all_goals try (exfalso; revert hc; decide)
      -- Join `(mCap, req)` after `if (st == 2)`
      refine wp_join_group
        (fun (mCap, req, ()) m' =>
          (encodeMod0Words M).length ≤ mCap.toNat ∧
          2 * mCap.toNat + M.fns.length ≤ req.toNat ∧
          req.toNat ≤ jitX64EmitWsWords progBs.length ∧
          m' = m1)
        (fun J1 (mCap, req, ()) m' ⟨hmCapGe, h2mLe, hreqLe, hm'Eq⟩ => ?_)
        (fun J1 hJ1 => ?_)
      · subst m'
        rw [Blocks.get_here]
        c0_hfast_nogrp_nobound
        · -- `work_words < req` (`WORK_TOO_SMALL`)
          have hnotReq : ¬ jitX64EmitWsWords progBs.length ≤ ws.length := by
            change (workCapBytes >>> (3 : Nat)).toNat < req.toNat at hc; omega
          refine wp_join_group
            (fun _ m'' => ∃ ws0, ws0.length = ws.length ∧ metaOfWords ws0 = ⟨0, 0, 0, false⟩ ∧
              (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ array64 workPtr ws0 ⋆ R) m'')
            (fun J2 _ m'' ⟨ws0, hlen0, hmeta0, hm0'⟩ => by
              rw [Blocks.get_here]; c0_hfast_nogrp_nobound
              refine hPost 3#64 outBs ws0 m'' rfl hlen0 ?_ hm0'
              unfold SpecEmitWorkRel; rw [ite_eq_right hnotReq]; exact Or.inl ⟨rfl, hmeta0⟩)
            (fun J2 hJ2 => ?_)
          c0_hfast_nogrp_nobound
          · have hm1' : (array64 workPtr ws' ⋆
                (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ R)) m1 := by
              dsimp only [Arg.val] at hm1; framecalc using hm1
            refine wp_store_vm (base := workPtr) (xs := ws') 0 (by simp) (by omega) hm1'
              fun m2 hm2 => ?_
            c0_hfast_nogrp_nobound
            refine wp_store_vm 1 (by simp <;> decide) (by simp; omega) hm2 fun m3 hm3 => ?_
            c0_hfast_nogrp_nobound
            refine wp_store_vm 2 (by simp <;> decide) (by simp; omega) hm3 fun m4 hm4 => ?_
            c0_hfast_nogrp_nobound
            refine wp_store_vm 3 (by simp <;> decide) (by simp; omega) hm4 fun m5 hm5 => ?_
            c0_hfast_nogrp_nobound
            let wsZ := (((ws'.set 0 0#64).set 1 0#64).set 2 0#64).set 3 0#64
            refine hJ2 () m5 ⟨wsZ, by simp [wsZ, hws'Len], ?_,
              by dsimp only [Arg.val] at hm5; framecalc using hm5⟩
            dsimp only [wsZ]; rw [metaOfWords_set4 ws' (by omega)]; rfl
          · exfalso; change ¬ 4 ≤ (workCapBytes >>> (3 : Nat)).toNat at hc; omega
        · -- `req ≤ work_words`: run Pass 1 + size/cap checks + Pass 2 + write 4 metadata words
          have hreqOk : req.toNat ≤ ws.length := by
            change ¬ (workCapBytes >>> (3 : Nat)).toNat < req.toNat at hc; omega
          refine wp_load_vm (base := workPtr) (xs := ws') 0 (by simp) (by omega)
            (by dsimp only [Arg.val] at hm1; framecalc using hm1) fun v0 hv0 => ?_
          subst hv0
          c0_hfast_nogrp_nobound
          refine wp_load_vm (base := workPtr) (xs := ws') 1 (by simp <;> decide) (by omega)
            (by dsimp only [Arg.val] at hm1; framecalc using hm1) fun v1 hv1 => ?_
          subst hv1
          c0_hfast_nogrp_nobound
          refine wp_join_group
            (fun (valid, ()) m' => (valid.toNat != 0) = wireHeaderOk progBs ∧ m' = m1)
            (fun Jv (valid, ()) m' ⟨hvalEq, hm'Eq2⟩ => ?_)
            (fun Jv hJv => ?_)
          · subst m'
            rw [Blocks.get_here]
            c0_hfast_nogrp_nobound
            rw [h0Hi]
            refine ⟨_, X, hP1 (workPtr, mCap, BitVec.ofNat 64 M.fns.length, ()) m1 _ X
              ⟨M, ws', Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ R,
                hW, hM, hmCapGe, rfl, by omega, by omega,
                by dsimp only [Arg.val] at hm1 ⊢; framecalc using hm1,
                fun ws2 m2 hws2Len hP1Ok hm2 => ?_⟩,
              fun _ _ h => h, fun _ _ _ _ h => h⟩
            c0_hfast_nogrp_nobound
            let PFin : Tup Val [i64, i64] → Mem 64 → Prop := fun (tb, rc, ()) m3 =>
              ∃ outBs', outBs'.length = outBs.length ∧
                tb = BitVec.ofNat 64 (totalBytesSpec M) ∧
                SpecEmitMetaRel progBs outCap.toNat rc.toNat
                  ⟨tb.toNat, M.outLen, M.maxDepth, wireHeaderOk progBs⟩ outBs' ∧
                (Eq (progBs.At modPtr) ⋆ Eq (outBs'.At outPtr) ⋆ array64 workPtr ws2 ⋆ R) m3
            refine wp_join_group PFin
              (fun Jf (tb, rc, ()) m3 ⟨outBs', hout'Len, htbEq, hMetaRel, hm3⟩ => ?_)
              (fun Jf hJf => ?_)
            · rw [Blocks.get_here]
              c0_hfast_nogrp_nobound
              have hm3' : (array64 workPtr ws2 ⋆
                  (Eq (progBs.At modPtr) ⋆ Eq (outBs'.At outPtr) ⋆ R)) m3 := by
                framecalc using hm3
              refine wp_store_vm 0 (by simp) (by omega) hm3' fun m4 hm4 => ?_
              c0_hfast_nogrp_nobound
              refine wp_store_vm 1 (by simp <;> decide) (by simp; omega) hm4 fun m5 hm5 => ?_
              c0_hfast_nogrp_nobound
              refine wp_store_vm 2 (by simp <;> decide) (by simp; omega) hm5 fun m6 hm6 => ?_
              c0_hfast_nogrp_nobound
              refine wp_store_vm 3 (by simp <;> decide) (by simp; omega) hm6 fun m7 hm7 => ?_
              c0_hfast_nogrp_nobound
              let wsOut :=
                (((ws2.set 0 tb).set 1 ((ws'[1]?.getD 0#64) &&& (4294967295 : BitVec 64))).set
                  2 ((ws'[1]?.getD 0#64) >>> (32 : Nat))).set 3 valid
              have hmeta : metaOfWords wsOut =
                  ⟨tb.toNat, M.outLen, M.maxDepth, wireHeaderOk progBs⟩ := by
                dsimp only [wsOut]
                rw [metaOfWords_set4 ws2 (by omega), h1Lo, h1Hi, hvalEq]
                congr 1
                · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hout32]
                · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmd32]
              refine hPost rc outBs' wsOut m7 hout'Len (by simp [wsOut, hws2Len, hws'Len]) ?_
                (by dsimp only [Arg.val] at hm7; framecalc using hm7)
              rw [hmeta]
              unfold SpecEmitWorkRel
              split
              · exact hMetaRel
              · exact Or.inr hMetaRel
            · -- Size / out_cap dispatch + Pass 2
              have htbNat : (BitVec.ofNat 64 (totalBytesSpec M)).toNat = totalBytesSpec M := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
              c0_hfast_nogrp_nobound
              · -- `total_bytes >= 2^30` (`CODE_TOO_LARGE`)
                have hge : jitMaxBytesSpec ≤ totalBytesSpec M := by
                  change 1073741824 ≤ (BitVec.ofNat 64 (totalBytesSpec M)).toNat at hc
                  dsimp only [jitMaxBytesSpec]; omega
                refine hJf _ m2 ⟨outBs, rfl, rfl, ?_, by framecalc using hm2⟩
                unfold SpecEmitMetaRel
                refine ⟨rfl, rfl, rfl, htbNat, ?_⟩
                rw [ite_eq_right (by change ¬ totalBytesSpec M < jitMaxBytesSpec; omega)]; rfl
              · -- `total_bytes < 2^30`: inner `if (out_cap < total_bytes)` join
                have hlt : totalBytesSpec M < jitMaxBytesSpec := by
                  change ¬ 1073741824 ≤ (BitVec.ofNat 64 (totalBytesSpec M)).toNat at hc
                  dsimp only [jitMaxBytesSpec]; omega
                refine wp_join_group PFin
                  (fun Jf2 p m3 h3 => by rw [Blocks.get_here]; exact hJf p m3 h3)
                  (fun Jf2 hJf2 => ?_)
                c0_hfast_nogrp_nobound
                · -- `out_cap < total_bytes` (`OUT_TOO_SMALL`)
                  have hcapLt : outCap.toNat < totalBytesSpec M := by
                    change outCap.toNat < (BitVec.ofNat 64 (totalBytesSpec M)).toNat at hc; omega
                  refine hJf2 _ m2 ⟨outBs, rfl, rfl, ?_, by framecalc using hm2⟩
                  unfold SpecEmitMetaRel
                  refine ⟨rfl, rfl, rfl, htbNat, ?_⟩
                  rw [ite_eq_left (by change totalBytesSpec M < jitMaxBytesSpec; exact hlt),
                    ite_eq_right (by change ¬ totalBytesSpec M ≤ outCap.toNat; omega)]
                  rfl
                · -- `total_bytes ≤ out_cap`: call `jit_x64_pass2`
                  have hcapGe : totalBytesSpec M ≤ outCap.toNat := by
                    change ¬ outCap.toNat < (BitVec.ofNat 64 (totalBytesSpec M)).toNat at hc; omega
                  have hspLen : (specLowerModBytes M).length = totalBytesSpec M :=
                    specLowerModBytes_length M
                  refine ⟨_, X, hP2 _ m2 _ X ⟨M, outBs, ws2, Eq (progBs.At modPtr) ⋆ R,
                    hM, hP1Ok, hlt, hout64, by rw [hspLen, houtL]; exact hcapGe, by omega,
                    by dsimp only [Arg.val] at hm2 ⊢; framecalc using hm2, fun m3 hm3 => ?_⟩,
                    fun _ _ h => h, fun _ _ _ _ h => h⟩
                  c0_hfast_nogrp_nobound
                  let outBs' := spliceBytes outBs 0 (specLowerModBytes M)
                  have hout'Len : outBs'.length = outBs.length :=
                    spliceBytes_length (by rw [Nat.zero_add, hspLen, houtL]; exact hcapGe)
                  refine hJf2 _ m3 ⟨outBs', hout'Len, by rw [hspLen], ?_,
                    by dsimp only [Arg.val] at hm3; framecalc using hm3⟩
                  unfold SpecEmitMetaRel
                  refine ⟨rfl, rfl, rfl, by rw [hspLen, htbNat], ?_⟩
                  rw [ite_eq_left (by change totalBytesSpec M < jitMaxBytesSpec; exact hlt),
                    ite_eq_left (by change totalBytesSpec M ≤ outCap.toNat; exact hcapGe)]
                  exact ⟨rfl, spliceBytes_take_zero (by rw [hspLen, houtL]; exact hcapGe)⟩
          · -- `if (st == 2) { valid = 1; }`
            c0_hfast_nogrp_nobound
            all_goals first
              | (exfalso; revert hc; decide)
              | (apply hJv; dsimp only [Arg.val]; exact ⟨by simp [hwh], rfl⟩)
      · -- `if (st == 2) { m_cap = 2 * total_words; req = 5 * total_words; }`
        c0_hfast_nogrp_nobound
        all_goals try (exfalso; revert hc; decide)
        first
        | (have hwhF : wireHeaderOk progBs = false := hwh
           have hMTrap : M = trapMod0 := emitMod_of_not_valid hlenLt fun m0 hv => by
             have := (wireHeaderOk_iff_validModBytes hlenLt).mpr ⟨m0, hv⟩
             rw [hwhF] at this; cases this
           have h4 : (encodeMod0Words M).length = 4 := by rw [hMTrap]; decide
           have h1 : M.fns.length = 1 := by rw [hMTrap]; decide
           apply hJ1; dsimp only [Arg.val]
           refine ⟨by simp [h4], by simp [h1], ?_, rfl⟩
           unfold jitX64EmitWsWords
           rw [show (9 : BitVec 64).toNat = 9 from rfl]
           exact Nat.le_max_left _ _)
        | (have hwhT : wireHeaderOk progBs = true := hwh
           obtain ⟨h2tw, hnfTw⟩ := emitMod_valid_caps hlenLt hwhT
           have h2eq : (2 * (modLen >>> (3 : Nat))).toNat = 2 * (progBs.length / 8) := by
             rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, htw,
               Nat.mod_eq_of_lt (by omega)]
           have h5eq : (5 * (modLen >>> (3 : Nat))).toNat = 5 * (progBs.length / 8) := by
             rw [BitVec.toNat_mul, show (5 : BitVec 64).toNat = 5 from rfl, htw,
               Nat.mod_eq_of_lt (by omega)]
           apply hJ1; dsimp only [Arg.val]
           refine ⟨by rw [h2eq]; exact h2tw,
             by rw [h2eq, h5eq]; dsimp only [M] at *; omega, ?_, rfl⟩
           unfold jitX64EmitWsWords; rw [h5eq]; exact Nat.le_max_right _ _)

/-! ## 5. Closed 31-Function Composed Module Soundness (`emitC0Mod_ok`) -/

theorem emitC0Specs_nodup : (emitC0Specs.map SpecEntry.name).Nodup := by decide

private theorem emitC0Env_has_of_mem {e : SpecEntry} (he : e ∈ emitC0Specs) :
    emitC0Env.Has e.name e.eff :=
  fun _ _ _ _ h => Env.ofTable_of_mem he emitC0Specs_nodup h

theorem emitC0Env_has_load_le : emitC0Env.Has "lqb0_load_le" lqb0LoadLeSpec :=
  emitC0Env_has_of_mem (e := ⟨"lqb0_load_le", _, _, lqb0LoadLeSpec, true⟩)
    (by simp [emitC0Specs, sfiWrapC0Specs])
theorem emitC0Env_has_store_le : emitC0Env.Has "lqb0_store_le" lqb0StoreLeSpec :=
  emitC0Env_has_of_mem (e := ⟨"lqb0_store_le", _, _, lqb0StoreLeSpec, true⟩)
    (by simp [emitC0Specs, sfiWrapC0Specs])
theorem emitC0Env_has_mem_width : emitC0Env.Has "lqb0_mem_width" lqb0MemWidthSpec :=
  emitC0Env_has_of_mem (e := ⟨"lqb0_mem_width", _, _, lqb0MemWidthSpec, true⟩)
    (by simp [emitC0Specs, sfiWrapC0Specs])
theorem emitC0Env_has_validate_mod : emitC0Env.Has "lqb0_validate_mod" lqb0ValidateModSpec :=
  emitC0Env_has_of_mem (e := ⟨"lqb0_validate_mod", _, _, lqb0ValidateModSpec, true⟩)
    (by simp [emitC0Specs, sfiWrapC0Specs])
theorem emitC0Env_has_build_fn_offs : emitC0Env.Has "sfi_build_fn_offs" sfiBuildFnOffsSpec :=
  emitC0Env_has_of_mem (e := ⟨"sfi_build_fn_offs", _, _, sfiBuildFnOffsSpec, true⟩)
    (by simp [emitC0Specs, sfiWrapC0Specs])
theorem emitC0Env_has_instr_valid : emitC0Env.Has "sfi_instr_valid" sfiInstrValidSpec :=
  emitC0Env_has_of_mem (e := ⟨"sfi_instr_valid", _, _, sfiInstrValidSpec, true⟩)
    (by simp [emitC0Specs, sfiWrapC0Specs])
theorem emitC0Env_has_guard_ok : emitC0Env.Has "sfi_guard_ok" sfiGuardOkSpec :=
  emitC0Env_has_of_mem (e := ⟨"sfi_guard_ok", _, _, sfiGuardOkSpec, true⟩)
    (by simp [emitC0Specs, sfiWrapC0Specs])
theorem emitC0Env_has_jump_ok : emitC0Env.Has "sfi_jump_ok" sfiJumpOkSpec :=
  emitC0Env_has_of_mem (e := ⟨"sfi_jump_ok", _, _, sfiJumpOkSpec, true⟩)
    (by simp [emitC0Specs, sfiWrapC0Specs])
theorem emitC0Env_has_module_ok : emitC0Env.Has "sfi_module_ok" sfiModuleOkSpec :=
  emitC0Env_has_of_mem (e := ⟨"sfi_module_ok", _, _, sfiModuleOkSpec, true⟩)
    (by simp [emitC0Specs, sfiWrapC0Specs])
theorem emitC0Env_has_emit_len : emitC0Env.Has "sfi_emit_len" sfiEmitLenSpec :=
  emitC0Env_has_of_mem (e := ⟨"sfi_emit_len", _, _, sfiEmitLenSpec, true⟩)
    (by simp [emitC0Specs, sfiWrapC0Specs])
theorem emitC0Env_has_build_pc_map : emitC0Env.Has "sfi_build_pc_map" sfiBuildPcMapSpec :=
  emitC0Env_has_of_mem (e := ⟨"sfi_build_pc_map", _, _, sfiBuildPcMapSpec, true⟩)
    (by simp [emitC0Specs, sfiWrapC0Specs])
theorem emitC0Env_has_copy_mod : emitC0Env.Has "sfi_copy_mod" sfiCopyModSpec :=
  emitC0Env_has_of_mem (e := ⟨"sfi_copy_mod", _, _, sfiCopyModSpec, true⟩)
    (by simp [emitC0Specs, sfiWrapC0Specs])
theorem emitC0Env_has_wrap_fn : emitC0Env.Has "sfi_wrap_fn" sfiWrapFnSpec :=
  emitC0Env_has_of_mem (e := ⟨"sfi_wrap_fn", _, _, sfiWrapFnSpec, true⟩)
    (by simp [emitC0Specs, sfiWrapC0Specs])
theorem emitC0Env_has_wrap_mod : emitC0Env.Has "sfi_wrap_mod" sfiWrapModSpec :=
  emitC0Env_has_of_mem (e := ⟨"sfi_wrap_mod", _, _, sfiWrapModSpec, true⟩)
    (by simp [emitC0Specs, sfiWrapC0Specs])
theorem emitC0Env_has_materialize_mod : emitC0Env.Has "sfi_materialize_mod" sfiMaterializeModSpec :=
  emitC0Env_has_of_mem (e := ⟨"sfi_materialize_mod", _, _, sfiMaterializeModSpec, true⟩)
    (by simp [emitC0Specs, sfiWrapC0Specs])
theorem emitC0Env_has_emit_le : emitC0Env.Has "jit_emit_le" jitEmitLeSpec :=
  emitC0Env_has_of_mem (e := ⟨"jit_emit_le", _, _, jitEmitLeSpec, true⟩)
    (by simp [emitC0Specs, jitX64BackendSpecs])
theorem emitC0Env_has_slot_disp : emitC0Env.Has "jit_slot_disp_bytes" jitSlotDispBytesSpec :=
  emitC0Env_has_of_mem (e := ⟨"jit_slot_disp_bytes", _, _, jitSlotDispBytesSpec, true⟩)
    (by simp [emitC0Specs, jitX64BackendSpecs])
theorem emitC0Env_has_r15_op : emitC0Env.Has "jit_emit_r15_op" jitEmitR15OpSpec :=
  emitC0Env_has_of_mem (e := ⟨"jit_emit_r15_op", _, _, jitEmitR15OpSpec, true⟩)
    (by simp [emitC0Specs, jitX64BackendSpecs])
theorem emitC0Env_has_rel32 : emitC0Env.Has "jit_emit_rel32" jitEmitRel32Spec :=
  emitC0Env_has_of_mem (e := ⟨"jit_emit_rel32", _, _, jitEmitRel32Spec, true⟩)
    (by simp [emitC0Specs, jitX64BackendSpecs])
theorem emitC0Env_has_entry_stub : emitC0Env.Has "jit_emit_entry_stub" jitEmitEntryStubSpec :=
  emitC0Env_has_of_mem (e := ⟨"jit_emit_entry_stub", _, _, jitEmitEntryStubSpec, true⟩)
    (by simp [emitC0Specs, jitX64BackendSpecs])
theorem emitC0Env_has_fn_prologue : emitC0Env.Has "jit_emit_fn_prologue" jitEmitFnPrologueSpec :=
  emitC0Env_has_of_mem (e := ⟨"jit_emit_fn_prologue", _, _, jitEmitFnPrologueSpec, true⟩)
    (by simp [emitC0Specs, jitX64BackendSpecs])
theorem emitC0Env_has_fuel_prefix : emitC0Env.Has "jit_emit_fuel_prefix" jitEmitFuelPrefixSpec :=
  emitC0Env_has_of_mem (e := ⟨"jit_emit_fuel_prefix", _, _, jitEmitFuelPrefixSpec, true⟩)
    (by simp [emitC0Specs, jitX64BackendSpecs])
theorem emitC0Env_has_binop_bytes : emitC0Env.Has "jit_binop_bytes" jitBinopBytesSpec :=
  emitC0Env_has_of_mem (e := ⟨"jit_binop_bytes", _, _, jitBinopBytesSpec, true⟩)
    (by simp [emitC0Specs, jitX64BackendSpecs])
theorem emitC0Env_has_instr_bytes : emitC0Env.Has "jit_instr_bytes" jitInstrBytesSpec :=
  emitC0Env_has_of_mem (e := ⟨"jit_instr_bytes", _, _, jitInstrBytesSpec, true⟩)
    (by simp [emitC0Specs, jitX64BackendSpecs])
theorem emitC0Env_has_emit_binop : emitC0Env.Has "jit_emit_binop" jitEmitBinopSpec :=
  emitC0Env_has_of_mem (e := ⟨"jit_emit_binop", _, _, jitEmitBinopSpec, true⟩)
    (by simp [emitC0Specs, jitX64BackendSpecs])
theorem emitC0Env_has_emit_call : emitC0Env.Has "jit_emit_call" jitEmitCallSpec :=
  emitC0Env_has_of_mem (e := ⟨"jit_emit_call", _, _, jitEmitCallSpec, true⟩)
    (by simp [emitC0Specs, jitX64BackendSpecs])
theorem emitC0Env_has_op_body : emitC0Env.Has "jit_emit_op_body" jitEmitInstrBodySpec :=
  emitC0Env_has_of_mem (e := ⟨"jit_emit_op_body", _, _, jitEmitInstrBodySpec, true⟩)
    (by simp [emitC0Specs, jitX64BackendSpecs])
theorem emitC0Env_has_emit_instr : emitC0Env.Has "jit_emit_instr" jitEmitInstrSpec :=
  emitC0Env_has_of_mem (e := ⟨"jit_emit_instr", _, _, jitEmitInstrSpec, true⟩)
    (by simp [emitC0Specs, jitX64BackendSpecs])
theorem emitC0Env_has_pass1 : emitC0Env.Has "jit_x64_pass1" jitX64Pass1Spec :=
  emitC0Env_has_of_mem (e := ⟨"jit_x64_pass1", _, _, jitX64Pass1Spec, true⟩)
    (by simp [emitC0Specs, jitX64BackendSpecs])
theorem emitC0Env_has_pass2 : emitC0Env.Has "jit_x64_pass2" jitX64Pass2Spec :=
  emitC0Env_has_of_mem (e := ⟨"jit_x64_pass2", _, _, jitX64Pass2Spec, true⟩)
    (by simp [emitC0Specs, jitX64BackendSpecs])

theorem emitC0Mod_acyclic : emitC0_module.checkAcyclic = true := by t_kernel_rfl

public theorem emitC0Mod_ok : LeanQbe.T.ModuleOk emitC0Env emitC0_module :=
  Env.ofTable_moduleOk emitC0Mod_acyclic
    ⟨ SfiWrapC0.lqb0_load_le_wf, SfiWrapC0.lqb0_store_le_wf, SfiWrapC0.lqb0_mem_width_wf,
      SfiWrapC0.lqb0_validate_mod_wf, sfi_build_fn_offs_wf, sfi_instr_valid_wf, sfi_guard_ok_wf,
      sfi_jump_ok_wf, sfi_module_ok_wf, sfi_emit_len_wf, sfi_build_pc_map_wf, sfi_copy_mod_wf,
      sfi_wrap_fn_wf, sfi_wrap_mod_wf, sfi_materialize_mod_wf,
      jit_emit_le_wf, jit_slot_disp_bytes_wf, jit_emit_r15_op_wf, jit_emit_rel32_wf,
      jit_emit_entry_stub_wf, jit_emit_fn_prologue_wf, jit_emit_fuel_prefix_wf,
      jit_binop_bytes_wf, jit_instr_bytes_wf, jit_emit_binop_wf, jit_emit_call_wf,
      jit_emit_op_body_wf, jit_emit_instr_wf, jit_x64_pass1_wf, jit_x64_pass2_wf,
      jit_x64_emit_lqb0_wf, trivial ⟩
    ⟨ .of (CoreVM.lqb0_load_le_wp _),
      .of (CoreVM.lqb0_store_le_wp _),
      .of (CoreVM.lqb0_mem_width_wp _),
      .of (CoreVM.lqb0_validate_mod_wp _ emitC0Env_has_load_le),
      .of (sfi_build_fn_offs_wp _ emitC0Env_has_load_le),
      .of (sfi_instr_valid_wp _ emitC0Env_has_load_le),
      .of (sfi_guard_ok_wp _ emitC0Env_has_load_le emitC0Env_has_mem_width),
      .of (sfi_jump_ok_wp _ emitC0Env_has_load_le),
      .of (sfi_module_ok_wp _ emitC0Env_has_load_le emitC0Env_has_instr_valid
        emitC0Env_has_guard_ok emitC0Env_has_jump_ok),
      .of (sfi_emit_len_wp _ emitC0Env_has_instr_valid),
      .of (sfi_build_pc_map_wp _ emitC0Env_has_load_le emitC0Env_has_emit_len),
      .of (sfi_copy_mod_wp _ emitC0Env_has_load_le),
      .of (sfi_wrap_fn_wp _ emitC0Env_has_load_le emitC0Env_has_mem_width
        emitC0Env_has_instr_valid),
      .of (sfi_wrap_mod_wp _ emitC0Env_has_load_le emitC0Env_has_build_pc_map
        emitC0Env_has_wrap_fn),
      .of (sfi_materialize_mod_wp _ emitC0Env_has_load_le emitC0Env_has_validate_mod
        emitC0Env_has_build_fn_offs emitC0Env_has_module_ok emitC0Env_has_copy_mod
        emitC0Env_has_wrap_mod),
      .of (jit_emit_le_wp _ emitC0Env_has_store_le),
      .of (jit_slot_disp_bytes_wp _),
      .of (jit_emit_r15_op_wp _ emitC0Env_has_emit_le),
      .of (jit_emit_rel32_wp _ emitC0Env_has_emit_le),
      .of (jit_emit_entry_stub_wp _ emitC0Env_has_emit_le),
      .of (jit_emit_fn_prologue_wp _ emitC0Env_has_emit_le emitC0Env_has_r15_op),
      .of (jit_emit_fuel_prefix_wp _ emitC0Env_has_emit_le emitC0Env_has_rel32),
      .of (jit_binop_bytes_wp _ emitC0Env_has_slot_disp),
      .of (jit_instr_bytes_wp _ emitC0Env_has_slot_disp emitC0Env_has_binop_bytes),
      .of (jit_emit_binop_wp _ emitC0Env_has_emit_le emitC0Env_has_slot_disp emitC0Env_has_r15_op),
      .of (jit_emit_call_wp _ emitC0Env_has_emit_le emitC0Env_has_slot_disp emitC0Env_has_r15_op
        emitC0Env_has_rel32),
      .of (jit_emit_op_body_wp _ emitC0Env_has_emit_le emitC0Env_has_slot_disp emitC0Env_has_r15_op
        emitC0Env_has_rel32 emitC0Env_has_emit_binop emitC0Env_has_emit_call),
      .of (jit_emit_instr_wp _ emitC0Env_has_fuel_prefix emitC0Env_has_op_body),
      .of (jit_x64_pass1_wp _ emitC0Env_has_slot_disp emitC0Env_has_instr_bytes),
      .of (jit_x64_pass2_wp _ emitC0Env_has_entry_stub emitC0Env_has_fn_prologue
        emitC0Env_has_emit_instr),
      .of (jit_x64_emit_lqb0_wp _ emitC0Env_has_materialize_mod emitC0Env_has_pass1
        emitC0Env_has_pass2),
      trivial ⟩

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0
