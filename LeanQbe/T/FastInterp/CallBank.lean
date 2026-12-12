/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.CallBankCore

/-!
# CallBank Specification Step & Halting (`LeanQbe.T.FastInterp.CallBank`)

Re-exports `CallBankCore` (`CallBank`, `CallBankOk`, `execCall*`, `execRet*`, `BankOut`) and
defines the specification step `stepBank`, `BankCfg`, `BankSafe`, `BankHalts`, and `BankRel`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 5. Specification Step (`stepBank`), `BankSafe`, `BankHalts`, and `BankRel` -/

/-- Configuration carried by the `CallBank` VM loop. -/
public structure BankCfg where
  pc : USize
  hi : ByteArray
  mem : ByteArray
  bank : CallBank

/-- Logical `VM.State` projection of a `BankCfg` (specification-only). -/
@[expose] public def BankCfg.toState (c : BankCfg) : VM.State :=
  ⟨c.pc, c.hi, c.mem, c.bank.toStack, c.bank.retCount⟩

/-- Proof that `c : BankCfg` can safely take one `stepBank` step in `P`. -/
public structure BankSafe (P : Prog) (c : BankCfg) : Prop where
  hpc : c.pc.toNat < P.code.size
  hmem : c.mem.size < USize.size
  hhi : c.hi.size < USize.size
  hbank : CallBankOk c.bank
  hins : VM.InstrSafe P c.toState (P.code[c.pc.toNat]'hpc)

/-- Predicate identifying `call`, `callTable`, `callInd`, `ret`, `stackAddr`, and `roAddr`
instructions (instructions touching `CallBank` or `P.roBase`). -/
@[expose, inline] public def isCallOrRet : Instr → Bool
  | .call .. | .callTable .. | .callInd .. | .ret .. | .stackAddr .. | .roAddr .. => true
  | _ => false

/-- For every non-`call`/non-`callTable`/non-`ret` instruction, `VM.InstrSafe` is independent of
`stk` and `retCount`. -/
public theorem instrSafe_nonCallRet_irrel {P : Prog} {pc : USize} {hi mem : ByteArray}
    {stk1 stk2 : List VM.SavedFrame} {rc1 rc2 : UInt16} {ins : Instr}
    (hcr : isCallOrRet ins = false)
    (h : VM.InstrSafe P ⟨pc, hi, mem, stk1, rc1⟩ ins) :
    VM.InstrSafe P ⟨pc, hi, mem, stk2, rc2⟩ ins := by
  cases ins <;> first | exact h | simp [isCallOrRet] at hcr

/-- Erased-`Prog` non-`call`/non-`callTable`/non-`ret` instruction step for `CallBank` /
`stepPackCold` (keeps `P : Prog` 100% erased at runtime, preserving 6 C register args). -/
@[expose, always_inline] public def stepBankNonCall (P : Prog)
    (pc : USize) (hi mem : ByteArray)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ins : Instr) (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins) : VM.LoopOut :=
  let ctl : VM.CallStk := ⟨[], [], 0, 0⟩
  let set1 (d : Slot) (v : UInt64) (hd : Frame.SlotOk hi d) : VM.LoopOut :=
    .next (pc + 1) (Frame.set hi d v hd hhi) mem ctl
  let set2 (d0 d1 : Slot) (v0 v1 : UInt64)
      (hd0 : Frame.SlotOk hi d0) (hd1 : Frame.SlotOk hi d1) : VM.LoopOut :=
    let hi1 := Frame.set hi d0 v0 hd0 hhi
    have hsz1 : hi1.size = hi.size := Frame.set_size hi d0 v0 hd0 hhi
    have hd1' : Frame.SlotOk hi1 d1 := by unfold Frame.SlotOk; rw [hsz1]; exact hd1
    .next (pc + 1) (Frame.set hi1 d1 v1 hd1' (hsz1 ▸ hhi)) mem ctl
  match ins, hins with
  | .addM d a b m, h => set1 d ((Frame.get hi a h.2.1 hhi + Frame.get hi b h.2.2 hhi) &&& m) h.1
  | .subM d a b m, h => set1 d ((Frame.get hi a h.2.1 hhi - Frame.get hi b h.2.2 hhi) &&& m) h.1
  | .mulM d a b m, h => set1 d ((Frame.get hi a h.2.1 hhi * Frame.get hi b h.2.2 hhi) &&& m) h.1
  | .negM d a m, h => set1 d ((0 - Frame.get hi a h.2 hhi) &&& m) h.1
  | .and d a b, h => set1 d (Frame.get hi a h.2.1 hhi &&& Frame.get hi b h.2.2 hhi) h.1
  | .or d a b, h => set1 d (Frame.get hi a h.2.1 hhi ||| Frame.get hi b h.2.2 hhi) h.1
  | .xor d a b, h => set1 d (Frame.get hi a h.2.1 hhi ^^^ Frame.get hi b h.2.2 hhi) h.1
  | .notM d a m, h => set1 d ((~~~Frame.get hi a h.2 hhi) &&& m) h.1
  | .shlM d a b n m, h =>
    set1 d ((Frame.get hi a h.2.1 hhi <<< (Frame.get hi b h.2.2 hhi % n.toUInt64)) &&& m) h.1
  | .lshr d a b n, h =>
    set1 d (Frame.get hi a h.2.1 hhi >>> (Frame.get hi b h.2.2 hhi % n.toUInt64)) h.1
  | .addI d a imm m, h => set1 d ((Frame.get hi a h.2 hhi + imm) &&& m) h.1
  | .subI d a imm m, h => set1 d ((Frame.get hi a h.2 hhi - imm) &&& m) h.1
  | .mulI d a imm m, h => set1 d ((Frame.get hi a h.2 hhi * imm) &&& m) h.1
  | .andI d a imm, h => set1 d (Frame.get hi a h.2 hhi &&& imm) h.1
  | .orI d a imm, h => set1 d (Frame.get hi a h.2 hhi ||| imm) h.1
  | .xorI d a imm, h => set1 d (Frame.get hi a h.2 hhi ^^^ imm) h.1
  | .shlI d a amt m, h => set1 d ((Frame.get hi a h.2 hhi <<< amt.toUInt64) &&& m) h.1
  | .lshrI d a amt, h => set1 d (Frame.get hi a h.2 hhi >>> amt.toUInt64) h.1
  | .ashrI d a amt sh m, h => set1 d (VM.vmEvalAshrI amt sh m (Frame.get hi a h.2 hhi)) h.1
  | .mov d a, h => set1 d (Frame.get hi a h.2 hhi) h.1
  | .movI d imm, h => set1 d imm h
  | .cmp o d a b sh, h =>
    set1 d (VM.vmEvalCmp o sh (Frame.get hi a h.2.1 hhi) (Frame.get hi b h.2.2 hhi)) h.1
  | .cmpI o d a imm sh, h => set1 d (VM.vmEvalCmp o sh (Frame.get hi a h.2 hhi) imm) h.1
  | .select d c a b, h =>
    let vc := Frame.get hi c h.2.1 hhi
    set1 d (if vc != 0 then Frame.get hi a h.2.2.1 hhi else Frame.get hi b h.2.2.2 hhi) h.1
  | .zext d a, h => set1 d (Frame.get hi a h.2 hhi) h.1
  | .sext d a sh m, h => set1 d (VM.vmEvalSext sh m (Frame.get hi a h.2 hhi)) h.1
  | .trunc d a m, h => set1 d (Frame.get hi a h.2 hhi &&& m) h.1
  | .addc d0 d1 a b c n m, h =>
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2.1 hhi
    let vc := Frame.get hi c h.2.2.2.2 hhi
    let cin : UInt64 := (decide (vc != 0)).toUInt64
    let s1 := va + vb
    let s2 := s1 + cin
    let r0 := if n == 64 then s2 else s2 &&& m
    let r1 : UInt64 :=
      if n == 64 then (decide (s1 < va)).toUInt64 ||| (decide (s2 < s1)).toUInt64
      else (decide (m < s2)).toUInt64
    set2 d0 d1 r0 r1 h.1 h.2.1
  | .subb d0 d1 a b c m, h =>
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2.1 hhi
    let vc := Frame.get hi c h.2.2.2.2 hhi
    let cin : UInt64 := (decide (vc != 0)).toUInt64
    let r0 := (va - vb - cin) &&& m
    let r1 : UInt64 :=
      (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
    set2 d0 d1 r0 r1 h.1 h.2.1
  | .umulw d0 d1 a b n m, h =>
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2 hhi
    if n == 64 then
      set2 d0 d1 (va * vb) (VM.vmMulHi64 va vb) h.1 h.2.1
    else if n ≤ 32 then
      let lo64 := va * vb
      set2 d0 d1 (lo64 &&& m) (lo64 >>> n.toUInt64) h.1 h.2.1
    else
      let lo64 := va * vb
      let hi64 := VM.vmMulHi64 va vb
      let nw := n.toUInt64
      set2 d0 d1 (lo64 &&& m) (((hi64 <<< (64 - nw)) ||| (lo64 >>> nw)) &&& m) h.1 h.2.1
  | .smulw d0 d1 a b n sh m, h =>
    let va := Frame.get hi a h.2.2.1 hhi
    let vb := Frame.get hi b h.2.2.2 hhi
    let sa := (VM.vmSext64 sh va).toUInt64
    let sb := (VM.vmSext64 sh vb).toUInt64
    let lo64 := sa * sb
    let uhi64 := VM.vmMulHi64 sa sb
    let shi64 :=
      uhi64 - (sb &&& ((0 : UInt64) - (sa >>> 63))) - (sa &&& ((0 : UInt64) - (sb >>> 63)))
    let r0 := if n == 64 then lo64 else lo64 &&& m
    let r1 :=
      if n == 64 then shi64
      else ((shi64 <<< sh.toUInt64) ||| (lo64 >>> n.toUInt64)) &&& m
    set2 d0 d1 r0 r1 h.1 h.2.1
  | .ld1 d a m, h =>
    let addr := Frame.get hi a h.2.1 hhi
    set1 d ((ld1 mem addr.toUSize (h.2.2 hhi h.2.1)) &&& m) h.1
  | .ld2 d a m, h =>
    let addr := Frame.get hi a h.2.1 hhi
    set1 d ((ld2 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m) h.1
  | .ld4 d a m, h =>
    let addr := Frame.get hi a h.2.1 hhi
    set1 d ((ld4 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m) h.1
  | .ld8 d a m, h =>
    let addr := Frame.get hi a h.2.1 hhi
    set1 d ((ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m) h.1
  | .ldBool d a, h =>
    let addr := Frame.get hi a h.2.1 hhi
    set1 d (ld1 mem addr.toUSize (h.2.2 hhi h.2.1).1) h.1
  | .st1 v a, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi a h.2.1 hhi
    .next (pc + 1) hi (st1 mem addr.toUSize vv (h.2.2 hhi h.2.1)) ctl
  | .st2 v a, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi a h.2.1 hhi
    .next (pc + 1) hi (st2 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) ctl
  | .st4 v a, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi a h.2.1 hhi
    .next (pc + 1) hi (st4 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) ctl
  | .st8 v a, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi a h.2.1 hhi
    .next (pc + 1) hi (st8 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) ctl
  | .jmp tgt, _ => .next tgt.toUSize hi mem ctl
  | .jnz c tgt, h =>
    .next (if Frame.get hi c h hhi != 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .call .., _ | .callTable .., _ | .callInd .., _
  | .ret .., _ | .stackAddr .., _ | .roAddr .., _ => .next pc hi mem ctl
  | .trap, h => False.elim h
  | .ld4x d b i disp m, h =>
    let addr := Frame.get hi b h.2.1 hhi + (Frame.get hi i h.2.2.1 hhi <<< 2) + disp
    set1 d ((ld4 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) &&& m) h.1
  | .st4x v b i disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi b h.2.1 hhi + (Frame.get hi i h.2.2.1 hhi <<< 2) + disp
    .next (pc + 1) hi (st4 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) ctl
  | .ld1x d b i disp m, h =>
    let addr := Frame.get hi b h.2.1 hhi + Frame.get hi i h.2.2.1 hhi + disp
    set1 d ((ld1 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1)) &&& m) h.1
  | .st1x v b i disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi b h.2.1 hhi + Frame.get hi i h.2.2.1 hhi + disp
    .next (pc + 1) hi (st1 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1)) ctl
  | .ld8d d b disp m, h =>
    let addr := Frame.get hi b h.2.1 hhi + disp
    set1 d ((ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m) h.1
  | .st8d v b disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi b h.2.1 hhi + disp
    .next (pc + 1) hi (st8 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) ctl
  | .ld8x d b i disp m, h =>
    let addr := Frame.get hi b h.2.1 hhi + (Frame.get hi i h.2.2.1 hhi <<< 3) + disp
    set1 d ((ld8 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) &&& m) h.1
  | .st8x v b i disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi b h.2.1 hhi + (Frame.get hi i h.2.2.1 hhi <<< 3) + disp
    .next (pc + 1) hi (st8 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) ctl
  | .ld4d d b disp m, h =>
    let addr := Frame.get hi b h.2.1 hhi + disp
    set1 d ((ld4 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) &&& m) h.1
  | .st4d v b disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi b h.2.1 hhi + disp
    .next (pc + 1) hi (st4 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) ctl
  | .ld1d d b disp m, h =>
    let addr := Frame.get hi b h.2.1 hhi + disp
    set1 d ((ld1 mem addr.toUSize (h.2.2 hhi h.2.1)) &&& m) h.1
  | .st1d v b disp, h =>
    let vv := Frame.get hi v h.1 hhi
    let addr := Frame.get hi b h.2.1 hhi + disp
    .next (pc + 1) hi (st1 mem addr.toUSize vv (h.2.2 hhi h.2.1)) ctl
  | .jeq a b tgt, h =>
    .next (if Frame.get hi a h.1 hhi == Frame.get hi b h.2 hhi then tgt.toUSize else pc + 1)
      hi mem ctl
  | .jne a b tgt, h =>
    .next (if Frame.get hi a h.1 hhi != Frame.get hi b h.2 hhi then tgt.toUSize else pc + 1)
      hi mem ctl
  | .jult a b tgt, h =>
    .next (if Frame.get hi a h.1 hhi < Frame.get hi b h.2 hhi then tgt.toUSize else pc + 1)
      hi mem ctl
  | .juge a b tgt, h =>
    .next (if Frame.get hi b h.2 hhi ≤ Frame.get hi a h.1 hhi then tgt.toUSize else pc + 1)
      hi mem ctl
  | .jeqI a imm tgt, h =>
    .next (if Frame.get hi a h hhi == imm then tgt.toUSize else pc + 1) hi mem ctl
  | .jneI a imm tgt, h =>
    .next (if Frame.get hi a h hhi != imm then tgt.toUSize else pc + 1) hi mem ctl
  | .jtst a imm tgt, h =>
    .next (if (Frame.get hi a h hhi &&& imm) != 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .jntst a imm tgt, h =>
    .next (if (Frame.get hi a h hhi &&& imm) == 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .jvgt b i tgt, h =>
    let v := ld1 mem (Frame.get hi b h.1 hhi + Frame.get hi i h.2.1 hhi).toUSize
      (h.2.2 hhi h.1 h.2.1)
    .next (if v - 1 < 0x7f then tgt.toUSize else pc + 1) hi mem ctl
  | .jvge b i tgt, h =>
    let v := ld1 mem (Frame.get hi b h.1 hhi + Frame.get hi i h.2.1 hhi).toUSize
      (h.2.2 hhi h.1 h.2.1)
    .next (if (v &&& 0x80) == 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .jsgt8 a tgt, h =>
    .next (if (Frame.get hi a h hhi &&& 0xff) - 1 < 0x7f then tgt.toUSize else pc + 1) hi mem ctl
  | .jslt8 a tgt, h =>
    .next (if (Frame.get hi a h hhi &&& 0x80) != 0 then tgt.toUSize else pc + 1) hi mem ctl
  | .incjlt i lim tgt, h =>
    let vi := Frame.get hi i h.1 hhi + 1
    let hi' := Frame.set hi i vi h.1 hhi
    have hsz' : hi'.size = hi.size := Frame.set_size hi i vi h.1 hhi
    have hlim : Frame.SlotOk hi' lim := by unfold Frame.SlotOk; rw [hsz']; exact h.2
    let vlim := Frame.get hi' lim hlim (hsz' ▸ hhi)
    .next (if vi < vlim then tgt.toUSize else pc + 1) hi' mem ctl
  | ins, h => VM.stepCold P pc hi mem ctl hmem hhi ins h

public theorem stepBankNonCall_eq_stepSafeAux (P : Prog) (fns : Array FnInfo) (hfns : fns = P.fns)
    (pc : USize) (hi mem : ByteArray)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ins : Instr) (hcr : isCallOrRet ins = false)
    (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins) :
    stepBankNonCall P pc hi mem hmem hhi ins hins =
    VM.stepSafeAux P fns hfns pc hi mem ⟨[], [], 0, 0⟩ hmem hhi (fun _ hx => by cases hx) false
      (fun h => Bool.noConfusion h) ins hins := by
  cases ins <;>
    first
    | rfl
    | (simp [isCallOrRet] at hcr)
    | (dsimp only [stepBankNonCall, VM.stepSafeAux]; simp only [Bool.false_eq_true, ↓reduceDIte])

/-- Instruction dispatch over `CallBank`. For non-`call`/non-`callTable`/non-`callInd`/non-`ret`/
non-`stackAddr`/non-`roAddr` instructions, delegates to erased-`Prog` `stepBankNonCall` so neither
`P` nor `bank.toStack` is computed at runtime. -/
@[expose, inline] public def stepBankAux (P : Prog) (fns : Array FnInfo) (hfns : fns = P.fns)
    (callTables : Array (Array UInt32)) (hct : callTables = P.callTables)
    (fnStackBytes : Array UInt32) (_hfsb : fnStackBytes = P.fnStackBytes)
    (roBase : UInt64) (_hro : roBase = P.roBase)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (ins : Instr) (hins : VM.InstrSafe P ⟨pc, hi, mem, bank.toStack, bank.retCount⟩ ins) :
    BankOut :=
  if hcr : isCallOrRet ins = false then
    have h' : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins :=
      instrSafe_nonCallRet_irrel hcr hins
    BankOut.ofLoopOut bank (stepBankNonCall P pc hi mem hmem hhi ins h')
  else
    match ins, hins with
    | .call fnIdx argBase retBase, h =>
      let (pc', hi', bank') := CallBank.execCallSp fns fnStackBytes pc hi bank fnIdx argBase retBase
        hhi hbank (hfns ▸ h.1) (hfns ▸ (h.2 h.1).1) (hfns ▸ (h.2 h.1).2)
      .next pc' hi' mem bank'
    | .callTable tblIdx idxSlot argBase retBase _ _, h =>
      have htbl : tblIdx.toNat < callTables.size := hct ▸ h.2.1
      have htbl' : tblIdx.toUSize.toNat < callTables.size := by
        rw [VM.u32_toUSize_toNat]; exact htbl
      let tbl := callTables.uget tblIdx.toUSize htbl'
      have htblEq : tbl = P.callTables[tblIdx.toNat]'h.2.1 := by
        subst hct
        change P.callTables[tblIdx.toUSize.toNat]'htbl' = P.callTables[tblIdx.toNat]'h.2.1
        congr 1
      let vidx := Frame.get hi idxSlot h.1 hhi
      have hv := h.2.2 hhi h.1 h.2.1
      have hv' : vidx.toUSize.toNat < tbl.size := by
        rw [VM.u64_toUSize_toNat_of_lt hv.1, htblEq]; exact hv.2.1
      let fnIdx := tbl.uget vidx.toUSize hv'
      have hfnEq : fnIdx = (P.callTables[tblIdx.toNat]'h.2.1)[vidx.toNat]'hv.2.1 := by
        have hvn : vidx.toUSize.toNat = vidx.toNat := VM.u64_toUSize_toNat_of_lt hv.1
        have hcongr : ∀ {a b : Array UInt32} {i j : Nat} (hab : a = b) (hij : i = j)
            (ha : i < a.size) (hb : j < b.size), a[i]'ha = b[j]'hb := by
          intro a b i j hab hij ha hb; subst hab; subst hij; rfl
        exact hcongr htblEq hvn hv' hv.2.1
      have hfs := hv.2.2 hv.2.1
      have hcal := hfs.2 hfs.1
      have hfn : fnIdx.toNat < fns.size := by rw [hfnEq, hfns]; exact hfs.1
      have harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]'hfn).arity := by
        have heq : fns[fnIdx.toNat]'hfn =
            P.fns[((P.callTables[tblIdx.toNat]'h.2.1)[vidx.toNat]'hv.2.1).toNat]'hfs.1 := by
          subst hfns; congr 1; exact congrArg UInt32.toNat hfnEq
        rw [heq]; exact hcal.2.2.1
      have har : (fns[fnIdx.toNat]'hfn).arity.toNat ≤ (fns[fnIdx.toNat]'hfn).numSlots.toNat := by
        have heq : fns[fnIdx.toNat]'hfn =
            P.fns[((P.callTables[tblIdx.toNat]'h.2.1)[vidx.toNat]'hv.2.1).toNat]'hfs.1 := by
          subst hfns; congr 1; exact congrArg UInt32.toNat hfnEq
        rw [heq]; exact hcal.2.2.2
      let (pc', hi', bank') := CallBank.execCallSp fns fnStackBytes pc hi bank fnIdx argBase retBase
        hhi hbank hfn harg har
      .next pc' hi' mem bank'
    | .callInd ptrSlot argBase retBase _ _, h =>
      let vptr := Frame.get hi ptrSlot h.1 hhi
      let fnIdx := (vptr >>> 3).toUInt32
      have hv := h.2 hhi h.1
      have hcal := hv.2.2 hv.2.1
      let (pc', hi', bank') := CallBank.execCallSp fns fnStackBytes pc hi bank fnIdx argBase retBase
        hhi hbank (hfns ▸ hv.2.1) (by subst hfns; exact hcal.2.2.1)
        (by subst hfns; exact hcal.2.2.2)
      .next pc' hi' mem bank'
    | .ret resBase, h =>
      CallBank.execRetSp fns fnStackBytes pc hi mem bank resBase hhi hbank h.1 h.2
    | .stackAddr d off, h =>
      .next (pc + 1) (Frame.set hi d (bank.sp + off.toUInt64) h hhi) mem bank
    | .roAddr d off, h =>
      .next (pc + 1) (Frame.set hi d (roBase + off.toUInt64) h hhi) mem bank
    | _, _ => .next pc hi mem bank

/-- Canonical one-step transition for `CallBank` configurations. -/
@[expose] public def stepBank (P : Prog) (c : BankCfg) (hc : BankSafe P c) : BankOut :=
  stepBankAux P P.fns rfl P.callTables rfl P.fnStackBytes rfl P.roBase rfl c.pc c.hi c.mem c.bank
    hc.hmem hc.hhi hc.hbank (P.code[c.pc.toNat]'hc.hpc) hc.hins

public theorem stepBankAux_callTable_eq (P : Prog) (fns : Array FnInfo) (hfns : fns = P.fns)
    (callTables : Array (Array UInt32)) (hct : callTables = P.callTables)
    (fnStackBytes : Array UInt32) (hfsb : fnStackBytes = P.fnStackBytes)
    (roBase : UInt64) (hro : roBase = P.roBase)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (tblIdx : UInt32) (idxSlot argBase retBase : Slot) (arity retCount : UInt16)
    (h : VM.InstrSafe P ⟨pc, hi, mem, bank.toStack, bank.retCount⟩
      (.callTable tblIdx idxSlot argBase retBase arity retCount)) :
    let vidx := Frame.get hi idxSlot h.1 hhi
    let hv := h.2.2 hhi h.1 h.2.1
    let fnIdx := (P.callTables[tblIdx.toNat]'h.2.1)[vidx.toNat]'hv.2.1
    let hfs := hv.2.2 hv.2.1
    let hcal := hfs.2 hfs.1
    let (pc', hi', bank') := CallBank.execCallSp P.fns P.fnStackBytes pc hi bank fnIdx
      argBase retBase hhi hbank hfs.1 hcal.2.2.1 hcal.2.2.2
    stepBankAux P fns hfns callTables hct fnStackBytes hfsb roBase hro pc hi mem bank
      hmem hhi hbank (.callTable tblIdx idxSlot argBase retBase arity retCount) h =
    .next pc' hi' mem bank' := by
  subst hfns; subst hct; subst hfsb; subst hro
  unfold stepBankAux
  simp only [isCallOrRet, Bool.true_eq_false, ↓reduceDIte]
  have hcongr : ∀ (f1 f2 : UInt32) (heq : f1 = f2)
      (h1 : f1.toNat < P.fns.size) (h2 : f2.toNat < P.fns.size)
      (ha1 : Frame.SliceOk hi argBase (P.fns[f1.toNat]'h1).arity)
      (ha2 : Frame.SliceOk hi argBase (P.fns[f2.toNat]'h2).arity)
      (hr1 : (P.fns[f1.toNat]'h1).arity.toNat ≤ (P.fns[f1.toNat]'h1).numSlots.toNat)
      (hr2 : (P.fns[f2.toNat]'h2).arity.toNat ≤ (P.fns[f2.toNat]'h2).numSlots.toNat),
      let r1 := CallBank.execCallSp P.fns P.fnStackBytes pc hi bank f1 argBase retBase
        hhi hbank h1 ha1 hr1
      let r2 := CallBank.execCallSp P.fns P.fnStackBytes pc hi bank f2 argBase retBase
        hhi hbank h2 ha2 hr2
      BankOut.next r1.1 r1.2.1 mem r1.2.2 = BankOut.next r2.1 r2.2.1 mem r2.2.2 := by
    intro f1 f2 heq h1 h2 ha1 ha2 hr1 hr2; subst heq; rfl
  refine hcongr _ _ ?_ _ _ _ _ _ _
  have htbl' : tblIdx.toUSize.toNat < P.callTables.size := by
    rw [VM.u32_toUSize_toNat]; exact h.2.1
  have htblEq : P.callTables.uget tblIdx.toUSize htbl' = P.callTables[tblIdx.toNat]'h.2.1 := by
    change P.callTables[tblIdx.toUSize.toNat]'htbl' = P.callTables[tblIdx.toNat]'h.2.1; congr 1
  have hv := h.2.2 hhi h.1 h.2.1
  have hvn : (Frame.get hi idxSlot h.1 hhi).toUSize.toNat =
      (Frame.get hi idxSlot h.1 hhi).toNat := VM.u64_toUSize_toNat_of_lt hv.1
  have hcongr2 : ∀ {a b : Array UInt32} {i j : Nat} (hab : a = b) (hij : i = j)
      (ha : i < a.size) (hb : j < b.size), a[i]'ha = b[j]'hb := by
    intro a b i j hab hij ha hb; subst hab; subst hij; rfl
  exact hcongr2 htblEq hvn _ hv.2.1

private theorem stepSafeAux_mem_size_nonCallRet (P : Prog) (pc : USize) (hi mem : ByteArray)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ins : Instr) (hcr : isCallOrRet ins = false)
    (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins) :
    match VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi
        (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hins with
    | .done _ mem' => mem'.size = mem.size
    | .next _ _ mem' _ => mem'.size = mem.size := by
  cases ins <;> dsimp only [VM.stepSafeAux]
  case call | callTable | callInd | ret => simp [isCallOrRet] at hcr
  case trap => exact False.elim hins
  case st1 | st1x | st1d => exact Array.size_uset _
  case st2 =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    unfold st2; dsimp only; simp only [ByteArray.uset, ByteArray.size, Array.size_uset]
  case st4 | st4x | st4d =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    unfold st4; exact ByteArray.size_usetUInt32LE ..
  case st8 | st8d | st8x =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    unfold st8; exact ByteArray.size_usetUInt64LE ..
  case umulw dlo dhi a b n m =>
    by_cases h64 : (n == 64) = true
    · simp only [h64, ↓reduceIte]
    · by_cases h32 : n ≤ 32
      · simp only [h64, h32, Bool.false_eq_true, ↓reduceIte]
      · simp only [h64, h32, Bool.false_eq_true, ↓reduceIte]
  case ashr | rotl | rotr | rotlI | rotrI | udiv | sdiv | urem | srem
     | udiv0 | sdiv0 | clz | ctz | popcnt | bswap =>
    unfold VM.stepCold; rfl
  all_goals rfl

private theorem stepBankAux_mem_size (P : Prog) (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (ins : Instr) (hins : VM.InstrSafe P ⟨pc, hi, mem, bank.toStack, bank.retCount⟩ ins) :
    match stepBankAux P P.fns rfl P.callTables rfl P.fnStackBytes rfl P.roBase rfl
        pc hi mem bank hmem hhi hbank ins hins with
    | .done _ mem' => mem'.size = mem.size
    | .next _ _ mem' _ => mem'.size = mem.size := by
  unfold stepBankAux
  by_cases hcr : isCallOrRet ins = false
  · simp only [hcr, ↓reduceDIte]
    rw [stepBankNonCall_eq_stepSafeAux P P.fns rfl pc hi mem hmem hhi ins hcr]
    have hsz := stepSafeAux_mem_size_nonCallRet P pc hi mem hmem hhi ins hcr
      (instrSafe_nonCallRet_irrel hcr hins)
    cases hres : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi
        (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins _ with
    | done rs mem' => rw [hres] at hsz; exact hsz
    | next pc' hi' mem' ctl' => rw [hres] at hsz; exact hsz
  · simp only [hcr]
    cases ins with
    | call fnIdx argBase retBase =>
      simp only [Bool.true_eq_false, ↓reduceDIte]
    | callTable tblIdx idxSlot argBase retBase arity retCount =>
      simp only [Bool.true_eq_false, ↓reduceDIte]
    | callInd ptrSlot argBase retBase arity retCount =>
      simp only [Bool.true_eq_false, ↓reduceDIte]
    | ret resBase =>
      simp only [Bool.true_eq_false, ↓reduceDIte]
      rcases bank with ⟨frames, ctl, overflow, depth, rc, sp⟩
      dsimp only [CallBank.execRetSp]
      by_cases hd1 : depth - 1 < callBankMaxDepth - 1
      · simp only [hd1, ↓reduceDIte]
      · by_cases hz : (depth == 0) = true <;>
          simp only [hd1, hz, Bool.false_eq_true, ↓reduceDIte]
    | stackAddr d off =>
      simp only [Bool.true_eq_false, ↓reduceDIte]
    | roAddr d off =>
      simp only [Bool.true_eq_false, ↓reduceDIte]
    | _ => simp [isCallOrRet] at hcr

/-- `stepBank` preserves `mem.size` on every transition. -/
public theorem stepBank_mem_size (P : Prog) (c : BankCfg) (hc : BankSafe P c) :
    match stepBank P c hc with
    | .done _ mem' => mem'.size = c.mem.size
    | .next _ _ mem' _ => mem'.size = c.mem.size :=
  stepBankAux_mem_size P c.pc c.hi c.mem c.bank hc.hmem hc.hhi hc.hbank
    (P.code[c.pc.toNat]'hc.hpc) hc.hins

/-- Exact-step termination predicate for `stepBank`. -/
public inductive BankHaltsIn (P : Prog) : Nat → BankCfg → Prop where
  | zero {c : BankCfg} (hc : BankSafe P c) :
      (∃ rs mem', stepBank P c hc = .done rs mem') → BankHaltsIn P 0 c
  | succ {n : Nat} {c : BankCfg} (hc : BankSafe P c) :
      (∀ pc' hi' mem' bank', stepBank P c hc = .next pc' hi' mem' bank' →
        BankHaltsIn P n ⟨pc', hi', mem', bank'⟩) → BankHaltsIn P (n + 1) c

/-- Halting predicate for `stepBank` (existentially quantified step count). -/
@[expose] public def BankHalts (P : Prog) (c : BankCfg) : Prop :=
  ∃ n, BankHaltsIn P n c

public theorem BankHalts.bankSafe {P : Prog} {c : BankCfg} (h : BankHalts P c) : BankSafe P c := by
  rcases h with ⟨n, hn⟩
  cases hn with
  | zero hc _ => exact hc
  | succ hc _ => exact hc

public theorem BankHalts.next {P : Prog} {c : BankCfg} (h : BankHalts P c)
    {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hstep : stepBank P c h.bankSafe = .next pc' hi' mem' bank') :
    BankHalts P ⟨pc', hi', mem', bank'⟩ := by
  rcases h with ⟨n, hn⟩
  cases hn with
  | zero hc hdone =>
    obtain ⟨rs, mem, hd⟩ := hdone
    have hEq : BankOut.done rs mem = .next pc' hi' mem' bank' := hd.symm.trans hstep
    cases hEq
  | succ hc hnext =>
    exact ⟨_, hnext pc' hi' mem' bank' hstep⟩

/-- Step-decreasing relation on halting `BankCfg`s (well-founded termination measure for
`Pack64VM.runPackedLoop`). -/
@[expose] public def BankRel (P : Prog) (y x : { c : BankCfg // BankHalts P c }) : Prop :=
  stepBank P x.1 x.2.bankSafe = .next y.1.pc y.1.hi y.1.mem y.1.bank

private theorem bankRel_acc_in (P : Prog) :
    ∀ (n : Nat) (c : BankCfg) (_hn : BankHaltsIn P n c) (h : BankHalts P c),
      Acc (BankRel P) ⟨c, h⟩
  | 0, c, .zero hc hdone, h =>
    Acc.intro (⟨c, h⟩ : { c : BankCfg // BankHalts P c }) fun y hy => by
      obtain ⟨rs, mem, hd⟩ := hdone
      have hEq : BankOut.done rs mem = .next y.1.pc y.1.hi y.1.mem y.1.bank :=
        hd.symm.trans hy
      cases hEq
  | n + 1, c, .succ hc hnext, h =>
    Acc.intro (⟨c, h⟩ : { c : BankCfg // BankHalts P c }) fun y hy =>
      bankRel_acc_in P n y.1 (hnext y.1.pc y.1.hi y.1.mem y.1.bank hy) y.2

public theorem bankRel_wf (P : Prog) : WellFounded (BankRel P) :=
  ⟨fun ⟨c, h⟩ => by
    obtain ⟨n, hn⟩ := h
    exact bankRel_acc_in P n c hn ⟨n, hn⟩⟩

public instance instBankRelWF (P : Prog) :
    WellFoundedRelation { c : BankCfg // BankHalts P c } where
  rel := BankRel P
  wf := bankRel_wf P

end LeanQbe.T.FastInterp
