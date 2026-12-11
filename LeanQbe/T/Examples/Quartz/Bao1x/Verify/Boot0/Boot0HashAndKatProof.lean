/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0EarlyInitKit
import LeanQbe.T.OpsLemmas

/-!
# Hardware Hash Engine Initialization Proof (`HashEngineInit`) on `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0HashAndKatProof`)

Strictly `<= std3`, zero-`sorry` machine-code verification of `init_hash`
(`0x6000_3b16..0x6000_3eb4`): all `13` constant tables (`428` words = `1,712` bytes matching
`combohashConstTables`) copied from `bao1x-boot0.img` `.rodata` into `HW_SEG_LKEY_MEM`,
plus `COMBOHASH Init` and `MFSM_DONE` polling establishing `HashEngineInit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

@[expose] public section

/-! ## 1. Universal Log-Extension Framing & Affine Symbolic Executor for `init_hash` -/

private theorem evalEffectsMmio_extends (priv : PrivMode) (env : MmioEnv 32)
    (orig : MachineState 32) (tick : Nat) (log : List (MmioEvent 32)) (e : Effects 32)
    {s' : MachineState 32} {log' : List (MmioEvent 32)} {uCause : Nat}
    (h : evalEffectsMmio priv env orig tick log e uCause = some (s', log')) :
    MmioLogExtends log log' := by
  induction e generalizing log with
  | done s =>
    simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]; exact MmioLogExtends.refl _
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () log h
  | nonmem_load _ addr bits _ ih =>
    have h1 := ih _ _ (_ :: log) h
    exact MmioLogExtends.trans ⟨[_], rfl⟩ h1
  | nonmem_store _ addr v _ ih =>
    have h1 := ih _ (_ :: log) h
    exact MmioLogExtends.trans ⟨[_], rfl⟩ h1
  | unimplemented _ | gp_unaligned _ _ =>
    cases priv with
    | U => simp [evalEffectsMmio] at h
    | M =>
      simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.2]; exact MmioLogExtends.refl _
  | divide_error | unaligned_sp _ | undefined _ =>
    simp [evalEffectsMmio] at h

private theorem mmioByteStep_mmioLogExtends (img : ByteArray) (baseAddr : BitVec 32)
    {env : MmioEnv 32} {s s' : MmioState 32}
    (h : MmioByteStep bao1xCfg img baseAddr env s s') : MmioLogExtends s.mmioLog s'.mmioLog := by
  rcases h with ⟨_, hEv⟩
  dsimp only at hEv
  split at hEv
  · rename_i res heq
    subst hEv
    exact evalEffectsMmio_extends bao1xCfg.priv env _ s.tick s.mmioLog _ heq
  · exact False.elim hEv

private theorem mmioByteSteps_mmioLogExtends (img : ByteArray) (baseAddr : BitVec 32)
    {env : MmioEnv 32} :
    ∀ {n : Nat} {s s' : MmioState 32},
      MmioByteSteps bao1xCfg img baseAddr env n s s' → MmioLogExtends s.mmioLog s'.mmioLog
  | 0, _, _, .refl _ => MmioLogExtends.refl _
  | _ + 1, _, _, .step hs hrest =>
    (mmioByteStep_mmioLogExtends img baseAddr hs).trans
      (mmioByteSteps_mmioLogExtends img baseAddr hrest)

/-- Every `Boot0Step` extends `mmioLog` monotonically (append-only newest-at-head). -/
theorem boot0Step_mmioLogExtends {env : MmioEnv 32} {s s' : MmioState 32}
    (h : Boot0Step env s s') : MmioLogExtends s.mmioLog s'.mmioLog :=
  mmioByteStep_mmioLogExtends bao1xBoot0Bytes BOOT0_START h

/-- Every `Boot0Steps` trace extends `mmioLog` monotonically. -/
theorem boot0Steps_mmioLogExtends {env : MmioEnv 32} {n : Nat} {s s' : MmioState 32}
    (h : Boot0Steps env n s s') : MmioLogExtends s.mmioLog s'.mmioLog :=
  mmioByteSteps_mmioLogExtends bao1xBoot0Bytes BOOT0_START h

/-- Affine symbolic value parameterized by loop index `j < limit` (stride `4 * j`). -/
inductive AVal where
  | unknown
  | const (v : BitVec 32)
  | plusIdx (base : BitVec 32)
  | romWord (roOff : Nat)
  deriving DecidableEq, Repr

def AVal.eval (j : Nat) : AVal → Option (BitVec 32)
  | .unknown    => none
  | .const v    => some v
  | .plusIdx b  => some (b + BitVec.ofNat 32 (4 * j))
  | .romWord ro => some (boot0U32At (ro + 4 * j))

def AVal.shift4 : AVal → AVal
  | .plusIdx b => .plusIdx (b + 4#32)
  | v          => v

private theorem aVal_eval_shift4 (j : Nat) (v : AVal) :
    v.shift4.eval j = match v with
      | .romWord ro => some (boot0U32At (ro + 4 * j))
      | _ => v.eval (j + 1) := by
  cases v with
  | unknown => rfl
  | const c => rfl
  | romWord ro => rfl
  | plusIdx b =>
    simp only [AVal.shift4, AVal.eval, Option.some.injEq]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega

def AVal.addConst (v : AVal) (c : BitVec 32) : AVal :=
  match v with
  | .const a   => .const (a + c)
  | .plusIdx a => .plusIdx (a + c)
  | _          => .unknown

def AVal.add (v1 v2 : AVal) : AVal :=
  match v1, v2 with
  | .const a, .const b     => .const (a + b)
  | .plusIdx a, .const b   => .plusIdx (a + b)
  | .const a, .plusIdx b   => .plusIdx (a + b)
  | _, _                   => .unknown

def aValEqDec (limit : Nat) (v1 v2 : AVal) : Option Bool :=
  match v1, v2 with
  | .const a, .const b => some (a == b)
  | .plusIdx a, .const b =>
    if a.toNat + 4 * limit < 2 ^ 32 ∧ (b.toNat < a.toNat ∨ a.toNat + 4 * limit ≤ b.toNat)
    then some false else none
  | .const b, .plusIdx a =>
    if a.toNat + 4 * limit < 2 ^ 32 ∧ (b.toNat < a.toNat ∨ a.toNat + 4 * limit ≤ b.toNat)
    then some false else none
  | _, _ => none

private theorem aValEqDec_sound {limit j : Nat} (hj : j < limit) {v1 v2 : AVal} {b : Bool}
    (hDec : aValEqDec limit v1 v2 = some b) {x1 x2 : BitVec 32}
    (h1 : v1.eval j = some x1) (h2 : v2.eval j = some x2) :
    (x1 == x2) = b := by
  have hNe : ∀ (a c : BitVec 32),
      a.toNat + 4 * limit < 2 ^ 32 →
      (c.toNat < a.toNat ∨ a.toNat + 4 * limit ≤ c.toNat) →
      a + BitVec.ofNat 32 (4 * j) ≠ c := by
    intro a c hNW hOut hEq
    have hTo := congrArg BitVec.toNat hEq
    rw [bv32_add_ofNat_toNat (by omega)] at hTo
    omega
  cases v1 with
  | unknown => cases h1
  | romWord _ => unfold aValEqDec at hDec; cases v2 <;> cases hDec
  | const a =>
    cases v2 with
    | const c =>
      simp only [AVal.eval, Option.some.injEq] at h1 h2
      simp only [aValEqDec, Option.some.injEq] at hDec
      rw [← h1, ← h2, hDec]
    | plusIdx c =>
      simp only [AVal.eval, Option.some.injEq] at h1 h2
      unfold aValEqDec at hDec; dsimp only at hDec; split at hDec
      · rename_i hC; injection hDec with hb; subst hb; rw [← h1, ← h2]
        exact beq_false_of_ne (Ne.symm (hNe c a hC.1 hC.2))
      · cases hDec
    | unknown | romWord _ => unfold aValEqDec at hDec; cases hDec
  | plusIdx a =>
    cases v2 with
    | const c =>
      simp only [AVal.eval, Option.some.injEq] at h1 h2
      unfold aValEqDec at hDec; dsimp only at hDec; split at hDec
      · rename_i hC; injection hDec with hb; subst hb; rw [← h1, ← h2]
        exact beq_false_of_ne (hNe a c hC.1 hC.2)
      · cases hDec
    | unknown | plusIdx _ | romWord _ => unfold aValEqDec at hDec; cases hDec

/-- Functional register map for `AffineSym` (only runs ~50 steps/table, O(1) proofs!). -/
abbrev ARegs := Reg → AVal

def ARegs.empty : ARegs := fun _ => .unknown

def ARegs.get (ar : ARegs) (r : Reg) : AVal :=
  if r = .x0 then .const 0#32 else ar r

def ARegs.set (ar : ARegs) (r : Reg) (v : AVal) : ARegs :=
  if r = .x0 then ar else fun r' => if r' = r then v else ar r'

def ARegs.agrees (j : Nat) (ar : ARegs) (rf : RegFile 32) : Prop :=
  ∀ (r : Reg) (x : BitVec 32), (ar.get r).eval j = some x → rf.get r = x

private theorem ARegs.set_agrees {j : Nat} {ar : ARegs} {rf : RegFile 32}
    (hA : ar.agrees j rf) (r : Reg) (v : BitVec 32) (av : AVal)
    (hv : ∀ x, av.eval j = some x → x = v) :
    (ar.set r av).agrees j (rf.set r v) := by
  intro r' x hx
  by_cases h0 : r' = .x0
  · subst h0; unfold ARegs.get at hx
    simp only [↓reduceIte, AVal.eval, Option.some.injEq] at hx; subst hx
    by_cases hr : r = .x0
    · subst hr; rfl
    · rw [regFile_get_set_ne rf r .x0 hr]; rfl
  · by_cases he : r' = r
    · subst he; unfold ARegs.get ARegs.set at hx
      simp only [h0, ↓reduceIte] at hx
      rw [regFile_get_set_eq rf r' h0, ← hv x hx]
    · unfold ARegs.get ARegs.set at hx
      by_cases hr0 : r = .x0
      · simp only [h0, hr0, ↓reduceIte] at hx
        rw [regFile_get_set_ne rf r r' (Ne.symm he)]
        exact hA r' x (by unfold ARegs.get; simp [h0, hx])
      · simp only [h0, hr0, he, ↓reduceIte] at hx
        rw [regFile_get_set_ne rf r r' (Ne.symm he)]
        exact hA r' x (by unfold ARegs.get; simp [h0, hx])

structure AffineSymState where
  pc          : BitVec 32
  limit       : Nat
  regs        : ARegs
  slot20      : AVal
  slot24      : AVal
  emittedCopy : Option (Nat × Nat) := none

def AffineSymState.matches (sp : BitVec 32) (j : Nat) (sym : AffineSymState)
    (st : MmioState 32) : Prop :=
  st.mach.pc = pc64 sym.pc ∧
  st.mach.data.regs.get .sp = sp ∧
  sym.regs.agrees j st.mach.data.regs ∧
  (∀ v, sym.slot20.eval j = some v →
    ∃ raw : Int, Mem.loadInt st.mach.data.dmem (sp + 20#32) 4 = some raw ∧
      BitVec.ofInt 32 raw = v) ∧
  (∀ v, sym.slot24.eval j = some v →
    ∃ raw : Int, Mem.loadInt st.mach.data.dmem (sp + 24#32) 4 = some raw ∧
      BitVec.ofInt 32 raw = v)

private theorem hw_seg_lkey_m0 {addr : BitVec 32}
    (hLo : HW_SEG_LKEY_MEM.toNat ≤ addr.toNat)
    (hHi : addr.toNat < HW_SEG_LKEY_MEM.toNat + 0x2800) :
    boot0Aperture addr = .m0 := by
  have hBase : HW_SEG_LKEY_MEM.toNat = 0x4002_0000 := by decide
  have hHi4 : addr.extractLsb' 28 4 = 0x4#4 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat]
    change (addr.toNat >>> 28) % 16 = 4
    omega
  unfold boot0Aperture; rw [hHi4]; decide

/-- Single affine symbolic step covering all 8 opcodes of the `init_hash` 13-table copy loop. -/
def affineSymExecOp (sz : Nat) (op : Operation) (sym : AffineSymState) :
    Option AffineSymState :=
  let nextPc := sym.pc + BitVec.ofNat 32 sz
  let r := sym.regs
  match op with
  | .LUI rd (.int64 imm) =>
    if rd == .sp then none
    else some { sym with
      pc := nextPc, regs := r.set rd (.const ((imm.toBitVec.setWidth 32) <<< 12)) }
  | .ADDI rd rs1 (.int64 imm) =>
    if rd == .sp then none
    else some { sym with
      pc := nextPc, regs := r.set rd ((r.get rs1).addConst (imm.toBitVec.setWidth 32)) }
  | .ADD rd rs1 rs2 =>
    if rd == .sp then none
    else some { sym with pc := nextPc, regs := r.set rd ((r.get rs1).add (r.get rs2)) }
  | .JAL rd (.int64 imm) =>
    if rd == .sp then none
    else
      let dst := sym.pc + imm.toBitVec.setWidth 32
      if dst.toNat % 2 = 0 then
        some { sym with pc := dst, regs := r.set rd (.const nextPc) }
      else none
  | .BEQ r1 r2 (.int64 imm) =>
    match aValEqDec sym.limit (r.get r1) (r.get r2) with
    | some true =>
      let dst := sym.pc + imm.toBitVec.setWidth 32
      if dst.toNat % 2 = 0 then some { sym with pc := dst } else none
    | some false => some { sym with pc := nextPc }
    | none => none
  | .BNE r1 r2 (.int64 imm) =>
    match aValEqDec sym.limit (r.get r1) (r.get r2) with
    | some false =>
      let dst := sym.pc + imm.toBitVec.setWidth 32
      if dst.toNat % 2 = 0 then some { sym with pc := dst } else none
    | some true => some { sym with pc := nextPc }
    | none => none
  | .LW rd { base := breg, offset := .int64 imm } =>
    if rd == .sp then none
    else if breg == .sp && imm == (20 : Int64) then
      some { sym with pc := nextPc, regs := r.set rd sym.slot20 }
    else if breg == .sp && imm == (24 : Int64) then
      some { sym with pc := nextPc, regs := r.set rd sym.slot24 }
    else if imm == (0 : Int64) then
      match r.get breg with
      | .plusIdx a =>
        if a.toNat % 4 = 0 ∧ BOOT0_START.toNat ≤ a.toNat ∧
           a.toNat + 4 * sym.limit ≤ BOOT0_START.toNat + bao1xBoot0Size then
          some { sym with
            pc := nextPc, regs := r.set rd (.romWord (a.toNat - BOOT0_START.toNat)) }
        else none
      | _ => none
    else none
  | .SW rs2 { base := breg, offset := .int64 imm } =>
    if breg == .sp && imm == (24 : Int64) then
      some { sym with pc := nextPc, slot24 := r.get rs2 }
    else if breg == .sp && imm == (20 : Int64) then
      some { sym with pc := nextPc, slot20 := r.get rs2 }
    else if imm == (0 : Int64) then
      match r.get breg, r.get rs2 with
      | .plusIdx a, .romWord roOff =>
        if a.toNat % 4 = 0 ∧ HW_SEG_LKEY_MEM.toNat ≤ a.toNat ∧
           a.toNat + 4 * sym.limit ≤ HW_SEG_LKEY_MEM.toNat + 0x2800 then
          some { sym with
            pc := nextPc
            emittedCopy := some (a.toNat - HW_SEG_LKEY_MEM.toNat, roOff) }
        else none
      | _, _ => none
    else none
  | _ => none

def affineSymStep (sym : AffineSymState) : Option AffineSymState :=
  match boot0FetchDecode sym.pc with
  | none => none
  | some (sz, ⟨op⟩) => affineSymExecOp sz op sym

def affineSymSteps : Nat → AffineSymState → Option AffineSymState
  | 0, sym     => some sym
  | n + 1, sym =>
    match affineSymStep sym with
    | none      => none
    | some sym' => affineSymSteps n sym'

private theorem sp_ne_of_beq_false {r : Reg} (h : (r == .sp) = false) : r ≠ .sp := by
  cases r <;> first | exact absurd h (by decide) | decide

private theorem reg_eq_sp_of_beq_true {r : Reg} (h : (r == .sp) = true) : r = .sp := by
  cases r <;> first | exact absurd h (by decide) | decide

private theorem isAligned32_of_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned; simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat]
  change (a.toNat >>> 0) % 4 = 0
  simpa using h

theorem bv32_bne_true {a b : BitVec 32} (h : a ≠ b) : (a != b) = true := by
  unfold bne; rw [beq_false_of_ne h]; rfl

theorem bv32_bne_false (a : BitVec 32) : (a != a) = false := by
  unfold bne; rw [beq_self_eq_true]; rfl

theorem bv32_sub_ne_zero {a b : BitVec 32} (h : a ≠ b) : a - b ≠ 0#32 := by
  intro hs; apply h
  have := congrArg (· + b) hs
  simpa [BitVec.sub_add_cancel] using this

private theorem loadInt_storeInt_sp20_sp24 {dmem : Mem 32} {sp : BitVec 32}
    (hSpan : InSramSpan sp 32) (v : Int) :
    Mem.loadInt (Mem.storeInt dmem (sp + 24#32) 4 v) (sp + 20#32) 4 =
      Mem.loadInt dmem (sp + 20#32) 4 := by
  have hDisj : ∀ (i j : Nat), i < 4 → j < 4 →
      (sp + 20#32) + BitVec.ofNat 32 i ≠ (sp + 24#32) + BitVec.ofNat 32 j := by
    intro i j hi hj hEq
    have hTo := congrArg BitVec.toNat hEq
    have hTop := sram_top_lt_pow32
    have hS2 := hSpan.2
    have h20 : (sp + 20#32).toNat = sp.toNat + 20 := by
      change (sp + BitVec.ofNat 32 20).toNat = _; exact bv32_add_ofNat_toNat (by omega)
    have h24 : (sp + 24#32).toNat = sp.toNat + 24 := by
      change (sp + BitVec.ofNat 32 24).toNat = _; exact bv32_add_ofNat_toNat (by omega)
    have hL : ((sp + 20#32) + BitVec.ofNat 32 i).toNat = sp.toNat + 20 + i := by
      rw [bv32_add_ofNat_toNat (by omega), h20]
    have hR : ((sp + 24#32) + BitVec.ofNat 32 j).toNat = sp.toNat + 24 + j := by
      rw [bv32_add_ofNat_toNat (by omega), h24]
    rw [hL, hR] at hTo; omega
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_storeInt_def,
      LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]
  congr 1; congr 1
  apply List.map_congr_left
  intro i hi
  have hi4 : i < 4 := List.mem_range.mp hi
  have hlen : (Int.toBytes 4 v).length ≤ 2 ^ 32 := by rw [Int.toBytes_length]; decide
  exact storeBytes_get?_outside hlen (fun k hk => by
    rw [Int.toBytes_length] at hk; exact hDisj i k hi4 hk)

private theorem loadInt_storeInt_sp24_sp20 {dmem : Mem 32} {sp : BitVec 32}
    (hSpan : InSramSpan sp 32) (v : Int) :
    Mem.loadInt (Mem.storeInt dmem (sp + 20#32) 4 v) (sp + 24#32) 4 =
      Mem.loadInt dmem (sp + 24#32) 4 := by
  have hDisj : ∀ (i j : Nat), i < 4 → j < 4 →
      (sp + 24#32) + BitVec.ofNat 32 i ≠ (sp + 20#32) + BitVec.ofNat 32 j := by
    intro i j hi hj hEq
    have hTo := congrArg BitVec.toNat hEq
    have hTop := sram_top_lt_pow32
    have hS2 := hSpan.2
    have h20 : (sp + 20#32).toNat = sp.toNat + 20 := by
      change (sp + BitVec.ofNat 32 20).toNat = _; exact bv32_add_ofNat_toNat (by omega)
    have h24 : (sp + 24#32).toNat = sp.toNat + 24 := by
      change (sp + BitVec.ofNat 32 24).toNat = _; exact bv32_add_ofNat_toNat (by omega)
    have hL : ((sp + 24#32) + BitVec.ofNat 32 i).toNat = sp.toNat + 24 + i := by
      rw [bv32_add_ofNat_toNat (by omega), h24]
    have hR : ((sp + 20#32) + BitVec.ofNat 32 j).toNat = sp.toNat + 20 + j := by
      rw [bv32_add_ofNat_toNat (by omega), h20]
    rw [hL, hR] at hTo; omega
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_storeInt_def,
      LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]
  congr 1; congr 1
  apply List.map_congr_left
  intro i hi
  have hi4 : i < 4 := List.mem_range.mp hi
  have hlen : (Int.toBytes 4 v).length ≤ 2 ^ 32 := by rw [Int.toBytes_length]; decide
  exact storeBytes_get?_outside hlen (fun k hk => by
    rw [Int.toBytes_length] at hk; exact hDisj i k hi4 hk)

private theorem bv32_ofInt_ofBytes_toBytes (v : BitVec 32) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 v.toInt)) = v := by
  simpa using BitVec.ofInt_ofBytes_toBytes 32 4 rfl v

private theorem affineSymStep_sound_mem (env : MmioEnv 32) {sp : BitVec 32} {j : Nat}
    {sym sym' : AffineSymState} {st : MmioState 32} {sz : Nat} {op : Operation}
    (hj : j < sym.limit)
    (hSpAl : sp.toNat % 4 = 0)
    (hSpanSp : InSramSpan sp 32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hSram : SramMapped st.mach.data.dmem)
    (hMatch : sym.matches sp j st)
    (hEm : ∀ d ro, sym.emittedCopy = some (d, ro) →
      HasMmioEvent st.mmioLog
        (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (d + 4 * j))
                (boot0U32At (ro + 4 * j)) 32))
    (hd : boot0FetchDecode sym.pc = some (sz, ⟨op⟩))
    (hMemOp : match op with | .LW _ _ | .SW _ _ => True | _ => False)
    (hStep : affineSymExecOp sz op sym = some sym') :
    sym'.limit = sym.limit ∧
    ∃ st', Boot0Step env st st' ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      SramMapped st'.mach.data.dmem ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      sym'.matches sp j st' ∧
      MmioLogExtends st.mmioLog st'.mmioLog ∧
      (∀ d ro, sym'.emittedCopy = some (d, ro) →
        HasMmioEvent st'.mmioLog
          (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (d + 4 * j))
                  (boot0U32At (ro + 4 * j)) 32)) := by
  unfold affineSymExecOp at hStep
  cases op with
  | LW rd src =>
    rcases src with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hsp : (rd == .sp)
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hStep
        split at hStep
        · -- `LW rd, 20(sp)`
          rename_i h20; injection hStep with hEq; subst hEq
          have hbSp : breg = .sp := reg_eq_sp_of_beq_true (Bool.and_eq_true_iff.mp h20).1
          have hi20 : imm = (20 : Int64) := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h20).2
          subst hbSp; subst hi20
          have hSpan20 : InSramSpan (sp + 20#32) 4 := by
            have hTop := sram_top_lt_pow32; have h1 := hSpanSp.1; have h2 := hSpanSp.2
            have hA : (sp + 20#32).toNat = sp.toNat + 20 := by
              change (sp + BitVec.ofNat 32 20).toNat = _; exact bv32_add_ofNat_toNat (by omega)
            exact ⟨by omega, by omega⟩
          have hAl20 : isAligned .W32 (sp + 20#32) = true := by
            have hTop := sram_top_lt_pow32; have h2 := hSpanSp.2
            have hA : (sp + 20#32).toNat = sp.toNat + 20 := by
              change (sp + BitVec.ofNat 32 20).toNat = _; exact bv32_add_ofNat_toNat (by omega)
            exact isAligned32_of_mod4 (by omega)
          obtain ⟨raw, hRaw⟩ := sram_loadInt_isSome hSram hSpan20
          have hAddr20 : st.mach.data.regs.get .sp + (20 : Int64).toBitVec.setWidth 32 =
              sp + 20#32 := by rw [hMatch.2.1]; rfl
          obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
            boot0Step_mem_lw_ex (env := env) hMatch.1 hd hAddr20 hAl20 hRaw
          refine ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
            by rw [hC']; exact IrqCsrsEq.refl _,
            ⟨hPc', ?_, ?_, hD'.symm ▸ hMatch.2.2.2.1, hD'.symm ▸ hMatch.2.2.2.2⟩,
            by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩
          · rw [hR', regFile_get_set_ne _ rd .sp (sp_ne_of_beq_false hsp), hMatch.2.1]
          · rw [hR']
            refine ARegs.set_agrees hMatch.2.2.1 rd _ _ (fun x hx => ?_)
            obtain ⟨raw', hRaw', hEqX⟩ := hMatch.2.2.2.1 x hx
            rw [hRaw] at hRaw'; injection hRaw' with hrr; rw [← hEqX, hrr]
        · split at hStep
          · -- `LW rd, 24(sp)`
            rename_i h24; injection hStep with hEq; subst hEq
            have hbSp : breg = .sp := reg_eq_sp_of_beq_true (Bool.and_eq_true_iff.mp h24).1
            have hi24 : imm = (24 : Int64) := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h24).2
            subst hbSp; subst hi24
            have hSpan24 : InSramSpan (sp + 24#32) 4 := by
              have hTop := sram_top_lt_pow32; have h1 := hSpanSp.1; have h2 := hSpanSp.2
              have hA : (sp + 24#32).toNat = sp.toNat + 24 := by
                change (sp + BitVec.ofNat 32 24).toNat = _; exact bv32_add_ofNat_toNat (by omega)
              exact ⟨by omega, by omega⟩
            have hAl24 : isAligned .W32 (sp + 24#32) = true := by
              have hTop := sram_top_lt_pow32; have h2 := hSpanSp.2
              have hA : (sp + 24#32).toNat = sp.toNat + 24 := by
                change (sp + BitVec.ofNat 32 24).toNat = _; exact bv32_add_ofNat_toNat (by omega)
              exact isAligned32_of_mod4 (by omega)
            obtain ⟨raw, hRaw⟩ := sram_loadInt_isSome hSram hSpan24
            have hAddr24 : st.mach.data.regs.get .sp + (24 : Int64).toBitVec.setWidth 32 =
                sp + 24#32 := by rw [hMatch.2.1]; rfl
            obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
              boot0Step_mem_lw_ex (env := env) hMatch.1 hd hAddr24 hAl24 hRaw
            refine ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
              by rw [hC']; exact IrqCsrsEq.refl _,
              ⟨hPc', ?_, ?_, hD'.symm ▸ hMatch.2.2.2.1, hD'.symm ▸ hMatch.2.2.2.2⟩,
              by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩
            · rw [hR', regFile_get_set_ne _ rd .sp (sp_ne_of_beq_false hsp), hMatch.2.1]
            · rw [hR']
              refine ARegs.set_agrees hMatch.2.2.1 rd _ _ (fun x hx => ?_)
              obtain ⟨raw', hRaw', hEqX⟩ := hMatch.2.2.2.2 x hx
              rw [hRaw] at hRaw'; injection hRaw' with hrr; rw [← hEqX, hrr]
          · split at hStep
            · -- ROM `LW rd, 0(breg)`
              rename_i hi0
              have hImm0 : imm = (0 : Int64) := beq_iff_eq.mp hi0
              subst hImm0
              cases hB : sym.regs.get breg with
              | plusIdx a =>
                rw [hB] at hStep; dsimp only at hStep; split at hStep
                · rename_i hRom; injection hStep with hEq; subst hEq
                  let addr := a + BitVec.ofNat 32 (4 * j)
                  have hBase := hMatch.2.2.1 breg addr (by rw [hB]; rfl)
                  have hNW : a.toNat + 4 * j < 2 ^ 32 := by
                    have : BOOT0_START.toNat + bao1xBoot0Size < 2 ^ 32 := by decide
                    omega
                  have hAddrTo : addr.toNat = a.toNat + 4 * j := bv32_add_ofNat_toNat hNW
                  have hAl : isAligned .W32 addr = true := isAligned32_of_mod4 (by omega)
                  have hOffEq : addr.toNat - BOOT0_START.toNat =
                      (a.toNat - BOOT0_START.toNat) + 4 * j := by omega
                  have hAddrEval : st.mach.data.regs.get breg + (0 : Int64).toBitVec.setWidth 32 =
                      addr := by rw [hBase]; exact BitVec.add_zero addr
                  obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
                    boot0Step_rom_lw_ex (env := env) hLayout hMatch.1 hd hAddrEval hAl
                      (by omega) (by omega)
                  refine ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                    by rw [hC']; exact IrqCsrsEq.refl _,
                    ⟨hPc', ?_, ?_, hD'.symm ▸ hMatch.2.2.2.1, hD'.symm ▸ hMatch.2.2.2.2⟩,
                    by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩
                  · rw [hR', regFile_get_set_ne _ rd .sp (sp_ne_of_beq_false hsp), hMatch.2.1]
                  · rw [hR']
                    exact ARegs.set_agrees hMatch.2.2.1 rd _ _ (fun x hx => by
                      simp only [AVal.eval, Option.some.injEq] at hx
                      rw [← hx, hOffEq])
                · cases hStep
              | unknown | const _ | romWord _ => rw [hB] at hStep; cases hStep
            · cases hStep
      · simp only [hsp, ↓reduceIte] at hStep; cases hStep
    | _ => cases hStep
  | SW rs2 dst =>
    rcases dst with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hStep
      split at hStep
      · -- `SW rs2, 24(sp)`
        rename_i h24; injection hStep with hEq; subst hEq
        have hbSp : breg = .sp := reg_eq_sp_of_beq_true (Bool.and_eq_true_iff.mp h24).1
        have hi24 : imm = (24 : Int64) := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h24).2
        subst hbSp; subst hi24
        have hSpan24 : InSramSpan (sp + 24#32) 4 := by
          have hTop := sram_top_lt_pow32; have h1 := hSpanSp.1; have h2 := hSpanSp.2
          have hA : (sp + 24#32).toNat = sp.toNat + 24 := by
            change (sp + BitVec.ofNat 32 24).toNat = _; exact bv32_add_ofNat_toNat (by omega)
          exact ⟨by omega, by omega⟩
        have hAl24 : isAligned .W32 (sp + 24#32) = true := by
          have hTop := sram_top_lt_pow32; have h2 := hSpanSp.2
          have hA : (sp + 24#32).toNat = sp.toNat + 24 := by
            change (sp + BitVec.ofNat 32 24).toNat = _; exact bv32_add_ofNat_toNat (by omega)
          exact isAligned32_of_mod4 (by omega)
        have hAddr24 : st.mach.data.regs.get .sp + (24 : Int64).toBitVec.setWidth 32 =
            sp + 24#32 := by rw [hMatch.2.1]; rfl
        obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
          boot0Step_sram_sw_ex (env := env) hSram hMatch.1 hd hAddr24 rfl hAl24 hSpan24
        refine ⟨rfl, st', hS,
          hD'.symm ▸ sram_storeInt_preserves_layout hLayout hSpan24 _,
          hD'.symm ▸ sram_storeInt_preserves_sramMapped hSram _ 4 (by decide) _,
          by rw [hC']; exact IrqCsrsEq.refl _,
          ⟨hPc', by rw [hR']; exact hMatch.2.1, by rw [hR']; exact hMatch.2.2.1, ?_, ?_⟩,
          by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩
        · intro v hv
          rw [hD', loadInt_storeInt_sp20_sp24 hSpanSp]
          exact hMatch.2.2.2.1 v hv
        · intro v hv
          have hVal := hMatch.2.2.1 rs2 v hv
          refine ⟨Int.ofBytes (Int.toBytes 4 (st.mach.data.regs.get rs2).toInt), ?_, ?_⟩
          · rw [hD']
            exact mem_loadInt_storeInt_self (n := 4) (by decide) _
          · rw [bv32_ofInt_ofBytes_toBytes, hVal]
      · split at hStep
        · -- `SW rs2, 20(sp)`
          rename_i h20; injection hStep with hEq; subst hEq
          have hbSp : breg = .sp := reg_eq_sp_of_beq_true (Bool.and_eq_true_iff.mp h20).1
          have hi20 : imm = (20 : Int64) := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h20).2
          subst hbSp; subst hi20
          have hSpan20 : InSramSpan (sp + 20#32) 4 := by
            have hTop := sram_top_lt_pow32; have h1 := hSpanSp.1; have h2 := hSpanSp.2
            have hA : (sp + 20#32).toNat = sp.toNat + 20 := by
              change (sp + BitVec.ofNat 32 20).toNat = _; exact bv32_add_ofNat_toNat (by omega)
            exact ⟨by omega, by omega⟩
          have hAl20 : isAligned .W32 (sp + 20#32) = true := by
            have hTop := sram_top_lt_pow32; have h2 := hSpanSp.2
            have hA : (sp + 20#32).toNat = sp.toNat + 20 := by
              change (sp + BitVec.ofNat 32 20).toNat = _; exact bv32_add_ofNat_toNat (by omega)
            exact isAligned32_of_mod4 (by omega)
          have hAddr20 : st.mach.data.regs.get .sp + (20 : Int64).toBitVec.setWidth 32 =
              sp + 20#32 := by rw [hMatch.2.1]; rfl
          obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
            boot0Step_sram_sw_ex (env := env) hSram hMatch.1 hd hAddr20 rfl hAl20 hSpan20
          refine ⟨rfl, st', hS,
            hD'.symm ▸ sram_storeInt_preserves_layout hLayout hSpan20 _,
            hD'.symm ▸ sram_storeInt_preserves_sramMapped hSram _ 4 (by decide) _,
            by rw [hC']; exact IrqCsrsEq.refl _,
            ⟨hPc', by rw [hR']; exact hMatch.2.1, by rw [hR']; exact hMatch.2.2.1, ?_, ?_⟩,
            by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩
          · intro v hv
            have hVal := hMatch.2.2.1 rs2 v hv
            refine ⟨Int.ofBytes (Int.toBytes 4 (st.mach.data.regs.get rs2).toInt), ?_, ?_⟩
            · rw [hD']; exact mem_loadInt_storeInt_self (n := 4) (by decide) _
            · rw [bv32_ofInt_ofBytes_toBytes, hVal]
          · intro v hv
            rw [hD', loadInt_storeInt_sp24_sp20 hSpanSp]
            exact hMatch.2.2.2.2 v hv
        · split at hStep
          · -- M0 `SW rs2, 0(breg)` into `HW_SEG_LKEY_MEM`
            rename_i hi0
            have hImm0 : imm = (0 : Int64) := beq_iff_eq.mp hi0
            subst hImm0
            cases hB : sym.regs.get breg with
            | plusIdx a =>
              cases hV : sym.regs.get rs2 with
              | romWord roOff =>
                rw [hB, hV] at hStep; dsimp only at hStep; split at hStep
                · rename_i hDst; injection hStep with hEq; subst hEq
                  let addr := a + BitVec.ofNat 32 (4 * j)
                  have hBase := hMatch.2.2.1 breg addr (by rw [hB]; rfl)
                  have hVal := hMatch.2.2.1 rs2 (boot0U32At (roOff + 4 * j)) (by rw [hV]; rfl)
                  have hNW : a.toNat + 4 * j < 2 ^ 32 := by
                    have : HW_SEG_LKEY_MEM.toNat + 0x2800 < 2 ^ 32 := by decide
                    omega
                  have hAddrTo : addr.toNat = a.toNat + 4 * j := bv32_add_ofNat_toNat hNW
                  have hAl : isAligned .W32 addr = true := isAligned32_of_mod4 (by omega)
                  have hAp : boot0Aperture addr = .m0 :=
                    hw_seg_lkey_m0 (by omega) (by omega)
                  have hAddrEval : st.mach.data.regs.get breg + (0 : Int64).toBitVec.setWidth 32 =
                      addr := by rw [hBase]; exact BitVec.add_zero addr
                  obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
                    boot0Step_mmio_sw_ex (env := env) hLayout hMatch.1 hd hAddrEval hVal hAl
                      (Or.inl hAp)
                  have hAddrKey : HW_SEG_LKEY_MEM +
                      BitVec.ofNat 32 ((a.toNat - HW_SEG_LKEY_MEM.toNat) + 4 * j) = addr := by
                    apply BitVec.eq_of_toNat_eq
                    have hNW2 : HW_SEG_LKEY_MEM.toNat +
                        ((a.toNat - HW_SEG_LKEY_MEM.toNat) + 4 * j) < 2 ^ 32 := by omega
                    rw [bv32_add_ofNat_toNat hNW2, hAddrTo]; omega
                  refine ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                    by rw [hC']; exact IrqCsrsEq.refl _,
                    ⟨hPc', by rw [hR']; exact hMatch.2.1, by rw [hR']; exact hMatch.2.2.1,
                     hD'.symm ▸ hMatch.2.2.2.1, hD'.symm ▸ hMatch.2.2.2.2⟩,
                    ⟨[_], hL'⟩, ?_⟩
                  intro d ro hOpt
                  injection hOpt with hPair
                  have hdEq : d = a.toNat - HW_SEG_LKEY_MEM.toNat :=
                    (congrArg Prod.fst hPair).symm
                  have hroEq : ro = roOff := (congrArg Prod.snd hPair).symm
                  rw [hdEq, hroEq, hL', hAddrKey]; exact .head _
                · cases hStep
              | unknown | const _ | plusIdx _ => rw [hB, hV] at hStep; cases hStep
            | unknown | const _ | romWord _ => rw [hB] at hStep; cases hStep
          · cases hStep
    | _ => cases hStep
  | _ => exact False.elim hMemOp

private theorem affineSymStep_sound (env : MmioEnv 32) {sp : BitVec 32} {j : Nat}
    {sym sym' : AffineSymState} {st : MmioState 32}
    (hj : j < sym.limit)
    (hSpAl : sp.toNat % 4 = 0)
    (hSpanSp : InSramSpan sp 32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hSram : SramMapped st.mach.data.dmem)
    (hMatch : sym.matches sp j st)
    (hEm : ∀ d ro, sym.emittedCopy = some (d, ro) →
      HasMmioEvent st.mmioLog
        (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (d + 4 * j))
                (boot0U32At (ro + 4 * j)) 32))
    (hStep : affineSymStep sym = some sym') :
    sym'.limit = sym.limit ∧
    ∃ st', Boot0Step env st st' ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      SramMapped st'.mach.data.dmem ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      sym'.matches sp j st' ∧
      MmioLogExtends st.mmioLog st'.mmioLog ∧
      (∀ d ro, sym'.emittedCopy = some (d, ro) →
        HasMmioEvent st'.mmioLog
          (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (d + 4 * j))
                  (boot0U32At (ro + 4 * j)) 32)) := by
  unfold affineSymStep at hStep
  cases hd : boot0FetchDecode sym.pc with
  | none => rw [hd] at hStep; cases hStep
  | some pair =>
    rcases pair with ⟨sz, ⟨op⟩⟩
    rw [hd] at hStep; unfold affineSymExecOp at hStep
    cases op with
    | LUI rd imm =>
      cases imm with
      | int64 i =>
        dsimp only at hStep
        cases hsp : (rd == .sp)
        · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
          subst hStep
          obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
            boot0Step_lui_ex (env := env) hMatch.1 hd
          refine ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
            by rw [hC']; exact IrqCsrsEq.refl _,
            ⟨hPc', ?_, ?_, hD'.symm ▸ hMatch.2.2.2.1, hD'.symm ▸ hMatch.2.2.2.2⟩,
            by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩
          · rw [hR', regFile_get_set_ne _ rd .sp (sp_ne_of_beq_false hsp), hMatch.2.1]
          · rw [hR']
            exact ARegs.set_agrees hMatch.2.2.1 rd _ _ (fun x hx => by
              simp only [AVal.eval, Option.some.injEq] at hx; exact hx.symm)
        · simp only [hsp, ↓reduceIte] at hStep; cases hStep
      | _ => cases hStep
    | ADDI rd rs1 imm =>
      cases imm with
      | int64 i =>
        dsimp only at hStep
        cases hsp : (rd == .sp)
        · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
          subst hStep
          obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
            boot0Step_addi_ex (env := env) hMatch.1 hd
          refine ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
            by rw [hC']; exact IrqCsrsEq.refl _,
            ⟨hPc', ?_, ?_, hD'.symm ▸ hMatch.2.2.2.1, hD'.symm ▸ hMatch.2.2.2.2⟩,
            by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩
          · rw [hR', regFile_get_set_ne _ rd .sp (sp_ne_of_beq_false hsp), hMatch.2.1]
          · rw [hR']
            refine ARegs.set_agrees hMatch.2.2.1 rd _ _ (fun x hx => ?_)
            cases h1 : sym.regs.get rs1 with
            | unknown | romWord _ => simp [AVal.addConst, h1, AVal.eval] at hx
            | const a =>
              have hr := hMatch.2.2.1 rs1 a (by rw [h1]; rfl)
              simp only [AVal.addConst, h1, AVal.eval, Option.some.injEq] at hx
              rw [← hx, hr]
            | plusIdx a =>
              have hr := hMatch.2.2.1 rs1 (a + BitVec.ofNat 32 (4 * j)) (by rw [h1]; rfl)
              simp only [AVal.addConst, h1, AVal.eval, Option.some.injEq] at hx
              rw [← hx, hr, BitVec.add_assoc, BitVec.add_comm (i.toBitVec.setWidth 32),
                  ← BitVec.add_assoc]
        · simp only [hsp, ↓reduceIte] at hStep; cases hStep
      | _ => cases hStep
    | ADD rd rs1 rs2 =>
      dsimp only at hStep
      cases hsp : (rd == .sp)
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
        subst hStep
        obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
          boot0Step_add_ex (env := env) hMatch.1 hd
        refine ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
          by rw [hC']; exact IrqCsrsEq.refl _,
          ⟨hPc', ?_, ?_, hD'.symm ▸ hMatch.2.2.2.1, hD'.symm ▸ hMatch.2.2.2.2⟩,
          by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩
        · rw [hR', regFile_get_set_ne _ rd .sp (sp_ne_of_beq_false hsp), hMatch.2.1]
        · rw [hR']
          refine ARegs.set_agrees hMatch.2.2.1 rd _ _ (fun x hx => ?_)
          cases h1 : sym.regs.get rs1 with
          | unknown | romWord _ => simp [AVal.add, h1, AVal.eval] at hx
          | const a =>
            cases h2 : sym.regs.get rs2 with
            | unknown | romWord _ => simp [AVal.add, h1, h2, AVal.eval] at hx
            | const b =>
              have hr1 := hMatch.2.2.1 rs1 a (by rw [h1]; rfl)
              have hr2 := hMatch.2.2.1 rs2 b (by rw [h2]; rfl)
              simp only [AVal.add, h1, h2, AVal.eval, Option.some.injEq] at hx
              rw [← hx, hr1, hr2]
            | plusIdx b =>
              have hr1 := hMatch.2.2.1 rs1 a (by rw [h1]; rfl)
              have hr2 := hMatch.2.2.1 rs2 (b + BitVec.ofNat 32 (4 * j)) (by rw [h2]; rfl)
              simp only [AVal.add, h1, h2, AVal.eval, Option.some.injEq] at hx
              rw [← hx, hr1, hr2, BitVec.add_assoc]
          | plusIdx a =>
            cases h2 : sym.regs.get rs2 with
            | unknown | romWord _ | plusIdx _ => simp [AVal.add, h1, h2, AVal.eval] at hx
            | const b =>
              have hr1 := hMatch.2.2.1 rs1 (a + BitVec.ofNat 32 (4 * j)) (by rw [h1]; rfl)
              have hr2 := hMatch.2.2.1 rs2 b (by rw [h2]; rfl)
              simp only [AVal.add, h1, h2, AVal.eval, Option.some.injEq] at hx
              rw [← hx, hr1, hr2, BitVec.add_assoc, BitVec.add_comm _ (BitVec.ofNat 32 (4 * j)),
                  ← BitVec.add_assoc]
      · simp only [hsp, ↓reduceIte] at hStep; cases hStep
    | JAL rd target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep
        cases hsp : (rd == .sp)
        · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hStep
          split at hStep
          · rename_i hAl; injection hStep with hEq; subst hEq
            obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
              boot0Step_jal_ex (env := env) hMatch.1 hd
                (tgt := sym.pc + imm.toBitVec.setWidth 32) rfl hAl
            refine ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
              by rw [hC']; exact IrqCsrsEq.refl _,
              ⟨hPc', ?_, ?_, hD'.symm ▸ hMatch.2.2.2.1, hD'.symm ▸ hMatch.2.2.2.2⟩,
              by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩
            · rw [hR', regFile_get_set_ne _ rd .sp (sp_ne_of_beq_false hsp), hMatch.2.1]
            · rw [hR']
              exact ARegs.set_agrees hMatch.2.2.1 rd _ _ (fun x hx => by
                simp only [AVal.eval, Option.some.injEq] at hx; exact hx.symm)
          · cases hStep
        · simp only [hsp, ↓reduceIte] at hStep; cases hStep
      | _ => cases hStep
    | BEQ r1 r2 target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep
        cases hCmp : aValEqDec sym.limit (sym.regs.get r1) (sym.regs.get r2) with
        | none => rw [hCmp] at hStep; cases hStep
        | some b =>
          rw [hCmp] at hStep
          have hEv12 : ∃ x1 x2, (sym.regs.get r1).eval j = some x1 ∧
              (sym.regs.get r2).eval j = some x2 := by
            cases h1 : sym.regs.get r1 <;> cases h2 : sym.regs.get r2 <;>
              simp [aValEqDec, h1, h2] at hCmp <;> exact ⟨_, _, rfl, rfl⟩
          obtain ⟨x1, x2, hx1, hx2⟩ := hEv12
          have hC := aValEqDec_sound hj hCmp hx1 hx2
          have hr1 := hMatch.2.2.1 r1 x1 hx1; have hr2 := hMatch.2.2.1 r2 x2 hx2
          cases b with
          | true =>
            dsimp only at hStep; split at hStep
            · rename_i hAl; injection hStep with hEq; subst hEq
              obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
                boot0Step_branch_ex (env := env) hMatch.1 hd (cond := true)
                  (tgt := sym.pc + imm.toBitVec.setWidth 32)
                  ⟨by rw [hr1, hr2, hC], rfl⟩ (fun _ => hAl)
              exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                by rw [hC']; exact IrqCsrsEq.refl _,
                ⟨hPc', by rw [hR']; exact hMatch.2.1, by rw [hR']; exact hMatch.2.2.1,
                 hD'.symm ▸ hMatch.2.2.2.1, hD'.symm ▸ hMatch.2.2.2.2⟩,
                by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩
            · cases hStep
          | false =>
            injection hStep with hEq; subst hEq
            obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
              boot0Step_branch_ex (env := env) hMatch.1 hd (cond := false)
                (tgt := sym.pc + imm.toBitVec.setWidth 32)
                ⟨by rw [hr1, hr2, hC], rfl⟩ (fun h => by cases h)
            exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
              by rw [hC']; exact IrqCsrsEq.refl _,
              ⟨hPc', by rw [hR']; exact hMatch.2.1, by rw [hR']; exact hMatch.2.2.1,
               hD'.symm ▸ hMatch.2.2.2.1, hD'.symm ▸ hMatch.2.2.2.2⟩,
              by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩
      | _ => cases hStep
    | BNE r1 r2 target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep
        cases hCmp : aValEqDec sym.limit (sym.regs.get r1) (sym.regs.get r2) with
        | none => rw [hCmp] at hStep; cases hStep
        | some b =>
          rw [hCmp] at hStep
          have hEv12 : ∃ x1 x2, (sym.regs.get r1).eval j = some x1 ∧
              (sym.regs.get r2).eval j = some x2 := by
            cases h1 : sym.regs.get r1 <;> cases h2 : sym.regs.get r2 <;>
              simp [aValEqDec, h1, h2] at hCmp <;> exact ⟨_, _, rfl, rfl⟩
          obtain ⟨x1, x2, hx1, hx2⟩ := hEv12
          have hC := aValEqDec_sound hj hCmp hx1 hx2
          have hr1 := hMatch.2.2.1 r1 x1 hx1; have hr2 := hMatch.2.2.1 r2 x2 hx2
          cases b with
          | false =>
            dsimp only at hStep; split at hStep
            · rename_i hAl; injection hStep with hEq; subst hEq
              have hNeq : true = (st.mach.data.regs.get r1 != st.mach.data.regs.get r2) := by
                rw [hr1, hr2,
                  bv32_bne_true (fun hEq => by rw [hEq, beq_self_eq_true] at hC; cases hC)]
              obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
                boot0Step_branch_ex (env := env) hMatch.1 hd (cond := true)
                  (tgt := sym.pc + imm.toBitVec.setWidth 32)
                  ⟨hNeq, rfl⟩ (fun _ => hAl)
              exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                by rw [hC']; exact IrqCsrsEq.refl _,
                ⟨hPc', by rw [hR']; exact hMatch.2.1, by rw [hR']; exact hMatch.2.2.1,
                 hD'.symm ▸ hMatch.2.2.2.1, hD'.symm ▸ hMatch.2.2.2.2⟩,
                by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩
            · cases hStep
          | true =>
            injection hStep with hEq; subst hEq
            have hEqb : false = (st.mach.data.regs.get r1 != st.mach.data.regs.get r2) := by
              rw [hr1, hr2, beq_iff_eq.mp hC, bv32_bne_false]
            obtain ⟨st', hS, hPc', hD', hR', hC', hL', _⟩ :=
              boot0Step_branch_ex (env := env) hMatch.1 hd (cond := false)
                (tgt := sym.pc + imm.toBitVec.setWidth 32)
                ⟨hEqb, rfl⟩ (fun h => by cases h)
            exact ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
              by rw [hC']; exact IrqCsrsEq.refl _,
              ⟨hPc', by rw [hR']; exact hMatch.2.1, by rw [hR']; exact hMatch.2.2.1,
               hD'.symm ▸ hMatch.2.2.2.1, hD'.symm ▸ hMatch.2.2.2.2⟩,
              by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩
      | _ => cases hStep
    | LW _ _ | SW _ _ =>
      exact affineSymStep_sound_mem env hj hSpAl hSpanSp hLayout hSram hMatch hEm hd trivial hStep
    | _ => cases hStep

private theorem affineSymSteps_sound (env : MmioEnv 32) {sp : BitVec 32} {j : Nat} :
    ∀ (n : Nat) {sym sym' : AffineSymState} {st : MmioState 32},
      j < sym.limit →
      sp.toNat % 4 = 0 →
      InSramSpan sp 32 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      SramMapped st.mach.data.dmem →
      sym.matches sp j st →
      (∀ d ro, sym.emittedCopy = some (d, ro) →
        HasMmioEvent st.mmioLog
          (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (d + 4 * j))
                  (boot0U32At (ro + 4 * j)) 32)) →
      affineSymSteps n sym = some sym' →
      sym'.limit = sym.limit ∧
      ∃ st', Boot0Steps env n st st' ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        sym'.matches sp j st' ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        (∀ d ro, sym'.emittedCopy = some (d, ro) →
          HasMmioEvent st'.mmioLog
            (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (d + 4 * j))
                    (boot0U32At (ro + 4 * j)) 32))
  | 0, _, _, st, _, _, _, hLayout, hSram, hMatch, hEm, hSteps => by
    injection hSteps with hEq; subst hEq
    exact ⟨rfl, st, .refl (cfg := bao1xCfg) st, hLayout, hSram, IrqCsrsEq.refl _, hMatch,
      MmioLogExtends.refl _, hEm⟩
  | n + 1, sym, sym', st, hj, hSpAl, hSpanSp, hLayout, hSram, hMatch, hEm, hSteps => by
    unfold affineSymSteps at hSteps
    cases h1 : affineSymStep sym with
    | none => rw [h1] at hSteps; cases hSteps
    | some sym1 =>
      rw [h1] at hSteps
      obtain ⟨hLim1, st1, hS1, hL1, hSr1, hIrq1, hM1, hExt1, hEm1⟩ :=
        affineSymStep_sound env hj hSpAl hSpanSp hLayout hSram hMatch hEm h1
      obtain ⟨hLim2, st2, hS2, hL2, hSr2, hIrq2, hM2, hExt2, hEm2⟩ :=
        affineSymSteps_sound env n (hLim1.symm ▸ hj) hSpAl hSpanSp hL1 hSr1 hM1 hEm1 hSteps
      exact ⟨hLim2.trans hLim1, st2, .step hS1 hS2, hL2, hSr2, hIrq1.trans hIrq2, hM2,
        hExt1.trans hExt2, hEm2⟩

/-! ## 2. Theorem 8: `init_hash` (`HashEngineInit`) & SHA-512 KAT Gate (`0x6000_415e`) -/

/-- Exact snapshot of all 14 live pointer registers + `*(sp+24)` at `0x6000_3bc2`. -/
structure HashLoopSnap where
  v_s11 : AVal
  v_ra  : AVal
  v_a1  : AVal
  v_a2  : AVal
  v_a3  : AVal
  v_a0  : AVal
  v_a5  : AVal
  v_s0  : AVal
  v_s2  : AVal
  v_t1  : AVal
  v_a6  : AVal
  v_s6  : AVal
  v_s10 : AVal
  v_s8  : AVal
  v_s24 : AVal
  deriving DecidableEq, Repr

def HashLoopSnap.toARegs (s : HashLoopSnap) : ARegs :=
  (((((((((((((ARegs.empty.set .s11 s.v_s11).set .ra s.v_ra).set .a1 s.v_a1).set .a2 s.v_a2).set
    .a3 s.v_a3).set .a0 s.v_a0).set .a5 s.v_a5).set .s0 s.v_s0).set .s2 s.v_s2).set
    .t1 s.v_t1).set .a6 s.v_a6).set .s6 s.v_s6).set .s10 s.v_s10).set .s8 s.v_s8

def HashLoopSnap.toSym (limit : Nat) (s : HashLoopSnap) : AffineSymState :=
  { pc := 0x6000_3bc2#32
  , limit := limit
  , regs := s.toARegs
  , slot20 := .const 0x4002_2800#32
  , slot24 := s.v_s24 }

def HashLoopSnap.ofSym (sym : AffineSymState) : HashLoopSnap :=
  { v_s11 := sym.regs.get .s11, v_ra  := sym.regs.get .ra
  , v_a1  := sym.regs.get .a1,  v_a2  := sym.regs.get .a2
  , v_a3  := sym.regs.get .a3,  v_a0  := sym.regs.get .a0
  , v_a5  := sym.regs.get .a5,  v_s0  := sym.regs.get .s0
  , v_s2  := sym.regs.get .s2,  v_t1  := sym.regs.get .t1
  , v_a6  := sym.regs.get .a6,  v_s6  := sym.regs.get .s6
  , v_s10 := sym.regs.get .s10, v_s8  := sym.regs.get .s8
  , v_s24 := sym.slot24 }

def HashLoopSnap.shift4 (s : HashLoopSnap) : HashLoopSnap :=
  { v_s11 := s.v_s11.shift4, v_ra  := s.v_ra.shift4
  , v_a1  := s.v_a1.shift4,  v_a2  := s.v_a2.shift4
  , v_a3  := s.v_a3.shift4,  v_a0  := s.v_a0.shift4
  , v_a5  := s.v_a5.shift4,  v_s0  := s.v_s0.shift4
  , v_s2  := s.v_s2.shift4,  v_t1  := s.v_t1.shift4
  , v_a6  := s.v_a6.shift4,  v_s6  := s.v_s6.shift4
  , v_s10 := s.v_s10.shift4, v_s8  := s.v_s8.shift4
  , v_s24 := s.v_s24.shift4 }

def HashLoopSnap.noRom (s : HashLoopSnap) : Bool :=
  let ok : AVal → Bool | .romWord _ => false | _ => true
  ok s.v_s11 && ok s.v_ra && ok s.v_a1 && ok s.v_a2 && ok s.v_a3 && ok s.v_a0 && ok s.v_a5 &&
  ok s.v_s0 && ok s.v_s2 && ok s.v_t1 && ok s.v_a6 && ok s.v_s6 && ok s.v_s10 && ok s.v_s8 &&
  ok s.v_s24

def AVal.evalAt (j : Nat) : AVal → AVal
  | .plusIdx b => .const (b + BitVec.ofNat 32 (4 * j))
  | v          => v

def HashLoopSnap.evalAt (j : Nat) (s : HashLoopSnap) : HashLoopSnap :=
  { v_s11 := s.v_s11.evalAt j, v_ra  := s.v_ra.evalAt j
  , v_a1  := s.v_a1.evalAt j,  v_a2  := s.v_a2.evalAt j
  , v_a3  := s.v_a3.evalAt j,  v_a0  := s.v_a0.evalAt j
  , v_a5  := s.v_a5.evalAt j,  v_s0  := s.v_s0.evalAt j
  , v_s2  := s.v_s2.evalAt j,  v_t1  := s.v_t1.evalAt j
  , v_a6  := s.v_a6.evalAt j,  v_s6  := s.v_s6.evalAt j
  , v_s10 := s.v_s10.evalAt j, v_s8  := s.v_s8.evalAt j
  , v_s24 := s.v_s24.evalAt j }

private theorem aVal_eval_evAt (j : Nat) {v : AVal}
    (h : (match v with | .romWord _ => false | _ => true) = true) :
    (v.evalAt j).eval 0 = v.eval j := by
  cases v with
  | unknown | const _ | plusIdx _ => simp [AVal.evalAt, AVal.eval]
  | romWord _ => cases h

private theorem aVal_eval_shift4_noRom (j : Nat) {v : AVal}
    (h : (match v with | .romWord _ => false | _ => true) = true) :
    v.shift4.eval j = v.eval (j + 1) := by
  cases v with
  | unknown | const _ | plusIdx _ => simpa using aVal_eval_shift4 j _
  | romWord _ => cases h

private theorem hashSnap_matches_of_sym {sp : BitVec 32} {j lim : Nat} {sym : AffineSymState}
    {st : MmioState 32} (hPc : sym.pc = 0x6000_3bc2#32)
    (hS20 : sym.slot20 = .const 0x4002_2800#32)
    (hM : sym.matches sp j st) :
    ((HashLoopSnap.ofSym sym).toSym lim).matches sp j st := by
  refine ⟨by change st.mach.pc = pc64 0x6000_3bc2#32; rw [← hPc]; exact hM.1, hM.2.1, ?_, ?_,
    hM.2.2.2.2⟩
  · intro r x hx
    cases r <;>
      simp only [HashLoopSnap.toSym, HashLoopSnap.toARegs, HashLoopSnap.ofSym,
        ARegs.get, ARegs.set, ARegs.empty, reduceCtorEq, ↓reduceIte, AVal.eval,
        Option.some.injEq] at hx
    all_goals first
      | (subst hx; rfl)
      | (cases hx)
      | (exact hM.2.2.1 _ x hx)
  · change ∀ v, (AVal.const 0x4002_2800#32).eval j = some v → _
    rw [← hS20]; exact hM.2.2.2.1

private theorem hashSnap_matches_shift4 {sp : BitVec 32} {j lim1 lim2 : Nat}
    {s : HashLoopSnap} {st : MmioState 32} (hNo : s.noRom = true)
    (hM : (s.shift4.toSym lim1).matches sp j st) :
    (s.toSym lim2).matches sp (j + 1) st := by
  unfold HashLoopSnap.noRom at hNo
  simp only [Bool.and_eq_true] at hNo
  rcases hNo with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩
  refine ⟨hM.1, hM.2.1, ?_, hM.2.2.2.1, ?_⟩
  · intro r x hx
    cases r <;>
      simp only [HashLoopSnap.toSym, HashLoopSnap.toARegs, ARegs.get, ARegs.set, ARegs.empty,
        reduceCtorEq, ↓reduceIte, AVal.eval, Option.some.injEq] at hx
    all_goals first
      | (subst hx; rfl)
      | (cases hx)
      | (apply hM.2.2.1 _ x
         simp only [HashLoopSnap.toSym, HashLoopSnap.toARegs, HashLoopSnap.shift4,
           ARegs.get, ARegs.set, reduceCtorEq, ↓reduceIte]
         rw [aVal_eval_shift4_noRom j (by assumption)]; exact hx)
  · intro v hv
    apply hM.2.2.2.2 v
    change s.v_s24.shift4.eval j = some v
    rw [aVal_eval_shift4_noRom j h15]; exact hv

private theorem hashSnap_matches_evalAt {sp : BitVec 32} {j lim1 lim2 : Nat}
    {s : HashLoopSnap} {st : MmioState 32} (hNo : s.noRom = true)
    (hM : (s.toSym lim1).matches sp j st) :
    ((s.evalAt j).toSym lim2).matches sp 0 st := by
  unfold HashLoopSnap.noRom at hNo
  simp only [Bool.and_eq_true] at hNo
  rcases hNo with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩
  refine ⟨hM.1, hM.2.1, ?_, hM.2.2.2.1, ?_⟩
  · intro r x hx
    cases r <;>
      simp only [HashLoopSnap.toSym, HashLoopSnap.toARegs, HashLoopSnap.evalAt,
        ARegs.get, ARegs.set, ARegs.empty, reduceCtorEq, ↓reduceIte] at hx
    all_goals first
      | (simp only [AVal.eval, Option.some.injEq] at hx; subst hx; rfl)
      | (simp only [AVal.eval] at hx; cases hx)
      | (rw [aVal_eval_evAt j (by assumption)] at hx
         exact hM.2.2.1 _ x (by
           simp only [HashLoopSnap.toSym, HashLoopSnap.toARegs, ARegs.get, ARegs.set,
             reduceCtorEq, ↓reduceIte]; exact hx))
  · intro v hv
    change (s.v_s24.evalAt j).eval 0 = some v at hv
    rw [aVal_eval_evAt j h15] at hv
    exact hM.2.2.2.2 v hv

private theorem hashSnap_matches_evalAt_rev {sp : BitVec 32} {lim1 lim2 : Nat}
    {s : HashLoopSnap} {st : MmioState 32} (hNo : s.noRom = true)
    (hM : ((s.evalAt 0).toSym lim1).matches sp 0 st) :
    (s.toSym lim2).matches sp 0 st := by
  unfold HashLoopSnap.noRom at hNo
  simp only [Bool.and_eq_true] at hNo
  rcases hNo with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩
  refine ⟨hM.1, hM.2.1, ?_, hM.2.2.2.1, ?_⟩
  · intro r x hx
    cases r <;>
      simp only [HashLoopSnap.toSym, HashLoopSnap.toARegs, ARegs.get, ARegs.set, ARegs.empty,
        reduceCtorEq, ↓reduceIte, AVal.eval, Option.some.injEq] at hx
    all_goals first
      | (subst hx; rfl)
      | (cases hx)
      | (apply hM.2.2.1 _ x
         simp only [HashLoopSnap.toSym, HashLoopSnap.toARegs, HashLoopSnap.evalAt,
           ARegs.get, ARegs.set, reduceCtorEq, ↓reduceIte]
         rw [aVal_eval_evAt 0 (by assumption)]; exact hx)
  · intro v hv
    apply hM.2.2.2.2 v
    change (s.v_s24.evalAt 0).eval 0 = some v
    rw [aVal_eval_evAt 0 h15]; exact hv

/-- Specification of one constant table in the `init_hash` 13-table copy loop. -/
structure HashTablePlan where
  desc      : HashConstTableDesc
  nFirst    : Nat
  nRest     : Nat
  snapFirst : HashLoopSnap
  snapRest  : HashLoopSnap

/-- Check `j = 0` (`nFirst` steps) AND the parametric `j ∈ 0..wordCount-2` loop body
(`nRest` steps) for one `HashTablePlan`! -/
def checkTablePlan (p : HashTablePlan) (snapNext : HashLoopSnap) : Bool :=
  p.desc.wordCount ≥ 1 &&
  p.snapFirst.noRom &&
  p.snapRest.noRom &&
  (match affineSymSteps p.nFirst (p.snapFirst.toSym 1) with
   | some s1 =>
     s1.pc == 0x6000_3bc2#32 &&
     s1.slot20 == .const 0x4002_2800#32 &&
     s1.emittedCopy == some (p.desc.dstOff, p.desc.rodataOff) &&
     (HashLoopSnap.ofSym s1).noRom &&
     (HashLoopSnap.ofSym s1).evalAt 0 == p.snapRest.evalAt 0
   | none => false) &&
  (match affineSymSteps p.nRest (p.snapRest.toSym (p.desc.wordCount - 1)) with
   | some s2 =>
     s2.pc == 0x6000_3bc2#32 &&
     s2.slot20 == .const 0x4002_2800#32 &&
     s2.emittedCopy == some (p.desc.dstOff + 4, p.desc.rodataOff + 4) &&
     HashLoopSnap.ofSym s2 == p.snapRest.shift4
   | none => false) &&
  (p.snapRest.evalAt (p.desc.wordCount - 1) == snapNext)

/-- Generic parametric loop soundness for `m` remaining iterations of `snapRest`. -/
private theorem hashTable_rest_loop (env : MmioEnv 32) {sp : BitVec 32}
    (p : HashTablePlan) (hNo : p.snapRest.noRom = true)
    (hSpAl : sp.toNat % 4 = 0) (hSpanSp : InSramSpan sp 32)
    (hStepCheck : ∃ s2, affineSymSteps p.nRest (p.snapRest.toSym (p.desc.wordCount - 1)) = some s2 ∧
      s2.pc = 0x6000_3bc2#32 ∧ s2.slot20 = .const 0x4002_2800#32 ∧
      s2.emittedCopy = some (p.desc.dstOff + 4, p.desc.rodataOff + 4) ∧
      HashLoopSnap.ofSym s2 = p.snapRest.shift4) :
    ∀ (m k : Nat) (st : MmioState 32),
      k + m ≤ p.desc.wordCount - 1 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      SramMapped st.mach.data.dmem →
      (p.snapRest.toSym (p.desc.wordCount - 1)).matches sp k st →
      ∃ st', Boot0Steps env (m * p.nRest) st st' ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        (p.snapRest.toSym (p.desc.wordCount - 1)).matches sp (k + m) st' ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        (∀ i, k ≤ i → i < k + m →
          HasMmioEvent st'.mmioLog
            (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (p.desc.dstOff + 4 * (i + 1)))
                    (boot0U32At (p.desc.rodataOff + 4 * (i + 1))) 32))
  | 0, k, st, _, hL, hSr, hM => by
    have h0 : 0 * p.nRest = 0 := Nat.zero_mul _
    exact ⟨st, h0.symm ▸ .refl (cfg := bao1xCfg) st, hL, hSr, IrqCsrsEq.refl _, hM,
      MmioLogExtends.refl _, fun _ h1 h2 => by omega⟩
  | m + 1, k, st, hKm, hL, hSr, hM => by
    rcases hStepCheck with ⟨s2, hExec, hPc2, hS20, hEm2, hSnap2⟩
    have hKlt : k < (p.snapRest.toSym (p.desc.wordCount - 1)).limit := by
      change k < p.desc.wordCount - 1; omega
    obtain ⟨_, st1, hSteps1, hL1, hSr1, hIrq1, hM1, hExt1, hEv1⟩ :=
      affineSymSteps_sound env p.nRest hKlt hSpAl hSpanSp hL hSr hM
        (fun _ _ h => by cases h) hExec
    have hM1Snap : (p.snapRest.toSym (p.desc.wordCount - 1)).matches sp (k + 1) st1 := by
      have h1 := hashSnap_matches_of_sym (lim := p.desc.wordCount - 1) hPc2 hS20 hM1
      rw [hSnap2] at h1
      exact hashSnap_matches_shift4 hNo h1
    have hEvK : HasMmioEvent st1.mmioLog
        (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (p.desc.dstOff + 4 * (k + 1)))
                (boot0U32At (p.desc.rodataOff + 4 * (k + 1))) 32) := by
      have h0 := hEv1 _ _ hEm2
      have hEq1 : (p.desc.dstOff + 4) + 4 * k = p.desc.dstOff + 4 * (k + 1) := by omega
      have hEq2 : (p.desc.rodataOff + 4) + 4 * k = p.desc.rodataOff + 4 * (k + 1) := by omega
      rwa [hEq1, hEq2] at h0
    obtain ⟨st2, hSteps2, hL2, hSr2, hIrq2, hM2, hExt2, hEvRest⟩ :=
      hashTable_rest_loop env p hNo hSpAl hSpanSp
        ⟨s2, hExec, hPc2, hS20, hEm2, hSnap2⟩ m (k + 1) st1 (by omega) hL1 hSr1 hM1Snap
    have hSumSteps : p.nRest + m * p.nRest = (m + 1) * p.nRest := by rw [Nat.succ_mul, Nat.add_comm]
    have hSumK : (k + 1) + m = k + (m + 1) := by omega
    refine ⟨st2, hSumSteps ▸ boot0Steps_trans hSteps1 hSteps2, hL2, hSr2,
      hIrq1.trans hIrq2, hSumK ▸ hM2, hExt1.trans hExt2, fun i hi1 hi2 => ?_⟩
    by_cases heq : i = k
    · subst heq; exact hasMmioEvent_of_extends hExt2 hEvK
    · exact hEvRest i (by omega) (by omega)

/-- Soundness of `checkTablePlan`: proves ALL `p.desc.wordCount` words are copied! -/
private theorem checkTablePlan_sound (env : MmioEnv 32) {sp : BitVec 32}
    (p : HashTablePlan) (snapNext : HashLoopSnap) (st : MmioState 32)
    (hSpAl : sp.toNat % 4 = 0) (hSpanSp : InSramSpan sp 32)
    (hL : Bao1xMmioMemLayout st.mach.data.dmem) (hSr : SramMapped st.mach.data.dmem)
    (hM : (p.snapFirst.toSym 1).matches sp 0 st)
    (hChk : checkTablePlan p snapNext = true) :
    ∃ n st', Boot0Steps env n st st' ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      SramMapped st'.mach.data.dmem ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      (snapNext.toSym 1).matches sp 0 st' ∧
      MmioLogExtends st.mmioLog st'.mmioLog ∧
      (∀ i < p.desc.wordCount,
        HasMmioEvent st'.mmioLog
          (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (p.desc.dstOff + 4 * i))
                  (boot0U32At (p.desc.rodataOff + 4 * i)) 32)) := by
  unfold checkTablePlan at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨hGe1, _⟩, hNoRest⟩, hM1Chk⟩, hM2Chk⟩, hNextEq⟩
  cases hEx1 : affineSymSteps p.nFirst (p.snapFirst.toSym 1) with
  | none => rw [hEx1] at hM1Chk; cases hM1Chk
  | some s1 =>
    rw [hEx1] at hM1Chk
    simp only [Bool.and_eq_true, beq_iff_eq] at hM1Chk
    rcases hM1Chk with ⟨⟨⟨⟨hPc1, hS20_1⟩, hEm1⟩, hNoS1⟩, hSnap1⟩
    cases hEx2 : affineSymSteps p.nRest (p.snapRest.toSym (p.desc.wordCount - 1)) with
    | none => rw [hEx2] at hM2Chk; cases hM2Chk
    | some s2 =>
      rw [hEx2] at hM2Chk
      simp only [Bool.and_eq_true, beq_iff_eq] at hM2Chk
      rcases hM2Chk with ⟨⟨⟨hPc2, hS20_2⟩, hEm2⟩, hSnap2⟩
      have h0lt1 : 0 < (p.snapFirst.toSym 1).limit := by change 0 < 1; omega
      obtain ⟨_, st1, hSteps1, hL1, hSr1, hIrq1, hM1, hExt1, hEv1⟩ :=
        affineSymSteps_sound env p.nFirst h0lt1 hSpAl hSpanSp hL hSr hM
          (fun _ _ h => by cases h) hEx1
      have hEv0 : HasMmioEvent st1.mmioLog
          (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (p.desc.dstOff + 4 * 0))
                  (boot0U32At (p.desc.rodataOff + 4 * 0)) 32) := by
        simpa using hEv1 _ _ hEm1
      have hM1Rest : (p.snapRest.toSym (p.desc.wordCount - 1)).matches sp 0 st1 := by
        have h1 := hashSnap_matches_of_sym (lim := 1) hPc1 hS20_1 hM1
        have h2 := hashSnap_matches_evalAt (lim2 := 1) hNoS1 h1
        rw [hSnap1] at h2
        exact hashSnap_matches_evalAt_rev hNoRest h2
      obtain ⟨st2, hSteps2, hL2, hSr2, hIrq2, hM2, hExt2, hEvRest⟩ :=
        hashTable_rest_loop env p hNoRest hSpAl hSpanSp
          ⟨s2, hEx2, hPc2, hS20_2, hEm2, hSnap2⟩
          (p.desc.wordCount - 1) 0 st1 (by omega) hL1 hSr1 hM1Rest
      have hM2Next : (snapNext.toSym 1).matches sp 0 st2 := by
        rw [← hNextEq]
        exact hashSnap_matches_evalAt hNoRest (by simpa using hM2)
      refine ⟨p.nFirst + (p.desc.wordCount - 1) * p.nRest, st2,
        boot0Steps_trans hSteps1 hSteps2, hL2, hSr2, hIrq1.trans hIrq2, hM2Next,
        hExt1.trans hExt2, fun i hi => ?_⟩
      cases i with
      | zero => exact hasMmioEvent_of_extends hExt2 hEv0
      | succ k => exact hEvRest k (by omega) (by omega)

/-- Exact 13-table plan matching `combohashConstTables` in `Boot0Header.lean`. -/
private def initHashSnaps : List (HashTablePlan × HashLoopSnap) :=
  let c := AVal.const
  let p := AVal.plusIdx
  let r0 := 0x6001_45c4#32; let e0 := 0x6001_45e4#32
  let r1 := 0x6001_4664#32; let e1 := 0x6001_4764#32
  let r2 := 0x6001_4764#32; let e2 := 0x6001_47a4#32
  let r3 := 0x6001_47a4#32; let e3 := 0x6001_4a24#32
  let r4 := 0x6001_45c4#32; let e4 := 0x6001_45e4#32
  let r5 := 0x6001_4764#32; let e5 := 0x6001_47a4#32
  let r6 := 0x6001_4a24#32; let e6 := 0x6001_4a74#32
  let r7 := 0x6001_45c4#32; let e7 := 0x6001_45e4#32
  let r8 := 0x6001_4a74#32; let e8 := 0x6001_4aac#32
  let r9 := 0x6001_4aac#32; let e9 := 0x6001_4ac4#32
  let r10 := 0x6001_4ac4#32; let e10 := 0x6001_4aec#32
  let r11 := 0x6001_4aec#32; let e11 := 0x6001_4b8c#32
  let r12 := 0x6001_4b8c#32; let e12 := 0x6001_4c74#32
  let b := HW_SEG_LKEY_MEM
  let mk (s11 ra a1 a2 a3 a0 a5 s0 s2 t1 a6 s6 s10 s8 s24 : AVal) : HashLoopSnap :=
    ⟨s11, ra, a1, a2, a3, a0, a5, s0, s2, t1, a6, s6, s10, s8, s24⟩
  let s0f  :=
    mk (p r0)  (c r1)  (c r2)  (c r3)  (c r4)  (c r5)  (c r6)  (c r7)  (c r8)  (c r9)  (c r10)
      (c r11) (p (b+0x000#32)) (c r12) (c 0#32)
  let s0r  :=
    mk (p (r0+4#32)) (c r1) (c r2) (c r3) (c r4) (c r5) (c r6) (c r7) (c r8) (c r9) (c r10) (c r11)
      (p (b+0x004#32)) (c r12) (c 0#32)
  let s1f  :=
    mk (c e0)  (p r1)  (c r2)  (c r3)  (c r4)  (c r5)  (c r6)  (c r7)  (c r8)  (c r9)  (c r10)
      (c r11) (p (b+0x020#32)) (c r12) (c 0#32)
  let s1r  :=
    mk (c 0#32) (p (r1+4#32)) (c r2) (c r3) (c r4) (c r5) (c r6) (c r7) (c r8) (c r9) (c r10)
      (c r11) (p (b+0x024#32)) (c r12) (c 0#32)
  let s2f  :=
    mk (c 0#32) (c e1) (p r2)  (c r3)  (c r4)  (c r5)  (c r6)  (c r7)  (c r8)  (c r9)  (c r10)
      (c r11) (p (b+0x120#32)) (c r12) (c 0#32)
  let s2r  :=
    mk (c 0#32) (c 0#32) (p (r2+4#32)) (c r3) (c r4) (c r5) (c r6) (c r7) (c r8) (c r9) (c r10)
      (c r11) (p (b+0x124#32)) (c r12) (c 0#32)
  let s3f  :=
    mk (c 0#32) (c 0#32) (c e2) (p r3) (c r4)  (c r5)  (c r6)  (c r7)  (c r8)  (c r9)  (c r10)
      (c r11) (p (b+0x160#32)) (c r12) (c 0#32)
  let s3r  :=
    mk (c 0#32) (c 0#32) (c 0#32) (p (r3+4#32)) (c r4) (c r5) (c r6) (c r7) (c r8) (c r9) (c r10)
      (c r11) (p (b+0x164#32)) (c r12) (c 0#32)
  let s4f  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c e3) (p r4) (c r5) (c r6)  (c r7)  (c r8)  (c r9)  (c r10)
      (c r11) (p (b+0x3e0#32)) (c r12) (c 0#32)
  let s4r  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (p (r4+4#32)) (c r5) (c r6) (c r7) (c r8) (c r9) (c r10)
      (c r11) (p (b+0x3e4#32)) (c r12) (c 0#32)
  let s5f  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c e4) (p r5) (c r6) (c r7) (c r8)  (c r9)  (c r10)
      (c r11) (p (b+0x400#32)) (c r12) (c 0#32)
  let s5r  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (p (r5+4#32)) (c r6) (c r7) (c r8) (c r9)
      (c r10) (c r11) (p (b+0x404#32)) (c r12) (c 0#32)
  let s6f  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c e5) (p r6) (c r7) (c r8) (c r9) (c r10)
      (c r11) (p (b+0x440#32)) (c r12) (c 0#32)
  let s6r  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (p (r6+4#32)) (c r7) (c r8) (c r9)
      (c r10) (c r11) (p (b+0x444#32)) (c r12) (c 0#32)
  let s7f  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c e6) (p r7) (c r8) (c r9) (c r10)
      (c r11) (p (b+0x490#32)) (c r12) (c 0#32)
  let s7r  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (p (r7+4#32)) (c r8) (c r9)
      (c r10) (c r11) (p (b+0x494#32)) (c r12) (c 0#32)
  let s8f  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c e7) (p r8) (c r9) (c r10)
      (c r11) (p (b+0x4b0#32)) (c r12) (c 0#32)
  let s8r  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (p (r8+4#32)) (c r9)
      (c r10) (c r11) (p (b+0x4b4#32)) (c r12) (c 0#32)
  let s9f  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c e8) (p r9) (c r10)
      (c r11) (p (b+0x4e8#32)) (c r12) (c 0#32)
  let s9r  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32)
      (p (r9+4#32)) (c r10) (c r11) (p (b+0x4ec#32)) (c r12) (c 0#32)
  let s10f :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c e9)
      (p r10) (c r11) (p (b+0x500#32)) (c r12) (c 0#32)
  let s10r :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32)
      (p (r10+4#32)) (c r11) (p (b+0x504#32)) (c r12) (c 0#32)
  let s11f :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32)
      (c e10) (p r11) (p (b+0x528#32)) (c r12) (c 0#32)
  let s11r :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32)
      (c 0#32) (p (r11+4#32)) (p (b+0x52c#32)) (c r12) (c 0#32)
  let s12f :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32)
      (c 0#32) (c e11) (p (b+0x5c8#32)) (p r12) (p 0#32)
  let s12r :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32)
      (c 0#32) (c 0#32) (p (b+0x5cc#32)) (p (r12+4#32)) (p 4#32)
  let sEnd :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32)
      (c 0#32) (c 0#32) (c (b+0x6b0#32)) (c e12) (c 232#32)
  let t (i : Nat) : HashConstTableDesc :=
    combohashConstTables.getD i ⟨"", 0, 0, 0, 0#32, 0#32⟩
  [ (⟨t 0,  40, 40, s0f,  s0r⟩,  s1f.evalAt 0)
  , (⟨t 1,  46, 42, s1f,  s1r⟩,  s2f.evalAt 0)
  , (⟨t 2,  47, 43, s2f,  s2r⟩,  s3f.evalAt 0)
  , (⟨t 3,  48, 44, s3f,  s3r⟩,  s4f.evalAt 0)
  , (⟨t 4,  49, 45, s4f,  s4r⟩,  s5f.evalAt 0)
  , (⟨t 5,  50, 46, s5f,  s5r⟩,  s6f.evalAt 0)
  , (⟨t 6,  51, 47, s6f,  s6r⟩,  s7f.evalAt 0)
  , (⟨t 7,  52, 48, s7f,  s7r⟩,  s8f.evalAt 0)
  , (⟨t 8,  53, 49, s8f,  s8r⟩,  s9f.evalAt 0)
  , (⟨t 9,  54, 50, s9f,  s9r⟩,  s10f.evalAt 0)
  , (⟨t 10, 55, 51, s10f, s10r⟩, s11f.evalAt 0)
  , (⟨t 11, 56, 52, s11f, s11r⟩, s12f.evalAt 0)
  , (⟨t 12, 57, 53, s12f, s12r⟩, sEnd) ]

private def initHashEndSnap : HashLoopSnap :=
  let c := AVal.const
  ⟨c 0#32, c 0#32, c 0#32, c 0#32, c 0#32, c 0#32, c 0#32, c 0#32, c 0#32, c 0#32, c 0#32,
   c 0#32, c (HW_SEG_LKEY_MEM + 0x6b0#32), c 0x6001_4c74#32, c 232#32⟩

private theorem initHash_descs_eq :
    initHashSnaps.map (fun x => x.1.desc) = combohashConstTables := by
  decide

private theorem initHash_all13_ok :
    initHashSnaps.all (fun x => checkTablePlan x.1 x.2) = true := by
  rfl

private theorem initHash_chain_ok :
    ∀ k : Fin 12,
      (initHashSnaps.getD k.val (⟨⟨"", 0, 0, 0, 0#32, 0#32⟩, 0, 0, initHashEndSnap,
        initHashEndSnap⟩,
        initHashEndSnap)).2 =
      ((initHashSnaps.getD (k.val +
        1) (⟨⟨"", 0, 0, 0, 0#32, 0#32⟩, 0, 0, initHashEndSnap, initHashEndSnap⟩,
        initHashEndSnap)).1.snapFirst.evalAt 0) := by
  decide

private theorem initHash_exit_exec :
    (affineSymSteps 15 (initHashEndSnap.toSym 1)).map (fun s => s.pc) =
      some 0x6000_3e6c#32 := by
  rfl

private def initHashPrologueStart : AffineSymState :=
  { pc := 0x6000_3b16#32
  , limit := 1
  , regs := ARegs.empty
  , slot20 := .unknown
  , slot24 := .unknown }

private theorem initHash_prologue_exec :
    (affineSymSteps 31 initHashPrologueStart).map
      (fun s => (s.pc, s.slot20, HashLoopSnap.ofSym s)) =
      some (0x6000_3bc2#32, .const 0x4002_2800#32,
        (initHashSnaps.head (by decide)).1.snapFirst.evalAt 0) := by
  rfl

private def combohash_init_spec : List (MmioEvent 32) :=
  [ .write (HW_COMBOHASH_BASE + 0x018#32) 0#32 32
  , .write (HW_COMBOHASH_BASE + 0x000#32) 0xff#32 32
  , .write (HW_COMBOHASH_BASE + 0x00c#32) 0xf#32 32
  , .write (HW_COMBOHASH_BASE + 0x004#32) 0x5a#32 32 ]

private theorem combohash_init_exec :
    (symExecSteps 9 { pc := 0x6000_3e6c#32, regs := SymRegs.empty }).map
      (fun s => (s.pc, s.regs.get .a0, s.emitted)) =
      some (0x6000_3ea6#32, some HW_COMBOHASH_BASE, combohash_init_spec) := by
  rfl

private theorem combohash_init_noCsr :
    symNoCsrSteps 9 { pc := 0x6000_3e6c#32, regs := SymRegs.empty } = true := by
  decide

private theorem combohash_poll_dec :
    boot0FetchDecode 0x6000_3ea6#32 =
      some (2, ⟨.LW .a1 { base := .a0, offset := .int64 12 }⟩) ∧
    boot0FetchDecode 0x6000_3ea8#32 = some (2, ⟨.ANDI .a1 .a1 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_3eaa#32 = some (2, ⟨.BEQ .a1 .x0 (.int64 (-4))⟩) ∧
    boot0FetchDecode 0x6000_3eac#32 =
      some (2, ⟨.LW .a1 { base := .a0, offset := .int64 12 }⟩) ∧
    boot0FetchDecode 0x6000_3eae#32 = some (4, ⟨.ORI .a1 .a1 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_3eb2#32 =
      some (2, ⟨.SW .a1 { base := .a0, offset := .int64 12 }⟩) := by
  decide

/-- Hardware liveness for `COMBOHASH.SFR_FR.MFSM_DONE` (bit 0 = 1) during `init_hash` poll. -/
def CombohashDoneLiveness (env : MmioEnv 32) : Prop :=
  ∀ t : Nat, ∃ k : Nat,
    env.mmioRead (t + 3 * k) (HW_COMBOHASH_BASE + 0x00c#32) 32 &&& 1#32 = 1#32

private theorem combohash_poll_loop (env : MmioEnv 32) :
    ∀ (k : Nat) (st : MmioState 32),
      st.mach.pc = pc64 0x6000_3ea6#32 →
      st.mach.data.regs.get .a0 = HW_COMBOHASH_BASE →
      Bao1xMmioMemLayout st.mach.data.dmem →
      env.mmioRead (st.tick + 3 * k) (HW_COMBOHASH_BASE + 0x00c#32) 32 &&& 1#32 = 1#32 →
      ∃ n st' v, Boot0Steps env n st st' ∧
        st'.mach.pc = pc64 0x6000_3eac#32 ∧
        st'.mach.data.regs.get .a0 = HW_COMBOHASH_BASE ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        v &&& 1#32 = 1#32 ∧
        HasMmioEvent st'.mmioLog (.read (HW_COMBOHASH_BASE + 0x00c#32) v 32)
  | 0, st, hPc, hA0, hL, hDone => by
    have hD0 : env.mmioRead st.tick (HW_COMBOHASH_BASE + 0x00c#32) 32 &&& 1#32 = 1#32 := by
      simpa using hDone
    obtain ⟨st1, hS1, hPc1, hD1, hR1, hC1, hLog1, _⟩ :=
      boot0Step_mmio_lw_ex (env := env) hL hPc combohash_poll_dec.1
        (addr := HW_COMBOHASH_BASE + 0x00c#32) (by rw [hA0]; rfl) (by decide) (Or.inl (by decide))
    obtain ⟨st2, hS2, hPc2, hD2, hR2, hC2, hLog2, _⟩ :=
      boot0Step_andi_ex (env := env) (st := st1) (by rw [hPc1]; rfl) combohash_poll_dec.2.1
    have hA1_2 : st2.mach.data.regs.get .a1 = 1#32 := by
      rw [hR2, regFile_get_set_eq _ .a1 (by decide), hR1, regFile_get_set_eq _ .a1 (by decide)]
      exact hD0
    have hA0_2 : st2.mach.data.regs.get .a0 = HW_COMBOHASH_BASE := by
      rw [hR2, regFile_get_set_ne _ .a1 .a0 (by decide),
          hR1, regFile_get_set_ne _ .a1 .a0 (by decide), hA0]
    obtain ⟨st3, hS3, hPc3, hD3, hR3, hC3, hLog3, _⟩ :=
      boot0Step_branch_ex (env := env) (st := st2) (by rw [hPc2]; rfl) combohash_poll_dec.2.2.1
        (cond := false) (tgt := 0x6000_3ea6#32)
        ⟨by rw [hA1_2]; rfl, by decide⟩ (fun h => by cases h)
    refine ⟨3, st3, env.mmioRead st.tick (HW_COMBOHASH_BASE + 0x00c#32) 32,
      .step hS1 (.step hS2 (.step hS3 (.refl (cfg := bao1xCfg) st3))),
      by rw [hPc3]; rfl, by rw [hR3, hA0_2], (hD3.trans hD2).trans hD1,
      by rw [hC3, hC2, hC1]; exact IrqCsrsEq.refl _,
      by rw [hLog3, hLog2, hLog1]; exact ⟨[_], rfl⟩, hD0,
      by rw [hLog3, hLog2, hLog1]; exact List.mem_cons_self ..⟩
  | k + 1, st, hPc, hA0, hL, hDone => by
    let rv := env.mmioRead st.tick (HW_COMBOHASH_BASE + 0x00c#32) 32
    by_cases hNow : rv &&& 1#32 = 1#32
    · exact combohash_poll_loop env 0 st hPc hA0 hL (by simpa [rv] using hNow)
    · have hZero : rv &&& 1#32 = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        have hLt : (rv &&& 1#32).toNat < 2 := by
          have hEq : (rv &&& 1#32).toNat = rv.toNat % 2 ^ 1 := by
            rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
          have hM := Nat.mod_lt rv.toNat (by decide : 0 < 2 ^ 1)
          omega
        have hNe1 : (rv &&& 1#32).toNat ≠ 1 := fun h =>
          hNow (BitVec.eq_of_toNat_eq h)
        have h0n : (0#32).toNat = 0 := rfl
        omega
      obtain ⟨st1, hS1, hPc1, hD1, hR1, hC1, hLog1, hT1⟩ :=
        boot0Step_mmio_lw_ex (env := env) hL hPc combohash_poll_dec.1
          (addr := HW_COMBOHASH_BASE + 0x00c#32) (by rw [hA0]; rfl) (by decide) (Or.inl (by decide))
      obtain ⟨st2, hS2, hPc2, hD2, hR2, hC2, hLog2, hT2⟩ :=
        boot0Step_andi_ex (env := env) (st := st1) (by rw [hPc1]; rfl) combohash_poll_dec.2.1
      have hA1_2 : st2.mach.data.regs.get .a1 = 0#32 := by
        rw [hR2, regFile_get_set_eq _ .a1 (by decide), hR1, regFile_get_set_eq _ .a1 (by decide)]
        exact hZero
      have hA0_2 : st2.mach.data.regs.get .a0 = HW_COMBOHASH_BASE := by
        rw [hR2, regFile_get_set_ne _ .a1 .a0 (by decide),
            hR1, regFile_get_set_ne _ .a1 .a0 (by decide), hA0]
      obtain ⟨st3, hS3, hPc3, hD3, hR3, hC3, hLog3, hT3⟩ :=
        boot0Step_branch_ex (env := env) (st := st2) (by rw [hPc2]; rfl) combohash_poll_dec.2.2.1
          (cond := true) (tgt := 0x6000_3ea6#32)
          ⟨by rw [hA1_2]; rfl, by decide⟩ (fun _ => by decide)
      have hTick3 : st3.tick + 3 * k = st.tick + 3 * (k + 1) := by omega
      obtain ⟨nRest, stEnd, v, hRest, hPcE, hA0E, hDE, hIrqE, hExtE, hBit, hEv⟩ :=
        combohash_poll_loop env k st3 hPc3 (by rw [hR3, hA0_2])
          (hD3.symm ▸ hD2.symm ▸ hD1.symm ▸ hL) (by rw [hTick3]; exact hDone)
      exact ⟨3 + nRest, stEnd, v,
        boot0Steps_trans (.step hS1 (.step hS2 (.step hS3 (.refl (cfg := bao1xCfg) st3)))) hRest,
        hPcE, hA0E, hDE.trans ((hD3.trans hD2).trans hD1),
        (by rw [hC3, hC2,
          hC1]; exact IrqCsrsEq.refl _ : IrqCsrsEq _ st3.mach.data.csrs).trans hIrqE,
        (by rw [hLog3, hLog2, hLog1]; exact ⟨[_],
          rfl⟩ : MmioLogExtends st.mmioLog st3.mmioLog).trans hExtE,
        hBit, hEv⟩

/-- List-level composition of `checkTablePlan_sound` across any contiguous sublist of plans. -/
private theorem checkPlans_chain_sound (env : MmioEnv 32) {sp : BitVec 32}
    (hSpAl : sp.toNat % 4 = 0) (hSpanSp : InSramSpan sp 32) :
    ∀ (ps : List (HashTablePlan × HashLoopSnap)) (endSnap : HashLoopSnap) (st : MmioState 32),
      ps.all (fun x => checkTablePlan x.1 x.2) = true →
      (match ps with
       | [] => (endSnap.toSym 1).matches sp 0 st
       | (p0, _) :: _ => (p0.snapFirst.toSym 1).matches sp 0 st) →
      (∀ (i : Nat) (hi : i + 1 < ps.length),
        (ps[i]'(by omega)).2 = (ps[i + 1]'hi).1.snapFirst.evalAt 0) →
      (∀ (hNe : ps ≠ []), (ps.getLast hNe).2 = endSnap) →
      Bao1xMmioMemLayout st.mach.data.dmem →
      SramMapped st.mach.data.dmem →
      ∃ n st', Boot0Steps env n st st' ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        (endSnap.toSym 1).matches sp 0 st' ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        (∀ x ∈ ps, ∀ i < x.1.desc.wordCount,
          HasMmioEvent st'.mmioLog
            (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (x.1.desc.dstOff + 4 * i))
                    (boot0U32At (x.1.desc.rodataOff + 4 * i)) 32))
  | [], endSnap, st, _, hM0, _, _, hL, hSr =>
    ⟨0, st, .refl (cfg := bao1xCfg) st, hL, hSr, IrqCsrsEq.refl _, hM0, MmioLogExtends.refl _,
      fun _ h => by cases h⟩
  | (p0, nxt0) :: rest, endSnap, st, hAll, hM0, hChain, hLast, hL, hSr => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    obtain ⟨n1, st1, hSteps1, hL1, hSr1, hIrq1, hM1, hExt1, hEv1⟩ :=
      checkTablePlan_sound env p0 nxt0 st hSpAl hSpanSp hL hSr hM0 hAll.1
    cases rest with
    | nil =>
      have hEndEq : nxt0 = endSnap := hLast (by simp)
      subst hEndEq
      refine ⟨n1, st1, hSteps1, hL1, hSr1, hIrq1, hM1, hExt1, fun x hx => ?_⟩
      rcases List.mem_singleton.mp hx with rfl
      exact hEv1
    | cons hd tl =>
      have hLink : nxt0 = hd.1.snapFirst.evalAt 0 := hChain 0 (by simp)
      have hNoHd : hd.1.snapFirst.noRom = true := by
        have hHdChk : checkTablePlan hd.1 hd.2 = true := by
          have h := hAll.2; simp only [List.all_cons, Bool.and_eq_true] at h; exact h.1
        unfold checkTablePlan at hHdChk
        simp only [Bool.and_eq_true] at hHdChk
        exact hHdChk.1.1.1.1.2
      have hM1Hd : (hd.1.snapFirst.toSym 1).matches sp 0 st1 := by
        rw [hLink] at hM1
        exact hashSnap_matches_evalAt_rev hNoHd hM1
      obtain ⟨n2, st2, hSteps2, hL2, hSr2, hIrq2, hM2, hExt2, hEv2⟩ :=
        checkPlans_chain_sound env hSpAl hSpanSp (hd :: tl) endSnap st1 hAll.2 hM1Hd
          (fun i hi => hChain (i + 1) (by simpa using hi))
          (fun _ => hLast (by simp)) hL1 hSr1
      refine ⟨n1 + n2, st2, boot0Steps_trans hSteps1 hSteps2, hL2, hSr2,
        hIrq1.trans hIrq2, hM2, hExt1.trans hExt2, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hInRest
      · intro i hi; exact hasMmioEvent_of_extends hExt2 (hEv1 i hi)
      · exact hEv2 x hInRest

/-- Part A of Theorem 8: Complete machine-code verification of `init_hash`
(`0x6000_3b16..0x6000_3eb4`) establishing **`HashEngineInit`**! -/
theorem bao1xBoot0_init_hash (env : MmioEnv 32) (st0 : MmioState 32)
    (hLive : CombohashDoneLiveness env)
    (hPc0 : st0.mach.pc = pc64 0x6000_3b16#32)
    (hSpAl : (st0.mach.data.regs.get .sp).toNat % 4 = 0)
    (hSpanSp : InSramSpan (st0.mach.data.regs.get .sp) 32)
    (hLayout : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hSram : SramMapped st0.mach.data.dmem) :
    ∃ n st', Boot0Steps env n st0 st' ∧
      st'.mach.pc = pc64 0x6000_3eb4#32 ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      SramMapped st'.mach.data.dmem ∧
      IrqCsrsEq st0.mach.data.csrs st'.mach.data.csrs ∧
      MmioLogExtends st0.mmioLog st'.mmioLog ∧
      HashEngineInit st'.mmioLog := by
  let sp := st0.mach.data.regs.get .sp
  have hM0 : initHashPrologueStart.matches sp 0 st0 := by
    refine ⟨hPc0, rfl, ?_, fun _ h => by simp [initHashPrologueStart, AVal.eval] at h,
      fun _ h => by simp [initHashPrologueStart, AVal.eval] at h⟩
    intro r x hx
    unfold initHashPrologueStart ARegs.get ARegs.empty at hx
    dsimp only at hx
    by_cases h0 : r = .x0
    · subst h0; simp only [↓reduceIte, AVal.eval, Option.some.injEq] at hx; subst hx; rfl
    · simp only [h0, ↓reduceIte, AVal.eval] at hx; cases hx
  -- 1. Prologue (`31` steps: `0x6000_3b16 → 0x6000_3bc2`)
  cases hPro : affineSymSteps 31 initHashPrologueStart with
  | none => have hc := initHash_prologue_exec; rw [hPro] at hc; cases hc
  | some sym1 =>
    have hObsPro : (sym1.pc, sym1.slot20, HashLoopSnap.ofSym sym1) =
        (0x6000_3bc2#32, .const 0x4002_2800#32,
          (initHashSnaps.head (by decide)).1.snapFirst.evalAt 0) := by
      have hc := initHash_prologue_exec; rw [hPro] at hc; exact Option.some.inj hc
    have h0lt1p : 0 < initHashPrologueStart.limit := by decide
    obtain ⟨_, st1, hSteps1, hL1, hSr1, hIrq1, hM1, hExt1, _⟩ :=
      affineSymSteps_sound env 31 h0lt1p hSpAl hSpanSp hLayout hSram hM0
        (fun _ _ h => by cases h) hPro
    have hM1Snap0 : (match initHashSnaps with
        | [] => (initHashEndSnap.toSym 1).matches sp 0 st1
        | (p0, _) :: _ => (p0.snapFirst.toSym 1).matches sp 0 st1) := by
      have h0 := hashSnap_matches_of_sym (lim := 1)
        (congrArg Prod.fst hObsPro) (congrArg (fun x => x.2.1) hObsPro) hM1
      have hSnEq : HashLoopSnap.ofSym sym1 =
        (initHashSnaps.head (by decide)).1.snapFirst.evalAt 0 :=
        congrArg (fun x => x.2.2) hObsPro
      have hNo0 : (initHashSnaps.head (by decide)).1.snapFirst.noRom = true := by decide
      rw [hSnEq] at h0
      exact hashSnap_matches_evalAt_rev hNo0 h0
    -- 2. All 13 constant tables (`428` words copied into `HW_SEG_LKEY_MEM`)
    have hChainAll : ∀ (i : Nat) (hi : i + 1 < initHashSnaps.length),
        (initHashSnaps[i]'(by omega)).2 = (initHashSnaps[i + 1]'hi).1.snapFirst.evalAt 0 := by
      intro i hi
      have hLen : initHashSnaps.length = 13 := by decide
      have h := initHash_chain_ok ⟨i, by omega⟩
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i < initHashSnaps.length),
             List.getElem?_eq_getElem hi] using h
    have hLastEq : ∀ (hNe : initHashSnaps ≠ []),
        (initHashSnaps.getLast hNe).2 = initHashEndSnap := fun _ => rfl
    obtain ⟨nTab, st2, hSteps2, hL2, hSr2, hIrq2, hM2, hExt2, hAllWords⟩ :=
      checkPlans_chain_sound env hSpAl hSpanSp initHashSnaps initHashEndSnap st1
        initHash_all13_ok hM1Snap0 hChainAll hLastEq hL1 hSr1
    -- 3. Loop exit (`15` steps: `0x6000_3bc2 → 0x6000_3e6c`)
    cases hExit : affineSymSteps 15 (initHashEndSnap.toSym 1) with
    | none => have hc := initHash_exit_exec; rw [hExit] at hc; cases hc
    | some sym3 =>
      have hPc3Sym : sym3.pc = 0x6000_3e6c#32 := by
        have hc := initHash_exit_exec; rw [hExit] at hc; exact Option.some.inj hc
      have h0lt1e : 0 < (initHashEndSnap.toSym 1).limit := by change 0 < 1; omega
      obtain ⟨_, st3, hSteps3, hL3, hSr3, hIrq3, hM3, hExt3, _⟩ :=
        affineSymSteps_sound env 15 h0lt1e hSpAl hSpanSp hL2 hSr2 hM2
          (fun _ _ h => by cases h) hExit
      have hPc3 : st3.mach.pc = pc64 0x6000_3e6c#32 := by rw [hM3.1, hPc3Sym]
      -- 4. `COMBOHASH Init` (`9` steps: `0x6000_3e6c → 0x6000_3ea6`)
      obtain ⟨sym4, st4, pfx4, hEx4, hObs4, hSteps4, hL4, hD4, hM4, hLog4, hOrd4⟩ :=
        symRun_pfx env 9 { pc := 0x6000_3e6c#32, regs := SymRegs.empty } _ _
          rfl hL3 (fun _ h => by cases h)
          ⟨hPc3, SymRegs.empty_agrees _, fun _ h => by cases h⟩ combohash_init_exec
      have hIrq4 : IrqCsrsEq st3.mach.data.csrs st4.mach.data.csrs :=
        symExecSteps_preserves_irqCsrs env 9 (sym :=
          { pc := 0x6000_3e6c#32, regs := SymRegs.empty })
          (st := st3) hL3 (fun _ h => by cases h)
          ⟨hPc3, SymRegs.empty_agrees _, fun _ h => by cases h⟩ trivial hEx4
          combohash_init_noCsr hSteps4
      have hPc4 : st4.mach.pc = pc64 0x6000_3ea6#32 := by
        have hp : sym4.pc = 0x6000_3ea6#32 := congrArg Prod.fst hObs4; rw [hM4.1, hp]
      have hA0_4 : st4.mach.data.regs.get .a0 = HW_COMBOHASH_BASE :=
        hM4.2.1 .a0 _ (congrArg (fun x => x.2.1) hObs4)
      have hEm4 : sym4.emitted = combohash_init_spec := congrArg (fun x => x.2.2) hObs4
      -- 5. `MFSM_DONE` poll (`0x6000_3ea6 → 0x6000_3eac`)
      obtain ⟨kPoll, hDoneK⟩ := hLive st4.tick
      obtain ⟨nPoll, st5, rvDone, hSteps5, hPc5, hA0_5, hD5, hIrq5, hExt5, hDoneBit, hDoneEv⟩ :=
        combohash_poll_loop env kPoll st4 hPc4 hA0_4 hL4 hDoneK
      -- 6. Clear `MFSM_DONE` (`3` steps: `0x6000_3eac → 0x6000_3eb4`)
      obtain ⟨st6, hS6, hPc6, hD6, hR6, hC6, hLog6, _⟩ :=
        boot0Step_mmio_lw_ex (env := env) (hD5.symm ▸ hL4) hPc5 combohash_poll_dec.2.2.2.1
          (addr :=
            HW_COMBOHASH_BASE + 0x00c#32) (by rw [hA0_5]; rfl) (by decide) (Or.inl (by decide))
      obtain ⟨st7, hS7, hPc7, hD7, hR7, hC7, hLog7, _⟩ :=
        boot0Step_ori_ex (env := env) (st := st6) (by rw [hPc6]; rfl) combohash_poll_dec.2.2.2.2.1
      have hA0_7 : st7.mach.data.regs.get .a0 = HW_COMBOHASH_BASE := by
        rw [hR7, regFile_get_set_ne _ .a1 .a0 (by decide),
            hR6, regFile_get_set_ne _ .a1 .a0 (by decide), hA0_5]
      obtain ⟨st8, hS8, hPc8, hD8, _, hC8, hLog8, _⟩ :=
        boot0Step_mmio_sw_ex (env := env) (hD7.symm ▸ hD6.symm ▸ hD5.symm ▸ hL4)
          (by rw [hPc7]; rfl) combohash_poll_dec.2.2.2.2.2
          (addr := HW_COMBOHASH_BASE + 0x00c#32) (val := st7.mach.data.regs.get .a1)
          (by rw [hA0_7]; rfl) rfl (by decide) (Or.inl (by decide))
      have hStepsAll : Boot0Steps env _ st0 st8 :=
        boot0Steps_trans hSteps1 (boot0Steps_trans hSteps2 (boot0Steps_trans hSteps3
          (boot0Steps_trans hSteps4 (boot0Steps_trans hSteps5
            (.step hS6 (.step hS7 (.step hS8 (.refl (cfg := bao1xCfg) st8))))))))
      have hExt28 : MmioLogExtends st2.mmioLog st8.mmioLog :=
        boot0Steps_mmioLogExtends (boot0Steps_trans hSteps3 (boot0Steps_trans hSteps4
          (boot0Steps_trans hSteps5 (.step hS6 (.step hS7 (.step hS8 (.refl (cfg :=
            bao1xCfg) st8)))))))
      have hExt48 : MmioLogExtends st4.mmioLog st8.mmioLog :=
        boot0Steps_mmioLogExtends (boot0Steps_trans hSteps5
          (.step hS6 (.step hS7 (.step hS8 (.refl (cfg := bao1xCfg) st8)))))
      have hExt58 : MmioLogExtends st5.mmioLog st8.mmioLog :=
        boot0Steps_mmioLogExtends (.step hS6 (.step hS7 (.step hS8 (.refl (cfg := bao1xCfg) st8))))
      have hWords8 : ∀ t ∈ combohashConstTables, ∀ i < t.wordCount,
          HasMmioEvent st8.mmioLog
            (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (t.dstOff + 4 * i))
                    (boot0U32At (t.rodataOff + 4 * i)) 32) := by
        intro t ht i hi
        rw [← initHash_descs_eq] at ht
        obtain ⟨x, hxMem, rfl⟩ := List.mem_map.mp ht
        exact hasMmioEvent_of_extends hExt28 (hAllWords x hxMem i hi)
      have hInit8 : HasOrderedMmio st8.mmioLog combohash_init_spec := by
        rw [hEm4] at hOrd4
        exact hasOrderedMmio_of_extends hExt48
          (by rw [hLog4]; exact hasOrderedMmio_concat (l1 := st3.mmioLog) (evs1 :=
            []) trivial hOrd4)
      have hDone8 : ∃ v, v &&& 1#32 = 1#32 ∧
          HasMmioEvent st8.mmioLog (.read (HW_COMBOHASH_BASE + 0x00c#32) v 32) :=
        ⟨rvDone, hDoneBit, hasMmioEvent_of_extends hExt58 hDoneEv⟩
      have hD83 : st8.mach.data.dmem = st3.mach.data.dmem :=
        (((hD8.trans hD7).trans hD6).trans hD5).trans hD4
      have hIrq58 : IrqCsrsEq st5.mach.data.csrs st8.mach.data.csrs := by
        rw [hC8, hC7, hC6]; exact IrqCsrsEq.refl _
      exact ⟨_, st8, hStepsAll, by rw [hPc8]; rfl,
        hD83.symm ▸ hL3, hD83.symm ▸ hSr3,
        ((((hIrq1.trans hIrq2).trans hIrq3).trans hIrq4).trans hIrq5).trans hIrq58,
        boot0Steps_mmioLogExtends hStepsAll,
        ⟨hWords8, hInit8, hDone8⟩⟩


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
