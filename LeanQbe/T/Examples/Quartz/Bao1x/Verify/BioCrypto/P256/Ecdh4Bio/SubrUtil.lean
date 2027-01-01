/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.BlockExecSound
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StackMem

/-!
# Polymorphic `BlockExecSound`-Verified IO, Event & Memory Helpers (`Ecdh4Bio.SubrUtil`)

Zero-Kraken-signature `CoreObsIoExec` specifications for ALL shared compact subroutines
across `p256_ecdh_4core_c{0,1,2,3}`:
1. `RegsPreservedExcept` (compact single-conjunct register frame across `x0..x15`) + linear-time
   step-by-step `evalSLBlock4_cons` / `SLBlock4Pre_cons` helpers (zero exponential `let` blowup!).
2. `push8_exec` & `pop8_exec` (2×-unrolled 8-word FIFO push/pop, all 21 instances).
3. `evWait_exec`, `evSet_exec` (3-bank ring-event synchronization `sh ∈ {0, 7, 14}`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isSReg isWritableSReg bv32_even_and_not1)

@[expose] public section

/-! ## 1. Shared Ring-Bank Arithmetic, Register Frame & Linear-Time `SLBlock4` Helpers -/

/-- All RV32E registers `x0..x15` NOT in `changed` are preserved from `c` to `c'`. -/
def RegsPreservedExcept (c c' : BioCoreState) (changed : List Reg) : Prop :=
  ∀ r : Reg, r.toNat < 16 → r ∉ changed → c'.regs.get r = c.regs.get r

theorem regsPreservedExcept_refl (c : BioCoreState) (changed : List Reg) :
    RegsPreservedExcept c c changed := fun _ _ _ => rfl

theorem regsPreservedExcept_trans {c₀ c₁ c₂ : BioCoreState} {ch₁ ch₂ ch : List Reg}
    (h1 : RegsPreservedExcept c₀ c₁ ch₁) (h2 : RegsPreservedExcept c₁ c₂ ch₂)
    (hs1 : ∀ r ∈ ch₁, r ∈ ch) (hs2 : ∀ r ∈ ch₂, r ∈ ch) :
    RegsPreservedExcept c₀ c₂ ch := fun r hr hni =>
  (h2 r hr (fun hm => hni (hs2 r hm))).trans (h1 r hr (fun hm => hni (hs1 r hm)))

theorem regsPreservedExcept_get {c c' : BioCoreState} {ch : List Reg}
    (h : RegsPreservedExcept c c' ch) (r : Reg) (hr : r.toNat < 16) (hni : r ∉ ch) :
    c'.regs.get r = c.regs.get r := h r hr hni

/-- 3-bank ring shift step (`0 → 7 → 14 → 0`). -/
def nextBank (sh : Nat) : Nat :=
  if sh + 7 < 21 then sh + 7 else 0

theorem nextBank_valid {sh : Nat} (h : sh = 0 ∨ sh = 7 ∨ sh = 14) :
    nextBank sh = 0 ∨ nextBank sh = 7 ∨ nextBank sh = 14 := by
  rcases h with rfl | rfl | rfl <;> decide

theorem extractLsb_wordIdx {a : BitVec 32} (_h : a.toNat < 0x1000) :
    a.extractLsb' 2 10 = BitVec.ofNat 10 (a.toNat / 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]

theorem imemReadWord_writeWord_same (im : Imem) (w : BitVec 10) (v : BitVec 32) :
    (im.writeWord w v).readWord w = v := by
  simp [WordMem.readWord, WordMem.writeWord]

theorem imemReadWord_writeWord_ne (im : Imem) {w₁ w₂ : BitVec 10} (h : w₁ ≠ w₂) (v : BitVec 32) :
    (im.writeWord w₁ v).readWord w₂ = im.readWord w₂ := by
  simp [WordMem.readWord, WordMem.writeWord, List.lookup, beq_false_of_ne (Ne.symm h)]

theorem imemAgreeOutside_writeWord_in {im : Imem} {a : BitVec 32} {v : BitVec 32} {lo hi : Nat}
    (hlt : a.toNat < 0x1000) (hin : lo ≤ a.toNat / 4 ∧ a.toNat / 4 < hi) :
    imemAgreeOutside im (im.writeWord (a.extractLsb' 2 10) v) lo hi := by
  intro w hw hdisj
  rw [extractLsb_wordIdx hlt]
  apply imemReadWord_writeWord_ne
  intro heq
  have h1 := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hw] at h1
  omega

theorem imemAgreeOutside_trans' {im₀ im₁ im₂ : Imem} {lo hi : Nat}
    (h1 : imemAgreeOutside im₀ im₁ lo hi) (h2 : imemAgreeOutside im₁ im₂ lo hi) :
    imemAgreeOutside im₀ im₂ lo hi :=
  fun w hw hd => (h2 w hw hd).trans (h1 w hw hd)

theorem imemAgreeOutside_mono {im₀ im₁ : Imem} {lo₁ hi₁ lo₂ hi₂ : Nat}
    (h : imemAgreeOutside im₀ im₁ lo₁ hi₁) (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    imemAgreeOutside im₀ im₁ lo₂ hi₂ :=
  fun w hw hd => h w hw (by omega)

theorem imemReadWords_cons (im : Imem) (addr : BitVec 32) (n : Nat) :
    imemReadWords im addr (n + 1) =
      im.readWord (BitVec.ofNat 10 (addr.toNat / 4)) :: imemReadWords im (addr + 4#32) n := rfl

theorem bv32_add_const_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem bv32_ofNat_add {a b : Nat} (_h : a + b < 2 ^ 32) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv32_add_zero_i64 (p : BitVec 32) :
    p + (0 : Int64).toBitVec.setWidth 32 = p := by
  rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]

private theorem i64_neg1_w32 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := rfl
private theorem i64_neg12_w32 : (-12 : Int64).toBitVec.setWidth 32 = 0xfffffff4#32 := rfl

private theorem bv32_succ_add_neg1 {k : Nat} (_hk : k < 2 ^ 32) :
    BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  rw [i64_neg1_w32]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change ((k + 1) % 2 ^ 32 + 4294967295) % 2 ^ 32 = k % 2 ^ 32
  omega

private theorem bv32_add_neg12_even {basePc : Nat} (hfit : basePc + 18 < 0x1000)
    (hev : basePc % 2 = 0) :
    (BitVec.ofNat 32 (basePc + 14) + (-12 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (basePc + 2) := by
  have h1 : BitVec.ofNat 32 (basePc + 14) + (-12 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (basePc + 2) := by
    rw [i64_neg12_w32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change ((basePc + 14) % 2 ^ 32 + 4294967284) % 2 ^ 32 = (basePc + 2) % 2 ^ 32
    omega
  rw [h1]
  exact bv32_even_and_not1 (by omega) (by omega)

private theorem bv32_ofNat_succ_ne_zero {m : Nat} (hm : m + 1 < 2 ^ 32) :
    BitVec.ofNat 32 (m + 1) ≠ 0#32 := fun h => by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl] at h1
  omega

private theorem bv32_ofNat_succ_bne_zero {m : Nat} (hm : m + 1 < 2 ^ 32) :
    (BitVec.ofNat 32 (m + 1) != 0#32) = true :=
  bne_iff_ne.mpr (bv32_ofNat_succ_ne_zero hm)

/-- Linear-time single-step `CoreObsIoExec` for one `MiniOp4` inside a decoded `SLBlock4`,
avoiding exponential `evalSLBlock4` `let`-duplication! -/
theorem decodeSLBlock4_cons_split {cid : CoreId} {pc n : Nat} {op : MiniOp4} {sz : Nat}
    {rest : List (Nat × MiniOp4 × Nat)}
    (h : decodeSLBlock4 cid pc (n + 1) = some ((pc, op, sz) :: rest)) :
    decodeMini4At cid pc = some (op, sz) ∧ decodeSLBlock4 cid (pc + sz) n = some rest := by
  unfold decodeSLBlock4 at h
  cases h1 : decodeMini4At cid pc with
  | none => rw [h1] at h; cases h
  | some p =>
    rcases p with ⟨op', sz'⟩
    rw [h1] at h
    dsimp only at h
    cases h2 : decodeSLBlock4 cid (pc + sz') n with
    | none => rw [h2] at h; cases h
    | some r' =>
      rw [h2] at h
      dsimp only at h
      cases h
      exact ⟨rfl, h2⟩

/-- Single-step `CoreObsIoExec` for a decoded `MiniOp4` with explicit post-state equality. -/
theorem stepMini4_exec {cid : CoreId} {pc : Nat} {op : MiniOp4} {sz : Nat}
    (hdec : decodeMini4At cid pc = some (op, sz))
    {c c' : BioCoreState} {im im' : Imem} {pops pops' : List (BitVec 32)} {st : CoreStepSpec}
    (hload : coreImemLoaded cid im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : Mini4Pre cid op c pops)
    (heq : execMini4 op sz c im pops = (c', im', pops', st)) :
    CoreObsIoExec cid [st] (fun c0 im0 => c0 = c ∧ im0 = im) (fun c0 im0 => c0 = c' ∧ im0 = im') ∧
    coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
    c'.pc = BitVec.ofNat 32 (pc + sz) := by
  have h := coreObsIoExec_of_decodeMini4At hdec c im pops hload hnt hnp hpc hpre
  rw [heq] at h
  exact h

private theorem setSReg_a0 (c : BioCoreState) (v : BitVec 32) :
    setSReg c .a0 v = { c with regs := { c.regs with X10 := v } } := rfl
private theorem setSReg_a3 (c : BioCoreState) (v : BitVec 32) :
    setSReg c .a3 v = { c with regs := { c.regs with X13 := v } } := rfl
private theorem setSReg_a4 (c : BioCoreState) (v : BitVec 32) :
    setSReg c .a4 v = { c with regs := { c.regs with X14 := v } } := rfl
private theorem setSReg_x27 (c : BioCoreState) (v : BitVec 32) :
    setSReg c .x27 v = { c with eventMask := v } := rfl

private theorem bioRegs_get_set_a0 (regs : BioRegs) (v : BitVec 32) :
    ({ regs with X10 := v } : BioRegs).get .a0 = v := rfl
private theorem bioRegs_get_set_a3 (regs : BioRegs) (v : BitVec 32) :
    ({ regs with X13 := v } : BioRegs).get .a3 = v := rfl
private theorem bioRegs_get_set_a4 (regs : BioRegs) (v : BitVec 32) :
    ({ regs with X14 := v } : BioRegs).get .a4 = v := rfl

private theorem regsPreserved_set_a0 (c : BioCoreState) (pc' v : BitVec 32) (ch : List Reg)
    (hm : .a0 ∈ ch) :
    RegsPreservedExcept c { c with pc := pc', regs := { c.regs with X10 := v } } ch := by
  intro r hr hni; cases r <;> first | rfl | exact absurd hm hni | (simp [Reg.toNat] at hr)

private theorem regsPreserved_set_a3 (c : BioCoreState) (pc' v : BitVec 32) (ch : List Reg)
    (hm : .a3 ∈ ch) :
    RegsPreservedExcept c { c with pc := pc', regs := { c.regs with X13 := v } } ch := by
  intro r hr hni; cases r <;> first | rfl | exact absurd hm hni | (simp [Reg.toNat] at hr)

private theorem regsPreserved_set_a4 (c : BioCoreState) (pc' v : BitVec 32) (ch : List Reg)
    (hm : .a4 ∈ ch) :
    RegsPreservedExcept c { c with pc := pc', regs := { c.regs with X14 := v } } ch := by
  intro r hr hni; cases r <;> first | rfl | exact absurd hm hni | (simp [Reg.toNat] at hr)

private theorem regsPreserved_set_a0_a3_a4 (c : BioCoreState) (pc' v10 v13 v14 : BitVec 32) :
    RegsPreservedExcept c
      { c with
        pc := pc'
        regs := { c.regs with X10 := v10, X13 := v13, X14 := v14 } }
      [.a0, .a3, .a4] := by
  intro r hr hni
  cases r <;> first | rfl | (simp only [Reg.toNat] at hr; omega) |
    (simp only [Reg.a0, Reg.a3, Reg.a4, List.mem_cons, true_or, or_true, not_true_eq_false] at hni)

/-! ## 2. `push8` & `pop8` (All 21 Compact 2×-Unrolled 8-Word FIFO Subroutines) -/

/-- Exact 6-op loop body of `DEF_PUSH8` at `basePc + 2`. -/
def push8BodyOps (basePc : Nat) (fid : FifoId) : List (Nat × MiniOp4 × Nat) :=
  [(basePc + 2, .lw .a4 .a0 0, 2),
   (basePc + 4, .fifoPush fid .a4, 2),
   (basePc + 6, .lw .a4 .a0 4, 2),
   (basePc + 8, .fifoPush fid .a4, 2),
   (basePc + 10, .imm .addi .a0 .a0 8, 2),
   (basePc + 12, .imm .addi .a3 .a3 (-1), 2)]

/-- Public/data trace of `k` remaining iterations of `DEF_PUSH8` loop. -/
def push8LoopTrace (basePc : Nat) (fid : FifoId) (ptr : BitVec 32) :
    Nat → List (BitVec 32) → List CoreStepSpec
  | 0, _ => []
  | k + 1, w0 :: w1 :: rest =>
    [(BitVec.ofNat 32 (basePc + 2), some (false, ptr, 4), .pure),
     (BitVec.ofNat 32 (basePc + 4), none, .fifoPush fid w0),
     (BitVec.ofNat 32 (basePc + 6), some (false, ptr + 4#32, 4), .pure),
     (BitVec.ofNat 32 (basePc + 8), none, .fifoPush fid w1),
     (BitVec.ofNat 32 (basePc + 10), none, .pure),
     (BitVec.ofNat 32 (basePc + 12), none, .pure),
     (BitVec.ofNat 32 (basePc + 14), none, .pure)] ++
    push8LoopTrace basePc fid (ptr + 8#32) k rest
  | _ + 1, _ => []

/-- Full trace of `DEF_PUSH8` pushing 8 words `ws` from `ptr` to `fid`. -/
def push8Trace (basePc : Nat) (fid : FifoId) (ptr : BitVec 32) (ws : List (BitVec 32)) :
    List CoreStepSpec :=
  (BitVec.ofNat 32 basePc, none, .pure) ::
  push8LoopTrace basePc fid ptr 4 ws ++
  [(BitVec.ofNat 32 (basePc + 16), none, .pure)]

private theorem push8LoopTrace_zero (basePc : Nat) (fid : FifoId) (ptr : BitVec 32)
    (ws : List (BitVec 32)) : push8LoopTrace basePc fid ptr 0 ws = [] := rfl

private theorem push8LoopTrace_succ (basePc : Nat) (fid : FifoId) (ptr : BitVec 32)
    (k : Nat) (w0 w1 : BitVec 32) (rest : List (BitVec 32)) :
    push8LoopTrace basePc fid ptr (k + 1) (w0 :: w1 :: rest) =
      [(BitVec.ofNat 32 (basePc + 2), some (false, ptr, 4), .pure),
       (BitVec.ofNat 32 (basePc + 4), none, .fifoPush fid w0),
       (BitVec.ofNat 32 (basePc + 6), some (false, ptr + 4#32, 4), .pure),
       (BitVec.ofNat 32 (basePc + 8), none, .fifoPush fid w1),
       (BitVec.ofNat 32 (basePc + 10), none, .pure),
       (BitVec.ofNat 32 (basePc + 12), none, .pure),
       (BitVec.ofNat 32 (basePc + 14), none, .pure)] ++
      push8LoopTrace basePc fid (ptr + 8#32) k rest := rfl

theorem push8_exec {cid : CoreId} {fid : FifoId} {basePc : Nat}
    (hpro : decodeMini4At cid basePc = some (.imm .addi .a3 .x0 4, 2))
    (hbody : decodeSLBlock4 cid (basePc + 2) 6 = some (push8BodyOps basePc fid))
    (hbr : checkBranchAt cid (basePc + 14) 1 .a3 .x0 (-12) 2 = true)
    (hret : checkRetAt cid (basePc + 16) 2 = true)
    (hfitPc : basePc + 18 < 0x1000) (hevPc : basePc % 2 = 0)
    {c₀ : BioCoreState} {im₀ : Imem} {ptr ra : BitVec 32}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 basePc) (ha0 : c₀.regs.get .a0 = ptr)
    (hra : c₀.regs.get .ra = ra)
    (hptr : isLocalWordAddr ptr ∧ ptr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec cid (push8Trace basePc fid ptr (imemReadWords im₀ ptr 8))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a0, .a3, .a4]) := by
  rcases decodeSLBlock4_cons_split hbody with ⟨hd1, hb1⟩
  rcases decodeSLBlock4_cons_split hb1 with ⟨hd2, hb2⟩
  rcases decodeSLBlock4_cons_split hb2 with ⟨hd3, hb3⟩
  rcases decodeSLBlock4_cons_split hb3 with ⟨hd4, hb4⟩
  rcases decodeSLBlock4_cons_split hb4 with ⟨hd5, hb5⟩
  rcases decodeSLBlock4_cons_split hb5 with ⟨hd6, _⟩
  have hloop : ∀ (k : Nat) (p : BitVec 32) (c : BioCoreState),
      1 ≤ k → k ≤ 4 →
      c.trapped = false → c.pendingWb = none → c.pc = BitVec.ofNat 32 (basePc + 2) →
      c.regs.get .a0 = p → c.regs.get .a3 = BitVec.ofNat 32 k →
      isLocalWordAddr p → p.toNat + 8 * k ≤ 0x1000 →
      CoreObsIoExec cid (push8LoopTrace basePc fid p k (imemReadWords im₀ p (2 * k)))
        (fun c1 im1 => c1 = c ∧ im1 = im₀)
        (fun c' im' =>
          im' = im₀ ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = BitVec.ofNat 32 (basePc + 16) ∧
          RegsPreservedExcept c c' [.a0, .a3, .a4]) := by
    intro k
    induction k with
    | zero => intro _ _ h1; omega
    | succ k' ih =>
      intro p c _ hk4 hntC hnpC hpcC ha0C ha3C hpAl hpFit
      have hp4Al : isLocalWordAddr (p + 4#32) := by
        have := bv32_add_const_toNat (a := p) (k := 4) (by omega)
        exact ⟨by omega, by have := hpAl.2; omega⟩
      have h0 : p + (0 : Int64).toBitVec.setWidth 32 = p := bv32_add_zero_i64 p
      have h4 : p + (4 : Int64).toBitVec.setWidth 32 = p + 4#32 := rfl
      have hsub1 : BitVec.ofNat 32 (k' + 1) + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 k' :=
        bv32_succ_add_neg1 (by omega)
      let w0 := im₀.readWord (BitVec.ofNat 10 (p.toNat / 4))
      let w1 := im₀.readWord (BitVec.ofNat 10 ((p + 4#32).toNat / 4))
      have hcomb : CoreObsIoExec cid
          [(BitVec.ofNat 32 (basePc + 2), some (false, p, 4), .pure),
           (BitVec.ofNat 32 (basePc + 4), none, .fifoPush fid w0),
           (BitVec.ofNat 32 (basePc + 6), some (false, p + 4#32, 4), .pure),
           (BitVec.ofNat 32 (basePc + 8), none, .fifoPush fid w1),
           (BitVec.ofNat 32 (basePc + 10), none, .pure),
           (BitVec.ofNat 32 (basePc + 12), none, .pure),
           (BitVec.ofNat 32 (basePc + 14), none, .pure)]
          (fun c1 im1 => c1 = c ∧ im1 = im₀)
          (fun c7 im7 =>
            im7 = im₀ ∧ c7.trapped = false ∧ c7.pendingWb = none ∧
            c7.pc = (if k' =
              0 then BitVec.ofNat 32 (basePc + 16) else BitVec.ofNat 32 (basePc + 2)) ∧
            c7.regs.get .a0 = p + 8#32 ∧ c7.regs.get .a3 = BitVec.ofNat 32 k' ∧
            RegsPreservedExcept c c7 [.a0, .a3, .a4]) := by
        let c1 := { c with pc := BitVec.ofNat 32 (basePc + 4), regs := { c.regs with X14 := w0 } }
        let c2 := { c with pc := BitVec.ofNat 32 (basePc + 6), regs := { c.regs with X14 := w0 } }
        let c3 := { c with pc := BitVec.ofNat 32 (basePc + 8), regs := { c.regs with X14 := w1 } }
        let c4 := { c with pc := BitVec.ofNat 32 (basePc + 10), regs := { c.regs with X14 := w1 } }
        let c5 :=
          { c with
            pc := BitVec.ofNat 32 (basePc + 12)
            regs := { c.regs with X10 := p + 8#32, X14 := w1 } }
        let c6 :=
          { c with
            pc := BitVec.ofNat 32 (basePc + 14)
            regs := { c.regs with X10 := p + 8#32, X13 := BitVec.ofNat 32 k', X14 := w1 } }
        have hs1 := stepMini4_exec hd1 hload hntC hnpC hpcC
          (by simp only [Mini4Pre, getSReg, ha0C, h0]; exact hpAl)
          (c' := c1) (im' := im₀) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 2), some (false, p, 4), .pure)) (by
            simp only [execMini4, mini4MemAccess, getSReg, setSReg_a4, ha0C, h0, hpcC,
              extractLsb_wordIdx hpAl.1, bv32_ofNat_add (by omega : basePc + 2 + 2 < 2 ^ 32)]
            rfl)
        have hs2 := stepMini4_exec hd2 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 rfl trivial
          (c' := c2) (im' := im₀) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 4), none, .fifoPush fid w0)) (by
            simp only [execMini4, mini4MemAccess, getSReg, c1, c2, bioRegs_get_set_a4,
              bv32_ofNat_add (by omega : basePc + 4 + 2 < 2 ^ 32)])
        have hs3 := stepMini4_exec hd3 hs2.2.1 hs2.2.2.1 hs2.2.2.2.1 rfl
          (by
            have ha02 : getSReg c2 .a0 = p := ha0C
            simp only [Mini4Pre, ha02, h4]; exact hp4Al)
          (c' := c3) (im' := im₀) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 6), some (false, p + 4#32, 4), .pure)) (by
            have ha02 : getSReg c2 .a0 = p := ha0C
            simp only [execMini4, mini4MemAccess, setSReg_a4, ha02, h4, c2, c3,
              extractLsb_wordIdx hp4Al.1, bv32_ofNat_add (by omega : basePc + 6 + 2 < 2 ^ 32)]
            rfl)
        have hs4 := stepMini4_exec hd4 hs3.2.1 hs3.2.2.1 hs3.2.2.2.1 rfl trivial
          (c' := c4) (im' := im₀) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 8), none, .fifoPush fid w1)) (by
            simp only [execMini4, mini4MemAccess, getSReg, c3, c4, bioRegs_get_set_a4,
              bv32_ofNat_add (by omega : basePc + 8 + 2 < 2 ^ 32)])
        have hs5 := stepMini4_exec hd5 hs4.2.1 hs4.2.2.1 hs4.2.2.2.1 rfl trivial
          (c' := c5) (im' := im₀) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 10), none, .pure)) (by
            have ha04 : getSReg c4 .a0 = p := ha0C
            simp only [execMini4, mini4MemAccess, evalImmOp4, setSReg_a0, ha04, c4, c5,
              show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
              bv32_ofNat_add (by omega : basePc + 10 + 2 < 2 ^ 32)])
        have hs6 := stepMini4_exec hd6 hs5.2.1 hs5.2.2.1 hs5.2.2.2.1 rfl trivial
          (c' := c6) (im' := im₀) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 12), none, .pure)) (by
            have ha35 : getSReg c5 .a3 = BitVec.ofNat 32 (k' + 1) := ha3C
            simp only [execMini4, mini4MemAccess, evalImmOp4, setSReg_a3, ha35, hsub1, c5, c6,
              bv32_ofNat_add (by omega : basePc + 12 + 2 < 2 ^ 32)])
        have hpres6 : RegsPreservedExcept c c6 [.a0, .a3, .a4] :=
          regsPreserved_set_a0_a3_a4 c (BitVec.ofNat 32 (basePc + 14)) (p +
            8#32) (BitVec.ofNat 32 k') w1
        have hbrStep := coreObsIoExec_branch hbr
          (P := fun cx imx => cx = c6 ∧ imx = im₀)
          (Q := fun c7 im7 =>
            im7 = im₀ ∧ c7.trapped = false ∧ c7.pendingWb = none ∧
            c7.pc = (if k' =
              0 then BitVec.ofNat 32 (basePc + 16) else BitVec.ofNat 32 (basePc + 2)) ∧
            c7.regs.get .a0 = p + 8#32 ∧ c7.regs.get .a3 = BitVec.ofNat 32 k' ∧
            RegsPreservedExcept c c7 [.a0, .a3, .a4])
          (fun cx imx ⟨hcx, himx⟩ => by
            subst hcx himx
            have hbrCond : evalBrCond 1 (getSReg c6 .a3) (getSReg c6 .x0) = decide (k' ≠ 0) := by
              change (BitVec.ofNat 32 k' != 0#32) = decide (k' ≠ 0)
              cases k' with
              | zero => decide
              | succ m =>
                rw [bv32_ofNat_succ_bne_zero (by omega)]
                rfl
            have htgt := bv32_add_neg12_even hfitPc hevPc
            have hfall : (BitVec.ofNat 32 (basePc + 14) + 2#32) &&& ~~~1#32 =
                BitVec.ofNat 32 (basePc + 16) := by
              rw [bv32_ofNat_add (by omega : basePc + 14 + 2 < 2 ^ 32)]
              exact bv32_even_and_not1 (by omega) (by omega)
            refine ⟨hload, rfl, hntC, hnpC, rfl, hntC, hnpC, ?_, rfl, rfl, hpres6⟩
            rw [hbrCond, htgt, hfall]; cases k' <;> rfl)
        simpa only [List.cons_append, List.nil_append] using
          (((((hs1.1.trans hs2.1).trans hs3.1).trans hs4.1).trans hs5.1).trans hs6.1).trans hbrStep
      have hwords : imemReadWords im₀ p (2 * (k' + 1)) =
          w0 :: w1 :: imemReadWords im₀ (p + 8#32) (2 * k') := by
        rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, imemReadWords_cons, imemReadWords_cons,
          BitVec.add_assoc, show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl]
      rw [hwords, push8LoopTrace_succ]
      clear hsub1 h0 h4 hp4Al hwords
      cases k' with
      | zero =>
        rw [push8LoopTrace_zero, List.append_nil]
        exact hcomb.conseq (fun _ _ h => h) fun c7 im7 h7 =>
          ⟨h7.1, h7.2.1, h7.2.2.1, by simp only [↓reduceIte] at h7; exact h7.2.2.2.1,
            h7.2.2.2.2.2.2⟩
      | succ k'' =>
        have hp8Al : isLocalWordAddr (p + 8#32) := by
          have := bv32_add_const_toNat (a := p) (k := 8) (by omega)
          exact ⟨by omega, by have := hpAl.2; omega⟩
        have hp8Fit : (p + 8#32).toNat + 8 * (k'' + 1) ≤ 0x1000 := by
          have := bv32_add_const_toNat (a := p) (k := 8) (by omega); omega
        refine hcomb.trans (CoreObsIoExec.bind_state fun c7 im7 h7 => ?_)
        rcases h7 with ⟨rfl, hnt7, hnp7, hpc7, ha07, ha37, hpres7⟩
        have hpc7' : c7.pc = BitVec.ofNat 32 (basePc + 2) := by
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc7; exact hpc7
        refine (ih (p +
          8#32) c7 (by omega) (by omega) hnt7 hnp7 hpc7' ha07 ha37 hp8Al hp8Fit).conseq
          (fun _ _ h => h) fun cF imF ⟨rfl, hntF, hnpF, hpcF, hpresF⟩ =>
          ⟨rfl, hntF, hnpF, hpcF,
            regsPreservedExcept_trans hpres7 hpresF (fun _ h => h) (fun _ h => h)⟩
  let cPro := { c₀ with pc := BitVec.ofNat 32 (basePc + 2), regs := { c₀.regs with X13 := 4#32 } }
  have hsPro := stepMini4_exec hpro hload hnt hnp hpc trivial
    (c' := cPro) (im' := im₀) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 basePc, none, .pure)) (by
      simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a3, hpc,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        bv32_ofNat_add (by omega : basePc + 2 < 2 ^ 32)]
      rfl)
  have hpresPro := regsPreserved_set_a3 c₀ (BitVec.ofNat 32 (basePc + 2)) 4#32 [.a0, .a3, .a4]
    (by simp only [List.mem_cons, true_or, or_true])
  have hstepLoop := hloop 4 ptr cPro (by decide) (by decide) hnt hnp rfl ha0 rfl hptr.1 hptr.2
  have hstepRet := coreObsIoExec_ret hret
    (P := fun c' im' =>
      im' = im₀ ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = BitVec.ofNat 32 (basePc + 16) ∧ RegsPreservedExcept c₀ c' [.a0, .a3, .a4])
    (Q := fun c' im' =>
      im' = im₀ ∧ coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a0, .a3, .a4])
    (fun c1 im1 h_pt => by
      rcases h_pt with ⟨him1, hnt1, hnp1, hpc1, hpres1⟩
      subst him1
      have hra1 : c1.regs.X1 = ra :=
        (hpres1 .ra (by decide) (by simp only [Reg.ra, Reg.a0, Reg.a3, Reg.a4, List.mem_cons,
          List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true])).trans hra
      exact ⟨hload, hpc1, hnt1, hnp1, rfl, hload, hnt1, hnp1, by rw [hra1], hpres1⟩)
  have hall := (hsPro.1.trans (hstepLoop.conseq (fun _ _ h => h) fun c1 im1 ⟨him1, hnt1, hnp1, hpc1,
    hpres1⟩ =>
    ⟨him1, hnt1, hnp1, hpc1,
      regsPreservedExcept_trans hpresPro hpres1 (fun _ h => h) (fun _ h => h)⟩)).trans hstepRet
  simpa only [push8Trace, List.cons_append, List.nil_append] using hall

/-- Exact 6-op loop body of `DEF_POP8` at `basePc + 2`. -/
noncomputable def pop8BodyOps (basePc : Nat) (fid : FifoId) : List (Nat × MiniOp4 × Nat) :=
  [(basePc + 2, .fifoPop .a4 fid, 2),
   (basePc + 4, .sw .a4 .a0 0, 2),
   (basePc + 6, .fifoPop .a4 fid, 2),
   (basePc + 8, .sw .a4 .a0 4, 2),
   (basePc + 10, .imm .addi .a0 .a0 8, 2),
   (basePc + 12, .imm .addi .a3 .a3 (-1), 2)]

/-- Public/data trace of `k` remaining iterations of `DEF_POP8` loop. -/
def pop8LoopTrace (basePc : Nat) (fid : FifoId) (ptr : BitVec 32) :
    Nat → List (BitVec 32) → List CoreStepSpec
  | 0, _ => []
  | k + 1, w0 :: w1 :: rest =>
    [(BitVec.ofNat 32 (basePc + 2), none, .fifoPop fid w0),
     (BitVec.ofNat 32 (basePc + 4), some (true, ptr, 4), .pure),
     (BitVec.ofNat 32 (basePc + 6), none, .fifoPop fid w1),
     (BitVec.ofNat 32 (basePc + 8), some (true, ptr + 4#32, 4), .pure),
     (BitVec.ofNat 32 (basePc + 10), none, .pure),
     (BitVec.ofNat 32 (basePc + 12), none, .pure),
     (BitVec.ofNat 32 (basePc + 14), none, .pure)] ++
    pop8LoopTrace basePc fid (ptr + 8#32) k rest
  | _ + 1, _ => []

/-- Full trace of `DEF_POP8` popping 8 words `ws` from `fid` into `ptr`. -/
def pop8Trace (basePc : Nat) (fid : FifoId) (ptr : BitVec 32) (ws : List (BitVec 32)) :
    List CoreStepSpec :=
  (BitVec.ofNat 32 basePc, none, .pure) ::
  pop8LoopTrace basePc fid ptr 4 ws ++
  [(BitVec.ofNat 32 (basePc + 16), none, .pure)]

private theorem pop8LoopTrace_zero (basePc : Nat) (fid : FifoId) (ptr : BitVec 32)
    (ws : List (BitVec 32)) : pop8LoopTrace basePc fid ptr 0 ws = [] := rfl

private theorem pop8LoopTrace_succ (basePc : Nat) (fid : FifoId) (ptr : BitVec 32)
    (k : Nat) (w0 w1 : BitVec 32) (rest : List (BitVec 32)) :
    pop8LoopTrace basePc fid ptr (k + 1) (w0 :: w1 :: rest) =
      [(BitVec.ofNat 32 (basePc + 2), none, .fifoPop fid w0),
       (BitVec.ofNat 32 (basePc + 4), some (true, ptr, 4), .pure),
       (BitVec.ofNat 32 (basePc + 6), none, .fifoPop fid w1),
       (BitVec.ofNat 32 (basePc + 8), some (true, ptr + 4#32, 4), .pure),
       (BitVec.ofNat 32 (basePc + 10), none, .pure),
       (BitVec.ofNat 32 (basePc + 12), none, .pure),
       (BitVec.ofNat 32 (basePc + 14), none, .pure)] ++
      pop8LoopTrace basePc fid (ptr + 8#32) k rest := rfl

theorem pop8_exec {cid : CoreId} {fid : FifoId} {basePc : Nat}
    (hpro : decodeMini4At cid basePc = some (.imm .addi .a3 .x0 4, 2))
    (hbody : decodeSLBlock4 cid (basePc + 2) 6 = some (pop8BodyOps basePc fid))
    (hbr : checkBranchAt cid (basePc + 14) 1 .a3 .x0 (-12) 2 = true)
    (hret : checkRetAt cid (basePc + 16) 2 = true)
    (hfitPc : basePc + 18 < 0x1000) (hevPc : basePc % 2 = 0)
    {c₀ : BioCoreState} {im₀ : Imem} {ptr ra : BitVec 32} {ws : List (BitVec 32)}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 basePc) (ha0 : c₀.regs.get .a0 = ptr)
    (hra : c₀.regs.get .ra = ra) (hws : ws.length = 8)
    (hptr : isCoreStackAddr cid ptr ∧ ptr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec cid (pop8Trace basePc fid ptr ws)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a0, .a3, .a4] ∧
        imemReadWords im' ptr 8 = ws ∧
        imemAgreeOutside im₀ im' (ptr.toNat / 4) (ptr.toNat / 4 + 8)) := by
  rcases decodeSLBlock4_cons_split hbody with ⟨hd1, hb1⟩
  rcases decodeSLBlock4_cons_split hb1 with ⟨hd2, hb2⟩
  rcases decodeSLBlock4_cons_split hb2 with ⟨hd3, hb3⟩
  rcases decodeSLBlock4_cons_split hb3 with ⟨hd4, hb4⟩
  rcases decodeSLBlock4_cons_split hb4 with ⟨hd5, hb5⟩
  rcases decodeSLBlock4_cons_split hb5 with ⟨hd6, _⟩
  have hloop : ∀ (k : Nat) (p : BitVec 32) (xs : List (BitVec 32)) (c : BioCoreState) (im : Imem),
      1 ≤ k → k ≤ 4 → xs.length = 2 * k →
      coreImemLoaded cid im → c.trapped = false → c.pendingWb = none →
      c.pc = BitVec.ofNat 32 (basePc + 2) →
      c.regs.get .a0 = p → c.regs.get .a3 = BitVec.ofNat 32 k →
      isCoreStackAddr cid p → p.toNat + 8 * k ≤ 0x1000 →
      CoreObsIoExec cid (pop8LoopTrace basePc fid p k xs)
        (fun c1 im1 => c1 = c ∧ im1 = im)
        (fun c' im' =>
          coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = BitVec.ofNat 32 (basePc + 16) ∧
          RegsPreservedExcept c c' [.a0, .a3, .a4] ∧
          imemReadWords im' p (2 * k) = xs ∧
          imemAgreeOutside im im' (p.toNat / 4) (p.toNat / 4 + 2 * k)) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ h1; omega
    | succ k' ih =>
      intro p xs c im _ hk4 hxsLen hldC hntC hnpC hpcC ha0C ha3C hpStk hpFit
      rcases xs with _ | ⟨w0, _ | ⟨w1, rest⟩⟩
      · simp only [List.length_nil] at hxsLen; omega
      · simp only [List.length_cons, List.length_nil] at hxsLen; omega
      · have hrestLen : rest.length = 2 * k' := by simp only [List.length_cons] at hxsLen; omega
        have h0 : p + (0 : Int64).toBitVec.setWidth 32 = p := bv32_add_zero_i64 p
        have h4 : p + (4 : Int64).toBitVec.setWidth 32 = p + 4#32 := rfl
        have hp4Stk : isCoreStackAddr cid (p + 4#32) := by
          have := bv32_add_const_toNat (a := p) (k := 4) (by omega)
          exact ⟨by have := hpStk.1; omega, by omega, by have := hpStk.2.2; omega⟩
        have hsub1 : BitVec.ofNat 32 (k' + 1) + (-1 : Int64).toBitVec.setWidth 32 =
          BitVec.ofNat 32 k' :=
          bv32_succ_add_neg1 (by omega)
        let im1a := im.writeWord (p.extractLsb' 2 10) w0
        let im1 := im1a.writeWord ((p + 4#32).extractLsb' 2 10) w1
        have hag1 : imemAgreeOutside im im1 (p.toNat / 4) (p.toNat / 4 + 2) :=
          imemAgreeOutside_trans'
            (imemAgreeOutside_writeWord_in hpStk.2.1 (by omega))
            (imemAgreeOutside_writeWord_in hp4Stk.2.1
              (by have := bv32_add_const_toNat (a := p) (k := 4) (by omega); omega))
        have hr0 : im1.readWord (BitVec.ofNat 10 (p.toNat / 4)) = w0 := by
          unfold im1 im1a
          rw [extractLsb_wordIdx hp4Stk.2.1, extractLsb_wordIdx hpStk.2.1,
            imemReadWord_writeWord_ne _ (by
              intro h; have h1 := congrArg BitVec.toNat h
              have := bv32_add_const_toNat (a := p) (k := 4) (by omega)
              simp only [BitVec.toNat_ofNat] at h1
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega),
            imemReadWord_writeWord_same]
        have hr1 : im1.readWord (BitVec.ofNat 10 ((p + 4#32).toNat / 4)) = w1 := by
          unfold im1; rw [extractLsb_wordIdx hp4Stk.2.1, imemReadWord_writeWord_same]
        have hcomb : CoreObsIoExec cid
            [(BitVec.ofNat 32 (basePc + 2), none, .fifoPop fid w0),
             (BitVec.ofNat 32 (basePc + 4), some (true, p, 4), .pure),
             (BitVec.ofNat 32 (basePc + 6), none, .fifoPop fid w1),
             (BitVec.ofNat 32 (basePc + 8), some (true, p + 4#32, 4), .pure),
             (BitVec.ofNat 32 (basePc + 10), none, .pure),
             (BitVec.ofNat 32 (basePc + 12), none, .pure),
             (BitVec.ofNat 32 (basePc + 14), none, .pure)]
            (fun c1 im1 => c1 = c ∧ im1 = im)
            (fun c7 im7 =>
              im7 = im1 ∧ coreImemLoaded cid im7 ∧ c7.trapped = false ∧ c7.pendingWb = none ∧
              c7.pc = (if k' =
                0 then BitVec.ofNat 32 (basePc + 16) else BitVec.ofNat 32 (basePc + 2)) ∧
              c7.regs.get .a0 = p + 8#32 ∧ c7.regs.get .a3 = BitVec.ofNat 32 k' ∧
              RegsPreservedExcept c c7 [.a0, .a3, .a4]) := by
          let c1 := { c with pc := BitVec.ofNat 32 (basePc + 4), regs := { c.regs with X14 := w0 } }
          let c2 := { c with pc := BitVec.ofNat 32 (basePc + 6), regs := { c.regs with X14 := w0 } }
          let c3 := { c with pc := BitVec.ofNat 32 (basePc + 8), regs := { c.regs with X14 := w1 } }
          let c4 :=
            { c with
              pc := BitVec.ofNat 32 (basePc + 10)
              regs := { c.regs with X14 := w1 } }
          let c5 :=
            { c with
              pc := BitVec.ofNat 32 (basePc + 12)
              regs := { c.regs with X10 := p + 8#32, X14 := w1 } }
          let c6 :=
            { c with
              pc := BitVec.ofNat 32 (basePc + 14)
              regs := { c.regs with X10 := p + 8#32, X13 := BitVec.ofNat 32 k', X14 := w1 } }
          have hs1 := stepMini4_exec hd1 hldC hntC hnpC hpcC (List.cons_ne_nil _ _)
            (c' := c1) (im' := im) (pops := w0 :: w1 :: rest) (pops' := w1 :: rest)
            (st := (BitVec.ofNat 32 (basePc + 2), none, .fifoPop fid w0)) (by
              simp only [execMini4, mini4MemAccess, setSReg_a4, hpcC, List.headD_cons,
                List.tail_cons,
                bv32_ofNat_add (by omega : basePc + 2 + 2 < 2 ^ 32)]
              rfl)
          have hs2 := stepMini4_exec hd2 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 rfl
            (by
              have ha01 : getSReg c1 .a0 = p := ha0C
              simp only [Mini4Pre, ha01, h0]; exact hpStk)
            (c' := c2) (im' := im1a) (pops := w1 :: rest) (pops' := w1 :: rest)
            (st := (BitVec.ofNat 32 (basePc + 4), some (true, p, 4), .pure)) (by
              have ha01 : getSReg c1 .a0 = p := ha0C
              simp only [execMini4, mini4MemAccess, ha01, h0, c1, c2, im1a,
                show getSReg c1 .a4 = w0 from rfl,
                bv32_ofNat_add (by omega : basePc + 4 + 2 < 2 ^ 32)])
          have hs3 := stepMini4_exec hd3 hs2.2.1 hs2.2.2.1 hs2.2.2.2.1 rfl (List.cons_ne_nil _ _)
            (c' := c3) (im' := im1a) (pops := w1 :: rest) (pops' := rest)
            (st := (BitVec.ofNat 32 (basePc + 6), none, .fifoPop fid w1)) (by
              simp only [execMini4, mini4MemAccess, setSReg_a4, c2, c3, List.headD_cons,
                List.tail_cons,
                bv32_ofNat_add (by omega : basePc + 6 + 2 < 2 ^ 32)])
          have hs4 := stepMini4_exec hd4 hs3.2.1 hs3.2.2.1 hs3.2.2.2.1 rfl
            (by
              have ha03 : getSReg c3 .a0 = p := ha0C
              simp only [Mini4Pre, ha03, h4]; exact hp4Stk)
            (c' := c4) (im' := im1) (pops := rest) (pops' := rest)
            (st := (BitVec.ofNat 32 (basePc + 8), some (true, p + 4#32, 4), .pure)) (by
              have ha03 : getSReg c3 .a0 = p := ha0C
              simp only [execMini4, mini4MemAccess, ha03, h4, c3, c4, im1,
                show getSReg c3 .a4 = w1 from rfl,
                bv32_ofNat_add (by omega : basePc + 8 + 2 < 2 ^ 32)])
          have hs5 := stepMini4_exec hd5 hs4.2.1 hs4.2.2.1 hs4.2.2.2.1 rfl trivial
            (c' := c5) (im' := im1) (pops := rest) (pops' := rest)
            (st := (BitVec.ofNat 32 (basePc + 10), none, .pure)) (by
              have ha04 : getSReg c4 .a0 = p := ha0C
              simp only [execMini4, mini4MemAccess, evalImmOp4, setSReg_a0, ha04, c4, c5,
                show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
                bv32_ofNat_add (by omega : basePc + 10 + 2 < 2 ^ 32)])
          have hs6 := stepMini4_exec hd6 hs5.2.1 hs5.2.2.1 hs5.2.2.2.1 rfl trivial
            (c' := c6) (im' := im1) (pops := rest) (pops' := rest)
            (st := (BitVec.ofNat 32 (basePc + 12), none, .pure)) (by
              have ha35 : getSReg c5 .a3 = BitVec.ofNat 32 (k' + 1) := ha3C
              simp only [execMini4, mini4MemAccess, evalImmOp4, setSReg_a3, ha35, hsub1, c5, c6,
                bv32_ofNat_add (by omega : basePc + 12 + 2 < 2 ^ 32)])
          have hpres6 : RegsPreservedExcept c c6 [.a0, .a3, .a4] :=
            regsPreserved_set_a0_a3_a4 c (BitVec.ofNat 32 (basePc + 14)) (p +
              8#32) (BitVec.ofNat 32 k') w1
          have hbrStep := coreObsIoExec_branch hbr
            (P := fun cx imx => cx = c6 ∧ imx = im1)
            (Q := fun c7 im7 =>
              im7 = im1 ∧ coreImemLoaded cid im7 ∧ c7.trapped = false ∧ c7.pendingWb = none ∧
              c7.pc = (if k' =
                0 then BitVec.ofNat 32 (basePc + 16) else BitVec.ofNat 32 (basePc + 2)) ∧
              c7.regs.get .a0 = p + 8#32 ∧ c7.regs.get .a3 = BitVec.ofNat 32 k' ∧
              RegsPreservedExcept c c7 [.a0, .a3, .a4])
            (fun cx imx ⟨hcx, himx⟩ => by
              subst hcx himx
              have hbrCond : evalBrCond 1 (getSReg c6 .a3) (getSReg c6 .x0) = decide (k' ≠ 0) := by
                change (BitVec.ofNat 32 k' != 0#32) = decide (k' ≠ 0)
                cases k' with
                | zero => decide
                | succ m =>
                  rw [bv32_ofNat_succ_bne_zero (by omega)]
                  rfl
              have htgt := bv32_add_neg12_even hfitPc hevPc
              have hfall : (BitVec.ofNat 32 (basePc + 14) + 2#32) &&& ~~~1#32 =
                  BitVec.ofNat 32 (basePc + 16) := by
                rw [bv32_ofNat_add (by omega : basePc + 14 + 2 < 2 ^ 32)]
                exact bv32_even_and_not1 (by omega) (by omega)
              refine ⟨hs6.2.1, rfl, hntC, hnpC, rfl, hs6.2.1, hntC, hnpC, ?_, rfl, rfl, hpres6⟩
              rw [hbrCond, htgt, hfall]; cases k' <;> rfl)
          simpa only [List.cons_append, List.nil_append] using
            (((((hs1.1.trans hs2.1).trans hs3.1).trans hs4.1).trans hs5.1).trans hs6.1).trans
              hbrStep
        rw [pop8LoopTrace_succ]
        clear hsub1 h0 h4 hp4Stk
        cases k' with
        | zero =>
          cases rest with
          | nil =>
            rw [pop8LoopTrace_zero, List.append_nil]
            refine hcomb.conseq (fun _ _ h => h) fun c7 im7 ⟨rfl, hld7, hnt7, hnp7, hpc7, _, _,
              hpres7⟩ =>
              ⟨hld7, hnt7, hnp7, by simp only [↓reduceIte] at hpc7; exact hpc7, hpres7,
                by simp only [imemReadWords, hr0, hr1], hag1⟩
          | cons _ _ => simp only [List.length_cons] at hrestLen; omega
        | succ k'' =>
          have hp8Stk : isCoreStackAddr cid (p + 8#32) := by
            have := bv32_add_const_toNat (a := p) (k := 8) (by omega)
            exact ⟨by have := hpStk.1; omega, by omega, by have := hpStk.2.2; omega⟩
          have hp8Fit : (p + 8#32).toNat + 8 * (k'' + 1) ≤ 0x1000 := by
            have := bv32_add_const_toNat (a := p) (k := 8) (by omega); omega
          refine hcomb.trans (CoreObsIoExec.bind_state fun c7 im7 h7 => ?_)
          rcases h7 with ⟨rfl, hld7, hnt7, hnp7, hpc7, ha07, ha37, hpres7⟩
          have hpc7' : c7.pc = BitVec.ofNat 32 (basePc + 2) := by
            simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc7; exact hpc7
          refine (ih (p + 8#32) rest c7 im1 (by omega) (by omega) hrestLen hld7 hnt7 hnp7 hpc7'
              ha07 ha37 hp8Stk hp8Fit).conseq (fun _ _ h => h) fun cF imF
              ⟨hldF, hntF, hnpF, hpcF, hpresF, hwF, hagF⟩ => ?_
          have hp8Div : (p + 8#32).toNat / 4 = p.toNat / 4 + 2 := by
            have := bv32_add_const_toNat (a := p) (k := 8) (by omega); omega
          have hp4Div : (p + 4#32).toNat / 4 = p.toNat / 4 + 1 := by
            have := bv32_add_const_toNat (a := p) (k := 4) (by omega); omega
          have hagAll : imemAgreeOutside im imF (p.toNat / 4) (p.toNat / 4 + 2 * (k'' + 2)) :=
            imemAgreeOutside_trans'
              (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by omega))
              (imemAgreeOutside_mono hagF (by omega) (by omega))
          have hwAll : imemReadWords imF p (2 * (k'' + 2)) = w0 :: w1 :: rest := by
            rw [show 2 * (k'' + 2) = (2 * (k'' + 1) + 1) + 1 by omega, imemReadWords_cons,
              imemReadWords_cons, BitVec.add_assoc, show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl,
                hwF]
            rw [hagF (p.toNat / 4) (by omega) (.inl (by omega)), hr0,
              hagF ((p + 4#32).toNat / 4) (by omega) (.inl (by omega)), hr1]
          exact ⟨hldF, hntF, hnpF, hpcF,
            regsPreservedExcept_trans hpres7 hpresF (fun _ h => h) (fun _ h => h), hwAll, hagAll⟩
  let cPro := { c₀ with pc := BitVec.ofNat 32 (basePc + 2), regs := { c₀.regs with X13 := 4#32 } }
  have hsPro := stepMini4_exec hpro hload hnt hnp hpc trivial
    (c' := cPro) (im' := im₀) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 basePc, none, .pure)) (by
      simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a3, hpc,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        bv32_ofNat_add (by omega : basePc + 2 < 2 ^ 32)]
      rfl)
  have hpresPro := regsPreserved_set_a3 c₀ (BitVec.ofNat 32 (basePc + 2)) 4#32 [.a0, .a3, .a4]
    (by simp only [List.mem_cons, true_or, or_true])
  have hstepLoop :=
    hloop 4 ptr ws cPro im₀ (by decide) (by decide) hws hload hnt hnp rfl ha0 rfl hptr.1 hptr.2
  have hstepRet := coreObsIoExec_ret hret
    (P := fun c' im' =>
      coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = BitVec.ofNat 32 (basePc + 16) ∧ RegsPreservedExcept c₀ c' [.a0, .a3, .a4] ∧
      imemReadWords im' ptr 8 = ws ∧
      imemAgreeOutside im₀ im' (ptr.toNat / 4) (ptr.toNat / 4 + 8))
    (Q := fun c' im' =>
      coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a0, .a3, .a4] ∧
      imemReadWords im' ptr 8 = ws ∧
      imemAgreeOutside im₀ im' (ptr.toNat / 4) (ptr.toNat / 4 + 8))
    (fun c1 im1 h_pt => by
      rcases h_pt with ⟨hld1, hnt1, hnp1, hpc1, hpres1, hw1, hag1⟩
      have hra1 : c1.regs.X1 = ra :=
        (hpres1 .ra (by decide) (by simp only [Reg.ra, Reg.a0, Reg.a3, Reg.a4, List.mem_cons,
          List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true])).trans hra
      exact ⟨hld1, hpc1, hnt1, hnp1, hld1, hnt1, hnp1, by rw [hra1], hpres1, hw1, hag1⟩)
  have hall := (hsPro.1.trans (hstepLoop.conseq (fun _ _ h => h)
    fun c1 im1 ⟨hld1, hnt1, hnp1, hpc1, hpres1, hw1, hag1⟩ =>
      ⟨hld1, hnt1, hnp1, hpc1,
        regsPreservedExcept_trans hpresPro hpres1 (fun _ h => h) (fun _ h => h), hw1,
          hag1⟩)).trans hstepRet
  simpa only [pop8Trace, List.cons_append, List.nil_append] using hall

/-! ## 3. Event Helpers (`ev_wait`, `ev_set`) -/

def evWaitTrace (basePc : Nat) (shAddr mask : BitVec 32) : List CoreStepSpec :=
  [(BitVec.ofNat 32 basePc, some (false, shAddr, 4), .pure),
   (BitVec.ofNat 32 (basePc + 2), none, .pure),
   (BitVec.ofNat 32 (basePc + 6), none, .pure),
   (BitVec.ofNat 32 (basePc + 8), none, .evWait mask),
   (BitVec.ofNat 32 (basePc + 10), none, .pure)]

theorem evWait_exec {cid : CoreId} {basePc : Nat} {shOff : Int64}
    (hpre3 : decodeSLBlock4 cid basePc 3 = some
      [(basePc, .lw .a4 .sp shOff, 2),
       (basePc + 2, .bin .sll .a3 .a3 .a4, 4),
       (basePc + 6, .bin .add .x27 .x0 .a3, 2)])
    (hwait : checkEvWaitAt cid (basePc + 8) .a3 2 = true)
    (hret : checkRetAt cid (basePc + 10) 2 = true)
    (hfitPc : basePc + 12 < 0x1000) (hevPc : basePc % 2 = 0)
    {c₀ : BioCoreState} {im₀ : Imem} {sp0 evConst ra : BitVec 32} {sh : Nat}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 basePc) (hsp : c₀.regs.get .sp = sp0)
    (ha3 : c₀.regs.get .a3 = evConst) (hra : c₀.regs.get .ra = ra)
    (hshAl : isLocalWordAddr (sp0 + shOff.toBitVec.setWidth 32))
    (hshVal : im₀.readWord (BitVec.ofNat 10 ((sp0 + shOff.toBitVec.setWidth 32).toNat / 4)) =
      BitVec.ofNat 32 sh)
    (hshLt : sh < 32) (hmaskNz : (evConst <<< sh) ≠ 0#32) :
    CoreObsIoExec cid (evWaitTrace basePc (sp0 + shOff.toBitVec.setWidth 32) (evConst <<< sh))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4]) := by
  rcases decodeSLBlock4_cons_split hpre3 with ⟨hd1, hb1⟩
  rcases decodeSLBlock4_cons_split hb1 with ⟨hd2, hb2⟩
  rcases decodeSLBlock4_cons_split hb2 with ⟨hd3, _⟩
  have hsll : evalBinOp4 .sll evConst (BitVec.ofNat 32 sh) = evConst <<< sh := by
    unfold evalBinOp4
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32),
      Nat.mod_eq_of_lt hshLt]
  let c1 :=
    { c₀ with
      pc := BitVec.ofNat 32 (basePc + 2)
      regs := { c₀.regs with X14 := BitVec.ofNat 32 sh } }
  let c2 :=
    { c1 with
      pc := BitVec.ofNat 32 (basePc + 6)
      regs := { c1.regs with X13 := evConst <<< sh } }
  let c3 := { c2 with pc := BitVec.ofNat 32 (basePc + 8), eventMask := evConst <<< sh }
  have hs1 := stepMini4_exec hd1 hload hnt hnp hpc (by
    simp only [Mini4Pre, getSReg,
      hsp]; exact hshAl)
    (c' := c1) (im' := im₀) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 basePc, some (false, sp0 + shOff.toBitVec.setWidth 32, 4), .pure)) (by
      simp only [execMini4, mini4MemAccess, getSReg, setSReg_a4, hsp, hpc,
        extractLsb_wordIdx hshAl.1, hshVal, bv32_ofNat_add (by omega : basePc + 2 < 2 ^ 32)]
      rfl)
  have hs2 := stepMini4_exec hd2 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 rfl trivial
    (c' := c2) (im' := im₀) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 (basePc + 2), none, .pure)) (by
      have ha31 : getSReg c1 .a3 = evConst := ha3
      simp only [execMini4, mini4MemAccess, ha31, setSReg_a3, c1, c2,
        show getSReg c1 .a4 = BitVec.ofNat 32 sh from rfl, hsll,
        bv32_ofNat_add (by omega : basePc + 2 + 4 < 2 ^ 32)])
  have hs3 := stepMini4_exec hd3 hs2.2.1 hs2.2.2.1 hs2.2.2.2.1 rfl trivial
    (c' := c3) (im' := im₀) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 (basePc + 6), none, .pure)) (by
      simp only [execMini4, mini4MemAccess, evalBinOp4, setSReg_x27, c2, c3,
        show getSReg c2 .x0 = 0#32 from rfl,
        show getSReg c2 .a3 = evConst <<< sh from rfl, BitVec.zero_add,
        bv32_ofNat_add (by omega : basePc + 6 + 2 < 2 ^ 32)])
  have hp10 : (BitVec.ofNat 32 (basePc + 8) + 2#32) &&& ~~~1#32 =
    BitVec.ofNat 32 (basePc + 10) := by
    rw [bv32_ofNat_add (by omega : basePc + 8 + 2 < 2 ^ 32)]
    exact bv32_even_and_not1 (by omega) (by omega)
  have hpres3 : RegsPreservedExcept c₀ c3 [.a3, .a4] :=
    regsPreservedExcept_trans
      (regsPreserved_set_a4 c₀ (BitVec.ofNat 32 (basePc + 2)) (BitVec.ofNat 32 sh) [.a3, .a4]
        (by simp only [List.mem_cons, true_or, or_true]))
      (regsPreserved_set_a3 c1 (BitVec.ofNat 32 (basePc + 6)) (evConst <<< sh) [.a3, .a4]
        (by simp only [List.mem_cons, true_or]))
      (fun _ h => h) (fun _ h => h)
  have hstep2 := coreObsIoExec_evWait hwait hmaskNz
    (P := fun cx imx => cx = c3 ∧ imx = im₀)
    (Q := fun c4 im4 =>
      im4 = im₀ ∧ coreImemLoaded cid im4 ∧ c4.trapped = false ∧ c4.pendingWb = none ∧
      c4.pc = BitVec.ofNat 32 (basePc + 10) ∧ RegsPreservedExcept c₀ c4 [.a3, .a4])
    (fun cx imx ⟨hcx, himx⟩ => by
      subst hcx himx
      refine ⟨hload, rfl, hnt, hnp, rfl, fun v => ⟨rfl, hload, hnt, hnp, hp10, ?_⟩⟩
      exact regsPreservedExcept_trans hpres3
        (regsPreserved_set_a3 c3 _ v [.a3, .a4] (by simp only [List.mem_cons, true_or]))
        (fun _ h => h) (fun _ h => h))
  have hstep3 := coreObsIoExec_ret hret
    (P := fun c4 im4 =>
      im4 = im₀ ∧ coreImemLoaded cid im4 ∧ c4.trapped = false ∧ c4.pendingWb = none ∧
      c4.pc = BitVec.ofNat 32 (basePc + 10) ∧ RegsPreservedExcept c₀ c4 [.a3, .a4])
    (Q := fun c' im' =>
      im' = im₀ ∧ coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4])
    (fun c4 im4 h_pt => by
      rcases h_pt with ⟨him4, hld4, hnt4, hnp4, hpc4, hpres4⟩
      have hra4 : c4.regs.X1 = ra :=
        (hpres4 .ra (by decide) (by simp only [Reg.ra, Reg.a3, Reg.a4, List.mem_cons,
          List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true])).trans hra
      exact ⟨hld4, hpc4, hnt4, hnp4, him4, hld4, hnt4, hnp4, by rw [hra4], hpres4⟩)
  have hall := (((hs1.1.trans hs2.1).trans hs3.1).trans hstep2).trans hstep3
  simpa only [evWaitTrace, List.cons_append, List.nil_append] using hall

def evSetTrace (basePc : Nat) (shAddr : BitVec 32) (mask24 : BitVec 24) : List CoreStepSpec :=
  [(BitVec.ofNat 32 basePc, some (false, shAddr, 4), .pure),
   (BitVec.ofNat 32 (basePc + 2), none, .pure),
   (BitVec.ofNat 32 (basePc + 6), none, .evSet mask24),
   (BitVec.ofNat 32 (basePc + 8), none, .pure)]

theorem evSet_exec {cid : CoreId} {basePc : Nat}
    (hpre3 : decodeSLBlock4 cid basePc 3 = some
      [(basePc, .lw .a4 .sp 0, 2),
       (basePc + 2, .bin .sll .a3 .a3 .a4, 4),
       (basePc + 6, .evSet .a3, 2)])
    (hret : checkRetAt cid (basePc + 8) 2 = true)
    (hfitPc : basePc + 10 < 0x1000)
    {c₀ : BioCoreState} {im₀ : Imem} {sp0 evConst ra : BitVec 32} {sh : Nat}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 basePc) (hsp : c₀.regs.get .sp = sp0)
    (ha3 : c₀.regs.get .a3 = evConst) (hra : c₀.regs.get .ra = ra)
    (hshAl : isLocalWordAddr sp0)
    (hshVal : im₀.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 sh)
    (hshLt : sh < 32) :
    CoreObsIoExec cid (evSetTrace basePc sp0 ((evConst <<< sh).setWidth 24))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4]) := by
  rcases decodeSLBlock4_cons_split hpre3 with ⟨hd1, hb1⟩
  rcases decodeSLBlock4_cons_split hb1 with ⟨hd2, hb2⟩
  rcases decodeSLBlock4_cons_split hb2 with ⟨hd3, _⟩
  have h0 : sp0 + (0 : Int64).toBitVec.setWidth 32 = sp0 := bv32_add_zero_i64 sp0
  have hsll : evalBinOp4 .sll evConst (BitVec.ofNat 32 sh) = evConst <<< sh := by
    unfold evalBinOp4
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32),
      Nat.mod_eq_of_lt hshLt]
  let c1 :=
    { c₀ with
      pc := BitVec.ofNat 32 (basePc + 2)
      regs := { c₀.regs with X14 := BitVec.ofNat 32 sh } }
  let c2 :=
    { c1 with
      pc := BitVec.ofNat 32 (basePc + 6)
      regs := { c1.regs with X13 := evConst <<< sh } }
  let c3 := { c2 with pc := BitVec.ofNat 32 (basePc + 8) }
  have hs1 := stepMini4_exec hd1 hload hnt hnp hpc (by
    simp only [Mini4Pre, getSReg, hsp,
      h0]; exact hshAl)
    (c' := c1) (im' := im₀) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 basePc, some (false, sp0, 4), .pure)) (by
      simp only [execMini4, mini4MemAccess, getSReg, setSReg_a4, hsp, h0, hpc,
        extractLsb_wordIdx hshAl.1, hshVal, bv32_ofNat_add (by omega : basePc + 2 < 2 ^ 32)]
      rfl)
  have hs2 := stepMini4_exec hd2 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 rfl trivial
    (c' := c2) (im' := im₀) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 (basePc + 2), none, .pure)) (by
      have ha31 : getSReg c1 .a3 = evConst := ha3
      simp only [execMini4, mini4MemAccess, ha31, setSReg_a3, c1, c2,
        show getSReg c1 .a4 = BitVec.ofNat 32 sh from rfl, hsll,
        bv32_ofNat_add (by omega : basePc + 2 + 4 < 2 ^ 32)])
  have hs3 := stepMini4_exec hd3 hs2.2.1 hs2.2.2.1 hs2.2.2.2.1 rfl trivial
    (c' := c3) (im' := im₀) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 (basePc + 6), none, .evSet ((evConst <<< sh).setWidth 24))) (by
      simp only [execMini4, mini4MemAccess, c2, c3,
        show getSReg c2 .a3 = evConst <<< sh from rfl,
        bv32_ofNat_add (by omega : basePc + 6 + 2 < 2 ^ 32)])
  have hpres3 : RegsPreservedExcept c₀ c3 [.a3, .a4] :=
    regsPreservedExcept_trans
      (regsPreserved_set_a4 c₀ (BitVec.ofNat 32 (basePc + 2)) (BitVec.ofNat 32 sh) [.a3, .a4]
        (by simp only [List.mem_cons, true_or, or_true]))
      (regsPreserved_set_a3 c1 (BitVec.ofNat 32 (basePc + 6)) (evConst <<< sh) [.a3, .a4]
        (by simp only [List.mem_cons, true_or]))
      (fun _ h => h) (fun _ h => h)
  have hstep2 := coreObsIoExec_ret hret
    (P := fun cx imx => cx = c3 ∧ imx = im₀)
    (Q := fun c' im' =>
      im' = im₀ ∧ coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4])
    (fun cx imx ⟨hcx, himx⟩ => by
      subst hcx himx
      have hra3 : c3.regs.X1 = ra :=
        (hpres3 .ra (by decide) (by simp only [Reg.ra, Reg.a3, Reg.a4, List.mem_cons,
          List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true])).trans hra
      exact ⟨hload, rfl, hnt, hnp, rfl, hload, hnt, hnp, by rw [hra3], hpres3⟩)
  have hall := ((hs1.1.trans hs2.1).trans hs3.1).trans hstep2
  simpa only [evSetTrace, List.cons_append, List.nil_append] using hall

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
