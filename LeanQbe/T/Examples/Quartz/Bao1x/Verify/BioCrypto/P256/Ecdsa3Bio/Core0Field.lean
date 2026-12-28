/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core0Step
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 0 Pure Field Helpers (`P256.Ecdsa3Bio.Core0Field`)

Machine-code `C0Reach` (`CTByteSem` `CtProfile.bao1x`) + algebraic specs for core Layer-1
subroutines of `p256_3core_c0`:
- `.Llazy_load8` (`0x05a..0x074`)
- `.Llazy_fold_add_reg` (`0x150..0x1ac`)
- `.Llazy_fold_sub_reg` (`0x008..0x05a`)
- `fe_freeze` (`0x504..0x540` → `.Llazy_load8` + `.Llazy_fold_add_reg`) → `P256FieldMath.feFreeze`
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. 8×32 Limb Evaluation, Carry/Borrow Helpers & Slot Compatibility -/

/-- Little-endian 256-bit value of a list of 32-bit `BitVec` limbs. -/
def eval8 (ws : List (BitVec 32)) : Nat :=
  evalRadix (2 ^ 32) (ws.map BitVec.toNat)

/-- Two 8-word aligned slots are either identical (in-place) or completely disjoint (`32 B`). -/
def SlotCompat (a b : BitVec 32) : Prop :=
  a = b ∨ ∀ i < 8, ∀ j < 8, a + BitVec.ofNat 32 (4 * i) ≠ b + BitVec.ofNat 32 (4 * j)

theorem slotCompat_refl (a : BitVec 32) : SlotCompat a a := Or.inl rfl

theorem slotCompat_of_disjoint {a b : BitVec 32} (ha : a.toNat + 32 ≤ 2 ^ 32)
    (hb : b.toNat + 32 ≤ 2 ^ 32) (h : a.toNat + 32 ≤ b.toNat ∨ b.toNat + 32 ≤ a.toNat) :
    SlotCompat a b := by
  refine Or.inr fun i hi j hj heq => ?_
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  omega

theorem slotCompat_ne_gt {a b : BitVec 32} (hc : SlotCompat a b) {i j : Nat}
    (hi : i < 8) (hj : j < 8) (hij : i < j) :
    b + BitVec.ofNat 32 (4 * j) ≠ a + BitVec.ofNat 32 (4 * i) := by
  rcases hc with rfl | hdisj
  · intro heq
    have hnat := congrArg (fun x => (x - a).toNat) heq
    simp only [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at hnat
    omega
  · exact fun heq => hdisj i hi j hj heq.symm

theorem eval8_8 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    eval8 [w0, w1, w2, w3, w4, w5, w6, w7] =
      w0.toNat + 2 ^ 32 * w1.toNat + 2 ^ 64 * w2.toNat + 2 ^ 96 * w3.toNat +
      2 ^ 128 * w4.toNat + 2 ^ 160 * w5.toNat + 2 ^ 192 * w6.toNat + 2 ^ 224 * w7.toNat := by
  simp only [eval8, evalRadix, List.map_cons, List.map_nil]
  omega

theorem eval8_lt_pow256 {ws : List (BitVec 32)} (hlen : ws.length = 8) :
    eval8 ws < 2 ^ 256 := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3,
    _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at hlen
  rw [eval8_8]
  have := w0.isLt; have := w1.isLt; have := w2.isLt; have := w3.isLt
  have := w4.isLt; have := w5.isLt; have := w6.isLt; have := w7.isLt
  omega

theorem bv32_add_carry (a b : BitVec 32) :
    (a + b).toNat + (if (a + b).ult b then 1 else 0) * 2 ^ 32 = a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.ult, BitVec.toNat_add]
  by_cases h : a.toNat + b.toNat < 2 ^ 32
  · have hm : (a.toNat + b.toNat) % 2 ^ 32 = a.toNat + b.toNat := Nat.mod_eq_of_lt h
    simp only [hm, show ¬ (a.toNat + b.toNat < b.toNat) by omega, decide_false, Bool.false_eq_true,
      ↓reduceIte, Nat.zero_mul, Nat.add_zero]
  · have hm : (a.toNat + b.toNat) % 2 ^ 32 = a.toNat + b.toNat - 2 ^ 32 := by omega
    simp only [hm, show a.toNat + b.toNat - 2 ^ 32 < b.toNat by omega, decide_true, ↓reduceIte,
      Nat.one_mul]
    omega

theorem bv32_sub_borrow (a b : BitVec 32) :
    (a - b).toNat + b.toNat = a.toNat + (if a.ult b then 1 else 0) * 2 ^ 32 := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.ult, BitVec.toNat_sub]
  by_cases h : a.toNat < b.toNat
  · simp [h]
    omega
  · simp [h]
    omega

theorem bv32_ult_toNat (a b : BitVec 32) :
    (if a.ult b then 1#32 else 0#32).toNat = if a.ult b then 1 else 0 := by
  split <;> rfl

theorem bv32_xor_allOnes (x : BitVec 32) :
    (x ^^^ (0#32 - 1#32)).toNat = 2 ^ 32 - 1 - x.toNat := by
  have h1 : x ^^^ (0#32 - 1#32) = ~~~x := by
    rw [show (0#32 : BitVec 32) - 1#32 = BitVec.allOnes 32 from rfl, BitVec.xor_allOnes]
  rw [h1, BitVec.toNat_not]

theorem bv32_and_eq_allOnes (a b : BitVec 32) :
    (a &&& b) = 0xffffffff#32 ↔ a = 0xffffffff#32 ∧ b = 0xffffffff#32 := by
  constructor
  · intro h
    constructor <;> (
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hb := congrArg (fun x => x[i]'hi) h
      simp only [BitVec.getElem_and] at hb
      have hff : (0xffffffff#32 : BitVec 32)[i]'hi = true := by
        change (BitVec.allOnes 32)[i]'hi = true
        exact BitVec.getElem_allOnes i hi
      rw [hff] at hb ⊢
      grind)
  · rintro ⟨rfl, rfl⟩
    decide

theorem bv32_or_eq_zero (a b : BitVec 32) :
    (a ||| b) = 0#32 ↔ a = 0#32 ∧ b = 0#32 := by
  constructor
  · intro h
    constructor <;> (
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hb := congrArg (fun x => x[i]'hi) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero] at hb ⊢
      grind)
  · rintro ⟨rfl, rfl⟩
    decide

theorem c0_fetch_at {pc sz : Nat} {ins : Instr}
    (hev : pc % 2 = 0) (hi : pc / 2 ≤ c0TextHws.length)
    (hchk : checkPureBlockHws (c0TextHws.drop (pc / 2)) [(sz, ins)] = true) :
    fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat pc) = some (sz, ins) := by
  have h := c0_fetchDecode_of_hws hi hchk
  rwa [show 2 * (pc / 2) = pc by omega] at h

theorem C0Reach.trans_eq {ms₀ ms₁ ms₁' ms₂ : MachineState 32} {L₁ L₂ : LeakTrace 32}
    (h₁ : C0Reach ms₀ ms₁ L₁) (heq : ms₁ = ms₁') (h₂ : C0Reach ms₁' ms₂ L₂) :
    C0Reach ms₀ ms₂ (L₁ ++ L₂) := by
  subst heq
  exact h₁.trans h₂

theorem C0Reach.cast {ms₀ ms₁ ms₁' : MachineState 32} {L L' : LeakTrace 32}
    (h : C0Reach ms₀ ms₁ L) (hms : ms₁ = ms₁') (hL : L = L') : C0Reach ms₀ ms₁' L' := by
  subst hms
  subst hL
  exact h

theorem bv32_jalr_even_self (retPc : BitVec 32) (hret : retPc.toNat % 2 = 0) :
    (retPc + BitVec.setWidth 32 (Int64.toBitVec 0)) &&& ~~~1#32 = retPc := by
  have h0 : BitVec.setWidth 32 (Int64.toBitVec 0) = 0#32 := rfl
  rw [h0]
  wnf_omega

theorem c0AluListEndPc_ofNat_cons (n sz : Nat) (op : Operation) (rest : List (Nat × Operation))
    (h : n + sz < 2 ^ 32) :
    c0AluListEndPc (Int64.ofNat n) ((sz, op) :: rest) =
      c0AluListEndPc (Int64.ofNat (n + sz)) rest := by
  simp only [c0AluListEndPc, int64_nextPc_eq n sz h]

theorem c0AluListLeak_ofNat_cons (n sz : Nat) (op : Operation) (rest : List (Nat × Operation))
    (h : n + sz < 2 ^ 32) :
    c0AluListLeak (Int64.ofNat n) ((sz, op) :: rest) =
      .fetch (BitVec.ofNat 32 n) sz :: c0AluListLeak (Int64.ofNat (n + sz)) rest := by
  have hb : (Int64.ofNat n).toBitVec.setWidth 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [Int64.ofNat, Int64.toBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change .fetch ((Int64.ofNat n).toBitVec.setWidth 32) sz ::
      c0AluListLeak (Int64.ofBitVec
        (((Int64.ofNat n).toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64)) rest = _
  rw [int64_nextPc_eq n sz h, hb]

local macro:65 a:term:66 " ▸₁ " b:term:65 : term => `(($a).trans ($b))

private theorem fd_at (pc sz : Nat) (ins : Instr)
    (hev : pc % 2 = 0 := by decide)
    (hi : pc / 2 ≤ c0TextHws.length := by rw [c0TextHws_length]; decide)
    (hchk : checkPureBlockHws (c0TextHws.drop (pc / 2)) [(sz, ins)] = true := by decide +kernel) :
    fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat pc) = some (sz, ins) :=
  c0_fetch_at hev hi hchk

private theorem sw_limb {d : MachineData 32} {ws : List (BitVec 32)} {out : BitVec 32}
    {R : Mem 32 → Prop} (pc sz k : Nat) (rs : Reg) (r : BitVec 32)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ws).At out) ⋆ R)
    (hlen : ws.length = 8) (hal : out.toNat % 4 = 0)
    (hval : d.regs.get rs = r) (ha0 : d.regs.get .x10 = out)
    (hk : k < 8 := by decide)
    (hev : pc % 2 = 0 := by decide)
    (hi : pc / 2 ≤ c0TextHws.length := by rw [c0TextHws_length]; decide)
    (hchk : checkPureBlockHws (c0TextHws.drop (pc / 2))
      [(sz, ⟨.SW rs ⟨.x10, .int64 (Int64.ofNat (4 * k))⟩⟩)] = true := by decide +kernel) :
    let dm' := Mem.storeInt d.dmem (out + BitVec.ofNat 32 (4 * k)) 4 r.toInt
    (dm' =⋆ Eq ((words32ToBytes (ws.set k r)).At out) ⋆ R) ∧
    C0Reach ⟨d, Int64.ofNat pc⟩
      ⟨{ d with dmem := dm' },
        Int64.ofBitVec
          (((Int64.ofNat pc).toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64)⟩
      [.fetch ((Int64.ofNat pc).toBitVec.setWidth 32) sz,
       .store (out + BitVec.ofNat 32 (4 * k)) .W32] := by
  have h := C0Reach.step_sw_words (d := d) (ws := ws) (R := R) (k := k)
    (c0_fetch_at hev hi hchk) hmem (by omega) (by omega) hal
    (by
      rw [ha0]
      congr 1
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 64 (4 * k)).toNat % 2 ^ 32 = (4 * k) % 2 ^ 32
      simp only [BitVec.toNat_ofNat]
      omega)
  simpa only [hval] using h

private theorem alu_at {d : MachineData 32} {regs' : RegFile 32} (i : Nat)
    (ops : List (Nat × Operation))
    (hi : i ≤ c0TextHws.length := by rw [c0TextHws_length]; decide)
    (hchk : checkPureBlockHws (c0TextHws.drop i) (ops.map fun p => (p.1, ⟨p.2⟩)) = true := by
      decide +kernel)
    (hev : c0EvalAluList ops d.regs = some regs') :
    C0Reach ⟨d, Int64.ofNat (2 * i)⟩ ⟨{ d with regs := regs' },
      c0AluListEndPc (Int64.ofNat (2 * i)) ops⟩ (c0AluListLeak (Int64.ofNat (2 * i)) ops) :=
  C0Reach.step_aluList hi hchk hev

/-! ## 2. `.Llazy_load8` (`0x05a..0x074`) -/

/-- Exact `CtProfile.bao1x` leakage trace of `.Llazy_load8` (`0x05a..0x074`). -/
noncomputable def lazyLoad8Leak (a retPc : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x5a#32 2, .load a .W32
  , .fetch 0x5c#32 2, .load (a + 4#32) .W32
  , .fetch 0x5e#32 4, .load (a + 8#32) .W32
  , .fetch 0x62#32 4, .load (a + 12#32) .W32
  , .fetch 0x66#32 2, .load (a + 20#32) .W32
  , .fetch 0x68#32 2
  , .fetch 0x6a#32 4, .load (a + 16#32) .W32
  , .fetch 0x6e#32 2, .load (a + 24#32) .W32
  , .fetch 0x70#32 2, .load (a + 28#32) .W32
  , .fetch 0x72#32 2, .jalr retPc ]

/-- **Verified `.Llazy_load8` (`0x05a..0x074`):** loads 8 words `w0..w7` from `a0` into
`(s0, s1, gp, tp, x26, x27, a1, a2)` (and `a3 := w5`) and returns via `jr t2`. -/
theorem lazyLoad8_reach {d : MachineData 32} {a w0 w1 w2 w3 w4 w5 w6 w7 retPc : BitVec 32}
    (ha0 : d.regs.get .x10 = a) (ht2 : d.regs.get .x7 = retPc)
    (hal : a.toNat % 4 = 0) (hret : retPc.toNat % 2 = 0)
    (hm : HasWords32 d.dmem a [w0, w1, w2, w3, w4, w5, w6, w7]) :
    let r' := ((((((((d.regs.set .x8 w0).set .x9 w1).set .x3 w2).set .x4 w3).set .x13 w5).set
      .x27 w5).set .x26 w4).set .x11 w6).set .x12 w7
    C0Reach ⟨d, Int64.ofNat 0x5a⟩
      ⟨{ d with regs := r' }, Int64.ofBitVec (retPc.zeroExtend 64)⟩
      (lazyLoad8Leak a retPc) := by
  have hw0 : HasWord32 d.dmem a w0 := by simpa using hm 0 (by simp)
  have hw1 : HasWord32 d.dmem (a + 4#32) w1 := hm 1 (by simp)
  have hw2 : HasWord32 d.dmem (a + 8#32) w2 := hm 2 (by simp)
  have hw3 : HasWord32 d.dmem (a + 12#32) w3 := hm 3 (by simp)
  have hw4 : HasWord32 d.dmem (a + 16#32) w4 := hm 4 (by simp)
  have hw5 : HasWord32 d.dmem (a + 20#32) w5 := hm 5 (by simp)
  have hw6 : HasWord32 d.dmem (a + 24#32) w6 := hm 6 (by simp)
  have hw7 : HasWord32 d.dmem (a + 28#32) w7 := hm 7 (by simp)
  have halK : ∀ k, k % 4 = 0 → (a + BitVec.ofNat 32 k).toNat % 4 = 0 := fun k hk => by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have s0 := C0Reach.step_lw (d := d) (fd_at 0x5a 2 ⟨.LW .x8 ⟨.x10, .int64 0⟩⟩)
    (by simp [ha0]) hw0 hal
  let r0 := d.regs.set .x8 w0
  have s1 := C0Reach.step_lw (d := { d with regs := r0 }) (fd_at 0x5c 2 ⟨.LW .x9 ⟨.x10, .int64 4⟩⟩)
    (by simp [r0, ha0]) hw1 (halK 4 rfl)
  let r1 := r0.set .x9 w1
  have s2 := C0Reach.step_lw (d := { d with regs := r1 }) (fd_at 0x5e 4 ⟨.LW .x3 ⟨.x10, .int64 8⟩⟩)
    (by simp [r1, r0, ha0]) hw2 (halK 8 rfl)
  let r2 := r1.set .x3 w2
  have s3 := C0Reach.step_lw (d := { d with regs := r2 }) (fd_at 0x62 4 ⟨.LW .x4 ⟨.x10, .int64 12⟩⟩)
    (by simp [r2, r1, r0, ha0]) hw3 (halK 12 rfl)
  let r3 := r2.set .x4 w3
  have s4 := C0Reach.step_lw (d := { d with regs :=
    r3 }) (fd_at 0x66 2 ⟨.LW .x13 ⟨.x10, .int64 20⟩⟩)
    (by simp [r3, r2, r1, r0, ha0]) hw5 (halK 20 rfl)
  let r4 := r3.set .x13 w5
  let r5 := r4.set .x27 w5
  have s5 := C0Reach.step_alu (d := { d with regs := r4 }) (regs' := r5)
    (fd_at 0x68 2 ⟨.ADD .x27 .x0 .x13⟩) (by simp [c0EvalAluOp, r5, r4])
  have s6 := C0Reach.step_lw (d := { d with regs :=
    r5 }) (fd_at 0x6a 4 ⟨.LW .x26 ⟨.x10, .int64 16⟩⟩)
    (by simp [r5, r4, r3, r2, r1, r0, ha0]) hw4 (halK 16 rfl)
  let r6 := r5.set .x26 w4
  have s7 := C0Reach.step_lw (d := { d with regs :=
    r6 }) (fd_at 0x6e 2 ⟨.LW .x11 ⟨.x10, .int64 24⟩⟩)
    (by simp [r6, r5, r4, r3, r2, r1, r0, ha0]) hw6 (halK 24 rfl)
  let r7 := r6.set .x11 w6
  have s8 := C0Reach.step_lw (d := { d with regs :=
    r7 }) (fd_at 0x70 2 ⟨.LW .x12 ⟨.x10, .int64 28⟩⟩)
    (by simp [r7, r6, r5, r4, r3, r2, r1, r0, ha0]) hw7 (halK 28 rfl)
  let r8 := r7.set .x12 w7
  have s9 := C0Reach.step_jalr (d := { d with regs :=
    r8 }) (fd_at 0x72 2 ⟨.JALR .x0 .x7 (.int64 0)⟩)
  have ht2' : r8.get .x7 = retPc := by simp [r8, r7, r6, r5, r4, r3, r2, r1, r0, ht2]
  have hretEq := bv32_jalr_even_self retPc hret
  have hall := s0 ▸₁ s1 ▸₁ s2 ▸₁ s3 ▸₁ s4 ▸₁ s5 ▸₁ s6 ▸₁ s7 ▸₁ s8 ▸₁ s9
  refine hall.cast (by simp only [ht2', hretEq, RegFile.set_x0]; rfl) ?_
  simp only [lazyLoad8Leak, ht2', hretEq, List.cons_append, List.nil_append]
  rfl

/-! ## 3. `.Llazy_fold_add_reg` (`0x150..0x1ac`) & `.Llazy_fold_sub_reg` (`0x008..0x05a`) -/

/-- Pure 8-limb output of `.Llazy_fold_add_reg` (`u + k * p256Delta mod 2^256`). -/
def foldAddLimbs (u0 u1 u2 u3 u4 u5 u6 u7 k : BitVec 32) : List (BitVec 32) :=
  let r0 := u0 + k
  let c0 : BitVec 32 := if r0.ult k then 1#32 else 0#32
  let r1 := u1 + c0
  let c1 : BitVec 32 := if r1.ult c0 then 1#32 else 0#32
  let r2 := u2 + c1
  let c2 : BitVec 32 := if r2.ult c1 then 1#32 else 0#32
  let b2 := k - c2
  let r3 := u3 - b2
  let b3 : BitVec 32 := if u3.ult b2 then 1#32 else 0#32
  let r4 := u4 - b3
  let b4 : BitVec 32 := if u4.ult b3 then 1#32 else 0#32
  let r5 := u5 - b4
  let b5 : BitVec 32 := if u5.ult b4 then 1#32 else 0#32
  let b5k := b5 + k
  let r6 := u6 - b5k
  let b6 : BitVec 32 := if u6.ult b5k then 1#32 else 0#32
  let c7 := k - b6
  let r7 := u7 + c7
  [r0, r1, r2, r3, r4, r5, r6, r7]

private theorem foldAdd_nat_arith
    {u0 u1 u2 u3 u4 u5 u6 u7 k r0 c0 r1 c1 r2 c2 b2 r3 b3 r4 b4 r5 b5 b5k r6 b6 c7 r7 c7o : Nat}
    (hr0 : r0 < 2 ^ 32) (hr1 : r1 < 2 ^ 32) (hr2 : r2 < 2 ^ 32) (hr3 : r3 < 2 ^ 32)
    (hr4 : r4 < 2 ^ 32) (hr5 : r5 < 2 ^ 32) (hr6 : r6 < 2 ^ 32) (hr7 : r7 < 2 ^ 32)
    (e0 : r0 + c0 * 2 ^ 32 = u0 + k) (e1 : r1 + c1 * 2 ^ 32 = u1 + c0)
    (e2 : r2 + c2 * 2 ^ 32 = u2 + c1) (e3 : r3 + b2 = u3 + b3 * 2 ^ 32)
    (e4 : r4 + b3 = u4 + b4 * 2 ^ 32) (e5 : r5 + b4 = u5 + b5 * 2 ^ 32)
    (e6 : r6 + b5k = u6 + b6 * 2 ^ 32) (e7 : r7 + c7o * 2 ^ 32 = u7 + c7)
    (hb5k : b5k = b5 + k) (hb2 : b2 + c2 = k) (hc7 : c7 + b6 = k) :
    r0 + 2 ^ 32 * r1 + 2 ^ 64 * r2 + 2 ^ 96 * r3 +
      2 ^ 128 * r4 + 2 ^ 160 * r5 + 2 ^ 192 * r6 + 2 ^ 224 * r7 =
    (u0 + 2 ^ 32 * u1 + 2 ^ 64 * u2 + 2 ^ 96 * u3 +
      2 ^ 128 * u4 + 2 ^ 160 * u5 + 2 ^ 192 * u6 + 2 ^ 224 * u7 + k * p256Delta) % 2 ^ 256 := by
  have hdelta : (p256Delta : Int) = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := by decide
  have hsumI : (r0 : Int) + 2 ^ 32 * r1 + 2 ^ 64 * r2 + 2 ^ 96 * r3 +
      2 ^ 128 * r4 + 2 ^ 160 * r5 + 2 ^ 192 * r6 + 2 ^ 224 * r7 + c7o * 2 ^ 256 =
      u0 + 2 ^ 32 * u1 + 2 ^ 64 * u2 + 2 ^ 96 * u3 +
      2 ^ 128 * u4 + 2 ^ 160 * u5 + 2 ^ 192 * u6 + 2 ^ 224 * u7 + k * (p256Delta : Int) := by
    have ie0 : (r0 : Int) + c0 * 2 ^ 32 = u0 + k := by exact_mod_cast e0
    have ie1 : (r1 : Int) + c1 * 2 ^ 32 = u1 + c0 := by exact_mod_cast e1
    have ie2 : (r2 : Int) + c2 * 2 ^ 32 = u2 + c1 := by exact_mod_cast e2
    have ie3 : (r3 : Int) + b2 = u3 + b3 * 2 ^ 32 := by exact_mod_cast e3
    have ie4 : (r4 : Int) + b3 = u4 + b4 * 2 ^ 32 := by exact_mod_cast e4
    have ie5 : (r5 : Int) + b4 = u5 + b5 * 2 ^ 32 := by exact_mod_cast e5
    have ie6 : (r6 : Int) + b5k = u6 + b6 * 2 ^ 32 := by exact_mod_cast e6
    have ie7 : (r7 : Int) + c7o * 2 ^ 32 = u7 + c7 := by exact_mod_cast e7
    have ib5k : (b5k : Int) = b5 + k := by exact_mod_cast hb5k
    have ib2 : (b2 : Int) + c2 = k := by exact_mod_cast hb2
    have ic7 : (c7 : Int) + b6 = k := by exact_mod_cast hc7
    grind
  have hsum : r0 + 2 ^ 32 * r1 + 2 ^ 64 * r2 + 2 ^ 96 * r3 +
      2 ^ 128 * r4 + 2 ^ 160 * r5 + 2 ^ 192 * r6 + 2 ^ 224 * r7 + c7o * 2 ^ 256 =
      u0 + 2 ^ 32 * u1 + 2 ^ 64 * u2 + 2 ^ 96 * u3 +
      2 ^ 128 * u4 + 2 ^ 160 * u5 + 2 ^ 192 * u6 + 2 ^ 224 * u7 + k * p256Delta := by
    exact_mod_cast hsumI
  have hlt : r0 + 2 ^ 32 * r1 + 2 ^ 64 * r2 + 2 ^ 96 * r3 +
      2 ^ 128 * r4 + 2 ^ 160 * r5 + 2 ^ 192 * r6 + 2 ^ 224 * r7 < 2 ^ 256 := by omega
  rw [← hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem foldAddLimbs_eval8 (u0 u1 u2 u3 u4 u5 u6 u7 k : BitVec 32) (hk : k.toNat ≤ 4) :
    eval8 (foldAddLimbs u0 u1 u2 u3 u4 u5 u6 u7 k) =
      (eval8 [u0, u1, u2, u3, u4, u5, u6, u7] + k.toNat * p256Delta) % 2 ^ 256 := by
  unfold foldAddLimbs
  dsimp only
  rw [eval8_8, eval8_8]
  generalize hr0 : u0 + k = r0
  generalize hc0 : (if r0.ult k then 1#32 else 0#32) = c0
  generalize hr1 : u1 + c0 = r1
  generalize hc1 : (if r1.ult c0 then 1#32 else 0#32) = c1
  generalize hr2 : u2 + c1 = r2
  generalize hc2 : (if r2.ult c1 then 1#32 else 0#32) = c2
  generalize hb2 : k - c2 = b2
  generalize hr3 : u3 - b2 = r3
  generalize hb3 : (if u3.ult b2 then 1#32 else 0#32) = b3
  generalize hr4 : u4 - b3 = r4
  generalize hb4 : (if u4.ult b3 then 1#32 else 0#32) = b4
  generalize hr5 : u5 - b4 = r5
  generalize hb5 : (if u5.ult b4 then 1#32 else 0#32) = b5
  generalize hb5k : b5 + k = b5k
  generalize hr6 : u6 - b5k = r6
  generalize hb6 : (if u6.ult b5k then 1#32 else 0#32) = b6
  generalize hc7 : k - b6 = c7
  generalize hr7 : u7 + c7 = r7
  have e0 : r0.toNat + c0.toNat * 2 ^ 32 = u0.toNat + k.toNat := by
    rw [← hc0, bv32_ult_toNat, ← hr0]
    exact bv32_add_carry u0 k
  have e1 : r1.toNat + c1.toNat * 2 ^ 32 = u1.toNat + c0.toNat := by
    rw [← hc1, bv32_ult_toNat, ← hr1]
    exact bv32_add_carry u1 c0
  have e2 : r2.toNat + c2.toNat * 2 ^ 32 = u2.toNat + c1.toNat := by
    rw [← hc2, bv32_ult_toNat, ← hr2]
    exact bv32_add_carry u2 c1
  have e3 : r3.toNat + b2.toNat = u3.toNat + b3.toNat * 2 ^ 32 := by
    rw [← hb3, bv32_ult_toNat, ← hr3]
    exact bv32_sub_borrow u3 b2
  have e4 : r4.toNat + b3.toNat = u4.toNat + b4.toNat * 2 ^ 32 := by
    rw [← hb4, bv32_ult_toNat, ← hr4]
    exact bv32_sub_borrow u4 b3
  have e5 : r5.toNat + b4.toNat = u5.toNat + b5.toNat * 2 ^ 32 := by
    rw [← hb5, bv32_ult_toNat, ← hr5]
    exact bv32_sub_borrow u5 b4
  have e6 : r6.toNat + b5k.toNat = u6.toNat + b6.toNat * 2 ^ 32 := by
    rw [← hb6, bv32_ult_toNat, ← hr6]
    exact bv32_sub_borrow u6 b5k
  have e7 : r7.toNat + (if r7.ult c7 then 1 else 0) * 2 ^ 32 = u7.toNat + c7.toNat := by
    rw [← hr7]
    exact bv32_add_carry u7 c7
  have hc0' : c0.toNat ≤ 1 := by rw [← hc0, bv32_ult_toNat]; split <;> omega
  have hc1' : c1.toNat ≤ 1 := by rw [← hc1, bv32_ult_toNat]; split <;> omega
  have hc2' : c2.toNat ≤ 1 := by rw [← hc2, bv32_ult_toNat]; split <;> omega
  have hb3' : b3.toNat ≤ 1 := by rw [← hb3, bv32_ult_toNat]; split <;> omega
  have hb4' : b4.toNat ≤ 1 := by rw [← hb4, bv32_ult_toNat]; split <;> omega
  have hb5' : b5.toNat ≤ 1 := by rw [← hb5, bv32_ult_toNat]; split <;> omega
  have hb6' : b6.toNat ≤ 1 := by rw [← hb6, bv32_ult_toNat]; split <;> omega
  have hb5k' : b5k.toNat = b5.toNat + k.toNat := by
    rw [← hb5k, BitVec.toNat_add]
    omega
  have hc2_le : c2.toNat ≤ k.toNat := by
    by_cases hk0 : k.toNat = 0
    · have := u0.isLt; have := u1.isLt; have := u2.isLt; omega
    · omega
  have hb2' : b2.toNat + c2.toNat = k.toNat := by
    rw [← hb2, BitVec.toNat_sub]
    omega
  have hb6_le : b6.toNat ≤ k.toNat := by
    by_cases hk0 : k.toNat = 0
    · have := u3.isLt; have := u4.isLt; have := u5.isLt; have := u6.isLt; omega
    · omega
  have hc7' : c7.toNat + b6.toNat = k.toNat := by
    rw [← hc7, BitVec.toNat_sub]
    omega
  exact foldAdd_nat_arith r0.isLt r1.isLt r2.isLt r3.isLt r4.isLt r5.isLt r6.isLt r7.isLt
    e0 e1 e2 e3 e4 e5 e6 e7 hb5k' hb2' hc7'

/-- Exact `CtProfile.bao1x` leakage trace of `.Llazy_fold_add_reg` (`0x150..0x1ac`). -/
noncomputable def foldAddLeak (out retPc : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x150#32 2, .fetch 0x152#32 2, .store out .W32
  , .fetch 0x154#32 4, .fetch 0x158#32 2, .fetch 0x15a#32 2, .store (out + 4#32) .W32
  , .fetch 0x15c#32 4, .fetch 0x160#32 4, .fetch 0x164#32 4, .fetch 0x168#32 4
  , .fetch 0x16c#32 4, .store (out + 8#32) .W32
  , .fetch 0x170#32 4, .fetch 0x174#32 4, .fetch 0x178#32 4, .store (out + 12#32) .W32
  , .fetch 0x17c#32 4, .fetch 0x180#32 4, .fetch 0x184#32 4, .store (out + 16#32) .W32
  , .fetch 0x188#32 4, .fetch 0x18c#32 4, .fetch 0x190#32 2, .store (out + 20#32) .W32
  , .fetch 0x192#32 2, .fetch 0x194#32 4, .fetch 0x198#32 4
  , .fetch 0x19c#32 4, .store (out + 24#32) .W32
  , .fetch 0x1a0#32 4, .fetch 0x1a4#32 2, .fetch 0x1a6#32 2, .store (out + 28#32) .W32
  , .fetch 0x1a8#32 4, .jalr retPc ]

/-- **Verified `.Llazy_fold_add_reg` (`0x150..0x1ac`):** folds `(s0,s1,gp,tp,x26,x27,a1,a2)` with
multiplier `a5 = k` into `out` (`a0`), preserving `a0`, `ra`, `sp`, `t0`, `t1`, `t2`, `R`. -/
theorem foldAdd_reach {d : MachineData 32} {out retPc u0 u1 u2 u3 u4 u5 u6 u7 k : BitVec 32}
    {old : List (BitVec 32)} {R : Mem 32 → Prop}
    (ha0 : d.regs.get .x10 = out) (hra : d.regs.get .x1 = retPc)
    (hs0 : d.regs.get .x8 = u0) (hs1 : d.regs.get .x9 = u1)
    (hgp : d.regs.get .x3 = u2) (htp : d.regs.get .x4 = u3)
    (hx26 : d.regs.get .x26 = u4) (hx27 : d.regs.get .x27 = u5)
    (ha1 : d.regs.get .x11 = u6) (ha2 : d.regs.get .x12 = u7)
    (ha5 : d.regs.get .x15 = k)
    (hal : out.toNat % 4 = 0) (hret : retPc.toNat % 2 = 0)
    (hold : old.length = 8) (hmem : d.dmem =⋆ Eq ((words32ToBytes old).At out) ⋆ R) :
    ∃ dm' r',
      (dm' =⋆ Eq ((words32ToBytes (foldAddLimbs u0 u1 u2 u3 u4 u5 u6 u7 k)).At out) ⋆ R) ∧
      r'.get .x10 = out ∧ r'.get .x1 = retPc ∧ r'.get .x2 = d.regs.get .x2 ∧
      r'.get .x5 = d.regs.get .x5 ∧ r'.get .x6 = d.regs.get .x6 ∧ r'.get .x7 = d.regs.get .x7 ∧
      C0Reach ⟨d, Int64.ofNat 0x150⟩
        ⟨{ d with regs := r', dmem := dm' }, Int64.ofBitVec (retPc.zeroExtend 64)⟩
        (foldAddLeak out retPc) := by
  unfold foldAddLimbs
  dsimp only
  generalize hr0 : u0 + k = r0
  generalize hc0 : (if r0.ult k then 1#32 else 0#32) = c0
  generalize hr1 : u1 + c0 = r1
  generalize hc1 : (if r1.ult c0 then 1#32 else 0#32) = c1
  generalize hr2 : u2 + c1 = r2
  generalize hc2 : (if r2.ult c1 then 1#32 else 0#32) = c2
  generalize hb2 : k - c2 = b2
  generalize hr3 : u3 - b2 = r3
  generalize hb3 : (if u3.ult b2 then 1#32 else 0#32) = b3
  generalize hr4 : u4 - b3 = r4
  generalize hb4 : (if u4.ult b3 then 1#32 else 0#32) = b4
  generalize hr5 : u5 - b4 = r5
  generalize hb5 : (if u5.ult b4 then 1#32 else 0#32) = b5
  generalize hb5k : b5 + k = b5k
  generalize hr6 : u6 - b5k = r6
  generalize hb6 : (if u6.ult b5k then 1#32 else 0#32) = b6
  generalize hc7 : k - b6 = c7
  generalize hr7 : u7 + c7 = r7
  let reg0 := d.regs.set .x8 r0
  have a0 := alu_at (d := d) (regs' := reg0) (0x150 / 2) [(2, .ADD .x8 .x8 .x15)]
    (hev := by simp [c0EvalAluList, c0EvalAluOp, reg0, hs0, ha5, hr0])
  have ⟨hm0, sw0⟩ := sw_limb (d := { d with regs := reg0 }) 0x152 2 0 .x8 r0 hmem hold hal
    (by simp [reg0]) (by simp [reg0, ha0])
  let dm0 := Mem.storeInt d.dmem (out + BitVec.ofNat 32 (4 * 0)) 4 r0.toInt
  let w0s := old.set 0 r0
  let reg1 := (reg0.set .x14 c0).set .x9 r1
  have a1 := alu_at (d := { d with regs := reg0, dmem := dm0 }) (regs' := reg1) (0x154 / 2)
    [(4, .SLTU .x14 .x8 .x15), (2, .ADD .x9 .x9 .x14)]
    (hev := by simp [c0EvalAluList, c0EvalAluOp, reg1, reg0, hs1, ha5, hc0, hr1])
  have ⟨hm1, sw1⟩ := sw_limb (d := { d with regs := reg1, dmem := dm0 }) 0x15a 2 1 .x9 r1 hm0
    (by simp [hold]) hal (by simp [reg1]) (by simp [reg1, reg0, ha0])
  let dm1 := Mem.storeInt dm0 (out + BitVec.ofNat 32 (4 * 1)) 4 r1.toInt
  let w1s := w0s.set 1 r1
  let reg2 := (((reg1.set .x14 c1).set .x3 r2).set .x14 c2).set .x14 b2
  have a2 := alu_at (d := { d with regs := reg1, dmem := dm1 }) (regs' := reg2) (0x15c / 2)
    [(4, .SLTU .x14 .x9 .x14), (4, .ADD .x3 .x3 .x14),
     (4, .SLTU .x14 .x3 .x14), (4, .SUB .x14 .x15 .x14)]
    (hev := by simp [c0EvalAluList, c0EvalAluOp, reg2, reg1, reg0, hgp, ha5, hc1, hr2, hc2, hb2])
  have ⟨hm2, sw2⟩ := sw_limb (d := { d with regs := reg2, dmem := dm1 }) 0x16c 4 2 .x3 r2 hm1
    (by simp [hold]) hal (by simp [reg2]) (by simp [reg2, reg1, reg0, ha0])
  let dm2 := Mem.storeInt dm1 (out + BitVec.ofNat 32 (4 * 2)) 4 r2.toInt
  let w2s := w1s.set 2 r2
  let reg3 := (reg2.set .x13 r3).set .x14 b3
  have a3 := alu_at (d := { d with regs := reg2, dmem := dm2 }) (regs' := reg3) (0x170 / 2)
    [(4, .SUB .x13 .x4 .x14), (4, .SLTU .x14 .x4 .x14)]
    (hev := by simp [c0EvalAluList, c0EvalAluOp, reg3, reg2, reg1, reg0, htp, hr3, hb3])
  have ⟨hm3, sw3⟩ := sw_limb (d := { d with regs := reg3, dmem := dm2 }) 0x178 4 3 .x13 r3 hm2
    (by simp [hold]) hal (by simp [reg3]) (by simp [reg3, reg2, reg1, reg0, ha0])
  let dm3 := Mem.storeInt dm2 (out + BitVec.ofNat 32 (4 * 3)) 4 r3.toInt
  let w3s := w2s.set 3 r3
  let reg4 := (reg3.set .x13 r4).set .x14 b4
  have a4 := alu_at (d := { d with regs := reg3, dmem := dm3 }) (regs' := reg4) (0x17c / 2)
    [(4, .SUB .x13 .x26 .x14), (4, .SLTU .x14 .x26 .x14)]
    (hev := by simp [c0EvalAluList, c0EvalAluOp, reg4, reg3, reg2, reg1, reg0, hx26, hr4, hb4])
  have ⟨hm4, sw4⟩ := sw_limb (d := { d with regs := reg4, dmem := dm3 }) 0x184 4 4 .x13 r4 hm3
    (by simp [hold]) hal (by simp [reg4])
    (by simp [reg4, reg3, reg2, reg1, reg0, ha0])
  let dm4 := Mem.storeInt dm3 (out + BitVec.ofNat 32 (4 * 4)) 4 r4.toInt
  let w4s := w3s.set 4 r4
  let reg5 := (reg4.set .x13 r5).set .x14 b5
  have a5 := alu_at (d := { d with regs := reg4, dmem := dm4 }) (regs' := reg5) (0x188 / 2)
    [(4, .SUB .x13 .x27 .x14), (4, .SLTU .x14 .x27 .x14)]
    (hev := by
      simp [c0EvalAluList, c0EvalAluOp, reg5, reg4, reg3, reg2, reg1, reg0, hx27, hr5, hb5])
  have ⟨hm5, sw5⟩ := sw_limb (d := { d with regs := reg5, dmem := dm4 }) 0x190 2 5 .x13 r5 hm4
    (by simp [hold]) hal (by simp [reg5])
    (by simp [reg5, reg4, reg3, reg2, reg1, reg0, ha0])
  let dm5 := Mem.storeInt dm4 (out + BitVec.ofNat 32 (4 * 5)) 4 r5.toInt
  let w5s := w4s.set 5 r5
  let reg6 := ((reg5.set .x14 b5k).set .x13 r6).set .x14 b6
  have a6 := alu_at (d := { d with regs := reg5, dmem := dm5 }) (regs' := reg6) (0x192 / 2)
    [(2, .ADD .x14 .x14 .x15), (4, .SUB .x13 .x11 .x14), (4, .SLTU .x14 .x11 .x14)]
    (hev := by simp [c0EvalAluList, c0EvalAluOp, reg6, reg5, reg4, reg3, reg2, reg1, reg0,
      ha1, ha5, hb5k, hr6, hb6])
  have ⟨hm6, sw6⟩ := sw_limb (d := { d with regs := reg6, dmem := dm5 }) 0x19c 4 6 .x13 r6 hm5
    (by simp [hold]) hal (by simp [reg6])
    (by simp [reg6, reg5, reg4, reg3, reg2, reg1, reg0, ha0])
  let dm6 := Mem.storeInt dm5 (out + BitVec.ofNat 32 (4 * 6)) 4 r6.toInt
  let w6s := w5s.set 6 r6
  let reg7 := (reg6.set .x15 c7).set .x12 r7
  have a7 := alu_at (d := { d with regs := reg6, dmem := dm6 }) (regs' := reg7) (0x1a0 / 2)
    [(4, .SUB .x15 .x15 .x14), (2, .ADD .x12 .x12 .x15)]
    (hev := by simp [c0EvalAluList, c0EvalAluOp, reg7, reg6, reg5, reg4, reg3, reg2, reg1, reg0,
      ha2, ha5, hc7, hr7])
  have ⟨hm7, sw7⟩ := sw_limb (d := { d with regs := reg7, dmem := dm6 }) 0x1a6 2 7 .x12 r7 hm6
    (by simp [hold]) hal (by simp [reg7])
    (by simp [reg7, reg6, reg5, reg4, reg3, reg2, reg1, reg0, ha0])
  let dm7 := Mem.storeInt dm6 (out + BitVec.ofNat 32 (4 * 7)) 4 r7.toInt
  have sret := C0Reach.step_jalr (d := { d with regs := reg7, dmem := dm7 })
    (fd_at 0x1a8 4 ⟨.JALR .x0 .x1 (.int64 0)⟩)
  have hlist : w6s.set 7 r7 = [r0, r1, r2, r3, r4, r5, r6, r7] := by
    rcases old with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3,
      _ | ⟨o4, _ | ⟨o5, _ | ⟨o6, _ | ⟨o7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try simp at hold
    rfl
  have hra7 : reg7.get .x1 = retPc := by
    simp [reg7, reg6, reg5, reg4, reg3, reg2, reg1, reg0, hra]
  have hretEq := bv32_jalr_even_self retPc hret
  refine ⟨dm7, reg7, hlist ▸ hm7,
    by simp [reg7, reg6, reg5, reg4, reg3, reg2, reg1, reg0, ha0], hra7,
    by simp [reg7, reg6, reg5, reg4, reg3, reg2, reg1, reg0],
    by simp [reg7, reg6, reg5, reg4, reg3, reg2, reg1, reg0],
    by simp [reg7, reg6, reg5, reg4, reg3, reg2, reg1, reg0],
    by simp [reg7, reg6, reg5, reg4, reg3, reg2, reg1, reg0], ?_⟩
  have hall := a0 ▸₁ sw0 ▸₁ a1 ▸₁ sw1 ▸₁ a2 ▸₁ sw2 ▸₁ a3 ▸₁ sw3 ▸₁ a4 ▸₁ sw4 ▸₁ a5 ▸₁ sw5 ▸₁
    a6 ▸₁ sw6 ▸₁ a7 ▸₁ sw7 ▸₁ sret
  refine hall.cast (by simp only [hra7, hretEq, RegFile.set_x0]) ?_
  simp only [foldAddLeak, c0AluListLeak, hra7, hretEq, List.cons_append, List.nil_append,
    show out + BitVec.ofNat 32 (4 * 0) = out by simp]
  rfl

/-- Pure 8-limb output of `.Llazy_fold_sub_reg` (`u - k * p256Delta mod 2^256`). -/
def foldSubLimbs (u0 u1 u2 u3 u4 u5 u6 u7 k : BitVec 32) : List (BitVec 32) :=
  let b0 : BitVec 32 := if u0.ult k then 1#32 else 0#32
  let r0 := u0 - k
  let b1 : BitVec 32 := if u1.ult b0 then 1#32 else 0#32
  let r1 := u1 - b0
  let b2 : BitVec 32 := if u2.ult b1 then 1#32 else 0#32
  let r2 := u2 - b1
  let a2 := k - b2
  let r3 := u3 + a2
  let a3 : BitVec 32 := if r3.ult a2 then 1#32 else 0#32
  let r4 := u4 + a3
  let a4 : BitVec 32 := if r4.ult a3 then 1#32 else 0#32
  let r5 := u5 + a4
  let a5 : BitVec 32 := if r5.ult a4 then 1#32 else 0#32
  let a5k := a5 + k
  let r6 := u6 + a5k
  let a6 : BitVec 32 := if r6.ult a5k then 1#32 else 0#32
  let d7 := a6 - k
  let r7 := u7 + d7
  [r0, r1, r2, r3, r4, r5, r6, r7]

private theorem foldSub_nat_arith
    {u0 u1 u2 u3 u4 u5 u6 u7 k b0 r0 b1 r1 b2 r2 a2 r3 a3 r4 a4 r5 a5 a5k r6 a6 r7 : Nat}
    (hk : k ≤ 4)
    (hr0 : r0 < 2 ^ 32) (hr1 : r1 < 2 ^ 32) (hr2 : r2 < 2 ^ 32) (hr3 : r3 < 2 ^ 32)
    (hr4 : r4 < 2 ^ 32) (hr5 : r5 < 2 ^ 32) (hr6 : r6 < 2 ^ 32) (hr7 : r7 < 2 ^ 32)
    (e0 : r0 + k = u0 + b0 * 2 ^ 32) (e1 : r1 + b0 = u1 + b1 * 2 ^ 32)
    (e2 : r2 + b1 = u2 + b2 * 2 ^ 32) (e3 : r3 + a3 * 2 ^ 32 = u3 + a2)
    (e4 : r4 + a4 * 2 ^ 32 = u4 + a3) (e5 : r5 + a5 * 2 ^ 32 = u5 + a4)
    (e6 : r6 + a6 * 2 ^ 32 = u6 + a5k) (e7 : r7 = (u7 + a6 + 2 ^ 32 - k) % 2 ^ 32)
    (ha2 : a2 + b2 = k) (ha5k : a5k = a5 + k) :
    r0 + 2 ^ 32 * r1 + 2 ^ 64 * r2 + 2 ^ 96 * r3 +
      2 ^ 128 * r4 + 2 ^ 160 * r5 + 2 ^ 192 * r6 + 2 ^ 224 * r7 =
    (u0 + 2 ^ 32 * u1 + 2 ^ 64 * u2 + 2 ^ 96 * u3 +
      2 ^ 128 * u4 + 2 ^ 160 * u5 + 2 ^ 192 * u6 + 2 ^ 224 * u7 +
      4 * 2 ^ 256 - k * p256Delta) % 2 ^ 256 := by
  have hdelta : (p256Delta : Int) = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := by decide
  have hq : ∃ q : Nat, r7 + q * 2 ^ 32 = u7 + a6 + 2 ^ 32 - k :=
    ⟨(u7 + a6 + 2 ^ 32 - k) / 2 ^ 32, by
      rw [e7, Nat.add_comm, Nat.mul_comm]
      exact Nat.div_add_mod _ _⟩
  rcases hq with ⟨q, hq⟩
  have hsumI : (r0 : Int) + 2 ^ 32 * r1 + 2 ^ 64 * r2 + 2 ^ 96 * r3 +
      2 ^ 128 * r4 + 2 ^ 160 * r5 + 2 ^ 192 * r6 + 2 ^ 224 * r7 + (q + 3) * 2 ^ 256 =
      u0 + 2 ^ 32 * u1 + 2 ^ 64 * u2 + 2 ^ 96 * u3 +
      2 ^ 128 * u4 + 2 ^ 160 * u5 + 2 ^ 192 * u6 + 2 ^ 224 * u7 +
      4 * 2 ^ 256 - k * (p256Delta : Int) := by
    have ie0 : (r0 : Int) + k = u0 + b0 * 2 ^ 32 := by exact_mod_cast e0
    have ie1 : (r1 : Int) + b0 = u1 + b1 * 2 ^ 32 := by exact_mod_cast e1
    have ie2 : (r2 : Int) + b1 = u2 + b2 * 2 ^ 32 := by exact_mod_cast e2
    have ie3 : (r3 : Int) + a3 * 2 ^ 32 = u3 + a2 := by exact_mod_cast e3
    have ie4 : (r4 : Int) + a4 * 2 ^ 32 = u4 + a3 := by exact_mod_cast e4
    have ie5 : (r5 : Int) + a5 * 2 ^ 32 = u5 + a4 := by exact_mod_cast e5
    have ie6 : (r6 : Int) + a6 * 2 ^ 32 = u6 + a5k := by exact_mod_cast e6
    have ie7 : (r7 : Int) + q * 2 ^ 32 = u7 + a6 + 2 ^ 32 - k := by
      have : k ≤ u7 + a6 + 2 ^ 32 := by omega
      omega
    have ia2 : (a2 : Int) + b2 = k := by exact_mod_cast ha2
    have ia5k : (a5k : Int) = a5 + k := by exact_mod_cast ha5k
    grind
  have hle : k * p256Delta ≤ 4 * 2 ^ 256 := by
    have := p256Delta_lt_pow224
    have : p256Delta ≤ 2 ^ 256 := by omega
    exact Nat.mul_le_mul hk this
  have hsum : r0 + 2 ^ 32 * r1 + 2 ^ 64 * r2 + 2 ^ 96 * r3 +
      2 ^ 128 * r4 + 2 ^ 160 * r5 + 2 ^ 192 * r6 + 2 ^ 224 * r7 + (q + 3) * 2 ^ 256 =
      u0 + 2 ^ 32 * u1 + 2 ^ 64 * u2 + 2 ^ 96 * u3 +
      2 ^ 128 * u4 + 2 ^ 160 * u5 + 2 ^ 192 * u6 + 2 ^ 224 * u7 +
      4 * 2 ^ 256 - k * p256Delta := by
    have hle' : k * p256Delta ≤
        u0 + 2 ^ 32 * u1 + 2 ^ 64 * u2 + 2 ^ 96 * u3 +
        2 ^ 128 * u4 + 2 ^ 160 * u5 + 2 ^ 192 * u6 + 2 ^ 224 * u7 + 4 * 2 ^ 256 := by omega
    omega
  have hlt : r0 + 2 ^ 32 * r1 + 2 ^ 64 * r2 + 2 ^ 96 * r3 +
      2 ^ 128 * r4 + 2 ^ 160 * r5 + 2 ^ 192 * r6 + 2 ^ 224 * r7 < 2 ^ 256 := by omega
  rw [← hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem foldSubLimbs_eval8 (u0 u1 u2 u3 u4 u5 u6 u7 k : BitVec 32) (hk : k.toNat ≤ 4) :
    eval8 (foldSubLimbs u0 u1 u2 u3 u4 u5 u6 u7 k) =
      (eval8 [u0, u1, u2, u3, u4, u5, u6, u7] + 4 * 2 ^ 256 - k.toNat * p256Delta) % 2 ^ 256 := by
  unfold foldSubLimbs
  dsimp only
  rw [eval8_8, eval8_8]
  generalize hb0 : (if u0.ult k then 1#32 else 0#32) = b0
  generalize hr0 : u0 - k = r0
  generalize hb1 : (if u1.ult b0 then 1#32 else 0#32) = b1
  generalize hr1 : u1 - b0 = r1
  generalize hb2 : (if u2.ult b1 then 1#32 else 0#32) = b2
  generalize hr2 : u2 - b1 = r2
  generalize ha2 : k - b2 = a2
  generalize hr3 : u3 + a2 = r3
  generalize ha3 : (if r3.ult a2 then 1#32 else 0#32) = a3
  generalize hr4 : u4 + a3 = r4
  generalize ha4 : (if r4.ult a3 then 1#32 else 0#32) = a4
  generalize hr5 : u5 + a4 = r5
  generalize ha5 : (if r5.ult a4 then 1#32 else 0#32) = a5
  generalize ha5k : a5 + k = a5k
  generalize hr6 : u6 + a5k = r6
  generalize ha6 : (if r6.ult a5k then 1#32 else 0#32) = a6
  generalize hd7 : a6 - k = d7
  generalize hr7 : u7 + d7 = r7
  have e0 : r0.toNat + k.toNat = u0.toNat + b0.toNat * 2 ^ 32 := by
    rw [← hb0, bv32_ult_toNat, ← hr0]
    exact bv32_sub_borrow u0 k
  have e1 : r1.toNat + b0.toNat = u1.toNat + b1.toNat * 2 ^ 32 := by
    rw [← hb1, bv32_ult_toNat, ← hr1]
    exact bv32_sub_borrow u1 b0
  have e2 : r2.toNat + b1.toNat = u2.toNat + b2.toNat * 2 ^ 32 := by
    rw [← hb2, bv32_ult_toNat, ← hr2]
    exact bv32_sub_borrow u2 b1
  have e3 : r3.toNat + a3.toNat * 2 ^ 32 = u3.toNat + a2.toNat := by
    rw [← ha3, bv32_ult_toNat, ← hr3]
    exact bv32_add_carry u3 a2
  have e4 : r4.toNat + a4.toNat * 2 ^ 32 = u4.toNat + a3.toNat := by
    rw [← ha4, bv32_ult_toNat, ← hr4]
    exact bv32_add_carry u4 a3
  have e5 : r5.toNat + a5.toNat * 2 ^ 32 = u5.toNat + a4.toNat := by
    rw [← ha5, bv32_ult_toNat, ← hr5]
    exact bv32_add_carry u5 a4
  have e6 : r6.toNat + a6.toNat * 2 ^ 32 = u6.toNat + a5k.toNat := by
    rw [← ha6, bv32_ult_toNat, ← hr6]
    exact bv32_add_carry u6 a5k
  have hb0' : b0.toNat ≤ 1 := by rw [← hb0, bv32_ult_toNat]; split <;> omega
  have hb1' : b1.toNat ≤ 1 := by rw [← hb1, bv32_ult_toNat]; split <;> omega
  have hb2' : b2.toNat ≤ 1 := by rw [← hb2, bv32_ult_toNat]; split <;> omega
  have ha3' : a3.toNat ≤ 1 := by rw [← ha3, bv32_ult_toNat]; split <;> omega
  have ha4' : a4.toNat ≤ 1 := by rw [← ha4, bv32_ult_toNat]; split <;> omega
  have ha5' : a5.toNat ≤ 1 := by rw [← ha5, bv32_ult_toNat]; split <;> omega
  have ha6' : a6.toNat ≤ 1 := by rw [← ha6, bv32_ult_toNat]; split <;> omega
  have hb2_le : b2.toNat ≤ k.toNat := by
    by_cases hk0 : k.toNat = 0
    · have := u0.isLt; have := u1.isLt; have := u2.isLt; omega
    · omega
  have ha2' : a2.toNat + b2.toNat = k.toNat := by rw [← ha2, BitVec.toNat_sub]; omega
  have ha5k' : a5k.toNat = a5.toNat + k.toNat := by rw [← ha5k, BitVec.toNat_add]; omega
  have er7 : r7.toNat = (u7.toNat + a6.toNat + 2 ^ 32 - k.toNat) % 2 ^ 32 := by
    have h7 : r7 = u7 + a6 - k := by rw [← hr7, ← hd7]; wnf_bv
    rw [h7]
    have hu7 := u7.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add]
    omega
  exact foldSub_nat_arith hk r0.isLt r1.isLt r2.isLt r3.isLt r4.isLt r5.isLt r6.isLt r7.isLt
    e0 e1 e2 e3 e4 e5 e6 er7 ha2' ha5k'

/-- Exact `CtProfile.bao1x` leakage trace of `.Llazy_fold_sub_reg` (`0x008..0x05a`). -/
noncomputable def foldSubLeak (out retPc : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x08#32 4, .fetch 0x0c#32 2, .fetch 0x0e#32 2, .store out .W32
  , .fetch 0x10#32 4, .fetch 0x14#32 2, .fetch 0x16#32 2, .store (out + 4#32) .W32
  , .fetch 0x18#32 4, .fetch 0x1c#32 4, .fetch 0x20#32 4
  , .fetch 0x24#32 4, .store (out + 8#32) .W32
  , .fetch 0x28#32 4, .fetch 0x2c#32 4, .fetch 0x30#32 2, .store (out + 12#32) .W32
  , .fetch 0x32#32 4, .fetch 0x36#32 4, .fetch 0x3a#32 2, .store (out + 16#32) .W32
  , .fetch 0x3c#32 4, .fetch 0x40#32 4, .fetch 0x44#32 2, .store (out + 20#32) .W32
  , .fetch 0x46#32 2, .fetch 0x48#32 4, .fetch 0x4c#32 4
  , .fetch 0x50#32 2, .store (out + 24#32) .W32
  , .fetch 0x52#32 2, .fetch 0x54#32 2, .fetch 0x56#32 2, .store (out + 28#32) .W32
  , .fetch 0x58#32 2, .jalr retPc ]

/-- **Verified `.Llazy_fold_sub_reg` (`0x008..0x05a`):** folds `(s0,s1,gp,tp,x26,x27,a1,a2)` with
multiplier `a5 = k` into `out` (`a0`), preserving `a0`, `ra`, `sp`, `t0`, `t1`, `t2`, `R`. -/
theorem foldSub_reach {d : MachineData 32} {out retPc u0 u1 u2 u3 u4 u5 u6 u7 k : BitVec 32}
    {old : List (BitVec 32)} {R : Mem 32 → Prop}
    (ha0 : d.regs.get .x10 = out) (hra : d.regs.get .x1 = retPc)
    (hs0 : d.regs.get .x8 = u0) (hs1 : d.regs.get .x9 = u1)
    (hgp : d.regs.get .x3 = u2) (htp : d.regs.get .x4 = u3)
    (hx26 : d.regs.get .x26 = u4) (hx27 : d.regs.get .x27 = u5)
    (ha1 : d.regs.get .x11 = u6) (ha2 : d.regs.get .x12 = u7)
    (ha5 : d.regs.get .x15 = k)
    (hal : out.toNat % 4 = 0) (hret : retPc.toNat % 2 = 0)
    (hold : old.length = 8) (hmem : d.dmem =⋆ Eq ((words32ToBytes old).At out) ⋆ R) :
    ∃ dm' r',
      (dm' =⋆ Eq ((words32ToBytes (foldSubLimbs u0 u1 u2 u3 u4 u5 u6 u7 k)).At out) ⋆ R) ∧
      r'.get .x10 = out ∧ r'.get .x1 = retPc ∧ r'.get .x2 = d.regs.get .x2 ∧
      r'.get .x5 = d.regs.get .x5 ∧ r'.get .x6 = d.regs.get .x6 ∧ r'.get .x7 = d.regs.get .x7 ∧
      C0Reach ⟨d, Int64.ofNat 0x08⟩
        ⟨{ d with regs := r', dmem := dm' }, Int64.ofBitVec (retPc.zeroExtend 64)⟩
        (foldSubLeak out retPc) := by
  unfold foldSubLimbs
  dsimp only
  generalize hb0 : (if u0.ult k then 1#32 else 0#32) = b0
  generalize hr0 : u0 - k = r0
  generalize hb1 : (if u1.ult b0 then 1#32 else 0#32) = b1
  generalize hr1 : u1 - b0 = r1
  generalize hb2 : (if u2.ult b1 then 1#32 else 0#32) = b2
  generalize hr2 : u2 - b1 = r2
  generalize ha2v : k - b2 = a2v
  generalize hr3 : u3 + a2v = r3
  generalize ha3v : (if r3.ult a2v then 1#32 else 0#32) = a3v
  generalize hr4 : u4 + a3v = r4
  generalize ha4v : (if r4.ult a3v then 1#32 else 0#32) = a4v
  generalize hr5 : u5 + a4v = r5
  generalize ha5v : (if r5.ult a4v then 1#32 else 0#32) = a5v
  generalize ha5k : a5v + k = a5k
  generalize hr6 : u6 + a5k = r6
  generalize ha6v : (if r6.ult a5k then 1#32 else 0#32) = a6v
  generalize hd7 : a6v - k = d7
  generalize hr7 : u7 + d7 = r7
  let reg0 := (d.regs.set .x14 b0).set .x8 r0
  have a0 := alu_at (d := d) (regs' := reg0) (0x08 / 2)
    [(4, .SLTU .x14 .x8 .x15), (2, .SUB .x8 .x8 .x15)]
    (hev := by simp [c0EvalAluList, c0EvalAluOp, reg0, hs0, ha5, hb0, hr0])
  have ⟨hm0, sw0⟩ := sw_limb (d := { d with regs := reg0 }) 0x0e 2 0 .x8 r0 hmem hold hal
    (by simp [reg0]) (by simp [reg0, ha0])
  let dm0 := Mem.storeInt d.dmem (out + BitVec.ofNat 32 (4 * 0)) 4 r0.toInt
  let w0s := old.set 0 r0
  let reg1 := (reg0.set .x13 b1).set .x9 r1
  have a1 := alu_at (d := { d with regs := reg0, dmem := dm0 }) (regs' := reg1) (0x10 / 2)
    [(4, .SLTU .x13 .x9 .x14), (2, .SUB .x9 .x9 .x14)]
    (hev := by simp [c0EvalAluList, c0EvalAluOp, reg1, reg0, hs1, hb1, hr1])
  have ⟨hm1, sw1⟩ := sw_limb (d := { d with regs := reg1, dmem := dm0 }) 0x16 2 1 .x9 r1 hm0
    (by simp [hold]) hal (by simp [reg1]) (by simp [reg1, reg0, ha0])
  let dm1 := Mem.storeInt dm0 (out + BitVec.ofNat 32 (4 * 1)) 4 r1.toInt
  let w1s := w0s.set 1 r1
  let reg2 := ((reg1.set .x14 b2).set .x3 r2).set .x14 a2v
  have a2 := alu_at (d := { d with regs := reg1, dmem := dm1 }) (regs' := reg2) (0x18 / 2)
    [(4, .SLTU .x14 .x3 .x13), (4, .SUB .x3 .x3 .x13), (4, .SUB .x14 .x15 .x14)]
    (hev := by simp [c0EvalAluList, c0EvalAluOp, reg2, reg1, reg0, hgp, ha5, hb2, hr2, ha2v])
  have ⟨hm2, sw2⟩ := sw_limb (d := { d with regs := reg2, dmem := dm1 }) 0x24 4 2 .x3 r2 hm1
    (by simp [hold]) hal (by simp [reg2]) (by simp [reg2, reg1, reg0, ha0])
  let dm2 := Mem.storeInt dm1 (out + BitVec.ofNat 32 (4 * 2)) 4 r2.toInt
  let w2s := w1s.set 2 r2
  let reg3 := (reg2.set .x13 r3).set .x14 a3v
  have a3 := alu_at (d := { d with regs := reg2, dmem := dm2 }) (regs' := reg3) (0x28 / 2)
    [(4, .ADD .x13 .x4 .x14), (4, .SLTU .x14 .x13 .x14)]
    (hev := by simp [c0EvalAluList, c0EvalAluOp, reg3, reg2, reg1, reg0, htp, hr3, ha3v])
  have ⟨hm3, sw3⟩ := sw_limb (d := { d with regs := reg3, dmem := dm2 }) 0x30 2 3 .x13 r3 hm2
    (by simp [hold]) hal (by simp [reg3]) (by simp [reg3, reg2, reg1, reg0, ha0])
  let dm3 := Mem.storeInt dm2 (out + BitVec.ofNat 32 (4 * 3)) 4 r3.toInt
  let w3s := w2s.set 3 r3
  let reg4 := (reg3.set .x13 r4).set .x14 a4v
  have a4 := alu_at (d := { d with regs := reg3, dmem := dm3 }) (regs' := reg4) (0x32 / 2)
    [(4, .ADD .x13 .x26 .x14), (4, .SLTU .x14 .x13 .x14)]
    (hev := by simp [c0EvalAluList, c0EvalAluOp, reg4, reg3, reg2, reg1, reg0, hx26, hr4, ha4v])
  have ⟨hm4, sw4⟩ := sw_limb (d := { d with regs := reg4, dmem := dm3 }) 0x3a 2 4 .x13 r4 hm3
    (by simp [hold]) hal (by simp [reg4])
    (by simp [reg4, reg3, reg2, reg1, reg0, ha0])
  let dm4 := Mem.storeInt dm3 (out + BitVec.ofNat 32 (4 * 4)) 4 r4.toInt
  let w4s := w3s.set 4 r4
  let reg5 := (reg4.set .x13 r5).set .x14 a5v
  have a5 := alu_at (d := { d with regs := reg4, dmem := dm4 }) (regs' := reg5) (0x3c / 2)
    [(4, .ADD .x13 .x27 .x14), (4, .SLTU .x14 .x13 .x14)]
    (hev := by
      simp [c0EvalAluList, c0EvalAluOp, reg5, reg4, reg3, reg2, reg1, reg0, hx27, hr5, ha5v])
  have ⟨hm5, sw5⟩ := sw_limb (d := { d with regs := reg5, dmem := dm4 }) 0x44 2 5 .x13 r5 hm4
    (by simp [hold]) hal (by simp [reg5])
    (by simp [reg5, reg4, reg3, reg2, reg1, reg0, ha0])
  let dm5 := Mem.storeInt dm4 (out + BitVec.ofNat 32 (4 * 5)) 4 r5.toInt
  let w5s := w4s.set 5 r5
  let reg6 := ((reg5.set .x14 a5k).set .x13 r6).set .x14 a6v
  have a6 := alu_at (d := { d with regs := reg5, dmem := dm5 }) (regs' := reg6) (0x46 / 2)
    [(2, .ADD .x14 .x14 .x15), (4, .ADD .x13 .x11 .x14), (4, .SLTU .x14 .x13 .x14)]
    (hev := by simp [c0EvalAluList, c0EvalAluOp, reg6, reg5, reg4, reg3, reg2, reg1, reg0,
      ha1, ha5, ha5k, hr6, ha6v])
  have ⟨hm6, sw6⟩ := sw_limb (d := { d with regs := reg6, dmem := dm5 }) 0x50 2 6 .x13 r6 hm5
    (by simp [hold]) hal (by simp [reg6])
    (by simp [reg6, reg5, reg4, reg3, reg2, reg1, reg0, ha0])
  let dm6 := Mem.storeInt dm5 (out + BitVec.ofNat 32 (4 * 6)) 4 r6.toInt
  let w6s := w5s.set 6 r6
  let reg7 := (reg6.set .x14 d7).set .x12 r7
  have a7 := alu_at (d := { d with regs := reg6, dmem := dm6 }) (regs' := reg7) (0x52 / 2)
    [(2, .SUB .x14 .x14 .x15), (2, .ADD .x12 .x12 .x14)]
    (hev := by simp [c0EvalAluList, c0EvalAluOp, reg7, reg6, reg5, reg4, reg3, reg2, reg1, reg0,
      ha2, ha5, hd7, hr7])
  have ⟨hm7, sw7⟩ := sw_limb (d := { d with regs := reg7, dmem := dm6 }) 0x56 2 7 .x12 r7 hm6
    (by simp [hold]) hal (by simp [reg7])
    (by simp [reg7, reg6, reg5, reg4, reg3, reg2, reg1, reg0, ha0])
  let dm7 := Mem.storeInt dm6 (out + BitVec.ofNat 32 (4 * 7)) 4 r7.toInt
  have sret := C0Reach.step_jalr (d := { d with regs := reg7, dmem := dm7 })
    (fd_at 0x58 2 ⟨.JALR .x0 .x1 (.int64 0)⟩)
  have hlist : w6s.set 7 r7 = [r0, r1, r2, r3, r4, r5, r6, r7] := by
    rcases old with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3,
      _ | ⟨o4, _ | ⟨o5, _ | ⟨o6, _ | ⟨o7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try simp at hold
    rfl
  have hra7 : reg7.get .x1 = retPc := by
    simp [reg7, reg6, reg5, reg4, reg3, reg2, reg1, reg0, hra]
  have hretEq := bv32_jalr_even_self retPc hret
  refine ⟨dm7, reg7, hlist ▸ hm7,
    by simp [reg7, reg6, reg5, reg4, reg3, reg2, reg1, reg0, ha0], hra7,
    by simp [reg7, reg6, reg5, reg4, reg3, reg2, reg1, reg0],
    by simp [reg7, reg6, reg5, reg4, reg3, reg2, reg1, reg0],
    by simp [reg7, reg6, reg5, reg4, reg3, reg2, reg1, reg0],
    by simp [reg7, reg6, reg5, reg4, reg3, reg2, reg1, reg0], ?_⟩
  have hall := a0 ▸₁ sw0 ▸₁ a1 ▸₁ sw1 ▸₁ a2 ▸₁ sw2 ▸₁ a3 ▸₁ sw3 ▸₁ a4 ▸₁ sw4 ▸₁ a5 ▸₁ sw5 ▸₁
    a6 ▸₁ sw6 ▸₁ a7 ▸₁ sw7 ▸₁ sret
  refine hall.cast (by simp only [hra7, hretEq, RegFile.set_x0]) ?_
  simp only [foldSubLeak, c0AluListLeak, hra7, hretEq, List.cons_append, List.nil_append,
    show out + BitVec.ofNat 32 (4 * 0) = out by simp]
  rfl

/-! ## 4. `fe_freeze` (`0x504..0x540` → `.Llazy_load8` + `.Llazy_fold_add_reg`) -/

/-- Pure 8-limb predicate bit `k ∈ {0, 1}` computed by `fe_freeze` (`0x508..0x53e`). -/
def feFreezeBit (u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 32) : BitVec 32 :=
  let t0 := (u0 &&& u1 &&& u2) + 1#32
  let c0 : BitVec 32 := if t0.ult 1#32 then 1#32 else 0#32
  let m := c0 ||| (u3 ||| u4 ||| u5)
  let c1 : BitVec 32 := if (0#32).ult m then 1#32 else 0#32
  let s6 := u6 + c1
  let c6a : BitVec 32 := if s6.ult c1 then 1#32 else 0#32
  let s6b := s6 + (0#32 - 2#32)
  let c6b : BitVec 32 := if s6b.ult (0#32 - 2#32) then 1#32 else 0#32
  let c6 := c6b ||| c6a
  let s7 := u7 + c6
  if s7.ult c6 then 1#32 else 0#32

private theorem feFreezeBit_top (u6 u7 c1 : BitVec 32) (hc1 : c1 = 0#32 ∨ c1 = 1#32) :
    (if (u7 + ((if (u6 + c1 + (0#32 - 2#32)).ult (0#32 - 2#32) then 1#32 else 0#32) |||
        (if (u6 + c1).ult c1 then 1#32 else 0#32))).ult
        ((if (u6 + c1 + (0#32 - 2#32)).ult (0#32 - 2#32) then 1#32 else 0#32) |||
        (if (u6 + c1).ult c1 then 1#32 else 0#32)) then 1#32 else 0#32).toNat =
      if u7.toNat = 0xffffffff ∧ u6.toNat + c1.toNat ≥ 2 then 1 else 0 := by
  have hm2 : (0#32 : BitVec 32) - 2#32 = 0xfffffffe#32 := rfl
  have hm2n : (0xfffffffe#32 : BitVec 32).toNat = 0xfffffffe := rfl
  have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
  have hu6 := u6.isLt
  have hu7 := u7.isLt
  rw [hm2]
  have hcarry6 : ((if (u6 + c1 + 0xfffffffe#32).ult 0xfffffffe#32 then 1#32 else 0#32) |||
      (if (u6 + c1).ult c1 then 1#32 else 0#32)) =
      if u6.toNat + c1.toNat ≥ 2 then 1#32 else 0#32 := by
    rcases hc1 with rfl | rfl
    · simp only [BitVec.add_zero, show u6.ult 0#32 = false by simp [BitVec.ult],
        Bool.false_eq_true, ↓reduceIte, BitVec.or_zero]
      have hcb : (u6 + 0xfffffffe#32).ult 0xfffffffe#32 = true ↔ u6.toNat ≥ 2 := by
        rw [BitVec.ult, BitVec.toNat_add, hm2n]
        simp only [decide_eq_true_eq]
        omega
      have h0n : (0#32 : BitVec 32).toNat = 0 := rfl
      by_cases h6 : u6.toNat ≥ 2
      · simp [hcb.mpr h6, h6, h0n]
      · have hcb' : (u6 + 0xfffffffe#32).ult 0xfffffffe#32 = false :=
          Bool.eq_false_iff.mpr fun ht => h6 (hcb.mp ht)
        simp [hcb', h6, h0n]
    · by_cases hmax : u6.toNat = 0xffffffff
      · have : u6 = 0xffffffff#32 := BitVec.eq_of_toNat_eq hmax
        subst this
        decide
      · have hu61 : (u6 + 1#32).toNat = u6.toNat + 1 := by
          rw [BitVec.toNat_add, h1n]
          omega
        have hca : (u6 + 1#32).ult 1#32 = false := by
          rw [BitVec.ult, hu61, h1n]
          simp only [decide_eq_false_iff_not]
          omega
        simp only [hca, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero]
        have hcb : (u6 + 1#32 + 0xfffffffe#32).ult 0xfffffffe#32 = true ↔ u6.toNat + 1 ≥ 2 := by
          rw [BitVec.ult, BitVec.toNat_add, hu61, hm2n]
          simp only [decide_eq_true_eq]
          omega
        by_cases h6 : u6.toNat + 1 ≥ 2
        · simp [hcb.mpr h6, h6]
        · have hcb' : (u6 + 1#32 + 0xfffffffe#32).ult 0xfffffffe#32 = false :=
            Bool.eq_false_iff.mpr fun ht => h6 (hcb.mp ht)
          simp [hcb', h6]
  rw [hcarry6]
  by_cases h6 : u6.toNat + c1.toNat ≥ 2
  · simp only [h6, ↓reduceIte, and_true]
    by_cases h7 : u7.toNat = 0xffffffff
    · have : u7 = 0xffffffff#32 := BitVec.eq_of_toNat_eq h7
      subst this
      decide
    · have hlt : (u7 + 1#32).ult 1#32 = false := by
        rw [BitVec.ult, BitVec.toNat_add, h1n]
        simp only [decide_eq_false_iff_not]
        omega
      simp [hlt, h7]
  · simp only [h6, ↓reduceIte, and_false, BitVec.add_zero]
    have hlt : u7.ult 0#32 = false := by simp [BitVec.ult]
    simp [hlt]

theorem feFreezeBit_spec (u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 32) :
    (feFreezeBit u0 u1 u2 u3 u4 u5 u6 u7).toNat =
      if p256 ≤ eval8 [u0, u1, u2, u3, u4, u5, u6, u7] then 1 else 0 := by
  have hge := feFreezeGeP_iff (L := [u0, u1, u2, u3, u4, u5, u6, u7].map BitVec.toNat)
    ⟨rfl, by
      simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ ⟨b, _, rfl⟩
      exact b.isLt⟩
  have hge' : eval8 [u0, u1, u2, u3, u4, u5, u6, u7] ≥ p256 ↔
      u7.toNat = 0xffffffff ∧
      u6.toNat + (if (u0.toNat = 0xffffffff ∧ u1.toNat = 0xffffffff ∧ u2.toNat = 0xffffffff) ∨
        u3.toNat ≠ 0 ∨ u4.toNat ≠ 0 ∨ u5.toNat ≠ 0 then 1 else 0) ≥ 2 := by
    simpa [eval8, feFreezeGeP] using hge.symm
  have hand : (u0 &&& u1 &&& u2) = 0xffffffff#32 ↔
      u0.toNat = 0xffffffff ∧ u1.toNat = 0xffffffff ∧ u2.toNat = 0xffffffff := by
    rw [bv32_and_eq_allOnes, bv32_and_eq_allOnes]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h0, h1', h2⟩
      exact ⟨⟨BitVec.eq_of_toNat_eq h0, BitVec.eq_of_toNat_eq h1'⟩, BitVec.eq_of_toNat_eq h2⟩
  have hc0 : ((u0 &&& u1 &&& u2) + 1#32).ult 1#32 = true ↔
      u0.toNat = 0xffffffff ∧ u1.toNat = 0xffffffff ∧ u2.toNat = 0xffffffff := by
    rw [← hand]
    have hx := (u0 &&& u1 &&& u2).isLt
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_true_eq] at h
      rw [BitVec.toNat_ofNat]
      omega
    · intro h
      rw [h]
      decide
  have hor0 : (u3 ||| u4 ||| u5) = 0#32 ↔ u3.toNat = 0 ∧ u4.toNat = 0 ∧ u5.toNat = 0 := by
    rw [bv32_or_eq_zero, bv32_or_eq_zero]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h3, h4, h5⟩
      exact ⟨⟨BitVec.eq_of_toNat_eq h3, BitVec.eq_of_toNat_eq h4⟩, BitVec.eq_of_toNat_eq h5⟩
  unfold feFreezeBit
  dsimp only
  generalize hc0v : (if ((u0 &&& u1 &&& u2) + 1#32).ult 1#32 then 1#32 else 0#32) = c0
  generalize hc1v : (if (0#32).ult (c0 ||| (u3 ||| u4 ||| u5)) then 1#32 else 0#32) = c1
  have hc1_iff : c1 = 1#32 ↔
      (u0.toNat = 0xffffffff ∧ u1.toNat = 0xffffffff ∧ u2.toNat = 0xffffffff) ∨
      u3.toNat ≠ 0 ∨ u4.toNat ≠ 0 ∨ u5.toNat ≠ 0 := by
    have hlt0 : ∀ x : BitVec 32, (0#32).ult x = true ↔ x ≠ 0#32 := fun x => by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
      constructor
      · intro h h0; subst h0; simp at h
      · intro hne
        have : x.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
        omega
    have hor1 : (c0 ||| (u3 ||| u4 ||| u5)) ≠ 0#32 ↔ c0 ≠ 0#32 ∨ (u3 ||| u4 ||| u5) ≠ 0#32 := by
      have h0 := bv32_or_eq_zero c0 (u3 ||| u4 ||| u5)
      constructor
      · intro hne
        by_cases hc : c0 = 0#32
        · exact Or.inr fun hu => hne (h0.mpr ⟨hc, hu⟩)
        · exact Or.inl hc
      · rintro (hc | hu) hzero
        · exact hc (h0.mp hzero).1
        · exact hu (h0.mp hzero).2
    have hc0_ne : c0 ≠ 0#32 ↔ ((u0 &&& u1 &&& u2) + 1#32).ult 1#32 = true := by
      rw [← hc0v]
      split
      · rename_i h
        simp [h]
      · rename_i h
        simp [h]
    rw [← hc1v]
    split
    · rename_i h
      simp only [true_iff]
      rw [hlt0, hor1, hc0_ne, hc0] at h
      rcases h with h | h
      · exact Or.inl h
      · by_cases h3 : u3.toNat = 0
        · by_cases h4 : u4.toNat = 0
          · by_cases h5 : u5.toNat = 0
            · exact absurd (hor0.mpr ⟨h3, h4, h5⟩) h
            · exact Or.inr (Or.inr (Or.inr h5))
          · exact Or.inr (Or.inr (Or.inl h4))
        · exact Or.inr (Or.inl h3)
    · rename_i h
      simp only [show (0#32 : BitVec 32) ≠ 1#32 by decide, false_iff]
      intro hor
      apply h
      rw [hlt0, hor1, hc0_ne, hc0]
      rcases hor with h012 | h3 | h4 | h5
      · exact Or.inl h012
      · exact Or.inr fun hz => h3 (hor0.mp hz).1
      · exact Or.inr fun hz => h4 (hor0.mp hz).2.1
      · exact Or.inr fun hz => h5 (hor0.mp hz).2.2
  have hc1_val : c1 = 0#32 ∨ c1 = 1#32 := by rw [← hc1v]; split <;> simp
  rw [feFreezeBit_top u6 u7 c1 hc1_val]
  have hc1_nat : c1.toNat =
      if (u0.toNat = 0xffffffff ∧ u1.toNat = 0xffffffff ∧ u2.toNat = 0xffffffff) ∨
        u3.toNat ≠ 0 ∨ u4.toNat ≠ 0 ∨ u5.toNat ≠ 0 then 1 else 0 := by
    rcases hc1_val with hc1z | hc1o
    · rw [hc1z]
      have hno : ¬ ((u0.toNat = 0xffffffff ∧ u1.toNat = 0xffffffff ∧ u2.toNat = 0xffffffff) ∨
          u3.toNat ≠ 0 ∨ u4.toNat ≠ 0 ∨ u5.toNat ≠ 0) :=
        fun h => absurd (hc1_iff.mpr h) (by rw [hc1z]; decide)
      simp [hno]
    · rw [hc1o]
      simp [hc1_iff.mp hc1o]
  rw [hc1_nat]
  by_cases hp : p256 ≤ eval8 [u0, u1, u2, u3, u4, u5, u6, u7]
  · simp [hp, hge'.mp hp]
  · have hno : ¬ (u7.toNat = 0xffffffff ∧
        u6.toNat + (if (u0.toNat = 0xffffffff ∧ u1.toNat = 0xffffffff ∧ u2.toNat = 0xffffffff) ∨
          u3.toNat ≠ 0 ∨ u4.toNat ≠ 0 ∨ u5.toNat ≠ 0 then 1 else 0) ≥ 2) :=
      fun h => hp (hge'.mpr h)
    simp [hp, hno]

/-- Exact `CtProfile.bao1x` leakage trace of `fe_freeze` (`0x504..0x540` → `.Llazy_load8` +
`.Llazy_fold_add_reg`). -/
noncomputable def feFreezeLeak (out retPc : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x504#32 4, .jump] ++
  lazyLoad8Leak out 0x508#32 ++
  [ .fetch 0x508#32 2, .fetch 0x50a#32 2, .fetch 0x50c#32 4, .fetch 0x510#32 2
  , .fetch 0x512#32 4, .fetch 0x516#32 4, .fetch 0x51a#32 4, .fetch 0x51e#32 2
  , .fetch 0x520#32 4, .fetch 0x524#32 4, .fetch 0x528#32 4, .fetch 0x52c#32 2
  , .fetch 0x52e#32 2, .fetch 0x530#32 4, .fetch 0x534#32 2, .fetch 0x536#32 4
  , .fetch 0x53a#32 4, .fetch 0x53e#32 2, .jump ] ++
  foldAddLeak out retPc

private theorem feFreeze_alu1 {d : MachineData 32} {r1 : RegFile 32} {u0 u1 u2 : BitVec 32}
    (hr1_s0 : r1.get .x8 = u0) (hr1_s1 : r1.get .x9 = u1) (hr1_gp : r1.get .x3 = u2) :
    let c0 : BitVec 32 := if ((u0 &&& u1 &&& u2) + 1#32).ult 1#32 then 1#32 else 0#32
    ∃ r2a,
      (∀ r, r ≠ .x13 → r ≠ .x15 → r2a.get r = r1.get r) ∧
      r2a.get .x15 = c0 ∧
      C0Reach ⟨{ d with regs := r1 }, Int64.ofNat 0x508⟩
        ⟨{ d with regs := r2a }, Int64.ofNat 0x516⟩
        [.fetch 0x508#32 2, .fetch 0x50a#32 2, .fetch 0x50c#32 4,
         .fetch 0x510#32 2, .fetch 0x512#32 4] := by
  let ops : List (Nat × Operation) :=
    [ (2, .ADD .x13 .x0 .x8), (2, .AND .x13 .x13 .x9), (4, .AND .x13 .x13 .x3)
    , (2, .ADDI .x13 .x13 (.int64 1)), (4, .SLTIU .x15 .x13 (.int64 1)) ]
  let c0 : BitVec 32 := if ((u0 &&& u1 &&& u2) + 1#32).ult 1#32 then 1#32 else 0#32
  let r2a := ((((r1.set .x13 u0).set .x13 (u0 &&& u1)).set .x13 (u0 &&& u1 &&& u2)).set
    .x13 ((u0 &&& u1 &&& u2) + 1#32)).set .x15 c0
  have s := C0Reach.step_aluList (d := { d with regs := r1 }) (i := 0x508 / 2)
    (ops := ops) (regs' := r2a) (by rw [c0TextHws_length]; decide) (by decide +kernel)
    (by simp [ops, c0EvalAluList, c0EvalAluOp, r2a, c0, hr1_s0, hr1_s1, hr1_gp])
  have hpc : c0AluListEndPc (Int64.ofNat (2 * (0x508 / 2))) ops = Int64.ofNat 0x516 := by
    simp only [ops]
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hL : c0AluListLeak (Int64.ofNat (2 * (0x508 / 2))) ops =
      [.fetch 0x508#32 2, .fetch 0x50a#32 2, .fetch 0x50c#32 4,
       .fetch 0x510#32 2, .fetch 0x512#32 4] := by
    simp only [ops]
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  refine ⟨r2a, fun r h13 h15 => by simp [r2a, RegFile.get_set_of_ne, h13.symm, h15.symm],
    by simp [r2a]; rfl, s.cast (by rw [hpc]) hL⟩

private theorem feFreeze_alu2 {d : MachineData 32} {r2a : RegFile 32} {u3 u4 u5 u6 c0 : BitVec 32}
    (hr_tp : r2a.get .x4 = u3) (hr_26 : r2a.get .x26 = u4) (hr_27 : r2a.get .x27 = u5)
    (hr_a1 : r2a.get .x11 = u6) (hr_15 : r2a.get .x15 = c0) :
    let c1 : BitVec 32 := if (0#32).ult (c0 ||| (u3 ||| u4 ||| u5)) then 1#32 else 0#32
    let s6 := u6 + c1
    let c6a : BitVec 32 := if s6.ult c1 then 1#32 else 0#32
    ∃ r2b,
      (∀ r, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r2b.get r = r2a.get r) ∧
      r2b.get .x13 = s6 ∧ r2b.get .x14 = c6a ∧
      C0Reach ⟨{ d with regs := r2a }, Int64.ofNat 0x516⟩
        ⟨{ d with regs := r2b }, Int64.ofNat 0x52c⟩
        [.fetch 0x516#32 4, .fetch 0x51a#32 4, .fetch 0x51e#32 2,
         .fetch 0x520#32 4, .fetch 0x524#32 4, .fetch 0x528#32 4] := by
  let ops : List (Nat × Operation) :=
    [ (4, .OR .x13 .x4 .x26), (4, .OR .x13 .x13 .x27), (2, .OR .x15 .x15 .x13)
    , (4, .SLTU .x15 .x0 .x15), (4, .ADD .x13 .x11 .x15), (4, .SLTU .x14 .x13 .x15) ]
  let c1 : BitVec 32 := if (0#32).ult (c0 ||| (u3 ||| u4 ||| u5)) then 1#32 else 0#32
  let s6 := u6 + c1
  let c6a : BitVec 32 := if s6.ult c1 then 1#32 else 0#32
  let r2b := (((((r2a.set .x13 (u3 ||| u4)).set .x13 (u3 ||| u4 ||| u5)).set
    .x15 (c0 ||| (u3 ||| u4 ||| u5))).set .x15 c1).set .x13 s6).set .x14 c6a
  have s := C0Reach.step_aluList (d := { d with regs := r2a }) (i := 0x516 / 2)
    (ops := ops) (regs' := r2b) (by rw [c0TextHws_length]; decide) (by decide +kernel)
    (by simp [ops, c0EvalAluList, c0EvalAluOp, r2b, c1, s6, c6a, hr_tp, hr_26, hr_27, hr_a1, hr_15])
  have hpc : c0AluListEndPc (Int64.ofNat (2 * (0x516 / 2))) ops = Int64.ofNat 0x52c := by
    simp only [ops]
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hL : c0AluListLeak (Int64.ofNat (2 * (0x516 / 2))) ops =
      [.fetch 0x516#32 4, .fetch 0x51a#32 4, .fetch 0x51e#32 2,
       .fetch 0x520#32 4, .fetch 0x524#32 4, .fetch 0x528#32 4] := by
    simp only [ops]
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  refine ⟨r2b, fun r h13 h14 h15 => by
      simp [r2b, RegFile.get_set_of_ne, h13.symm, h14.symm, h15.symm],
    by simp [r2b]; rfl, by simp [r2b]; rfl, s.cast (by rw [hpc]) hL⟩

private theorem feFreeze_alu3 {d : MachineData 32} {r2b : RegFile 32} {u7 s6 c6a : BitVec 32}
    (hr_a2 : r2b.get .x12 = u7) (hr_13 : r2b.get .x13 = s6) (hr_14 : r2b.get .x14 = c6a) :
    let s6b := s6 + (0#32 - 2#32)
    let c6b : BitVec 32 := if s6b.ult (0#32 - 2#32) then 1#32 else 0#32
    let c6 := c6b ||| c6a
    let s7 := u7 + c6
    let kf : BitVec 32 := if s7.ult c6 then 1#32 else 0#32
    ∃ r2,
      (∀ r, r ≠ .x13 → r ≠ .x15 → r2.get r = r2b.get r) ∧
      r2.get .x15 = kf ∧
      C0Reach ⟨{ d with regs := r2b }, Int64.ofNat 0x52c⟩
        ⟨{ d with regs := r2 }, Int64.ofNat 0x53e⟩
        [.fetch 0x52c#32 2, .fetch 0x52e#32 2, .fetch 0x530#32 4,
         .fetch 0x534#32 2, .fetch 0x536#32 4, .fetch 0x53a#32 4] := by
  let ops : List (Nat × Operation) :=
    [ (2, .ADDI .x15 .x0 (.int64 (-2))), (2, .ADD .x13 .x13 .x15)
    , (4, .SLTU .x15 .x13 .x15), (2, .OR .x15 .x15 .x14)
    , (4, .ADD .x13 .x12 .x15), (4, .SLTU .x15 .x13 .x15) ]
  have hm2 : BitVec.setWidth 32 (Int64.toBitVec (-2)) = 0#32 - 2#32 := rfl
  generalize hm2v : (0#32 : BitVec 32) - 2#32 = m2
  rw [hm2v] at hm2
  let s6b := s6 + m2
  let c6b : BitVec 32 := if s6b.ult m2 then 1#32 else 0#32
  let c6 := c6b ||| c6a
  let s7 := u7 + c6
  let kf : BitVec 32 := if s7.ult c6 then 1#32 else 0#32
  let r2 := (((((r2b.set .x15 m2).set .x13 s6b).set .x15 c6b).set .x15 c6).set
    .x13 s7).set .x15 kf
  have hev : c0EvalAluList ops r2b = some r2 := by
    dsimp only [ops, c0EvalAluList, c0EvalAluOp]
    simp only [RegFile.get_x0, BitVec.zero_add, hm2, RegFile.get_set_same,
      RegFile.get_set_of_ne, hr_a2, hr_13, hr_14, ne_eq, reduceCtorEq, not_false_eq_true]
    rfl
  have s := C0Reach.step_aluList (d := { d with regs := r2b }) (i := 0x52c / 2)
    (ops := ops) (regs' := r2) (by rw [c0TextHws_length]; decide) (by decide +kernel) hev
  have hpc : c0AluListEndPc (Int64.ofNat (2 * (0x52c / 2))) ops = Int64.ofNat 0x53e := by
    simp only [ops]
    repeat rw [c0AluListEndPc_ofNat_cons _ _ _ _ (by decide)]
    rfl
  have hL : c0AluListLeak (Int64.ofNat (2 * (0x52c / 2))) ops =
      [.fetch 0x52c#32 2, .fetch 0x52e#32 2, .fetch 0x530#32 4,
       .fetch 0x534#32 2, .fetch 0x536#32 4, .fetch 0x53a#32 4] := by
    simp only [ops]
    repeat rw [c0AluListLeak_ofNat_cons _ _ _ _ (by decide)]
    rfl
  refine ⟨r2, fun r h13 h15 => by simp [r2, RegFile.get_set_of_ne, h13.symm, h15.symm],
    by simp [r2]; rfl, s.cast (by rw [hpc]) hL⟩

private theorem feFreeze_alu_aux {d : MachineData 32} {r1 : RegFile 32}
    {u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 32}
    (hr1_s0 : r1.get .x8 = u0) (hr1_s1 : r1.get .x9 = u1)
    (hr1_gp : r1.get .x3 = u2) (hr1_tp : r1.get .x4 = u3)
    (hr1_26 : r1.get .x26 = u4) (hr1_27 : r1.get .x27 = u5)
    (hr1_a1 : r1.get .x11 = u6) (hr1_a2 : r1.get .x12 = u7) :
    ∃ r2,
      (∀ r, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r2.get r = r1.get r) ∧
      r2.get .x15 = feFreezeBit u0 u1 u2 u3 u4 u5 u6 u7 ∧
      C0Reach ⟨{ d with regs := r1 }, Int64.ofNat 0x508⟩
        ⟨{ d with regs := r2 }, Int64.ofNat 0x53e⟩
        [ .fetch 0x508#32 2, .fetch 0x50a#32 2, .fetch 0x50c#32 4, .fetch 0x510#32 2
        , .fetch 0x512#32 4, .fetch 0x516#32 4, .fetch 0x51a#32 4, .fetch 0x51e#32 2
        , .fetch 0x520#32 4, .fetch 0x524#32 4, .fetch 0x528#32 4, .fetch 0x52c#32 2
        , .fetch 0x52e#32 2, .fetch 0x530#32 4, .fetch 0x534#32 2, .fetch 0x536#32 4
        , .fetch 0x53a#32 4 ] := by
  obtain ⟨r2a, h2a_eq, h2a_15, s2a⟩ := feFreeze_alu1 (d := d) hr1_s0 hr1_s1 hr1_gp
  obtain ⟨r2b, h2b_eq, h2b_13, h2b_14, s2b⟩ := feFreeze_alu2 (d := d)
    (by rw [h2a_eq .x4 (by decide) (by decide), hr1_tp])
    (by rw [h2a_eq .x26 (by decide) (by decide), hr1_26])
    (by rw [h2a_eq .x27 (by decide) (by decide), hr1_27])
    (by rw [h2a_eq .x11 (by decide) (by decide), hr1_a1]) h2a_15
  obtain ⟨r2, h2_eq, h2_15, s2c⟩ := feFreeze_alu3 (d := d)
    (by rw [h2b_eq .x12 (by decide) (by decide) (by decide),
      h2a_eq .x12 (by decide) (by decide), hr1_a2]) h2b_13 h2b_14
  refine ⟨r2, fun r h13 h14 h15 => by rw [h2_eq r h13 h15, h2b_eq r h13 h14 h15, h2a_eq r h13 h15],
    h2_15, (s2a.trans (s2b.trans s2c)).cast rfl rfl⟩

/-- **Verified `fe_freeze` (`0x504..0x540`):** freezes 8 limbs at `a0` in place to
`P256FieldMath.feFreeze (eval8 xs)`, preserving `a0`, `ra`, `sp`, `t0`, `t1`, `R`. -/
theorem feFreeze_reach {d : MachineData 32} {out retPc : BitVec 32}
    {xs : List (BitVec 32)} {R : Mem 32 → Prop}
    (ha0 : d.regs.get .x10 = out) (hra : d.regs.get .x1 = retPc)
    (hal : out.toNat % 4 = 0) (hret : retPc.toNat % 2 = 0)
    (hxs : xs.length = 8) (hmem : d.dmem =⋆ Eq ((words32ToBytes xs).At out) ⋆ R) :
    ∃ zs dm' r',
      zs.length = 8 ∧
      eval8 zs = feFreeze (eval8 xs) ∧
      (dm' =⋆ Eq ((words32ToBytes zs).At out) ⋆ R) ∧
      r'.get .x10 = out ∧ r'.get .x1 = retPc ∧ r'.get .x2 = d.regs.get .x2 ∧
      r'.get .x5 = d.regs.get .x5 ∧ r'.get .x6 = d.regs.get .x6 ∧
      C0Reach ⟨d, Int64.ofNat 0x504⟩
        ⟨{ d with regs := r', dmem := dm' }, Int64.ofBitVec (retPc.zeroExtend 64)⟩
        (feFreezeLeak out retPc) := by
  rcases xs with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3,
    _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at hxs
  have s0 := C0Reach.step_jal (d := d) (fd_at 0x504 4 ⟨.JAL .x7 (.int64 (-1194))⟩) (by decide)
  have hm : HasWords32 d.dmem out [u0, u1, u2, u3, u4, u5, u6, u7] :=
    hasWords32_of_sep hmem (by simp)
  have s1 := lazyLoad8_reach (d := { d with regs := d.regs.set .x7 0x508#32 }) (retPc := 0x508#32)
    (by simp [ha0]) (by simp) hal (by decide) hm
  obtain ⟨r1, hr1⟩ : ∃ r,
      (((((((((d.regs.set .x7 0x508#32).set .x8 u0).set .x9 u1).set .x3 u2).set
        .x4 u3).set .x13 u5).set .x27 u5).set .x26 u4).set .x11 u6).set .x12 u7 = r := ⟨_, rfl⟩
  obtain ⟨r2, hr2_eq, hr2_15, s2⟩ := feFreeze_alu_aux (d := d) (r1 := r1)
    (u0 := u0) (u1 := u1) (u2 := u2) (u3 := u3) (u4 := u4) (u5 := u5) (u6 := u6) (u7 := u7)
    (by rw [← hr1]; simp) (by rw [← hr1]; simp) (by rw [← hr1]; simp) (by rw [← hr1]; simp)
    (by rw [← hr1]; simp) (by rw [← hr1]; simp) (by rw [← hr1]; simp) (by rw [← hr1]; simp)
  have hr2_k (r : Reg) (h13 : r ≠ .x13 := by decide) (h14 : r ≠ .x14 := by decide)
      (h15 : r ≠ .x15 := by decide) : r2.get r = r1.get r := hr2_eq r h13 h14 h15
  have s3 := C0Reach.step_jal (d := { d with regs := r2 })
    (fd_at 0x53e 2 ⟨.JAL .x0 (.int64 (-1006))⟩) (by decide)
  obtain ⟨dm', r', hdm', hra0, hrra, hrsp, hrt0, hrt1, _, s4⟩ := foldAdd_reach
    (d := { d with regs := r2 }) (out := out) (retPc := retPc)
    (u0 := u0) (u1 := u1) (u2 := u2) (u3 := u3) (u4 := u4) (u5 := u5) (u6 := u6) (u7 := u7)
    (k := feFreezeBit u0 u1 u2 u3 u4 u5 u6 u7)
    (old := [u0, u1, u2, u3, u4, u5, u6, u7]) (R := R)
    (by rw [hr2_k .x10, ← hr1]; simp [ha0]) (by rw [hr2_k .x1, ← hr1]; simp [hra])
    (by rw [hr2_k .x8, ← hr1]; simp) (by rw [hr2_k .x9, ← hr1]; simp)
    (by rw [hr2_k .x3, ← hr1]; simp) (by rw [hr2_k .x4, ← hr1]; simp)
    (by rw [hr2_k .x26, ← hr1]; simp) (by rw [hr2_k .x27, ← hr1]; simp)
    (by rw [hr2_k .x11, ← hr1]; simp) (by rw [hr2_k .x12, ← hr1]; simp)
    hr2_15 hal hret rfl hmem
  have hk_bit := feFreezeBit_spec u0 u1 u2 u3 u4 u5 u6 u7
  have heval : eval8 (foldAddLimbs u0 u1 u2 u3 u4 u5 u6 u7 (feFreezeBit u0 u1 u2 u3 u4 u5 u6 u7)) =
      feFreeze (eval8 [u0, u1, u2, u3, u4, u5, u6, u7]) := by
    rw [foldAddLimbs_eval8 _ _ _ _ _ _ _ _ _ (by rw [hk_bit]; split <;> omega), hk_bit]
    rfl
  refine ⟨foldAddLimbs u0 u1 u2 u3 u4 u5 u6 u7 (feFreezeBit u0 u1 u2 u3 u4 u5 u6 u7),
    dm', r', rfl, heval, hdm', hra0, hrra,
    by rw [hrsp, hr2_k .x2, ← hr1]; simp, by rw [hrt0, hr2_k .x5, ← hr1]; simp,
    by rw [hrt1, hr2_k .x6, ← hr1]; simp, ?_⟩
  have hpc0 : Int64.ofBitVec (((Int64.ofNat 0x504 + -1194).toBitVec.setWidth 32).zeroExtend 64) =
      Int64.ofNat 0x5a := by decide
  have hpc1 : Int64.ofBitVec ((0x508#32 : BitVec 32).zeroExtend 64) = Int64.ofNat 0x508 := by decide
  have hpc3 : Int64.ofBitVec (((Int64.ofNat 0x53e + -1006).toBitVec.setWidth 32).zeroExtend 64) =
      Int64.ofNat 0x150 := by decide
  have hall := s0.trans_eq (by rw [hpc0]; rfl)
    (s1.trans_eq (by simp only [hr1, hpc1])
    (s2.trans (s3.trans_eq (by simp only [RegFile.set_x0, hpc3]) s4)))
  refine hall.cast rfl ?_
  have h504 : BitVec.setWidth 32 (Int64.ofNat 0x504).toBitVec = 0x504#32 := rfl
  have h53e : BitVec.setWidth 32 (Int64.ofNat 0x53e).toBitVec = 0x53e#32 := rfl
  simp only [feFreezeLeak, h504, h53e, List.append_assoc, List.cons_append, List.nil_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
