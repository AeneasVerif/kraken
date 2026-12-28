/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FeMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FieldAdd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FieldSub
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256CurveMath
import Kraken.RISCV.Regs

/-!
# Shared Core 2 & 3 Bytecode Interpreter (`run_bc`, `0x0590`) & Curve Formulas
(`Ecdsa4Bio.Core23BcRun`)

Verifies the 8-slot XYZZ bytecode interpreter `run_bc` (`0x0590 .. 0x05e2`, byte-identical in
`p256_4core_c2` and `p256_4core_c3`) over `CoreIoExec`, `Slots8`, and `P256CurveMath`:
1. `Slots8` focus/update/frame-read lemmas + `coreIoExec_collapse_privFifo` (collapses arbitrary
   private-FIFO sequences to `≤ 2` ops preserving `SharedCommStateEq`).
2. `bcRun_io`: generic recursive `CoreIoExec` proof for any valid bytecode list `bc : List BcInsn`
   terminated by `0xffff#16`, with secret-independent `bcRunPcs bc` and exact `evalBc` mod `p256`.
3. Instantiations for ALL 5 `.rodata` curve programs (`bc_dbl`, `bc_mmadd`, `bc_xyzz_add`,
   `bc_e8_c2_r`, `bc_dbl_xzz`) with direct links to `P256CurveMath`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

private theorem pcAt_eq_bc {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

private theorem montMul_mod_eq (a b : Nat) : montMul (a % p256) (b % p256) = montMul a b := by
  change ((a % p256) * (b % p256) * p256RInv) % p256 = (a * b * p256RInv) % p256
  simp only [Nat.mul_mod, Nat.mod_mod]

private theorem montMul_lt (a b : Nat) : montMul a b < p256 := by
  change (a * b * p256RInv) % p256 < p256
  exact Nat.mod_lt _ p256_pos

private theorem montMul_mod (a b : Nat) : montMul a b % p256 = montMul a b :=
  Nat.mod_eq_of_lt (montMul_lt a b)

private theorem fpAdd_mod_eq (a b : Nat) : fpAdd (a % p256) (b % p256) = fpAdd a b := by
  unfold fpAdd; simp only [Nat.add_mod, Nat.mod_mod]

private theorem fpSub_mod_eq (a b : Nat) : fpSub (a % p256) (b % p256) = fpSub a b := by
  unfold fpSub; rw [Nat.mod_mod, Nat.mod_mod]

private theorem montSqr_eq (a : Nat) : montSqr a = montMul a a := rfl

private theorem fpSub_fpSub_eq (a b : Nat) : fpSub (fpSub a b) b = fpSub a (fpAdd b b) := by
  unfold fpSub fpAdd
  have hp := p256_pos
  generalize p256 = P at hp ⊢
  have ha : a % P < P := Nat.mod_lt _ hp
  have hb : b % P < P := Nat.mod_lt _ hp
  rw [Nat.mod_mod]
  have hL : ((a % P + (P - b % P)) % P + (P - b % P)) % P =
      (a % P + 2 * (P - b % P)) % P := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
  rw [hL, Nat.mod_mod]
  have h2b : (b + b) % P = (b % P + b % P) % P := Nat.add_mod b b P
  rw [h2b]
  by_cases h : b % P + b % P < P
  · rw [Nat.mod_eq_of_lt h,
      show a % P + 2 * (P - b % P) = (a % P + (P - (b % P + b % P))) + P by omega,
      Nat.add_mod_right]
  · have hq : (b % P + b % P) % P = b % P + b % P - P := by
      have hsp : b % P + b % P = P + (b % P + b % P - P) := by omega
      rw [hsp, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hq]; congr 1; omega

private theorem montMul_fpAdd3 (a b : Nat) :
    montMul a (fpAdd (fpAdd b b) b) = fpAdd (fpAdd (montMul a b) (montMul a b)) (montMul a b) := by
  change (a * (((b + b) % p256 + b) % p256) * p256RInv) % p256 =
    (((a * b * p256RInv) % p256 + (a * b * p256RInv) % p256) % p256 +
      (a * b * p256RInv) % p256) % p256
  generalize p256 = P; generalize p256RInv = R
  have hL : (a * (((b + b) % P + b) % P) * R) % P = (a * (b + b + b) * R) % P := by
    simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
  have hR : (((a * b * R) % P + (a * b * R) % P) % P + (a * b * R) % P) % P =
      ((a * b * R) + (a * b * R) + (a * b * R)) % P := by
    simp only [Nat.add_mod, Nat.mod_mod]
  rw [hL, hR]; congr 1; grind

/-! ## 1. `step_pureBlt`, Private-FIFO Collapse & `HalfwordsAt` -/

theorem step_pureBlt {cid : CoreId} {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {h0 : Nat} {rs1 rs2 : Reg} {imm : Int64} {tgtOff : Nat}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * h0))
    (hchk : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop h0)
      [(4, ⟨.BLT rs1 rs2 (.int64 imm)⟩)] = true)
    (htgt : (0#32 + BitVec.ofNat 32 (2 * h0) + imm.toBitVec.setWidth 32) =
      0#32 + BitVec.ofNat 32 tgtOff)
    (heven : (0#32 + BitVec.ofNat 32 tgtOff).toNat % 2 = 0) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 (2 * h0)].length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] [BitVec.ofNat 32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = (if (ks₀.data.regs.get rs1).slt (ks₀.data.regs.get rs2)
        then pcAt 0#32 tgtOff else pcAt 0#32 (2 * h0 + 4)) ∧
      ks'.data = ks₀.data ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hfit := c23TextWords_fit cid
  have hfd : fetchDecode Config.rv32imc (c23TextBytes cid) 0#32 (pcAt 0#32 (2 * h0)) =
      some (4, ⟨.BLT rs1 rs2 (.int64 imm)⟩) :=
    fetchDecode_of_halfStream_single (h0 := h0) hfit (by decide) hchk
  have hpure : BioFetchPureAt (c23TextBytes cid) 0#32 (0#32 + BitVec.ofNat 32 (2 * h0)) := by
    have h := bioFetchPureAt_of_halfStream (h0 := h0) (base := 0#32) hfit (by decide) hchk
    exact h _ (by simp [blockPcs])
  let P : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    ms.pc = (if (ks₀.data.regs.get rs1).slt (ks₀.data.regs.get rs2)
      then pcAt 0#32 tgtOff else pcAt 0#32 (2 * h0 + 4)) ∧
    ms.data = ks₀.data ∧ fetchPcsOfLeak L = [BitVec.ofNat 32 (2 * h0)]
  have hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c23TextBytes cid) 0#32)
      (fun st => ∃ L, st.leak = [] ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt (c23TextBytes cid) 0#32 pc) ∧ P st.ms L)
      ⟨ks₀, []⟩ := by
    have hks : (⟨⟨ks₀.data, pcAt 0#32 (2 * h0)⟩, []⟩ : MachineStateCT 32) = ⟨ks₀, []⟩ := by
      cases ks₀; dsimp only at hpc₀; rw [hpc₀]
    rw [← hks]
    refine byteStepCT_blt_step hfd htgt heven ?_
    refine .done _ ⟨[.fetch (0#32 + BitVec.ofNat 32 (2 * h0)) 4,
      .branch ((ks₀.data.regs.get rs1).slt (ks₀.data.regs.get rs2))], rfl, ?_,
      ⟨rfl, rfl, by simp only [fetchPcsOfLeak, BitVec.zero_add]⟩⟩
    intro pc hm
    simp only [fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl; exact hpure
  obtain ⟨L, core', shared', ks', hExec, hrel', ⟨hpc', hd', hL⟩, hdom', hoff'⟩ :=
    coreIoExec_of_eventually_fetchPure (P := P) hrel₀ hlocal₀ hev
  rw [hL] at hExec
  exact ⟨core', shared', ks', hExec, hrel', hpc', hd', hdom', hoff'⟩

private theorem vec4_eq_bc {α : Type} {a b : Vec4 α} (h : ∀ i : Fin 4, a.get i = b.get i) :
    a = b := by
  cases a; cases b; congr 1
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3

private theorem applyBioIoOps_preserves_bc (s : BioSharedState) (ops : List BioIoOp) :
    (applyBioIoOps s ops).fifoEvents = s.fifoEvents ∧
    (applyBioIoOps s ops).extMem = s.extMem ∧
    (applyBioIoOps s ops).irqCfg = s.irqCfg := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons o r ih => cases o <;> exact ih _

/-- Collapse any `CoreIoExec` whose net communication effect is ONLY updating `lastRead` of empty
private FIFO `cid` to `[.fifoPush cid u, .fifoPop cid u]`. -/
theorem coreIoExec_collapse_privFifo {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {clks : List (BitVec 30)} {rawOps : List BioIoOp}
    {pcs : List (BitVec 32)}
    (h : CoreIoExec cid c₀ sh₀ clks c₁ sh₁ rawOps pcs)
    (he0 : (sh₀.fifos.get cid).entries = [])
    (he1 : (sh₁.fifos.get cid).entries = [])
    (hfOth : ∀ f : FifoId, f ≠ cid → sh₁.fifos.get f = sh₀.fifos.get f)
    (hev : sh₁.eventBits = sh₀.eventBits) (hflt : sh₁.filter = sh₀.filter) :
    CoreIoExec cid c₀ sh₀ clks c₁ sh₁
      [.fifoPush cid (sh₁.fifos.get cid).lastRead, .fifoPop cid (sh₁.fifos.get cid).lastRead]
      pcs := by
  let u := (sh₁.fifos.get cid).lastRead
  have hcomm := h.comm_eq
  have hpr := applyBioIoOps_preserves_bc sh₀ rawOps
  have hff : sh₁.fifos = (applyBioIoOps sh₀ [.fifoPush cid u, .fifoPop cid u]).fifos := by
    refine vec4_eq_bc fun f => ?_
    simp only [applyBioIoOps, List.foldl_cons, List.foldl_nil, applyBioIoOp]
    by_cases hf : f = cid
    · subst hf
      rw [Vec4.get_set_same, Vec4.get_set_same]
      have hp : ((sh₀.fifos.get f).push u).entries = [u] := by
        rw [bioFifo_entries_push (by rw [he0]; decide), he0]; rfl
      cases hq : sh₁.fifos.get f with
      | mk e lr =>
        have hu : lr = u := by dsimp only [u]; rw [hq]
        simp only [hq] at he1; subst he1 hu
        simp only [BioFifo.pop, hp]
    · rw [Vec4.get_set_of_ne _ (Ne.symm hf), Vec4.get_set_of_ne _ (Ne.symm hf)]
      exact hfOth f hf
  exact { h with comm_eq := ⟨hff, hev, hcomm.2.2.1.trans hpr.1, hcomm.2.2.2.1.trans hpr.2.1,
    hflt, hcomm.2.2.2.2.2.trans hpr.2.2⟩ }

/-- Contiguous little-endian 16-bit halfwords in separation memory. -/
noncomputable def HalfwordsAt (addr : BitVec 32) : List (BitVec 16) → Mem 32 → Prop
  | [] => Eq (([] : List UInt8).At addr)
  | h :: hs => Eq ((UInt16.ofBitVec h).At addr) ⋆ HalfwordsAt (addr + 2#32) hs

theorem wordsAt_eq_halfwordsAt (addr : BitVec 32) (ws : List (BitVec 32)) :
    WordsAt addr ws = HalfwordsAt addr (wordsToHalfwords ws) := by
  induction ws generalizing addr with
  | nil => rfl
  | cons w rest ih =>
    simp only [WordsAt, wordsToHalfwords, List.flatMap_cons, word32ToHalfwords,
      List.cons_append, List.nil_append, HalfwordsAt]
    have h4 : addr + 4#32 = (addr + 2#32) + 2#32 := by rw [BitVec.add_assoc]; rfl
    rw [h4, ih (addr + 2#32 + 2#32)]
    have hsplit := u32_At_eq_u16_sep (UInt32.ofBitVec w) addr
    rw [UInt32.toBitVec_ofBitVec] at hsplit
    rw [hsplit]
    ac_rfl

theorem halfwordsAt_append (addr : BitVec 32) (h1 h2 : List (BitVec 16)) :
    HalfwordsAt addr (h1 ++ h2) = HalfwordsAt addr h1 ⋆
      HalfwordsAt (addr + BitVec.ofNat 32 (2 * h1.length)) h2 := by
  induction h1 generalizing addr with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero]
    cases h2 with
    | nil =>
      have happ := Mem.At_append_sep ([] : List UInt8) ([] : List UInt8) addr (by decide)
      simpa only [List.nil_append, List.length_nil, BitVec.add_zero, HalfwordsAt] using happ
    | cons y ys =>
      have happ := Mem.At_append_sep ([] : List UInt8) (UInt16.ofBitVec y).toBytes addr
        (by rw [UInt16.toBytes_length]; decide)
      simp only [List.nil_append, List.length_nil, BitVec.add_zero] at happ
      simp only [HalfwordsAt]
      have h1 : Eq ((UInt16.ofBitVec y).At addr) ⋆ HalfwordsAt (addr + 2#32) ys =
          (Eq (([] : List UInt8).At addr) ⋆ Eq ((UInt16.ofBitVec y).At addr)) ⋆
            HalfwordsAt (addr + 2#32) ys := congrArg (· ⋆ HalfwordsAt (addr + 2#32) ys) happ
      exact h1.trans (by ac_rfl)
  | cons x xs ih =>
    simp only [List.cons_append, HalfwordsAt, List.length_cons]
    have hadd : addr + 2#32 + BitVec.ofNat 32 (2 * xs.length) =
        addr + BitVec.ofNat 32 (2 * (xs.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [ih (addr + 2#32), hadd]; ac_rfl

/-! ## 2. 8-Slot XYZZ Stack Frame (`Slots8`) & Uniform Slot Access -/

/-- Eight contiguous 32-byte field-element slots at `base + 0 .. base + 224`. -/
noncomputable def Slots8 (base : BitVec 32) (s : Fin 8 → List (BitVec 32)) : Mem 32 → Prop :=
  WordsAt base (s 0) ⋆ WordsAt (base + 32#32) (s 1) ⋆
  WordsAt (base + 64#32) (s 2) ⋆ WordsAt (base + 96#32) (s 3) ⋆
  WordsAt (base + 128#32) (s 4) ⋆ WordsAt (base + 160#32) (s 5) ⋆
  WordsAt (base + 192#32) (s 6) ⋆ WordsAt (base + 224#32) (s 7)

noncomputable def slotAddr (base : BitVec 32) (i : Fin 8) : BitVec 32 :=
  match i with
  | ⟨0, _⟩ => base
  | ⟨1, _⟩ => base + 32#32
  | ⟨2, _⟩ => base + 64#32
  | ⟨3, _⟩ => base + 96#32
  | ⟨4, _⟩ => base + 128#32
  | ⟨5, _⟩ => base + 160#32
  | ⟨6, _⟩ => base + 192#32
  | ⟨7, _⟩ => base + 224#32

theorem slotAddr_eq (base : BitVec 32) (i : Fin 8) :
    slotAddr base i = base + BitVec.ofNat 32 (32 * i.val) := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => simp [slotAddr]
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

noncomputable def slotsUpdate (s : Fin 8 → List (BitVec 32)) (i : Fin 8) (v : List (BitVec 32)) :
    Fin 8 → List (BitVec 32) :=
  fun j => if j = i then v else s j

theorem slotAddr_aligned {base : BitVec 32} (hb : isAligned .W32 base = true) (i : Fin 8) :
    isAligned .W32 (slotAddr base i) = true := by
  rw [slotAddr_eq]; exact isAligned_w32_add hb (32 * i.val) (by omega)

private theorem sep_foldr_extract {α : Type} (f : α → Mem 32 → Prop) (l : List α) {x : α}
    (hx : x ∈ l) :
    ∃ Q, l.foldr (fun a acc => f a ⋆ acc) Std.ExtHashMap.emp = f x ⋆ Q := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · exact ⟨_, rfl⟩
    · obtain ⟨Q, hQ⟩ := ih hy
      exact ⟨f y ⋆ Q, by dsimp only [List.foldr]; rw [hQ]; ac_rfl⟩

noncomputable def fin8List : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

private theorem mem_fin8List (i : Fin 8) : i ∈ fin8List := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [fin8List]

/-- Remaining 7 slots of `Slots8 base s` excluding slot `i`. -/
noncomputable def Slots8Except (base : BitVec 32) (s : Fin 8 → List (BitVec 32)) (i : Fin 8) :
    Mem 32 → Prop :=
  (fin8List.erase i).foldr
    (fun j acc => WordsAt (slotAddr base j) (s j) ⋆ acc) Std.ExtHashMap.emp

private theorem fin8_cases (i : Fin 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

theorem slots8_focus (base : BitVec 32) (s : Fin 8 → List (BitVec 32)) (i : Fin 8) :
    Slots8 base s = WordsAt (slotAddr base i) (s i) ⋆ Slots8Except base s i := by
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [Slots8, Slots8Except, slotAddr, fin8List, Std.ExtHashMap.sep_emp]; ac_rfl)

theorem slots8Except_update (base : BitVec 32) (s : Fin 8 → List (BitVec 32)) (i : Fin 8)
    (v : List (BitVec 32)) :
    Slots8Except base (slotsUpdate s i v) i = Slots8Except base s i := by
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Slots8Except, slotsUpdate, fin8List]

theorem slots8_update_eq (base : BitVec 32) (s : Fin 8 → List (BitVec 32)) (i : Fin 8)
    (v : List (BitVec 32)) :
    WordsAt (slotAddr base i) v ⋆ Slots8Except base s i = Slots8 base (slotsUpdate s i v) := by
  rw [slots8_focus base (slotsUpdate s i v) i, slots8Except_update]
  simp only [slotsUpdate, ↓reduceIte]

theorem slots8_frameRead8 (base : BitVec 32) (s : Fin 8 → List (BitVec 32))
    (hsLen : ∀ j : Fin 8, (s j).length = 8) (R : Mem 32 → Prop) (dst src : Fin 8) :
    FrameRead8 (slotAddr base dst) (s dst) (Slots8Except base s dst ⋆ R)
      (slotAddr base src) (s src) := by
  refine ⟨hsLen src, ?_⟩
  by_cases h : src = dst
  · subst h; exact Or.inl ⟨rfl, rfl⟩
  · right
    have hmem : src ∈ fin8List.erase dst :=
      (List.mem_erase_of_ne h).mpr (mem_fin8List src)
    obtain ⟨Q, hQ⟩ := sep_foldr_extract (fun j => WordsAt (slotAddr base j) (s j))
      (fin8List.erase dst) hmem
    exact ⟨Q ⋆ R, by change Slots8Except base s dst ⋆ R = _; unfold Slots8Except; rw [hQ]; ac_rfl⟩

/-! ## 3. Bytecode AST, Evaluator & Instruction Encoding (`run_bc`) -/

inductive BcOp where
  | mul | add | sub
  deriving DecidableEq, Repr

structure BcInsn where
  op : BcOp
  dst : Fin 8
  src1 : Fin 8
  src2 : Fin 8
  deriving DecidableEq, Repr

noncomputable def BcOp.code : BcOp → Nat
  | .mul => 0
  | .add => 1
  | .sub => 2

noncomputable def BcInsn.encode (ins : BcInsn) : BitVec 16 :=
  BitVec.ofNat 16 (ins.op.code * 4096 + ins.dst.val * 256 + ins.src1.val * 16 + ins.src2.val)

noncomputable def encodeBc (bc : List BcInsn) : List (BitVec 16) :=
  bc.map BcInsn.encode ++ [0xffff#16]

/-- Exact field semantics of a bytecode instruction mod `p256` (`montMul`, `fpAdd`, `fpSub`). -/
noncomputable def evalBcInsnMod (ins : BcInsn) (v : Fin 8 → Nat) : Fin 8 → Nat :=
  let a := v ins.src1
  let b := v ins.src2
  let res := match ins.op with
    | .mul => montMul a b
    | .add => fpAdd a b
    | .sub => fpSub a b
  fun j => if j = ins.dst then res else v j

noncomputable def evalBcMod : List BcInsn → (Fin 8 → Nat) → (Fin 8 → Nat)
  | [], v => v
  | ins :: rest, v => evalBcMod rest (evalBcInsnMod ins v)

private theorem bcDecode_chk : ∀ (op : Fin 3) (d s1 s2 : Fin 8),
    let w := (BitVec.ofNat 16 (op.val * 4096 + d.val * 256 + s1.val * 16 + s2.val)).signExtend 32
    w.slt 0#32 = false ∧
    ((w >>> 3) &&& 480#32) = BitVec.ofNat 32 (32 * d.val) ∧
    ((w <<< 1) &&& 480#32) = BitVec.ofNat 32 (32 * s1.val) ∧
    ((w &&& 15#32) <<< 5) = BitVec.ofNat 32 (32 * s2.val) ∧
    (w >>> 12) = BitVec.ofNat 32 op.val := by
  decide +kernel

private theorem bcInsn_decode_bits (ins : BcInsn) :
    let w := ins.encode.signExtend 32
    w.slt 0#32 = false ∧
    ((w >>> 3) &&& 480#32) = BitVec.ofNat 32 (32 * ins.dst.val) ∧
    ((w <<< 1) &&& 480#32) = BitVec.ofNat 32 (32 * ins.src1.val) ∧
    ((w &&& 15#32) <<< 5) = BitVec.ofNat 32 (32 * ins.src2.val) ∧
    (w >>> 12) = BitVec.ofNat 32 ins.op.code := by
  rcases ins with ⟨op, dst, src1, src2⟩
  cases op
  · exact bcDecode_chk 0 dst src1 src2
  · exact bcDecode_chk 1 dst src1 src2
  · exact bcDecode_chk 2 dst src1 src2

/-! ## 4. Decoded `run_bc` (`0x0590 .. 0x05e2`) & Generic `bcRun_io` -/

noncomputable def bcProlBody : List (Nat × Instr) :=
  [ (2, ⟨.LUI .a5 (.int64 1)⟩), (2, ⟨.ADD .a0 .a0 .a5⟩)
  , (2, ⟨.ADDI .sp .sp (.int64 (-8))⟩), (2, ⟨.SW .ra ⟨.sp, .int64 0⟩⟩)
  , (2, ⟨.SW .a0 ⟨.sp, .int64 4⟩⟩), (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ]

noncomputable def bcHeadBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a5 ⟨.sp, .int64 4⟩⟩), (4, ⟨.LH .a3 ⟨.a5, .int64 0⟩⟩) ]

noncomputable def bcDecodeBody : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .a5 .a5 (.int64 2)⟩), (2, ⟨.SW .a5 ⟨.sp, .int64 4⟩⟩)
  , (2, ⟨.ADDI .a5 .sp (.int64 8)⟩), (4, ⟨.SRLI .a0 .a3 3⟩)
  , (4, ⟨.ANDI .a0 .a0 (.int64 480)⟩), (2, ⟨.ADD .a0 .a0 .a5⟩)
  , (4, ⟨.SLLI .a1 .a3 1⟩), (4, ⟨.ANDI .a1 .a1 (.int64 480)⟩)
  , (2, ⟨.ADD .a1 .a1 .a5⟩), (4, ⟨.ANDI .a2 .a3 (.int64 15)⟩)
  , (2, ⟨.SLLI .a2 .a2 5⟩), (2, ⟨.ADD .a2 .a2 .a5⟩)
  , (2, ⟨.SRLI .a3 .a3 12⟩) ]

noncomputable def bcEpilBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .ra ⟨.sp, .int64 0⟩⟩), (2, ⟨.ADDI .sp .sp (.int64 8)⟩) ]

noncomputable def bcOpPcs : BcOp → List (BitVec 32)
  | .mul => [BitVec.ofNat 32 (2 * 741), BitVec.ofNat 32 (2 * 742)] ++ feMulPcs ++
      [BitVec.ofNat 32 (2 * 743)]
  | .add => [BitVec.ofNat 32 (2 * 741), BitVec.ofNat 32 (2 * 744), BitVec.ofNat 32 (2 * 745),
      BitVec.ofNat 32 (2 * 748)] ++ feAddPcs ++ [BitVec.ofNat 32 (2 * 749)]
  | .sub => [BitVec.ofNat 32 (2 * 741), BitVec.ofNat 32 (2 * 744), BitVec.ofNat 32 (2 * 745),
      BitVec.ofNat 32 (2 * 746)] ++ feSubPcs ++ [BitVec.ofNat 32 (2 * 747)]

noncomputable def bcLoopPcs : List BcInsn → List (BitVec 32)
  | [] => blockPcs 0#32 (2 * 718) bcHeadBody ++ [BitVec.ofNat 32 (2 * 721)]
  | ins :: rest =>
      blockPcs 0#32 (2 * 718) bcHeadBody ++ [BitVec.ofNat 32 (2 * 721)] ++
      blockPcs 0#32 (2 * 723) bcDecodeBody ++ bcOpPcs ins.op ++ bcLoopPcs rest

noncomputable def bcRunPcs (bc : List BcInsn) : List (BitVec 32) :=
  blockPcs 0#32 (2 * 712) bcProlBody ++ bcLoopPcs bc ++
  blockPcs 0#32 (2 * 750) bcEpilBody ++ [BitVec.ofNat 32 (2 * 752)]

private theorem c23_bcRun_chks (cid : CoreId) (hcid : cid = 2 ∨ cid = 3) :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 712) bcProlBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 718) bcHeadBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 721)
      [(4, ⟨.BLT .a3 .x0 (.int64 58)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 723) bcDecodeBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 741)
      [(2, ⟨.BNE .a3 .x0 (.int64 6)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 742)
      [(2, ⟨.JAL .ra (.int64 (-1036))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 743)
      [(2, ⟨.JAL .x0 (.int64 (-50))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 744)
      [(2, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 745)
      [(2, ⟨.BEQ .a3 .x0 (.int64 6)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 746)
      [(2, ⟨.JAL .ra (.int64 (-1300))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 747)
      [(2, ⟨.JAL .x0 (.int64 (-58))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 748)
      [(2, ⟨.JAL .ra (.int64 (-1380))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 749)
      [(2, ⟨.JAL .x0 (.int64 (-62))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 750) bcEpilBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop 752)
      [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Steps 1–4 of `bcStep_io`: fetch, check non-sentinel, decode `(dst, src1, src2, op)`, branch. -/
private theorem bcStep_decode_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {sp bcPtr raSaved m0 m1 m2 : BitVec 32} {ins : BcInsn}
    {s : Fin 8 → List (BitVec 32)} {Rbc R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 718))
    (hspAl : isAligned .W32 sp = true) (hbcAl : isAligned .W16 bcPtr = true)
    (hsp : ks₀.data.regs.get .sp = sp - 8#32)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec bcPtr).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R) :
    let pcs := ((blockPcs 0#32 (2 * 718) bcHeadBody ++ [BitVec.ofNat 32 (2 * 721)]) ++
      blockPcs 0#32 (2 * 723) bcDecodeBody) ++ [BitVec.ofNat 32 (2 * 741)]
    ∃ (c4 : BioCoreState) (sh4 : BioSharedState) (ks4 : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks c4 sh4 [] pcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c4 sh4 ks4 ∧
      ks4.pc = (if (BitVec.ofNat 32 ins.op.code != 0#32) then pcAt 0#32 (2 * 744)
        else pcAt 0#32 (2 * 741 + 2)) ∧
      (ks4.data.dmem =⋆ Slots8 sp s ⋆
        Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
        Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R) ∧
      ks4.data.regs.get .sp = sp - 8#32 ∧
      ks4.data.regs.get .a0 = slotAddr sp ins.dst ∧
      ks4.data.regs.get .a1 = slotAddr sp ins.src1 ∧
      ks4.data.regs.get .a2 = slotAddr sp ins.src2 ∧
      ks4.data.regs.get .a3 = BitVec.ofNat 32 ins.op.code ∧
      sh4.fifos = shared₀.fifos ∧ sh4.eventBits = shared₀.eventBits ∧
      sh4.filter = shared₀.filter ∧
      (∀ a, a ∈ ks4.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh4 := by
  intro pcs
  obtain ⟨_, cHead, cBlt, cDec, cBne, _, _, _, _, _, _, _, _, _, _⟩ := c23_bcRun_chks cid hcid
  let sp' := sp - 8#32
  have hsp'Al : isAligned .W32 sp' = true := by
    have h : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 8) := by
      dsimp only [sp']; rw [BitVec.sub_eq_add_neg]; rfl
    rw [h]; exact isAligned_w32_add hspAl (2 ^ 32 - 8) (by decide)
  have hsp'4 : sp' + (4 : Int64).toBitVec.setWidth 32 = sp - 4#32 := by
    dsimp only [sp']; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsp'8 : sp' + (8 : Int64).toBitVec.setWidth 32 = sp := by
    dsimp only [sp']; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have : (-(8#32 : BitVec 32) + (8 : Int64).toBitVec.setWidth 32) = 0#32 := by decide
    rw [this, BitVec.add_zero]
  have h0Eq : ∀ x : BitVec 32, x + (0 : Int64).toBitVec.setWidth 32 = x := fun x => by
    change x + 0#32 = x; exact BitVec.add_zero x
  have hsp4Al : isAligned .W32 (sp - 4#32) = true := by
    rw [show sp - 4#32 = sp' + 4#32 from hsp'4.symm]
    exact isAligned_w32_add hsp'Al 4 (by decide)
  let hw32 := ins.encode.signExtend 32
  have ⟨hNotLt, hDstB, hS1B, hS2B, hOpB⟩ := bcInsn_decode_bits ins
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hr1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cHead (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 721) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = (ks₀.data.regs.set .a5 bcPtr).set .a3 hw32) (by
      unfold bcHeadBody
      refine sl_lw (v := bcPtr) (R := Slots8 sp s ⋆ Eq ((UInt32.ofBitVec raSaved).At sp') ⋆
          Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆ Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆
          Rbc ⋆ R)
        (by rw [hsp, hsp'4]; exact (congrFun (by ac_rfl) _).mp hmem)
        (by rw [hsp, hsp'4]; exact hsp4Al)
        fun r1 hr1' => ?_
      refine sl_lh (v := UInt16.ofBitVec ins.encode)
        (R := Slots8 sp s ⋆ Eq ((UInt32.ofBitVec raSaved).At sp') ⋆
          Eq ((UInt32.ofBitVec bcPtr).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆ Rbc ⋆ R)
        (by rw [hr1']; rget_simp; rw [h0Eq]; exact (congrFun (by ac_rfl) _).mp hmem)
        (by rw [hr1']; rget_simp; rw [h0Eq]; exact hbcAl) fun r2 hr2' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_bc rfl, rfl, by rw [hr2', hr1']⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, _, hoff2⟩ :=
    step_pureBlt hR1 hloc1 hpc1 cBlt (tgtOff := 2 * 750) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hpc2' : ks2.pc = pcAt 0#32 (2 * 723) := by
    rw [hpc2, hr1]; rget_simp; rw [hNotLt]; exact pcAt_eq_bc rfl
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hd2, hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, hsp3, ha0_3, ha1_3, ha2_3, ha3_3⟩, hdom3, hoff3⟩ :=
    step_pureSL hR2 hloc2 hpc2' cDec (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 741) ∧
      (ms.data.dmem =⋆ Slots8 sp s ⋆
        Eq ((UInt32.ofBitVec raSaved).At sp') ⋆
        Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
        Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R) ∧
      ms.data.regs.get .sp = sp' ∧
      ms.data.regs.get .a0 = slotAddr sp ins.dst ∧
      ms.data.regs.get .a1 = slotAddr sp ins.src1 ∧
      ms.data.regs.get .a2 = slotAddr sp ins.src2 ∧
      ms.data.regs.get .a3 = BitVec.ofNat 32 ins.op.code) (by
      unfold bcDecodeBody
      have hsp_2 : ks2.data.regs.get .sp = sp' := by rw [hd2, hr1]; rget_simp; exact hsp
      have ha5_2 : ks2.data.regs.get .a5 = bcPtr := by rw [hd2, hr1]; rget_simp
      have ha3_2 : ks2.data.regs.get .a3 = hw32 := by rw [hd2, hr1]; rget_simp
      have hdm_2 : ks2.data.dmem = ks₀.data.dmem := by rw [hd2, hdm1]
      refine sl_addi (v := bcPtr + 2#32)
        (by change ks2.data.regs.get .a5 + _ = _; rw [ha5_2]; rfl) fun r1 hr1' => ?_
      refine sl_sw (old := UInt32.ofBitVec bcPtr)
        (R := Slots8 sp s ⋆ Eq ((UInt32.ofBitVec raSaved).At sp') ⋆
          Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆ Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆
          Rbc ⋆ R)
        (by rw [hr1']; rget_simp
            change ks2.data.dmem =⋆ Eq ((UInt32.ofBitVec bcPtr).At (ks2.data.regs.get .sp + _)) ⋆ _
            rw [hsp_2, hsp'4, hdm_2]; exact (congrFun (by ac_rfl) _).mp hmem)
        (by rw [hr1']; rget_simp
            change isAligned .W32 (ks2.data.regs.get .sp + _) = true
            rw [hsp_2, hsp'4]; exact hsp4Al) fun d1 hd1 => ?_
      rw [show r1.get .sp + (4 : Int64).toBitVec.setWidth 32 = sp - 4#32 by
            rw [hr1']; rget_simp; change ks2.data.regs.get .sp + _ = _; rw [hsp_2]; exact hsp'4,
          show r1.get .a5 = bcPtr + 2#32 by rw [hr1']; rget_simp] at hd1
      refine sl_addi (v := sp)
        (by rw [hr1']; rget_simp; change ks2.data.regs.get .sp + _ = _; rw [hsp_2]; exact hsp'8)
        fun r2 hr2' => ?_
      refine sl_srli (v := hw32 >>> 3) (by decide)
        (by rw [hr2', hr1']; rget_simp; change ks2.data.regs.get .a3 >>> 3 = _; rw [ha3_2])
        fun r3 hr3' => ?_
      refine sl_andi (v := BitVec.ofNat 32 (32 * ins.dst.val))
        (by rw [hr3']; rget_simp; exact hDstB)
        fun r4 hr4' => ?_
      refine sl_add (v := slotAddr sp ins.dst) (by
        rw [hr4', hr3', hr2']; rget_simp; rw [slotAddr_eq, BitVec.add_comm]) fun r5 hr5' => ?_
      refine sl_slli (v := hw32 <<< 1) (by decide) (by
        rw [hr5', hr4', hr3', hr2',
          hr1']; rget_simp; change ks2.data.regs.get .a3 <<< 1 = _; rw [ha3_2])
        fun r6 hr6' => ?_
      refine sl_andi (v := BitVec.ofNat 32 (32 * ins.src1.val))
        (by rw [hr6']; rget_simp; exact hS1B)
        fun r7 hr7' => ?_
      refine sl_add (v := slotAddr sp ins.src1) (by
        rw [hr7', hr6', hr5', hr4', hr3', hr2']; rget_simp; rw [slotAddr_eq, BitVec.add_comm])
        fun r8 hr8' => ?_
      refine sl_andi (v := hw32 &&& 15#32) (by
        rw [hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp
        change ks2.data.regs.get .a3 &&& _ = _; rw [ha3_2]; rfl) fun r9 hr9' => ?_
      refine sl_slli (v := BitVec.ofNat 32 (32 * ins.src2.val)) (by decide)
        (by rw [hr9']; rget_simp; exact hS2B)
        fun r10 hr10' => ?_
      refine sl_add (v := slotAddr sp ins.src2) (by
        rw [hr10', hr9', hr8', hr7', hr6', hr5', hr4', hr3', hr2']; rget_simp
        rw [slotAddr_eq, BitVec.add_comm]) fun r11 hr11' => ?_
      refine sl_srli (v := BitVec.ofNat 32 ins.op.code) (by decide) (by
        rw [hr11', hr10', hr9', hr8', hr7', hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp
        change ks2.data.regs.get .a3 >>> 12 = _; rw [ha3_2]; exact hOpB) fun r12 hr12' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_bc rfl, (congrFun (by ac_rfl) _).mp hd1,
        by rw [hr12', hr11', hr10', hr9', hr8', hr7', hr6', hr5', hr4', hr3', hr2',
            hr1']; rget_simp; exact hsp_2,
        by rw [hr12', hr11', hr10', hr9', hr8', hr7', hr6', hr5']; rget_simp,
        by rw [hr12', hr11', hr10', hr9', hr8']; rget_simp,
        by rw [hr12', hr11']; rget_simp,
        by rw [hr12']; rget_simp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 := bioLocalSramDom_of_iff hloc2 hdom3
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hd4, _, hoff4⟩ :=
    step_pureBne hR3 hloc3 hpc3 cBne (tgtOff := 2 * 744) (by decide) (by decide)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have htr04 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh4 := by
    have h12 := bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hsh1fl hoff1 hoff2
    have h13 := bioOffDmemPreserved_trans'' (by intro a; rw [hd2, hdm1])
      (by rw [hsh2fl, hsh1fl]) h12 hoff3
    exact bioOffDmemPreserved_trans'' (fun a =>
      by rw [hdom3 a, hd2, hdm1]) (by rw [hsh3fl, hsh2fl, hsh1fl]) h13 hoff4
  exact ⟨c4, sh4, ks4,
    coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE1 hE2) hE3) hE4,
    hR4, by rw [hpc4, ha3_3, RegFile.get_x0], by rw [hd4]; exact hdm3,
    by rw [hd4]; exact hsp3, by rw [hd4]; exact ha0_3, by rw [hd4]; exact ha1_3,
    by rw [hd4]; exact ha2_3, by rw [hd4]; exact ha3_3,
    by rw [hsh4f, hsh3f, hsh2f, hsh1f], by rw [hsh4e, hsh3e, hsh2e, hsh1e],
    by rw [hsh4fl, hsh3fl, hsh2fl, hsh1fl],
    fun a => by rw [hd4, hdom3 a, hd2, hdm1], htr04⟩

/-- Single non-sentinel iteration of `run_bc` (`0x059c .. 0x059c`). -/
private theorem bcStep_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {sp bcPtr raSaved m0 m1 m2 : BitVec 32} {ins : BcInsn}
    {s : Fin 8 → List (BitVec 32)} {Rbc R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 718))
    (hspAl : isAligned .W32 sp = true) (hbcAl : isAligned .W16 bcPtr = true)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ j : Fin 8, (s j).length = 8)
    (hsp : ks₀.data.regs.get .sp = sp - 8#32)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec bcPtr).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (res : List (BitVec 32)) (m0' m1' m2' : BitVec 32) (rawOps : List BioIoOp),
      (∀ clks : List (BitVec 30), clks.length =
          (blockPcs 0#32 (2 * 718) bcHeadBody ++ [BitVec.ofNat 32 (2 * 721)] ++
           blockPcs 0#32 (2 * 723) bcDecodeBody ++ bcOpPcs ins.op).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' rawOps
          (blockPcs 0#32 (2 * 718) bcHeadBody ++ [BitVec.ofNat 32 (2 * 721)] ++
           blockPcs 0#32 (2 * 723) bcDecodeBody ++ bcOpPcs ins.op)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 718) ∧
      res.length = 8 ∧
      evalWords32 res % p256 =
        (evalBcInsnMod ins (fun j => evalWords32 (s j) % p256)) ins.dst ∧
      ks'.data.regs.get .sp = sp - 8#32 ∧
      (ks'.data.dmem =⋆ Slots8 sp (slotsUpdate s ins.dst res) ⋆
        Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
        Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, cJalMul, cJMul, cSub1, cBeq,
    cJalSub, cJSub, cJalAdd, cJAdd, _, _⟩ := c23_bcRun_chks cid hcid
  let sp' := sp - 8#32
  have hsp'Al : isAligned .W32 sp' = true := by
    have h : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 8) := by
      dsimp only [sp']; rw [BitVec.sub_eq_add_neg]; rfl
    rw [h]; exact isAligned_w32_add hspAl (2 ^ 32 - 8) (by decide)
  have hsp'12 : sp' - 12#32 = sp - 20#32 := by
    dsimp only [sp']; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc]; rfl
  have hsp'8' : sp' - 8#32 = sp - 16#32 := by
    dsimp only [sp']; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc]; rfl
  have hsp'4' : sp' - 4#32 = sp - 12#32 := by
    dsimp only [sp']; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc]; rfl
  obtain ⟨c4, sh4, ks4, hE14, hR4, hpc4, hdm4, hsp4, ha0_4, ha1_4, ha2_4, ha3_4,
      hsh4f, hsh4e, hfl4, hdom4, htr04⟩ :=
    bcStep_decode_io hcid hrel₀ hlocal₀ hpc₀ hspAl hbcAl hsp hmem
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hlocal₀ hdom4
  have hdm3' : ks4.data.dmem =⋆ WordsAt (slotAddr sp ins.dst) (s ins.dst) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp' - 12#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp' - 8#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp' - 4#32)) ⋆
      (Slots8Except sp s ins.dst ⋆ Eq ((UInt32.ofBitVec raSaved).At sp') ⋆
        Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
        Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R) := by
    rw [slots8_focus sp s ins.dst] at hdm4
    rw [hsp'12, hsp'8', hsp'4']
    exact (congrFun (by ac_rfl) _).mp hdm4
  have hR_tail := slots8_frameRead8 sp s hsLen
    (Eq ((UInt32.ofBitVec raSaved).At sp') ⋆ Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
      Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R) ins.dst
  have hR_add := slots8_frameRead8 sp s hsLen
    (Eq ((UInt32.ofBitVec m0).At (sp' - 12#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp' - 8#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp' - 4#32)) ⋆
      Eq ((UInt32.ofBitVec raSaved).At sp') ⋆ Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
      Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R) ins.dst
  cases hop : ins.op
  · -- op = .mul
    have hpc4' : ks4.pc = pcAt 0#32 (2 * 742) := by
      rw [hpc4, hop]; exact pcAt_eq_bc rfl
    obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
      step_pureJal hR4 hloc4 hpc4' cJalMul (tgtOff := 2 * 224) (by decide) (by decide)
    have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
    have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hloc4
      (by intro a; rw [hdm5])
    obtain ⟨c6, sh6, ks6, res, u7, hE6, hR6, hpc6, hresL, _, _, hresMod, hdm6, _, hsp6, _,
      hf6, hf6o, hev6, hfl6, hdom6, hoff6⟩ :=
      feMul_io (ra := 0#32 + BitVec.ofNat 32 (2 * 742 + 2))
        hcid hR5 hloc5 hpc5 hsp'Al (slotAddr_aligned hspAl ins.dst)
        (slotAddr_aligned hspAl ins.src1) (slotAddr_aligned hspAl ins.src2)
        (hslotNe0 ins.src1) (by decide) (hsLen ins.dst) (hsLen ins.src1) (hsLen ins.src2)
        (by rw [hr5]; rget_simp; exact hsp4)
        (by rw [hr5]; rget_simp; exact ha0_4)
        (by rw [hr5]; rget_simp; exact ha1_4)
        (by rw [hr5]; rget_simp; exact ha2_4)
        (by rw [hr5]; rget_simp; decide)
        (by rw [hdm5]; exact (congrFun (by ac_rfl) _).mp hdm3')
        (hR_tail ins.src1) (hR_tail ins.src2) (by rw [hsh5f, hsh4f]; exact hfEmpty)
    have hloc6 := bioLocalSramDom_of_iff hloc5 hdom6
    obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hr7, hdm7, _, hoff7⟩ :=
      step_pureJal hR6 hloc6 (by rw [hpc6]; exact pcAt_eq_bc rfl) cJMul (tgtOff := 2 * 718)
        (by decide) (by decide)
    have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
    rw [RegFile.set_x0] at hr7
    have hExec :=
      coreIoExec_chain_nilR (coreIoExec_chain_nilL (coreIoExec_chain_nilR hE14 hE5) hE6) hE7
    have hPcs : ((((blockPcs 0#32 (2 * 718) bcHeadBody ++ [BitVec.ofNat 32 (2 * 721)]) ++
        blockPcs 0#32 (2 * 723) bcDecodeBody) ++ [BitVec.ofNat 32 (2 * 741)]) ++
        [BitVec.ofNat 32 (2 * 742)] ++ feMulPcs) ++ [BitVec.ofNat 32 (2 * 743)] =
        blockPcs 0#32 (2 * 718) bcHeadBody ++ [BitVec.ofNat 32 (2 * 721)] ++
        blockPcs 0#32 (2 * 723) bcDecodeBody ++ bcOpPcs .mul := by
      simp only [bcOpPcs, List.append_assoc, List.cons_append, List.nil_append]
    have hdm7' : ks7.data.dmem =⋆ Slots8 sp (slotsUpdate s ins.dst res) ⋆
        Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec (0#32 + BitVec.ofNat 32 (2 * 742 + 2))).At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec (slotAddr sp ins.dst)).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec 0#32).At (sp - 12#32)) ⋆
        Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R := by
      rw [hsp'12, hsp'8', hsp'4'] at hdm6
      rw [hdm7, ← slots8_update_eq]
      exact (congrFun (by ac_rfl) _).mp hdm6
    have hoff57 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh7 := by
      have h5 := bioOffDmemPreserved_trans'' hdom4 hfl4 htr04 hoff5
      have h6 := bioOffDmemPreserved_trans'' (fun a =>
        by rw [hdm5, hdom4 a]) (by rw [hsh5fl, hfl4]) h5 hoff6
      exact bioOffDmemPreserved_trans'' (fun a =>
        by rw [hdom6 a, hdm5, hdom4 a]) (by rw [hfl6, hsh5fl, hfl4]) h6 hoff7
    have hMod : evalWords32 res % p256 = (evalBcInsnMod ins (fun j =>
      evalWords32 (s j) % p256)) ins.dst := by
      simp only [evalBcInsnMod, hop, ↓reduceIte, hresMod]
      exact (montMul_mod_eq _ _).symm
    refine ⟨c7, sh7, ks7, res, _, _, _, _, fun clks hlen =>
      coreIoExec_castPcs (hExec clks (by rw [hPcs]; exact hlen)) hPcs,
      hR7, hpc7, hresL, hMod, by rw [hr7]; exact hsp6, hdm7',
      by rw [hsh7f]; exact hf6,
      fun f hf => by rw [hsh7f, hf6o f hf, hsh5f, hsh4f],
      by rw [hsh7e, hev6, hsh5e, hsh4e],
      by rw [hsh7fl, hfl6, hsh5fl, hfl4],
      fun a => by rw [hdm7, hdom6 a, hdm5, hdom4 a], hoff57⟩
  · -- op = .add
    have hpc4' : ks4.pc = pcAt 0#32 (2 * 744) := by
      rw [hpc4, hop]; rfl
    obtain ⟨c4b, sh4b, ks4b, hE4b, hR4b, ⟨hpc4b, hdm4b, hr4b⟩, _, hoff4b⟩ :=
      step_pureSL hR4 hloc4 hpc4' cSub1 (P := fun ms =>
        ms.pc = pcAt 0#32 (2 * 745) ∧ ms.data.dmem = ks4.data.dmem ∧
        ms.data.regs = ks4.data.regs.set .a3 0#32) (by
        refine sl_addi (v := 0#32) (by change ks4.data.regs.get .a3 + _ = _; rw [ha3_4, hop]; rfl)
          fun r1 hr1' => ?_
        refine execStraightLineCT_nil ⟨⟨pcAt_eq_bc rfl, rfl, hr1'⟩, ?_⟩
        simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
    have ⟨hsh4bf, hsh4be, hsh4bfl⟩ := coreIoExec_comm_nil hE4b
    have hloc4b : BioLocalSramDom ks4b.data.dmem := bioLocalSramDom_of_iff hloc4
      (by intro a; rw [hdm4b])
    obtain ⟨c4c, sh4c, ks4c, hE4c, hR4c, hpc4c, hd4c, _, hoff4c⟩ :=
      step_pureBeq hR4b hloc4b hpc4b cBeq (tgtOff := 2 * 748) (by decide) (by decide)
    have ⟨hsh4cf, hsh4ce, hsh4cfl⟩ := coreIoExec_comm_nil hE4c
    have hpc4c' : ks4c.pc = pcAt 0#32 (2 * 748) := by rw [hpc4c, hr4b]; rget_simp; rfl
    have hloc4c : BioLocalSramDom ks4c.data.dmem := bioLocalSramDom_of_iff hloc4b
      (by intro a; rw [hd4c])
    obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
      step_pureJal hR4c hloc4c hpc4c' cJalAdd (tgtOff := 0x0074) (by decide) (by decide)
    have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
    have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hloc4c
      (by intro a; rw [hdm5])
    obtain ⟨c6, sh6, ks6, res, hE6, hR6, hpc6, hresL, hresE, hdm6, _, hsp6, _, hdom6, hoff6⟩ :=
      feAdd_io (ra := 0#32 + BitVec.ofNat 32 (2 * 748 + 2))
        (sharedFieldImg_subimage_text hcid) hR5 hloc5 (by rw [hpc5]; rfl)
        (slotAddr_aligned hspAl ins.dst) (slotAddr_aligned hspAl ins.src1)
        (slotAddr_aligned hspAl ins.src2) (by decide) (hsLen ins.dst)
        (by rw [hr5]; rget_simp; rw [hd4c, hr4b]; rget_simp; exact ha0_4)
        (by rw [hr5]; rget_simp; rw [hd4c, hr4b]; rget_simp; exact ha1_4)
        (by rw [hr5]; rget_simp; rw [hd4c, hr4b]; rget_simp; exact ha2_4)
        (by rw [hr5]; rget_simp; decide)
        (by rw [hdm5, hd4c, hdm4b]; exact (congrFun (by ac_rfl) _).mp hdm3')
        (hR_add ins.src1) (hR_add ins.src2)
    have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
    have hloc6 := bioLocalSramDom_of_iff hloc5 hdom6
    obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hr7, hdm7, _, hoff7⟩ :=
      step_pureJal hR6 hloc6 (by rw [hpc6]; exact pcAt_eq_bc rfl) cJAdd (tgtOff := 2 * 718)
        (by decide) (by decide)
    have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
    rw [RegFile.set_x0] at hr7
    have hExec := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
      (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE14 hE4b) hE4c) hE5) hE6) hE7
    have h744 : blockPcs 0#32 (2 * 744) [(2, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩)] =
        [BitVec.ofNat 32 (2 * 744)] := by simp only [blockPcs, BitVec.zero_add]
    have hPcs : ((((((blockPcs 0#32 (2 * 718) bcHeadBody ++ [BitVec.ofNat 32 (2 * 721)]) ++
        blockPcs 0#32 (2 * 723) bcDecodeBody) ++ [BitVec.ofNat 32 (2 * 741)]) ++
        blockPcs 0#32 (2 * 744) [(2, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩)]) ++
        [BitVec.ofNat 32 (2 * 745)]) ++ [BitVec.ofNat 32 (2 * 748)] ++ feAddPcs) ++
        [BitVec.ofNat 32 (2 * 749)] =
        blockPcs 0#32 (2 * 718) bcHeadBody ++ [BitVec.ofNat 32 (2 * 721)] ++
        blockPcs 0#32 (2 * 723) bcDecodeBody ++ bcOpPcs .add := by
      rw [h744]; simp only [bcOpPcs, List.append_assoc, List.cons_append, List.nil_append]
    have hdm7' : ks7.data.dmem =⋆ Slots8 sp (slotsUpdate s ins.dst res) ⋆
        Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
        Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R := by
      rw [hdm7, ← slots8_update_eq, ← hsp'12, ← hsp'8', ← hsp'4']
      exact (congrFun (by ac_rfl) _).mp hdm6
    have hoff57 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh7 := by
      have h4b := bioOffDmemPreserved_trans'' hdom4 hfl4 htr04 hoff4b
      have h4c := bioOffDmemPreserved_trans'' (fun a =>
        by rw [hdm4b, hdom4 a]) (by rw [hsh4bfl, hfl4]) h4b hoff4c
      have h5 := bioOffDmemPreserved_trans'' (fun a =>
        by rw [hd4c, hdm4b, hdom4 a]) (by rw [hsh4cfl, hsh4bfl, hfl4]) h4c hoff5
      have h6 := bioOffDmemPreserved_trans'' (fun a =>
        by rw [hdm5, hd4c, hdm4b, hdom4 a]) (by rw [hsh5fl, hsh4cfl, hsh4bfl, hfl4]) h5 hoff6
      exact bioOffDmemPreserved_trans'' (fun a => by rw [hdom6 a, hdm5, hd4c, hdm4b, hdom4 a])
        (by rw [hsh6fl, hsh5fl, hsh4cfl, hsh4bfl, hfl4]) h6 hoff7
    have hMod : evalWords32 res % p256 = (evalBcInsnMod ins (fun j =>
      evalWords32 (s j) % p256)) ins.dst := by
      simp only [evalBcInsnMod, hop, ↓reduceIte, hresE, fpAdd_mod_eq]
      exact (feLazyAdd_spec (evalWords32_8_lt (hsLen ins.src1)) (evalWords32_8_lt
        (hsLen ins.src2))).2.2.2
    refine ⟨c7, sh7, ks7, res, m0, m1, m2, [], fun clks hlen =>
      coreIoExec_castPcs (hExec clks (by rw [hPcs]; exact hlen)) hPcs,
      hR7, hpc7, hresL, hMod,
      by rw [hr7, hsp6, hr5]; rget_simp; rw [hd4c, hr4b]; rget_simp; exact hsp4,
      hdm7',
      by rw [hsh7f, hsh6f, hsh5f, hsh4cf, hsh4bf, hsh4f]; exact hfEmpty,
      fun f _ => by rw [hsh7f, hsh6f, hsh5f, hsh4cf, hsh4bf, hsh4f],
      by rw [hsh7e, hsh6e, hsh5e, hsh4ce, hsh4be, hsh4e],
      by rw [hsh7fl, hsh6fl, hsh5fl, hsh4cfl, hsh4bfl, hfl4],
      fun a => by rw [hdm7, hdom6 a, hdm5, hd4c, hdm4b, hdom4 a], hoff57⟩
  · -- op = .sub
    have hpc4' : ks4.pc = pcAt 0#32 (2 * 744) := by
      rw [hpc4, hop]; rfl
    obtain ⟨c4b, sh4b, ks4b, hE4b, hR4b, ⟨hpc4b, hdm4b, hr4b⟩, _, hoff4b⟩ :=
      step_pureSL hR4 hloc4 hpc4' cSub1 (P := fun ms =>
        ms.pc = pcAt 0#32 (2 * 745) ∧ ms.data.dmem = ks4.data.dmem ∧
        ms.data.regs = ks4.data.regs.set .a3 1#32) (by
        refine sl_addi (v := 1#32) (by change ks4.data.regs.get .a3 + _ = _; rw [ha3_4, hop]; rfl)
          fun r1 hr1' => ?_
        refine execStraightLineCT_nil ⟨⟨pcAt_eq_bc rfl, rfl, hr1'⟩, ?_⟩
        simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
    have ⟨hsh4bf, hsh4be, hsh4bfl⟩ := coreIoExec_comm_nil hE4b
    have hloc4b : BioLocalSramDom ks4b.data.dmem := bioLocalSramDom_of_iff hloc4
      (by intro a; rw [hdm4b])
    obtain ⟨c4c, sh4c, ks4c, hE4c, hR4c, hpc4c, hd4c, _, hoff4c⟩ :=
      step_pureBeq hR4b hloc4b hpc4b cBeq (tgtOff := 2 * 748) (by decide) (by decide)
    have ⟨hsh4cf, hsh4ce, hsh4cfl⟩ := coreIoExec_comm_nil hE4c
    have hpc4c' : ks4c.pc = pcAt 0#32 (2 * 746) := by
      rw [hpc4c,
      hr4b]; rget_simp; exact pcAt_eq_bc rfl
    have hloc4c : BioLocalSramDom ks4c.data.dmem := bioLocalSramDom_of_iff hloc4b
      (by intro a; rw [hd4c])
    obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
      step_pureJal hR4c hloc4c hpc4c' cJalSub (tgtOff := 0x00c0) (by decide) (by decide)
    have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
    have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hloc4c
      (by intro a; rw [hdm5])
    have hdm5' : ks5.data.dmem =⋆ WordsAt (slotAddr sp ins.dst) (s ins.dst) ⋆
        (Slots8Except sp s ins.dst ⋆ (Eq ((UInt32.ofBitVec m0).At (sp' - 12#32)) ⋆
          Eq ((UInt32.ofBitVec m1).At (sp' - 8#32)) ⋆ Eq ((UInt32.ofBitVec m2).At (sp' - 4#32)) ⋆
          Eq ((UInt32.ofBitVec raSaved).At sp') ⋆
            Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
          Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R)) := by
      rw [hdm5, hd4c, hdm4b]; exact (congrFun (by ac_rfl) _).mp hdm3'
    obtain ⟨c6, sh6, ks6, res, hE6, hR6, hpc6, hresL, hresE, hdm6, _, hsp6, _, hdom6, hoff6⟩ :=
      feSub_io (ra := 0#32 + BitVec.ofNat 32 (2 * 746 + 2))
        (sharedFieldImg_subimage_text hcid) hR5 hloc5 (by rw [hpc5]; rfl)
        (slotAddr_aligned hspAl ins.dst) (slotAddr_aligned hspAl ins.src1)
        (slotAddr_aligned hspAl ins.src2) (by decide) (hsLen ins.dst)
        (by rw [hr5]; rget_simp; rw [hd4c, hr4b]; rget_simp; exact ha0_4)
        (by rw [hr5]; rget_simp; rw [hd4c, hr4b]; rget_simp; exact ha1_4)
        (by rw [hr5]; rget_simp; rw [hd4c, hr4b]; rget_simp; exact ha2_4)
        (by rw [hr5]; rget_simp; decide)
        hdm5' (frameRead8_to_words8In hdm5' (hR_add ins.src1))
        (frameRead8_to_words8In hdm5' (hR_add ins.src2))
    have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
    have hloc6 := bioLocalSramDom_of_iff hloc5 hdom6
    obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hr7, hdm7, _, hoff7⟩ :=
      step_pureJal hR6 hloc6 (by rw [hpc6]; exact pcAt_eq_bc rfl) cJSub (tgtOff := 2 * 718)
        (by decide) (by decide)
    have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
    rw [RegFile.set_x0] at hr7
    have hExec := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
      (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE14 hE4b) hE4c) hE5) hE6) hE7
    have h744 : blockPcs 0#32 (2 * 744) [(2, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩)] =
        [BitVec.ofNat 32 (2 * 744)] := by simp only [blockPcs, BitVec.zero_add]
    have hPcs : ((((((blockPcs 0#32 (2 * 718) bcHeadBody ++ [BitVec.ofNat 32 (2 * 721)]) ++
        blockPcs 0#32 (2 * 723) bcDecodeBody) ++ [BitVec.ofNat 32 (2 * 741)]) ++
        blockPcs 0#32 (2 * 744) [(2, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩)]) ++
        [BitVec.ofNat 32 (2 * 745)]) ++ [BitVec.ofNat 32 (2 * 746)] ++ feSubPcs) ++
        [BitVec.ofNat 32 (2 * 747)] =
        blockPcs 0#32 (2 * 718) bcHeadBody ++ [BitVec.ofNat 32 (2 * 721)] ++
        blockPcs 0#32 (2 * 723) bcDecodeBody ++ bcOpPcs .sub := by
      rw [h744]; simp only [bcOpPcs, List.append_assoc, List.cons_append, List.nil_append]
    have hdm7' : ks7.data.dmem =⋆ Slots8 sp (slotsUpdate s ins.dst res) ⋆
        Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
        Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R := by
      rw [hdm7, ← slots8_update_eq, ← hsp'12, ← hsp'8', ← hsp'4']
      exact (congrFun (by ac_rfl) _).mp hdm6
    have hoff57 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh7 := by
      have h4b := bioOffDmemPreserved_trans'' hdom4 hfl4 htr04 hoff4b
      have h4c := bioOffDmemPreserved_trans'' (fun a =>
        by rw [hdm4b, hdom4 a]) (by rw [hsh4bfl, hfl4]) h4b hoff4c
      have h5 := bioOffDmemPreserved_trans'' (fun a =>
        by rw [hd4c, hdm4b, hdom4 a]) (by rw [hsh4cfl, hsh4bfl, hfl4]) h4c hoff5
      have h6 := bioOffDmemPreserved_trans'' (fun a =>
        by rw [hdm5, hd4c, hdm4b, hdom4 a]) (by rw [hsh5fl, hsh4cfl, hsh4bfl, hfl4]) h5 hoff6
      exact bioOffDmemPreserved_trans'' (fun a => by rw [hdom6 a, hdm5, hd4c, hdm4b, hdom4 a])
        (by rw [hsh6fl, hsh5fl, hsh4cfl, hsh4bfl, hfl4]) h6 hoff7
    have hMod : evalWords32 res % p256 = (evalBcInsnMod ins (fun j =>
      evalWords32 (s j) % p256)) ins.dst := by
      simp only [evalBcInsnMod, hop, ↓reduceIte, hresE, fpSub_mod_eq]
      unfold fpSub
      have hsp' :=
        (feLazySub_spec (evalWords32_8_lt (hsLen ins.src1)) (evalWords32_8_lt
        (hsLen ins.src2))).2.2.1
      have h1 : evalWords32 (s ins.src1) % p256 < p256 := Nat.mod_lt _ p256_pos
      have h2 : evalWords32 (s ins.src2) % p256 < p256 := Nat.mod_lt _ p256_pos
      have hmod1 : (feLazySub (evalWords32 (s ins.src1)) (evalWords32 (s ins.src2)) +
          evalWords32 (s ins.src2)) % p256 = evalWords32 (s ins.src1) % p256 := by
        rw [hsp', Nat.add_mul_mod_self_right]
      have hmod2 : (feLazySub (evalWords32 (s ins.src1)) (evalWords32 (s ins.src2)) % p256 +
          evalWords32 (s ins.src2) % p256) % p256 = evalWords32 (s ins.src1) % p256 := by
        rwa [← Nat.add_mod]
      have hlt : feLazySub (evalWords32 (s ins.src1)) (evalWords32 (s ins.src2)) % p256 < p256 :=
        Nat.mod_lt _ p256_pos
      generalize feLazySub (evalWords32 (s ins.src1)) (evalWords32 (s ins.src2)) % p256 =
        r at hmod2 hlt ⊢
      generalize evalWords32 (s ins.src1) % p256 = x at h1 hmod2 ⊢
      generalize evalWords32 (s ins.src2) % p256 = y at h2 hmod2 ⊢
      generalize p256 = P at h1 h2 hlt hmod2 ⊢
      by_cases hxy : r + y < P
      · rw [Nat.mod_eq_of_lt hxy] at hmod2
        have : x + (P - y) = P + r := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      · have hq : (r + y) % P = r + y - P := by
          have hry : r + y = P + (r + y - P) := by omega
          rw [hry, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hq] at hmod2
        have : x + (P - y) = r := by omega
        rw [this, Nat.mod_eq_of_lt hlt]
    refine ⟨c7, sh7, ks7, res, m0, m1, m2, [], fun clks hlen =>
      coreIoExec_castPcs (hExec clks (by rw [hPcs]; exact hlen)) hPcs,
      hR7, hpc7, hresL, hMod,
      by rw [hr7, hsp6, hr5]; rget_simp; rw [hd4c, hr4b]; rget_simp; exact hsp4,
      hdm7',
      by rw [hsh7f, hsh6f, hsh5f, hsh4cf, hsh4bf, hsh4f]; exact hfEmpty,
      fun f _ => by rw [hsh7f, hsh6f, hsh5f, hsh4cf, hsh4bf, hsh4f],
      by rw [hsh7e, hsh6e, hsh5e, hsh4ce, hsh4be, hsh4e],
      by rw [hsh7fl, hsh6fl, hsh5fl, hsh4cfl, hsh4bfl, hfl4],
      fun a => by rw [hdm7, hdom6 a, hdm5, hd4c, hdm4b, hdom4 a], hoff57⟩

/-- Recursive loop lemma for `run_bc` (`0x059c .. 0x05dc`). -/
private theorem bcLoop_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3) (bc : List BcInsn)
    {sp bcPtr raSaved m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 718))
    (hspAl : isAligned .W32 sp = true) (hbcAl : isAligned .W16 bcPtr = true)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ j : Fin 8, (s j).length = 8)
    (hsp : ks₀.data.regs.get .sp = sp - 8#32)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec bcPtr).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      HalfwordsAt bcPtr (encodeBc bc) ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (m0' m1' m2' bcEnd : BitVec 32) (rawOps : List BioIoOp),
      (∀ clks : List (BitVec 30), clks.length = (bcLoopPcs bc).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' rawOps (bcLoopPcs bc)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 750) ∧
      (∀ j : Fin 8, (s' j).length = 8) ∧
      (∀ j : Fin 8, evalWords32 (s' j) % p256 =
        evalBcMod bc (fun k => evalWords32 (s k) % p256) j) ∧
      ks'.data.regs.get .sp = sp - 8#32 ∧
      (ks'.data.dmem =⋆ Slots8 sp s' ⋆
        Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec bcEnd).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
        HalfwordsAt bcPtr (encodeBc bc) ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  induction bc generalizing bcPtr m0 m1 m2 s R core₀ shared₀ ks₀ with
  | nil =>
    obtain ⟨_, cHead, cBlt, _, _, _, _, _, _, _, _, _, _, _, _⟩ := c23_bcRun_chks cid hcid
    let sp' := sp - 8#32
    have hsp'Al : isAligned .W32 sp' = true := by
      have h : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 8) := by
        dsimp only [sp']; rw [BitVec.sub_eq_add_neg]; rfl
      rw [h]; exact isAligned_w32_add hspAl (2 ^ 32 - 8) (by decide)
    have hsp'4 : sp' + (4 : Int64).toBitVec.setWidth 32 = sp - 4#32 := by
      dsimp only [sp']; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have hsp4Al : isAligned .W32 (sp - 4#32) = true := by
      rw [show sp - 4#32 = sp' + 4#32 from hsp'4.symm]; exact isAligned_w32_add hsp'Al 4 (by decide)
    have h0Eq : ∀ x : BitVec 32, x + (0 : Int64).toBitVec.setWidth 32 = x := fun x => by
      change x + 0#32 = x; exact BitVec.add_zero x
    have hEnc : HalfwordsAt bcPtr (encodeBc []) =
        Eq ((UInt16.ofBitVec 0xffff#16).At bcPtr) ⋆ HalfwordsAt (bcPtr + 2#32) [] := rfl
    rw [hEnc] at hmem
    obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hr1⟩, _, hoff1⟩ :=
      step_pureSL hrel₀ hlocal₀ hpc₀ cHead (P := fun ms =>
        ms.pc = pcAt 0#32 (2 * 721) ∧ ms.data.dmem = ks₀.data.dmem ∧
        ms.data.regs = (ks₀.data.regs.set .a5 bcPtr).set .a3 0xffffffff#32) (by
        unfold bcHeadBody
        refine sl_lw (v := bcPtr) (R := Slots8 sp s ⋆ Eq ((UInt32.ofBitVec raSaved).At sp') ⋆
            Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
            Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
            Eq ((UInt16.ofBitVec 0xffff#16).At bcPtr) ⋆ HalfwordsAt (bcPtr + 2#32) [] ⋆ R)
          (by rw [hsp, hsp'4]; exact (congrFun (by ac_rfl) _).mp hmem)
          (by rw [hsp, hsp'4]; exact hsp4Al)
          fun r1 hr1' => ?_
        refine sl_lh (v := UInt16.ofBitVec 0xffff#16)
          (R := Slots8 sp s ⋆ Eq ((UInt32.ofBitVec raSaved).At sp') ⋆
            Eq ((UInt32.ofBitVec bcPtr).At (sp - 4#32)) ⋆
            Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
            Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆ HalfwordsAt (bcPtr + 2#32) [] ⋆ R)
          (by rw [hr1']; rget_simp; rw [h0Eq]; exact (congrFun (by ac_rfl) _).mp hmem)
          (by rw [hr1']; rget_simp; rw [h0Eq]; exact hbcAl) fun r2 hr2' => ?_
        refine execStraightLineCT_nil ⟨⟨pcAt_eq_bc rfl, rfl, by rw [hr2', hr1']; rfl⟩, ?_⟩
        repeat rw [fetchPcsOfLeak_append]
        simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
    have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
    have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
      (by intro a; rw [hdm1])
    obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, _, hoff2⟩ :=
      step_pureBlt hR1 hloc1 hpc1 cBlt (tgtOff := 2 * 750) (by decide) (by decide)
    have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
    have hpc2' : ks2.pc = pcAt 0#32 (2 * 750) := by rw [hpc2, hr1]; rget_simp; rfl
    refine ⟨c2, sh2, ks2, s, m0, m1, m2, bcPtr, [], coreIoExec_chain_nilR hE1 hE2, hR2, hpc2',
      hsLen, fun _ => rfl, by rw [hd2, hr1]; rget_simp; exact hsp,
      by rw [hd2, hdm1, hEnc]; exact hmem,
      by rw [hsh2f, hsh1f]; exact hfEmpty,
      fun f _ => by rw [hsh2f, hsh1f],
      by rw [hsh2e, hsh1e], by rw [hsh2fl, hsh1fl],
      fun a => by rw [hd2, hdm1],
      bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hsh1fl hoff1 hoff2⟩
  | cons ins rest ih =>
    have hEnc : HalfwordsAt bcPtr (encodeBc (ins :: rest)) =
        Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ HalfwordsAt (bcPtr + 2#32) (encodeBc rest) :=
          rfl
    rw [hEnc] at hmem
    obtain ⟨c1, sh1, ks1, res, m0', m1', m2', ops1, hE1, hR1, hpc1, hresL, hresMod, hsp1, hdm1,
      hf1, hf1o, hev1, hfl1, hdom1, hoff1⟩ :=
      bcStep_io (raSaved := raSaved) (m0 := m0) (m1 := m1) (m2 := m2) (ins := ins)
        (Rbc := HalfwordsAt (bcPtr + 2#32) (encodeBc rest)) (R := R)
        hcid hrel₀ hlocal₀ hpc₀ hspAl hbcAl hslotNe0 hsLen hsp
        ((congrFun (by ac_rfl) _).mp hmem) hfEmpty
    have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
    have hbcAl2 : isAligned .W16 (bcPtr + 2#32) = true := isAligned_w16_add hbcAl 2 (by decide)
    have hs1Len : ∀ j : Fin 8, (slotsUpdate s ins.dst res j).length = 8 := fun j => by
      dsimp only [slotsUpdate]
      by_cases hj : j = ins.dst
      · simp [hj, hresL]
      · simp [hj, hsLen j]
    obtain ⟨c2, sh2, ks2, s', m0'', m1'', m2'', bcEnd, ops2, hE2, hR2, hpc2, hs'Len, hs'Mod,
      hsp2, hdm2, hf2, hf2o, hev2, hfl2, hdom2, hoff2⟩ :=
      ih (R := Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ R) hR1 hloc1 hpc1 hbcAl2
        hs1Len hsp1 (by exact (congrFun (by ac_rfl) _).mp hdm1) hf1
    have hModAll : ∀ j : Fin 8, evalWords32 (s' j) % p256 =
        evalBcMod (ins :: rest) (fun k => evalWords32 (s k) % p256) j := fun j => by
      rw [hs'Mod j]
      simp only [evalBcMod]
      congr 1; funext k
      dsimp only [slotsUpdate, evalBcInsnMod]
      split
      · rename_i hk; subst hk; simpa only [evalBcInsnMod, ↓reduceIte] using hresMod
      · rfl
    have hExec := coreIoExec_chain hE1 hE2
    have hPcs : (blockPcs 0#32 (2 * 718) bcHeadBody ++ [BitVec.ofNat 32 (2 * 721)] ++
        blockPcs 0#32 (2 * 723) bcDecodeBody ++ bcOpPcs ins.op) ++ bcLoopPcs rest =
        bcLoopPcs (ins :: rest) := by simp only [bcLoopPcs, List.append_assoc]
    refine ⟨c2, sh2, ks2, s', m0'', m1'', m2'', bcEnd, ops1 ++ ops2,
      fun clks hlen => coreIoExec_castPcs (hExec clks (by rw [hPcs]; exact hlen)) hPcs,
      hR2, hpc2, hs'Len, hModAll, hsp2,
      by rw [hEnc]; exact (congrFun (by ac_rfl) _).mp hdm2,
      hf2, fun f hf => (hf2o f hf).trans (hf1o f hf), hev2.trans hev1, hfl2.trans hfl1,
      fun a => (hdom2 a).trans (hdom1 a),
      bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2⟩

/-- **Shared Core 2 & 3 `CoreIoExec` Contract for `run_bc` (`0x0590`).** -/
theorem bcRun_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3) (bc : List BcInsn)
    {sp bcOff ra r0Old r1Old m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 712))
    (hspAl : isAligned .W32 sp = true) (hbcAl : isAligned .W16 (bcOff + 0x1000#32) = true)
    (hraEven : ra.getLsbD 0 = false)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ j : Fin 8, (s j).length = 8)
    (hsp : ks₀.data.regs.get .sp = sp) (ha0 : ks₀.data.regs.get .a0 = bcOff)
    (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      HalfwordsAt (bcOff + 0x1000#32) (encodeBc bc) ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (r0' r1' m0' m1' m2' u : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (bcRunPcs bc).length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          [.fifoPush cid u, .fifoPop cid u] (bcRunPcs bc)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (∀ j : Fin 8, (s' j).length = 8) ∧
      (∀ j : Fin 8, evalWords32 (s' j) % p256 =
        evalBcMod bc (fun k => evalWords32 (s k) % p256) j) ∧
      ks'.data.regs.get .sp = sp ∧
      ks'.data.regs.get .ra = ra ∧
      (ks'.data.dmem =⋆ Slots8 sp s' ⋆
        Eq ((UInt32.ofBitVec r0').At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1').At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
        HalfwordsAt (bcOff + 0x1000#32) (encodeBc bc) ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  obtain ⟨cProl, _, _, _, _, _, _, _, _, _, _, _, _, cEpil, cRet⟩ := c23_bcRun_chks cid hcid
  let sp' := sp - 8#32
  let bcPtr := bcOff + 0x1000#32
  have hsp'Al : isAligned .W32 sp' = true := by
    have h : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 8) := by
      dsimp only [sp']; rw [BitVec.sub_eq_add_neg]; rfl
    rw [h]; exact isAligned_w32_add hspAl (2 ^ 32 - 8) (by decide)
  have hsp'Eq : sp + (-8 : Int64).toBitVec.setWidth 32 = sp' := by
    dsimp only [sp']; rw [BitVec.sub_eq_add_neg]; rfl
  have hsp'4 : sp' + (4 : Int64).toBitVec.setWidth 32 = sp - 4#32 := by
    dsimp only [sp']; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsp'8 : sp' + (8 : Int64).toBitVec.setWidth 32 = sp := by
    dsimp only [sp']; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have : (-(8#32 : BitVec 32) + (8 : Int64).toBitVec.setWidth 32) = 0#32 := by decide
    rw [this, BitVec.add_zero]
  have h0Eq : ∀ x : BitVec 32, x + (0 : Int64).toBitVec.setWidth 32 = x := fun x => by
    change x + 0#32 = x; exact BitVec.add_zero x
  -- 1. Prologue
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1⟩, hdom1, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cProl (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 718) ∧
      (ms.data.dmem =⋆ Slots8 sp s ⋆
        Eq ((UInt32.ofBitVec ra).At sp') ⋆
        Eq ((UInt32.ofBitVec bcPtr).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
        HalfwordsAt bcPtr (encodeBc bc) ⋆ R) ∧
      ms.data.regs.get .sp = sp') (by
      unfold bcProlBody
      refine sl_lui (v := 0x1000#32) rfl fun r1 hr1' => ?_
      refine sl_add (v := bcPtr) (by rw [hr1']; rget_simp; rw [ha0]) fun r2 hr2' => ?_
      refine sl_addi (v := sp')
        (by rw [hr2', hr1']; rget_simp; rw [hsp]; exact hsp'Eq) fun r3 hr3' => ?_
      refine sl_sw (old := UInt32.ofBitVec r0Old)
        (R := Slots8 sp s ⋆ Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆ HalfwordsAt bcPtr (encodeBc bc) ⋆ R)
        (by rw [hr3']; rget_simp; rw [h0Eq]; exact (congrFun (by ac_rfl) _).mp hmem)
        (by rw [hr3']; rget_simp; rw [h0Eq]; exact hsp'Al) fun d1 hd1 => ?_
      rw [show r3.get .sp + (0 : Int64).toBitVec.setWidth 32 =
        sp' by rw [hr3']; rget_simp; exact h0Eq _,
          show r3.get .ra = ra by rw [hr3', hr2', hr1']; rget_simp; exact hra] at hd1
      refine sl_sw (old := UInt32.ofBitVec r1Old)
        (R := Slots8 sp s ⋆ Eq ((UInt32.ofBitVec ra).At sp') ⋆
          Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆ HalfwordsAt bcPtr (encodeBc bc) ⋆ R)
        (by rw [hr3']; rget_simp; rw [hsp'4]; exact (congrFun (by ac_rfl) _).mp hd1)
        (by rw [hr3']; rget_simp; rw [hsp'4]
            rw [show sp - 4#32 = sp' + 4#32 from hsp'4.symm]
            exact isAligned_w32_add hsp'Al 4 (by decide)) fun d2 hd2 => ?_
      rw [show r3.get .sp + (4 : Int64).toBitVec.setWidth 32 =
        sp - 4#32 by rw [hr3']; rget_simp; exact hsp'4,
          show r3.get .a0 = bcPtr by rw [hr3', hr2']; rget_simp] at hd2
      refine sl_addi (v := 0#32) (by rget_simp; rfl) fun r4 hr4' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_bc rfl, (congrFun (by ac_rfl) _).mp hd2,
        by rw [hr4', hr3']; rget_simp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
  -- 2. Loop
  obtain ⟨c2, sh2, ks2, s', m0', m1', m2', bcEnd, rawOps, hE2, hR2, hpc2, hs'Len, hs'Mod,
    hsp2, hdm2, hf2, hf2o, hev2, hfl2, hdom2, hoff2⟩ :=
    bcLoop_io hcid bc hR1 hloc1 hpc1 hspAl hbcAl hslotNe0 hsLen hsp1 hdm1
      (by rw [hsh1f]; exact hfEmpty)
  have hloc2 := bioLocalSramDom_of_iff hloc1 hdom2
  -- 3. Epilogue + ret
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, hsp3, hra3⟩, _, hoff3⟩ :=
    step_pureSL hR2 hloc2 hpc2 cEpil (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 752) ∧ ms.data.dmem = ks2.data.dmem ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra) (by
      unfold bcEpilBody
      refine sl_lw (v := ra) (R := Slots8 sp s' ⋆ Eq ((UInt32.ofBitVec bcEnd).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆ HalfwordsAt bcPtr (encodeBc bc) ⋆ R)
        (by rw [hsp2, h0Eq]; exact (congrFun (by ac_rfl) _).mp hdm2)
        (by rw [hsp2, h0Eq]; exact hsp'Al) fun r1 hr1' => ?_
      refine sl_addi (v := sp) (by rw [hr1']; rget_simp; rw [hsp2]; exact hsp'8) fun r2 hr2' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_bc rfl, rfl,
        by rw [hr2']; rget_simp, by rw [hr2', hr1']; rget_simp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hloc2 (by intro a; rw [hdm3])
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hd4, _, hoff4⟩ :=
    step_pureJr hR3 hloc3 hpc3 cRet hra3 hraEven
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hExecRaw :=
    coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilL hE1 hE2) hE3) hE4
  have hPcs : ((blockPcs 0#32 (2 * 712) bcProlBody ++ bcLoopPcs bc) ++
      blockPcs 0#32 (2 * 750) bcEpilBody) ++ [BitVec.ofNat 32 (2 * 752)] = bcRunPcs bc := by
    simp only [bcRunPcs, List.append_assoc]
  have hf4 : (sh4.fifos.get cid).entries = [] := by rw [hsh4f, hsh3f]; exact hf2
  have hf4o : ∀ f : FifoId, f ≠ cid → sh4.fifos.get f = shared₀.fifos.get f := fun f hf => by
    rw [hsh4f, hsh3f, hf2o f hf, hsh1f]
  have hev4 : sh4.eventBits = shared₀.eventBits := by rw [hsh4e, hsh3e, hev2, hsh1e]
  have hfl4 : sh4.filter = shared₀.filter := by rw [hsh4fl, hsh3fl, hfl2, hsh1fl]
  have hoffAll : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh4 := by
    have h12 := bioOffDmemPreserved_trans'' hdom1 hsh1fl hoff1 hoff2
    have h13 := bioOffDmemPreserved_trans'' (fun a =>
      (hdom2 a).trans (hdom1 a)) (by rw [hfl2, hsh1fl]) h12 hoff3
    exact bioOffDmemPreserved_trans'' (fun a =>
      by rw [hdm3, hdom2 a, hdom1 a]) (by rw [hsh3fl, hfl2, hsh1fl]) h13 hoff4
  refine ⟨c4, sh4, ks4, s', ra, bcEnd, m0', m1', m2', (sh4.fifos.get cid).lastRead,
    fun clks hlen => coreIoExec_collapse_privFifo
      (coreIoExec_castPcs (hExecRaw clks (by rw [hPcs]; exact hlen)) hPcs)
      hfEmpty hf4 hf4o hev4 hfl4,
    hR4, hpc4, hs'Len, hs'Mod, by rw [hd4]; exact hsp3, by rw [hd4]; exact hra3,
    by rw [hd4, hdm3]; exact hdm2, hf4, hf4o, hev4, hfl4,
    fun a => by rw [hd4, hdm3, hdom2 a, hdom1 a], hoffAll⟩

/-! ## 5. Exact `.rodata` Curve Bytecode Programs & `P256CurveMath` Links -/

noncomputable def bcDblProg : List BcInsn :=
  [ ⟨.add, 4, 1, 1⟩, ⟨.mul, 5, 4, 4⟩, ⟨.mul, 4, 4, 5⟩, ⟨.mul, 1, 4, 1⟩
  , ⟨.mul, 3, 4, 3⟩, ⟨.mul, 6, 0, 5⟩, ⟨.add, 7, 0, 2⟩, ⟨.sub, 0, 0, 2⟩
  , ⟨.mul, 2, 5, 2⟩, ⟨.add, 4, 0, 0⟩, ⟨.add, 4, 4, 0⟩, ⟨.mul, 7, 7, 4⟩
  , ⟨.mul, 0, 7, 7⟩, ⟨.sub, 0, 0, 6⟩, ⟨.sub, 0, 0, 6⟩, ⟨.sub, 4, 6, 0⟩
  , ⟨.mul, 4, 7, 4⟩, ⟨.sub, 1, 4, 1⟩ ]

noncomputable def bcMmaddProg : List BcInsn :=
  [ ⟨.sub, 6, 4, 0⟩, ⟨.sub, 7, 5, 1⟩, ⟨.mul, 2, 6, 6⟩, ⟨.mul, 3, 6, 2⟩
  , ⟨.mul, 6, 0, 2⟩, ⟨.mul, 0, 7, 7⟩, ⟨.sub, 0, 0, 3⟩, ⟨.sub, 0, 0, 6⟩
  , ⟨.sub, 0, 0, 6⟩, ⟨.sub, 4, 6, 0⟩, ⟨.mul, 4, 7, 4⟩, ⟨.mul, 6, 1, 3⟩
  , ⟨.sub, 1, 4, 6⟩ ]

noncomputable def bcE8C2RProg : List BcInsn :=
  [ ⟨.mul, 4, 4, 2⟩, ⟨.sub, 6, 6, 7⟩, ⟨.mul, 6, 6, 6⟩ ]

noncomputable def bcDblXzzProg : List BcInsn :=
  [ ⟨.add, 4, 1, 1⟩, ⟨.mul, 5, 4, 4⟩, ⟨.mul, 6, 0, 5⟩, ⟨.sub, 4, 0, 2⟩
  , ⟨.add, 1, 0, 2⟩, ⟨.mul, 4, 4, 1⟩, ⟨.add, 1, 4, 4⟩, ⟨.add, 4, 4, 1⟩
  , ⟨.mul, 0, 4, 4⟩, ⟨.sub, 0, 0, 6⟩, ⟨.sub, 0, 0, 6⟩, ⟨.mul, 1, 5, 2⟩ ]

noncomputable def bcXyzzAddProg : List BcInsn :=
  [ ⟨.mul, 0, 0, 6⟩, ⟨.mul, 4, 4, 2⟩, ⟨.mul, 1, 1, 7⟩, ⟨.mul, 5, 5, 3⟩
  , ⟨.mul, 2, 2, 6⟩, ⟨.mul, 3, 3, 7⟩, ⟨.sub, 4, 4, 0⟩, ⟨.sub, 5, 5, 1⟩
  , ⟨.mul, 6, 4, 4⟩, ⟨.mul, 7, 4, 6⟩, ⟨.mul, 2, 2, 6⟩, ⟨.mul, 3, 3, 7⟩
  , ⟨.mul, 6, 0, 6⟩, ⟨.mul, 0, 5, 5⟩, ⟨.sub, 0, 0, 7⟩, ⟨.sub, 0, 0, 6⟩
  , ⟨.sub, 0, 0, 6⟩, ⟨.sub, 4, 6, 0⟩, ⟨.mul, 4, 5, 4⟩, ⟨.mul, 1, 1, 7⟩
  , ⟨.sub, 1, 4, 1⟩ ]

-- Exact match against Core 2 & Core 3 `.rodata` halfwords (verified by kernel `decide +kernel`)!
theorem c2_bcDbl_matches :
    ((wordsToHalfwords (c23ImemWords 2)).drop 1280).take 19 = encodeBc bcDblProg := by
      decide +kernel
theorem c2_bcMmadd_matches :
    ((wordsToHalfwords (c23ImemWords 2)).drop 1299).take 14 = encodeBc bcMmaddProg := by
      decide +kernel
theorem c2_bcE8C2R_matches :
    ((wordsToHalfwords (c23ImemWords 2)).drop 1313).take 4 = encodeBc bcE8C2RProg := by
      decide +kernel
theorem c2_bcDblXzz_matches :
    ((wordsToHalfwords (c23ImemWords 2)).drop 1317).take 13 = encodeBc bcDblXzzProg := by
      decide +kernel
theorem c2_bcXyzzAdd_matches :
    ((wordsToHalfwords (c23ImemWords 2)).drop 1330).take 22 = encodeBc bcXyzzAddProg := by
      decide +kernel
theorem c3_bcDbl_matches :
    ((wordsToHalfwords (c23ImemWords 3)).drop 1318).take 19 = encodeBc bcDblProg := by
      decide +kernel
theorem c3_bcMmadd_matches :
    ((wordsToHalfwords (c23ImemWords 3)).drop 1337).take 14 = encodeBc bcMmaddProg := by
      decide +kernel

theorem evalBcMod_bcDbl (v : Fin 8 → Nat) :
    let out := evalBcMod bcDblProg v
    let P : XyzzPt := ⟨v 0 % p256, v 1 % p256, v 2 % p256, v 3 % p256⟩
    let Q := xyzzDblMont P
    out 0 = Q.X ∧ out 1 = Q.Y ∧ out 2 = Q.ZZ ∧ out 3 = Q.ZZZ := by
  dsimp only [evalBcMod, bcDblProg, evalBcInsnMod, xyzzDblMont]
  simp only [Fin.reduceEq, ↓reduceIte, montSqr_eq, fpAdd_mod_eq, fpSub_mod_eq, fpSub_fpSub_eq,
    montMul_fpAdd3]
  have hm0 : montMul (v 0) (montMul (fpAdd (v 1) (v 1)) (fpAdd (v 1) (v 1))) =
      montMul (v 0 % p256) (montMul (fpAdd (v 1) (v 1)) (fpAdd (v 1) (v 1))) := by
    rw [← montMul_mod_eq (v 0), montMul_mod]
  have hm1 : montMul (montMul (fpAdd (v 1) (v 1)) (montMul (fpAdd (v 1) (v 1)) (fpAdd (v 1)
    (v 1)))) (v 1) =
      montMul (montMul (fpAdd (v 1) (v 1)) (montMul (fpAdd (v 1) (v 1)) (fpAdd (v 1) (v 1))))
        (v 1 % p256) := by
    rw [← montMul_mod_eq _ (v 1), montMul_mod]
  have hm2 : montMul (montMul (fpAdd (v 1) (v 1)) (fpAdd (v 1) (v 1))) (v 2) =
      montMul (montMul (fpAdd (v 1) (v 1)) (fpAdd (v 1) (v 1))) (v 2 % p256) := by
    rw [← montMul_mod_eq _ (v 2), montMul_mod]
  have hm3 : montMul (montMul (fpAdd (v 1) (v 1)) (montMul (fpAdd (v 1) (v 1)) (fpAdd (v 1)
    (v 1)))) (v 3) =
      montMul (montMul (fpAdd (v 1) (v 1)) (montMul (fpAdd (v 1) (v 1)) (fpAdd (v 1) (v 1))))
        (v 3 % p256) := by
    rw [← montMul_mod_eq _ (v 3), montMul_mod]
  rw [hm0, hm1, hm2, hm3]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem evalBcMod_bcXyzzAdd (v : Fin 8 → Nat) :
    let out := evalBcMod bcXyzzAddProg v
    let P1 : XyzzPt := ⟨v 0 % p256, v 1 % p256, v 2 % p256, v 3 % p256⟩
    let P2 : XyzzPt := ⟨v 4 % p256, v 5 % p256, v 6 % p256, v 7 % p256⟩
    let Q := xyzzAddMont P1 P2
    out 0 = Q.X ∧ out 1 = Q.Y ∧ out 2 = Q.ZZ ∧ out 3 = Q.ZZZ := by
  dsimp only [evalBcMod, bcXyzzAddProg, evalBcInsnMod, xyzzAddMont]
  simp only [Fin.reduceEq, ↓reduceIte, montSqr_eq, fpSub_fpSub_eq, montMul_mod_eq, and_self]

theorem evalBcMod_bcDblXzz (v : Fin 8 → Nat) :
    let out := evalBcMod bcDblXzzProg v
    let P : XyzzPt := ⟨v 0 % p256, v 1 % p256, v 2 % p256, v 3 % p256⟩
    let Q := xyzzDblMont P
    out 0 = Q.X ∧ out 1 = Q.ZZ := by
  dsimp only [evalBcMod, bcDblXzzProg, evalBcInsnMod, xyzzDblMont]
  simp only [Fin.reduceEq, ↓reduceIte, montSqr_eq, fpAdd_mod_eq, fpSub_mod_eq, fpSub_fpSub_eq]
  have hm0 : montMul (v 0) (montMul (fpAdd (v 1) (v 1)) (fpAdd (v 1) (v 1))) =
      montMul (v 0 % p256) (montMul (fpAdd (v 1) (v 1)) (fpAdd (v 1) (v 1))) := by
    rw [← montMul_mod_eq (v 0), montMul_mod]
  have hm2 : montMul (montMul (fpAdd (v 1) (v 1)) (fpAdd (v 1) (v 1))) (v 2) =
      montMul (montMul (fpAdd (v 1) (v 1)) (fpAdd (v 1) (v 1))) (v 2 % p256) := by
    rw [← montMul_mod_eq _ (v 2), montMul_mod]
  have hcomm : montMul (fpSub (v 0) (v 2)) (fpAdd (v 0) (v 2)) =
      montMul (fpAdd (v 0) (v 2)) (fpSub (v 0) (v 2)) := by
    change (fpSub (v 0) (v 2) * fpAdd (v 0) (v 2) * p256RInv) % p256 =
      (fpAdd (v 0) (v 2) * fpSub (v 0) (v 2) * p256RInv) % p256
    rw [Nat.mul_comm (fpSub (v 0) (v 2))]
  have haddC : fpAdd (montMul (fpAdd (v 0) (v 2)) (fpSub (v 0) (v 2)))
      (fpAdd (montMul (fpAdd (v 0) (v 2)) (fpSub (v 0) (v 2))) (montMul (fpAdd (v 0) (v 2)) (fpSub
        (v 0) (v 2)))) =
      fpAdd (fpAdd (montMul (fpAdd (v 0) (v 2)) (fpSub (v 0) (v 2))) (montMul (fpAdd (v 0) (v 2))
        (fpSub (v 0) (v 2))))
        (montMul (fpAdd (v 0) (v 2)) (fpSub (v 0) (v 2))) := by
    unfold fpAdd; rw [Nat.add_comm]
  rw [hm0, hm2, hcomm, haddC]
  exact ⟨rfl, rfl⟩

theorem evalBcMod_bcE8C2R (v : Fin 8 → Nat) :
    let out := evalBcMod bcE8C2RProg v
    out 4 = montMul (v 4 % p256) (v 2 % p256) ∧
    out 6 = montSqr (fpSub (v 6 % p256) (v 7 % p256)) := by
  dsimp only [evalBcMod, bcE8C2RProg, evalBcInsnMod]
  simp only [Fin.reduceEq, ↓reduceIte, montSqr_eq, montMul_mod_eq, fpSub_mod_eq, and_self]

/-- Montgomery-domain `xyzzMmadd` (Step-0 affine + affine -> XYZZ). -/
noncomputable def xyzzMmaddMont (x1 y1 x2 y2 : Nat) : XyzzPt :=
  let h := fpSub x2 x1
  let r := fpSub y2 y1
  let hh := montSqr h
  let hhh := montMul h hh
  let q := montMul x1 hh
  let x3 := fpSub (fpSub (montSqr r) hhh) (fpAdd q q)
  let y3 := fpSub (montMul r (fpSub q x3)) (montMul y1 hhh)
  ⟨x3, y3, hh, hhh⟩

theorem evalBcMod_bcMmadd (v : Fin 8 → Nat) :
    let out := evalBcMod bcMmaddProg v
    let Q := xyzzMmaddMont (v 0 % p256) (v 1 % p256) (v 4 % p256) (v 5 % p256)
    out 0 = Q.X ∧ out 1 = Q.Y ∧ out 2 = Q.ZZ ∧ out 3 = Q.ZZZ := by
  dsimp only [evalBcMod, bcMmaddProg, evalBcInsnMod, xyzzMmaddMont]
  simp only [Fin.reduceEq, ↓reduceIte, montSqr_eq, fpSub_mod_eq, fpSub_fpSub_eq]
  have hQ : montMul (v 0) (montMul (fpSub (v 4) (v 0)) (fpSub (v 4) (v 0))) =
      montMul (v 0 % p256) (montMul (fpSub (v 4) (v 0)) (fpSub (v 4) (v 0))) := by
    rw [← montMul_mod_eq (v 0), montMul_mod]
  have hY : montMul (v 1) (montMul (fpSub (v 4) (v 0)) (montMul (fpSub (v 4) (v 0)) (fpSub (v 4)
    (v 0)))) =
      montMul (v 1 % p256) (montMul (fpSub (v 4) (v 0)) (montMul (fpSub (v 4) (v 0)) (fpSub (v 4)
        (v 0)))) := by
    rw [← montMul_mod_eq (v 1), montMul_mod]
  rw [hQ, hY]
  exact ⟨rfl, rfl, trivial, trivial⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
