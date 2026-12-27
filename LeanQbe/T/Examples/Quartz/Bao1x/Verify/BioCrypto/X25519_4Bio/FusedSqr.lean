/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SharedSubs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SharedSqr
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine

/-!
# Complete `fe_sqr` & Core-3 Dual-Mode `.Lreduce512` / `.Lred_stream_t` (`X25519_4Bio.FusedSqr`)

Zero-Kraken-TCB `CoreIoExec` proofs composing `SharedSqr.fe_sqr_body_exec` with:
1. `fe_sqr_c012_exec`: full `fe_sqr` (prologue -> `fe_sqr_body` -> reload -> `reduce512` -> `ret`)
   for Cores 0 (`0x0550`), 1 (`0x06ac`), and 2 (`0x079c`), writing `reduce512_8 (combaSqr16 a)`.
2. `c3_reduce512_exec`: Core 3 `.Lreduce512` (`0x07e4`, `x11 = 0`) -> `reduce512_8 t` + `ret`.
3. `c3_fe_sqr_stream_t_exec`: Core 3 `fe_sqr` (`0x0984`) -> `fe_sqr_body` -> `.Lred_stream_t`
   (`0x07e4..0x084c`, `0x08ec..0x0980`), storing `t[0..1]` at `88..92(sp)` (`32..36(caller_sp)`),
   streaming `t[2..4] -> FIFO2` and `t[5..7] -> FIFO0`, and jumping to `fe_mul_lo2_3way` (`0x0578`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   getSReg setSReg bv32_even_and_not1)

@[expose] public section

/-! ## 1. Pure Trace Builders -/

/-- Entry PC and frame size of `fe_sqr` for Cores 0, 1, 2. -/
def feSqrCfg012 (cid : CoreId) : Nat × Nat :=
  match cid.val with
  | 0 => (0x0550, 56)
  | 1 => (0x06ac, 60)
  | _ => (0x079c, 56)

/-- Complete pure IO trace of `fe_sqr` for Cores 0, 1, 2 (prologue + body + epilogue + reduce512).
    -/
def feSqr012Tr (cid : CoreId) : List (BitVec 32 × BioIoOp) :=
  let (pc, _) := feSqrCfg012 cid
  let body := feSqrBodyBase cid
  let (redPc, _) := red512Cfg cid
  purePcs [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 6)] ++
  feSqrBodyTr body ++
  purePcs [BitVec.ofNat 32 (body + 1264), BitVec.ofNat 32 (body + 1266),
           BitVec.ofNat 32 (body + 1268)] ++
  reduce512Tr redPc

/-- Exact 93-instruction pure trace of Core 3 `.Lreduce512` (`x11 = 0`, `0x07e4..0x08e8`). -/
def c3Reduce512Tr : List (BitVec 32 × BioIoOp) :=
  let head := [0x07e4, 0x07e8, 0x07ec, 0x07f0, 0x07f2, 0x07f4, 0x07f8, 0x07fa, 0x07fc, 0x0800,
    0x0804, 0x0806, 0x0808, 0x080c, 0x0810, 0x0812, 0x0814, 0x0818, 0x081c, 0x081e, 0x0820,
    0x0824, 0x0828, 0x082a, 0x082c, 0x082e, 0x0830, 0x0834, 0x0838, 0x083a, 0x083c, 0x0840,
    0x0842, 0x0844, 0x0848, 0x084a, 0x084c]
  let tail := [0x0850, 0x0852, 0x0854, 0x0858, 0x085c, 0x085e, 0x0860, 0x0864, 0x0868, 0x086a,
    0x086c, 0x086e, 0x0870, 0x0874, 0x0878, 0x087a, 0x087c, 0x0880, 0x0882, 0x0884, 0x0888,
    0x088a, 0x088c, 0x0890, 0x0894, 0x0896, 0x0898, 0x089c, 0x089e, 0x08a0, 0x08a4, 0x08a6,
    0x08a8, 0x08ac, 0x08b0, 0x08b2, 0x08b4, 0x08b8, 0x08ba, 0x08bc, 0x08c0, 0x08c2, 0x08c4,
    0x08c8, 0x08cc, 0x08ce, 0x08d0, 0x08d4, 0x08d6, 0x08d8, 0x08dc, 0x08de, 0x08e0, 0x08e2,
    0x08e4, 0x08e8]
  purePcs ((head ++ tail).map (BitVec.ofNat 32))

/-- Exact IO trace of Core 3 `.Lred_stream_t` (`0x07e4..0x084c` + `0x08ec..0x0980`) streaming
    `t[2..4] -> FIFO2` and `t[5..7] -> FIFO0` where `t = reduce512_8 prod16`. -/
def c3RedStreamTTr (t : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match t with
  | [_, _, t2, t3, t4, t5, t6, t7] =>
    let head := [0x07e4, 0x07e8, 0x07ec, 0x07f0, 0x07f2, 0x07f4, 0x07f8, 0x07fa, 0x07fc, 0x0800,
      0x0804, 0x0806, 0x0808, 0x080c, 0x0810, 0x0812, 0x0814, 0x0818, 0x081c, 0x081e, 0x0820,
      0x0824, 0x0828, 0x082a, 0x082c, 0x082e, 0x0830, 0x0834, 0x0838, 0x083a, 0x083c, 0x0840,
      0x0842, 0x0844, 0x0848, 0x084a, 0x084c]
    purePcs (head.map (BitVec.ofNat 32)) ++
    purePcs ([0x08ec, 0x08ee, 0x08f0, 0x08f4, 0x08f8, 0x08fa, 0x08fc, 0x0900, 0x0904, 0x0906].map
      (BitVec.ofNat 32)) ++ [(0x0908#32, .fifoPush 2 t2)] ++
    purePcs ([0x090a, 0x090c, 0x0910, 0x0914, 0x0916, 0x0918, 0x091c].map (BitVec.ofNat 32)) ++
    [(0x091e#32, .fifoPush 2 t3)] ++
    purePcs ([0x0920, 0x0924, 0x0926, 0x0928, 0x092c, 0x0930, 0x0932, 0x0934, 0x0938].map
      (BitVec.ofNat 32)) ++ [(0x093a#32, .fifoPush 2 t4)] ++
    purePcs ([0x093c, 0x0940, 0x0942, 0x0944, 0x0948, 0x094c, 0x094e, 0x0950, 0x0954].map
      (BitVec.ofNat 32)) ++ [(0x0956#32, .fifoPush 0 t5)] ++
    purePcs ([0x0958, 0x095c, 0x095e, 0x0960, 0x0964, 0x0968, 0x096a, 0x096c, 0x0970].map
      (BitVec.ofNat 32)) ++ [(0x0972#32, .fifoPush 0 t6)] ++
    purePcs ([0x0974, 0x0978, 0x097a, 0x097c].map (BitVec.ofNat 32)) ++
    [(0x097e#32, .fifoPush 0 t7), (0x0980#32, .pure)]
  | _ => []

/-- Exact IO trace of Core 3 `fe_sqr` (`0x0984`) through `.Lred_stream_t` to `0x0578`. -/
def c3FeSqrStreamTTr (t : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  purePcs [0x0984#32, 0x0988#32] ++
  feSqrBodyTr (feSqrBodyBase 3) ++
  purePcs [0x0e7c#32, 0x0e7e#32, 0x0e80#32] ++
  c3RedStreamTTr t

theorem c3RedStreamTTr_pcs (t : List (BitVec 32)) (ht : t.length = 8) :
    (c3RedStreamTTr t).map Prod.fst = (c3RedStreamTTr (List.replicate 8 0#32)).map Prod.fst := by
  rcases t with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ht
  simp only [c3RedStreamTTr, List.replicate, List.map_append, List.map_cons, List.map_nil]

theorem c3FeSqrStreamTTr_pcs (t : List (BitVec 32)) (ht : t.length = 8) :
    (c3FeSqrStreamTTr t).map Prod.fst =
      (c3FeSqrStreamTTr (List.replicate 8 0#32)).map Prod.fst := by
  simp only [c3FeSqrStreamTTr, List.map_append, c3RedStreamTTr_pcs t ht]

end

/-! ## 2. Address Helpers & `fe_sqr` Wrapper for Cores 0, 1, 2 -/

private theorem bv32_add_ofNat_fs (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem isCoreStackAddr_ofs_fs (cid : CoreId) (base : BitVec 32) (ofs : Nat)
    (hlo : coreStackBase cid ≤ base.toNat) (hhi : base.toNat + ofs + 4 ≤ 0x1000)
    (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isCoreStackAddr cid (base + BitVec.ofNat 32 ofs) := by
  have htoNat : (base + BitVec.ofNat 32 ofs).toNat = base.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega, by omega⟩

private theorem isLocalWordAddr_ofs_fs (base : BitVec 32) (ofs : Nat)
    (hhi : base.toNat + ofs + 4 ≤ 0x1000) (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isLocalWordAddr (base + BitVec.ofNat 32 ofs) := by
  have htoNat : (base + BitVec.ofNat 32 ofs).toNat = base.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega⟩

private theorem bv32_idx_ofs_fs (base : BitVec 32) (k : Nat)
    (hhi : base.toNat + 4 * k + 4 ≤ 0x1000) (hal : base.toNat % 4 = 0) :
    ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = base.toNat / 4 + k := by
  have htoNat : (base + BitVec.ofNat 32 (4 * k)).toNat = base.toNat + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (4 * k) % 2 ^ 32 = 4 * k := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.extractLsb'_toNat, htoNat, Nat.shiftRight_eq_div_pow]
  have : (base.toNat + 4 * k) / 4 < 1024 := by omega
  rw [Nat.mod_eq_of_lt this]; omega

private theorem bv32_sub_frame_fs (sp : BitVec 32) (fs : Nat) (negFs : Int64)
    (hfs : fs ≤ sp.toNat) (hsp : sp.toNat ≤ 0x1000)
    (hneg : negFs.toBitVec.setWidth 32 + BitVec.ofNat 32 fs = 0#32) :
    (sp + negFs.toBitVec.setWidth 32).toNat = sp.toNat - fs ∧
    (sp + negFs.toBitVec.setWidth 32) + BitVec.ofNat 32 fs = sp := by
  have hadd : (sp + negFs.toBitVec.setWidth 32) + BitVec.ofNat 32 fs = sp := by
    rw [BitVec.add_assoc, hneg, BitVec.add_zero]
  have hsub : sp + negFs.toBitVec.setWidth 32 = BitVec.ofNat 32 (sp.toNat - fs) := by
    have h1 : BitVec.ofNat 32 (sp.toNat - fs) + BitVec.ofNat 32 fs = sp := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have h2 := congrArg (· + negFs.toBitVec.setWidth 32) h1
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 32 fs), hneg, BitVec.add_zero] at h2
    exact h2.symm
  refine ⟨?_, hadd⟩
  rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem imemAgreeOutside_mono_fs {im0 im1 : Imem} {lo1 hi1 lo2 hi2 : Nat}
    (h : imemAgreeOutside im0 im1 lo1 hi1) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    imemAgreeOutside im0 im1 lo2 hi2 :=
  fun idx hidx =>
    h idx (by rcases hidx with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))

private noncomputable def sqrProlOps012 (pc : Nat) (negFs : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .imm .addi .x2 .x2 negFs, 4), (pc + 4, .sw .x1 .x2 48, 2), (pc + 6, .sw .x10 .x2 52, 2)]

private noncomputable def sqrReloadOps012 (pc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x10 .x2 52, 2), (pc + 2, .lw .x1 .x2 48, 2)]

private theorem sqr012_dec_c0 :
    decodeSLBlock4 0 0x0550 3 = some (sqrProlOps012 0x0550 (-56)) ∧
    decodeSLBlock4 0 0x0a48 2 = some (sqrReloadOps012 0x0a48) ∧
    checkJal4At 0 0x0a4c .x0 (-1536) 2 = true := ⟨rfl, rfl, rfl⟩

private theorem sqr012_dec_c1 :
    decodeSLBlock4 1 0x06ac 3 = some (sqrProlOps012 0x06ac (-60)) ∧
    decodeSLBlock4 1 0x0ba4 2 = some (sqrReloadOps012 0x0ba4) ∧
    checkJal4At 1 0x0ba8 .x0 (-1536) 2 = true := ⟨rfl, rfl, rfl⟩

private theorem sqr012_dec_c2 :
    decodeSLBlock4 2 0x079c 3 = some (sqrProlOps012 0x079c (-56)) ∧
    decodeSLBlock4 2 0x0c94 2 = some (sqrReloadOps012 0x0c94) ∧
    checkJal4At 2 0x0c98 .x0 (-1536) 2 = true := ⟨rfl, rfl, rfl⟩

private theorem sqrProl012_exec (cid : CoreId) (pc : Nat) (negFs : Int64) (c0 : BioCoreState)
    (im0 : Imem) (hdec : decodeSLBlock4 cid pc 3 = some (sqrProlOps012 pc negFs))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc)
    (h48 : isCoreStackAddr cid (c0.regs.X2 + negFs.toBitVec.setWidth 32 + 48#32))
    (h52 : isCoreStackAddr cid (c0.regs.X2 + negFs.toBitVec.setWidth 32 + 52#32)) :
    let sp' := c0.regs.X2 + negFs.toBitVec.setWidth 32
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (purePcs [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc +
        6)])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = (im0.writeWord ((sp' + 48#32).extractLsb' 2 10) c0.regs.X1).writeWord
        ((sp' + 52#32).extractLsb' 2 10) c0.regs.X10 ∧
      coreImemLoaded cid im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 8) ∧ c1.regs.X2 = sp' ∧
      [c1.regs.X11, c1.regs.X12, c1.regs.X8, c1.regs.X9,
       c1.regs.X3, c1.regs.X4, c1.gpioMask, c1.eventMask] =
      [c0.regs.X11, c0.regs.X12, c0.regs.X8, c0.regs.X9,
       c0.regs.X3, c0.regs.X4, c0.gpioMask, c0.eventMask] := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h48 h52 ⊢; subst tr; subst pw; subst pc'
  have h48' : (48 : Int64).toBitVec.setWidth 32 = 48#32 := by decide
  have h52' : (52 : Int64).toBitVec.setWidth 32 = 52#32 := by decide
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre cid (sqrProlOps012 pc negFs) c0' im0 [] := by
    dsimp only [SLBlock4Pre, sqrProlOps012, Mini4Pre, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0']
    rw [h48', h52']; exact ⟨trivial, h48, h52, trivial⟩
  have h := coreIoExec_of_slBlock4 cid 3 pc (sqrProlOps012 pc negFs) c0' im0 []
    hdec hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, sqrProlOps012, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex, hld, _, hnt1, hnp1⟩
  simp only [h48', h52'] at hex
  exact ⟨_, _, hex, rfl, hld, hnt1, hnp1, by simp only [bv32_add_ofNat_fs], rfl, rfl⟩

private theorem sqrReload012_exec (cid : CoreId) (pc : Nat) (c0 : BioCoreState) (im0 : Imem)
    (hdec : decodeSLBlock4 cid pc 2 = some (sqrReloadOps012 pc))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc)
    (h48 : isLocalWordAddr (c0.regs.X2 + 48#32)) (h52 : isLocalWordAddr (c0.regs.X2 + 52#32)) :
    ∃ c1 : BioCoreState,
      CoreIoExec cid (purePcs [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 2)])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 4) ∧
      c1.regs.X1 = im0.readWord ((c0.regs.X2 + 48#32).extractLsb' 2 10) ∧
      c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = im0.readWord ((c0.regs.X2 + 52#32).extractLsb' 2 10) ∧
      [c1.regs.X3, c1.eventMask, c1.regs.X6, c1.regs.X13] =
        [c0.regs.X3, c0.eventMask, c0.regs.X6, c0.regs.X13] := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h48 h52 ⊢; subst tr; subst pw; subst pc'
  have h48' : (48 : Int64).toBitVec.setWidth 32 = 48#32 := by decide
  have h52' : (52 : Int64).toBitVec.setWidth 32 = 52#32 := by decide
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre cid (sqrReloadOps012 pc) c0' im0 [] := by
    dsimp only [SLBlock4Pre, sqrReloadOps012, Mini4Pre, execMini4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0']
    rw [h48', h52']; exact ⟨h52, h48, trivial⟩
  have h := coreIoExec_of_slBlock4 cid 2 pc (sqrReloadOps012 pc) c0' im0 []
    hdec hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, sqrReloadOps012, execMini4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex, _, _, hnt1, hnp1⟩
  simp only [h48', h52'] at hex
  exact ⟨_, hex, hnt1, hnp1, by simp only [bv32_add_ofNat_fs], rfl, rfl, rfl, rfl⟩

public section

/-- **Complete `fe_sqr` Specification for Cores 0, 1, 2 (Zero-Kraken-TCB).** -/
theorem fe_sqr_c012_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1 ∨ cid = 2)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 (feSqrCfg012 cid).1)
    (hspLo : coreStackBase cid + (feSqrCfg012 cid).2 ≤ c0.regs.X2.toNat)
    (hspHi : c0.regs.X2.toNat ≤ 0x1000) (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hdLo : coreStackBase cid ≤ c0.regs.X10.toNat) (hdHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X10.toNat % 4 = 0)
    (hdisj : c0.regs.X10.toNat / 4 + 8 ≤ (c0.regs.X2.toNat - (feSqrCfg012 cid).2) / 4 ∨
      c0.regs.X2.toNat / 4 ≤ c0.regs.X10.toNat / 4) :
    let a := [c0.regs.X11, c0.regs.X12, c0.regs.X8, c0.regs.X9,
              c0.regs.X3, c0.regs.X4, c0.gpioMask, c0.eventMask]
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (feSqr012Tr cid)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded cid im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (c0.regs.X2.toNat - (feSqrCfg012 cid).2) / 4 ∨
          c0.regs.X2.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < c0.regs.X10.toNat / 4 ∨ c0.regs.X10.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 c0.regs.X10 8 = reduce512_8 (combaSqr16 a) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X10 = c0.regs.X10 := by
  have hcfg : ∃ negFs : Int64,
      let (pc, fs) := feSqrCfg012 cid
      let body := feSqrBodyBase cid
      let (redPc, rfs) := red512Cfg cid
      body = pc + 8 ∧ rfs = fs ∧ (fs = 56 ∨ fs = 60) ∧
      negFs.toBitVec.setWidth 32 + BitVec.ofNat 32 fs = 0#32 ∧
      decodeSLBlock4 cid pc 3 = some (sqrProlOps012 pc negFs) ∧
      decodeSLBlock4 cid (body + 1264) 2 = some (sqrReloadOps012 (body + 1264)) ∧
      checkJal4At cid (body + 1268) .x0 (-1536) 2 = true ∧
      ((BitVec.ofNat 32 (body + 1268) + (-1536 : Int64).toBitVec.setWidth 32) &&& ~~~1#32) =
        BitVec.ofNat 32 redPc := by
    rcases hcid with rfl | rfl | rfl
    · exact ⟨-56, rfl, rfl, Or.inl rfl, by decide, sqr012_dec_c0.1, sqr012_dec_c0.2.1,
        sqr012_dec_c0.2.2, by decide⟩
    · exact ⟨-60, rfl, rfl, Or.inr rfl, by decide, sqr012_dec_c1.1, sqr012_dec_c1.2.1,
        sqr012_dec_c1.2.2, by decide⟩
    · exact ⟨-56, rfl, rfl, Or.inl rfl, by decide, sqr012_dec_c2.1, sqr012_dec_c2.2.1,
        sqr012_dec_c2.2.2, by decide⟩
  rcases hcfg with ⟨negFs, hbodyEq, hrfsEq, hfsVal, hnegFs, hdProl, hdRel, hdJmp, hjmpTgt⟩
  let pc := (feSqrCfg012 cid).1
  let fs := (feSqrCfg012 cid).2
  let body := feSqrBodyBase cid
  let redPc := (red512Cfg cid).1
  have hspLo' : coreStackBase cid + fs ≤ c0.regs.X2.toNat := hspLo
  have hfs56 : fs = 56 ∨ fs = 60 := hfsVal
  have hfsAl : fs % 4 = 0 := by rcases hfs56 with h | h <;> omega
  have hspF := bv32_sub_frame_fs c0.regs.X2 fs negFs (by omega) hspHi hnegFs
  let sp' := c0.regs.X2 + negFs.toBitVec.setWidth 32
  have hsp'Nat : sp'.toNat = c0.regs.X2.toNat - fs := hspF.1
  have hsp'Lo : coreStackBase cid ≤ sp'.toNat := by omega
  have hsp'Hi : sp'.toNat + 56 ≤ 0x1000 := by rcases hfs56 with h | h <;> omega
  have hsp'Al : sp'.toNat % 4 = 0 := by omega
  have h48 := isCoreStackAddr_ofs_fs cid sp' 48 hsp'Lo (by omega) hsp'Al (by decide)
  have h52 := isCoreStackAddr_ofs_fs cid sp' 52 hsp'Lo (by omega) hsp'Al (by decide)
  have he1 := sqrProl012_exec cid pc negFs c0 im0 hdProl hload hnt hnp hpc h48 h52
  rcases he1 with ⟨c1, im1, hex1, him1, hld1, hnt1, hnp1, hc1_pc, hc1_x2, hc1_regs⟩
  have hi48 : ((c0.regs.X2 + negFs.toBitVec.setWidth 32 + 48#32).extractLsb' 2 10).toNat =
      sp'.toNat / 4 + 12 := by
    simpa [sp', show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl] using
      bv32_idx_ofs_fs sp' 12 (by omega) hsp'Al
  have hi52 : ((c0.regs.X2 + negFs.toBitVec.setWidth 32 + 52#32).extractLsb' 2 10).toNat =
      sp'.toNat / 4 + 13 := by
    simpa [sp', show BitVec.ofNat 32 (4 * 13) = 52#32 from rfl] using
      bv32_idx_ofs_fs sp' 13 (by omega) hsp'Al
  have hag01 : imemAgreeOutside im0 im1 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) := by
    rw [him1]
    have hspSub : sp'.toNat / 4 + 14 ≤ c0.regs.X2.toNat / 4 := by
      rcases hfs56 with h | h <;> omega
    exact (imemAgreeOutside_writeWord (by omega) (by omega) c0.regs.X1).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) c0.regs.X10)
  have he2 := fe_sqr_body_exec cid c1 im1 hld1 hnt1 hnp1
    (by rw [hc1_pc]; exact congrArg (BitVec.ofNat 32) hbodyEq.symm)
    (by rw [hc1_x2]; exact hsp'Lo) (by rw [hc1_x2]; omega) (by rw [hc1_x2]; exact hsp'Al)
  rcases he2 with ⟨c2, im2, hex2, hld2, hag12, hsqr2, hnt2, hnp2, hc2_pc, hc2_x2⟩
  rw [hc1_x2] at hag12 hsqr2 hc2_x2; rw [hc1_regs] at hsqr2
  have he3 := sqrReload012_exec cid (body + 1264) c2 im2 hdRel hld2 hnt2 hnp2 hc2_pc
    (by rw [hc2_x2]; exact ⟨h48.2.1, h48.2.2⟩) (by rw [hc2_x2]; exact ⟨h52.2.1, h52.2.2⟩)
  rcases he3 with ⟨c3, hex3, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2, hc3_x10, hc3_hi⟩
  rw [hc2_x2] at hc3_x1 hc3_x2 hc3_x10
  have hrd52 : im2.readWord ((c0.regs.X2 + negFs.toBitVec.setWidth 32 + 52#32).extractLsb' 2 10) =
      c0.regs.X10 := by
    rw [hag12 _ (Or.inr (by omega)), him1, readWord_writeWord_ite]
    simp only [beq_self_eq_true, ↓reduceIte]
  have hrd48 : im2.readWord ((c0.regs.X2 + negFs.toBitVec.setWidth 32 + 48#32).extractLsb' 2 10) =
      c0.regs.X1 := by
    have hne : (((c0.regs.X2 + negFs.toBitVec.setWidth 32 + 48#32).extractLsb' 2 10) ==
        ((c0.regs.X2 + negFs.toBitVec.setWidth 32 + 52#32).extractLsb' 2 10)) = false := by
      cases h : (((c0.regs.X2 + negFs.toBitVec.setWidth 32 + 48#32).extractLsb' 2 10) ==
          ((c0.regs.X2 + negFs.toBitVec.setWidth 32 + 52#32).extractLsb' 2 10))
      · rfl
      · exfalso; have := congrArg BitVec.toNat (eq_of_beq h); omega
    rw [hag12 _ (Or.inr (by omega)), him1, readWord_writeWord_ite, hne]
    simp only [Bool.false_eq_true, ↓reduceIte, readWord_writeWord_ite, beq_self_eq_true]
  rw [hrd48] at hc3_x1; rw [hrd52] at hc3_x10
  have hex4 := coreIoExec_jal4_tgt cid (body + 1268) .x0 (-1536) 2
    (BitVec.ofNat 32 (body + 1268) + 2#32) (BitVec.ofNat 32 redPc)
    c3 im2 hdJmp rfl hjmpTgt hld2 hnt3 hnp3 (by simpa [Nat.add_assoc] using hc3_pc)
  let c4 : BioCoreState :=
    { setSReg c3 .x0 (BitVec.ofNat 32 (body + 1268) + 2#32) with pc := BitVec.ofNat 32 redPc }
  have hc4_regs : c4.regs = c3.regs ∧ c4.eventMask = c3.eventMask := ⟨rfl, rfl⟩
  have he5 := reduce512_exec cid hcid c4 im2 hld2 hnt3 hnp3 rfl
    (by rw [hc4_regs.1, hc3_x2]; exact hsp'Lo) (by rw [hc4_regs.1, hc3_x2]; omega)
    (by rw [hc4_regs.1, hc3_x2]; exact hsp'Al)
    (by rw [hc4_regs.1, hc3_x10]; exact hdLo) (by rw [hc4_regs.1, hc3_x10]; exact hdHi)
    (by rw [hc4_regs.1, hc3_x10]; exact hdAl)
    (by rw [hc4_regs.1, hc3_x2, hc3_x10, hsp'Nat]
        rcases hdisj with h | h; exact Or.inl h
        exact Or.inr (by rcases hfs56 with hfs | hfs <;> omega))
  rcases he5 with ⟨c5, im5, hex5, hld5, hag25, hred5, hnt5, hnp5, hc5_pc, hc5_x1, hc5_x2, _, _, _,
    hc5_x10, _, _, _, _⟩
  simp only [hc4_regs.1, hc4_regs.2, hc3_x1, hc3_x2, hc3_x10, hc3_hi, hsqr2,
    hrfsEq] at hag25 hred5 hc5_pc hc5_x1 hc5_x2 hc5_x10
  have hc5_x2' : c5.regs.X2 = c0.regs.X2 := hc5_x2.trans hspF.2
  have hcomp := hex1.trans (hex2.trans (hex3.trans (hex4.trans hex5)))
  have htrEq : purePcs [BitVec.ofNat 32 pc, BitVec.ofNat 32 (pc + 4), BitVec.ofNat 32 (pc + 6)] ++
      (feSqrBodyTr body ++
      (purePcs [BitVec.ofNat 32 (body + 1264), BitVec.ofNat 32 (body + 1264 + 2)] ++
      ([(BitVec.ofNat 32 (body + 1268), .pure)] ++ reduce512Tr redPc))) = feSqr012Tr cid := by
    simp only [feSqr012Tr, purePcs, List.map, List.cons_append, List.nil_append, List.append_assoc,
      pc, body, redPc]
  have hcomp' : CoreIoExec cid (feSqr012Tr cid)
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = c5 ∧ im = im5) := htrEq ▸ hcomp
  have hag02 :=
    hag01.trans (imemAgreeOutside_mono_fs hag12 (Nat.le_refl _) (by rcases hfs56 with hfs | hfs <;>
      omega))
  exact ⟨c5, im5, hcomp', hld5, fun idx hspOut hdOut =>
    by rw [hag25 idx hdOut, hag02 idx (by rw [hsp'Nat]; exact hspOut)],
    hred5, hnt5, hnp5, hc5_pc, hc5_x1, hc5_x2', hc5_x10⟩

end

/-! ## 3. Core 3 Dual-Mode `.Lreduce512` (`0x07e4`) & `.Lred_stream_t` (`0x08ec`) -/

private noncomputable def c3RedHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x07e4, .imm .addi .x8 .x0 38, 4), (0x07e8, .bin .mul .x15 .x13 .x8, 4),
   (0x07ec, .bin .mulhu .x5 .x13 .x8, 4), (0x07f0, .lw .x14 .x2 28, 2),
   (0x07f2, .bin .add .x14 .x14 .x15, 2), (0x07f4, .bin .sltu .x7 .x14 .x15, 4),
   (0x07f8, .bin .add .x5 .x5 .x7, 2), (0x07fa, .imm .slli .x5 .x5 1, 2),
   (0x07fc, .imm .srli .x13 .x14 31, 4), (0x0800, .bin .or .x5 .x5 .x13, 4),
   (0x0804, .imm .slli .x14 .x14 1, 2), (0x0806, .imm .addi .x15 .x0 19, 2),
   (0x0808, .imm .srli .x12 .x14 1, 4), (0x080c, .bin .mul .x5 .x5 .x15, 4)]

private noncomputable def c3RedLimbAOps (pc : Nat) (ofsHi ofsLo : Int64) : List (Nat × MiniOp4 ×
    Nat) :=
  [(pc, .lw .x13 .x2 ofsHi, 2), (pc + 2, .lw .x14 .x2 ofsLo, 2),
   (pc + 4, .bin .mul .x15 .x13 .x8, 4), (pc + 8, .bin .mulhu .x9 .x13 .x8, 4),
   (pc + 12, .bin .add .x15 .x15 .x5, 2), (pc + 14, .bin .add .x14 .x14 .x15, 2),
   (pc + 16, .bin .sltu .x5 .x15 .x5, 4), (pc + 20, .bin .sltu .x15 .x14 .x15, 4),
   (pc + 24, .bin .add .x5 .x5 .x9, 2), (pc + 26, .bin .add .x5 .x5 .x15, 2),
   (pc + 28, .sw .x14 .x10 ofsLo, 2)]

private noncomputable def c3RedLimbBOps (pc : Nat) (ofsHi ofsLo : Int64) : List (Nat × MiniOp4 ×
    Nat) :=
  [(pc, .lw .x13 .x2 ofsHi, 2), (pc + 2, .bin .mul .x15 .x13 .x8, 4),
   (pc + 6, .bin .mulhu .x9 .x13 .x8, 4), (pc + 10, .lw .x14 .x2 ofsLo, 2),
   (pc + 12, .bin .add .x15 .x15 .x5, 2), (pc + 14, .bin .sltu .x5 .x15 .x5, 4),
   (pc + 18, .bin .add .x14 .x14 .x15, 2), (pc + 20, .sw .x14 .x10 ofsLo, 2),
   (pc + 22, .bin .sltu .x15 .x14 .x15, 4), (pc + 26, .bin .add .x5 .x5 .x9, 2),
   (pc + 28, .bin .add .x5 .x5 .x15, 2)]

private noncomputable def c3RedLimbRegOps (pc : Nat) (hiReg : Kraken.RISCV.Reg) (ofsLo : Int64) :
    List (Nat × MiniOp4 × Nat) :=
  [(pc, .bin .mul .x15 hiReg .x8, 4), (pc + 4, .bin .mulhu .x9 hiReg .x8, 4),
   (pc + 8, .lw .x14 .x2 ofsLo, 2), (pc + 10, .bin .add .x15 .x15 .x5, 2),
   (pc + 12, .bin .sltu .x5 .x15 .x5, 4), (pc + 16, .bin .add .x14 .x14 .x15, 2),
   (pc + 18, .sw .x14 .x10 ofsLo, 2), (pc + 20, .bin .sltu .x15 .x14 .x15, 4),
   (pc + 24, .bin .add .x5 .x5 .x9, 2), (pc + 26, .bin .add .x5 .x5 .x15, 2)]

private noncomputable def c3RedTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x08e0, .bin .add .x12 .x12 .x5, 2), (0x08e2, .sw .x12 .x10 28, 2),
   (0x08e4, .imm .addi .x2 .x2 56, 4)]

private noncomputable def c3StreamLimb2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x08ec, .lw .x13 .x2 40, 2), (0x08ee, .lw .x14 .x2 8, 2),
   (0x08f0, .bin .mul .x15 .x13 .x8, 4), (0x08f4, .bin .mulhu .x9 .x13 .x8, 4),
   (0x08f8, .bin .add .x15 .x15 .x5, 2), (0x08fa, .bin .add .x14 .x14 .x15, 2),
   (0x08fc, .bin .sltu .x5 .x15 .x5, 4), (0x0900, .bin .sltu .x15 .x14 .x15, 4),
   (0x0904, .bin .add .x5 .x5 .x9, 2), (0x0906, .bin .add .x5 .x5 .x15, 2),
   (0x0908, .fifoPush 2 .x14, 2)]

private noncomputable def c3StreamLimb3Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x090a, .lw .x13 .x2 44, 2), (0x090c, .bin .mul .x15 .x13 .x8, 4),
   (0x0910, .bin .mulhu .x9 .x13 .x8, 4), (0x0914, .lw .x14 .x2 12, 2),
   (0x0916, .bin .add .x15 .x15 .x5, 2), (0x0918, .bin .sltu .x5 .x15 .x5, 4),
   (0x091c, .bin .add .x14 .x14 .x15, 2), (0x091e, .fifoPush 2 .x14, 2),
   (0x0920, .bin .sltu .x15 .x14 .x15, 4), (0x0924, .bin .add .x5 .x5 .x9, 2),
   (0x0926, .bin .add .x5 .x5 .x15, 2)]

private noncomputable def c3StreamRegOps (pc : Nat) (hiReg : Kraken.RISCV.Reg) (ofsLo : Int64)
    (fid : FifoId) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .bin .mul .x15 hiReg .x8, 4), (pc + 4, .bin .mulhu .x9 hiReg .x8, 4),
   (pc + 8, .lw .x14 .x2 ofsLo, 2), (pc + 10, .bin .add .x15 .x15 .x5, 2),
   (pc + 12, .bin .sltu .x5 .x15 .x5, 4), (pc + 16, .bin .add .x14 .x14 .x15, 2),
   (pc + 18, .fifoPush fid .x14, 2), (pc + 20, .bin .sltu .x15 .x14 .x15, 4),
   (pc + 24, .bin .add .x5 .x5 .x9, 2), (pc + 26, .bin .add .x5 .x5 .x15, 2)]

private noncomputable def c3StreamTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x097c, .bin .add .x12 .x12 .x5, 2), (0x097e, .fifoPush 0 .x12, 2)]

private noncomputable def c3SqrProlOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0984, .imm .addi .x2 .x2 (-56), 4), (0x0988, .sw .x1 .x2 48, 4)]

private noncomputable def c3SqrAfterBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e7c, .imm .addi .x10 .x2 88, 2), (0x0e7e, .imm .addi .x11 .x0 1, 2)]

private theorem c3Red_dec_head :
    decodeSLBlock4 3 0x07e4 14 = some c3RedHeadOps ∧
    decodeSLBlock4 3 0x0810 11 = some (c3RedLimbAOps 0x0810 32 0) ∧
    decodeSLBlock4 3 0x082e 11 = some (c3RedLimbBOps 0x082e 36 4) ∧
    checkBranch4At 3 0x084c 1 .x11 .x0 160 4 = true := ⟨rfl, rfl, rfl, rfl⟩

private theorem c3Red_dec_store :
    decodeSLBlock4 3 0x0850 11 = some (c3RedLimbAOps 0x0850 40 8) ∧
    decodeSLBlock4 3 0x086e 11 = some (c3RedLimbBOps 0x086e 44 12) ∧
    decodeSLBlock4 3 0x088c 10 = some (c3RedLimbRegOps 0x088c .x3 16) ∧
    decodeSLBlock4 3 0x08a8 10 = some (c3RedLimbRegOps 0x08a8 .x27 20) ∧
    decodeSLBlock4 3 0x08c4 10 = some (c3RedLimbRegOps 0x08c4 .x6 24) ∧
    decodeSLBlock4 3 0x08e0 3 = some c3RedTailOps ∧
    checkJalr4At 3 0x08e8 .x1 = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3Red_dec_stream :
    decodeSLBlock4 3 0x08ec 11 = some c3StreamLimb2Ops ∧
    decodeSLBlock4 3 0x090a 11 = some c3StreamLimb3Ops ∧
    decodeSLBlock4 3 0x0928 10 = some (c3StreamRegOps 0x0928 .x3 16 2) ∧
    decodeSLBlock4 3 0x0944 10 = some (c3StreamRegOps 0x0944 .x27 20 0) ∧
    decodeSLBlock4 3 0x0960 10 = some (c3StreamRegOps 0x0960 .x6 24 0) ∧
    decodeSLBlock4 3 0x097c 2 = some c3StreamTailOps ∧
    checkJal4At 3 0x0980 .x0 (-1032) 2 = true ∧
    decodeSLBlock4 3 0x0984 2 = some c3SqrProlOps ∧
    decodeSLBlock4 3 0x0e7c 2 = some c3SqrAfterBodyOps ∧
    checkJal4At 3 0x0e80 .x0 (-1692) 2 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3RedHead_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x07e4#32) (h28 : isLocalWordAddr (c0.regs.X2 + 28#32)) :
    let t7 := im0.readWord ((c0.regs.X2 + 28#32).extractLsb' 2 10)
    let pLo := c0.regs.X13 * 38#32
    let pHi := bv32Mulhu c0.regs.X13 38#32
    let a4 := t7 + pLo
    let top := ((pHi + if a4.ult pLo then 1#32 else 0#32) <<< 1) ||| a4.ushiftRight 31
    ∃ c1 : BioCoreState,
      CoreIoExec 3 (purePcs ([0x07e4, 0x07e8, 0x07ec, 0x07f0, 0x07f2, 0x07f4, 0x07f8, 0x07fa,
        0x07fc, 0x0800, 0x0804, 0x0806, 0x0808, 0x080c].map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0810#32 ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧
      c1.regs.X5 = top * 19#32 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X8 = 38#32 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.regs.X12 = (a4 <<< 1).ushiftRight 1 ∧ c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h28 ⊢; subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨0x07e4#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em, false,
      none⟩
  have hpre : SLBlock4Pre 3 c3RedHeadOps c0' im0 [] := by
    dsimp only [SLBlock4Pre, c3RedHeadOps, Mini4Pre, execMini4, evalBinOp4, evalImmOp4, getSReg,
      setSReg, BioRegs.get, BioRegs.set, c0']
    exact ⟨trivial, trivial, trivial, h28, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 3 14 0x07e4 c3RedHeadOps c0' im0 []
    c3Red_dec_head.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c3RedHeadOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex, _, _, hnt1, hnp1⟩
  exact ⟨_, hex, hnt1, hnp1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3RedLimbA_exec (pc : Nat) (ofsHi ofsLo : Int64) (c0 : BioCoreState) (im0 : Imem)
    (hdec : decodeSLBlock4 3 pc 11 = some (c3RedLimbAOps pc ofsHi ofsLo))
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hx8 : c0.regs.X8 = 38#32)
    (hHi : isLocalWordAddr (c0.regs.X2 + ofsHi.toBitVec.setWidth 32))
    (hLo : isLocalWordAddr (c0.regs.X2 + ofsLo.toBitVec.setWidth 32))
    (hDst : isCoreStackAddr 3 (c0.regs.X10 + ofsLo.toBitVec.setWidth 32)) :
    let hi := im0.readWord ((c0.regs.X2 + ofsHi.toBitVec.setWidth 32).extractLsb' 2 10)
    let lo := im0.readWord ((c0.regs.X2 + ofsLo.toBitVec.setWidth 32).extractLsb' 2 10)
    let st := red512Step lo hi c0.regs.X5
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 (purePcs ([0, 2, 4, 8, 12, 14, 16, 20, 24, 26, 28].map (fun d =>
        BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X10 + ofsLo.toBitVec.setWidth 32).extractLsb' 2 10) st.1 ∧
      coreImemLoaded 3 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 30) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧
      c1.regs.X5 = st.2 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X8 = 38#32 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hx8 hHi hLo hDst ⊢; subst tr; subst pw; subst pc'; subst hx8
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, 38#32, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 3 (c3RedLimbAOps pc ofsHi ofsLo) c0' im0 [] := by
    dsimp only [SLBlock4Pre, c3RedLimbAOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0']
    exact ⟨hHi, hLo, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, hDst,
      trivial⟩
  have h := coreIoExec_of_slBlock4 3 11 pc (c3RedLimbAOps pc ofsHi ofsLo) c0' im0 []
    hdec hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c3RedLimbAOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex, hld, _, hnt1, hnp1⟩
  exact ⟨_, _, hex, rfl, hld, hnt1, hnp1, by simp only [bv32_add_ofNat_fs], rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3RedLimbB_exec (pc : Nat) (ofsHi ofsLo : Int64) (c0 : BioCoreState) (im0 : Imem)
    (hdec : decodeSLBlock4 3 pc 11 = some (c3RedLimbBOps pc ofsHi ofsLo))
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hx8 : c0.regs.X8 = 38#32)
    (hHi : isLocalWordAddr (c0.regs.X2 + ofsHi.toBitVec.setWidth 32))
    (hLo : isLocalWordAddr (c0.regs.X2 + ofsLo.toBitVec.setWidth 32))
    (hDst : isCoreStackAddr 3 (c0.regs.X10 + ofsLo.toBitVec.setWidth 32)) :
    let hi := im0.readWord ((c0.regs.X2 + ofsHi.toBitVec.setWidth 32).extractLsb' 2 10)
    let lo := im0.readWord ((c0.regs.X2 + ofsLo.toBitVec.setWidth 32).extractLsb' 2 10)
    let st := red512Step lo hi c0.regs.X5
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 (purePcs ([0, 2, 6, 10, 12, 14, 18, 20, 22, 26, 28].map (fun d =>
        BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X10 + ofsLo.toBitVec.setWidth 32).extractLsb' 2 10) st.1 ∧
      coreImemLoaded 3 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 30) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧
      c1.regs.X5 = st.2 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X8 = 38#32 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X12 = c0.regs.X12 ∧
      c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hx8 hHi hLo hDst ⊢; subst tr; subst pw; subst pc'; subst hx8
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, 38#32, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 3 (c3RedLimbBOps pc ofsHi ofsLo) c0' im0 [] := by
    dsimp only [SLBlock4Pre, c3RedLimbBOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0']
    exact ⟨hHi, trivial, trivial, hLo, trivial, trivial, trivial, hDst, trivial, trivial, trivial,
      trivial⟩
  have h := coreIoExec_of_slBlock4 3 11 pc (c3RedLimbBOps pc ofsHi ofsLo) c0' im0 []
    hdec hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c3RedLimbBOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex, hld, _, hnt1, hnp1⟩
  exact ⟨_, _, hex, rfl, hld, hnt1, hnp1, by simp only [bv32_add_ofNat_fs], rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3RedLimbReg_exec (pc : Nat) (hiReg : Kraken.RISCV.Reg) (ofsLo : Int64)
    (hreg : hiReg = .x3 ∨ hiReg = .x27 ∨ hiReg = .x6) (c0 : BioCoreState) (im0 : Imem)
    (hdec : decodeSLBlock4 3 pc 10 = some (c3RedLimbRegOps pc hiReg ofsLo))
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hx8 : c0.regs.X8 = 38#32)
    (hLo : isLocalWordAddr (c0.regs.X2 + ofsLo.toBitVec.setWidth 32))
    (hDst : isCoreStackAddr 3 (c0.regs.X10 + ofsLo.toBitVec.setWidth 32)) :
    let hi := getSReg c0 hiReg
    let lo := im0.readWord ((c0.regs.X2 + ofsLo.toBitVec.setWidth 32).extractLsb' 2 10)
    let st := red512Step lo hi c0.regs.X5
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 (purePcs ([0, 4, 8, 10, 12, 16, 18, 20, 24, 26].map (fun d =>
        BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X10 + ofsLo.toBitVec.setWidth 32).extractLsb' 2 10) st.1 ∧
      coreImemLoaded 3 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 28) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧
      c1.regs.X5 = st.2 ∧ c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X8 = 38#32 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X12 = c0.regs.X12 ∧ c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hx8 hLo hDst ⊢; subst tr; subst pw; subst pc'; subst hx8
  rcases hreg with rfl | rfl | rfl
  · let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, 38#32, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hpre : SLBlock4Pre 3 (c3RedLimbRegOps pc .x3 ofsLo) c0' im0 [] := by
      dsimp only [SLBlock4Pre, c3RedLimbRegOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0']
      exact ⟨trivial, trivial, hLo, trivial, trivial, trivial, hDst, trivial, trivial, trivial,
        trivial⟩
    have h := coreIoExec_of_slBlock4 3 10 pc (c3RedLimbRegOps pc .x3 ofsLo) c0' im0 []
      hdec hload rfl rfl rfl hpre
    dsimp only [evalSLBlock4, c3RedLimbRegOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hex, hld, _, hnt1, hnp1⟩
    exact ⟨_, _, hex, rfl, hld, hnt1, hnp1, by simp only [bv32_add_ofNat_fs], rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  · let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, 38#32, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hpre : SLBlock4Pre 3 (c3RedLimbRegOps pc .x27 ofsLo) c0' im0 [] := by
      dsimp only [SLBlock4Pre, c3RedLimbRegOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0']
      exact ⟨trivial, trivial, hLo, trivial, trivial, trivial, hDst, trivial, trivial, trivial,
        trivial⟩
    have h := coreIoExec_of_slBlock4 3 10 pc (c3RedLimbRegOps pc .x27 ofsLo) c0' im0 []
      hdec hload rfl rfl rfl hpre
    dsimp only [evalSLBlock4, c3RedLimbRegOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hex, hld, _, hnt1, hnp1⟩
    exact ⟨_, _, hex, rfl, hld, hnt1, hnp1, by simp only [bv32_add_ofNat_fs], rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  · let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, 38#32, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hpre : SLBlock4Pre 3 (c3RedLimbRegOps pc .x6 ofsLo) c0' im0 [] := by
      dsimp only [SLBlock4Pre, c3RedLimbRegOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0']
      exact ⟨trivial, trivial, hLo, trivial, trivial, trivial, hDst, trivial, trivial, trivial,
        trivial⟩
    have h := coreIoExec_of_slBlock4 3 10 pc (c3RedLimbRegOps pc .x6 ofsLo) c0' im0 []
      hdec hload rfl rfl rfl hpre
    dsimp only [evalSLBlock4, c3RedLimbRegOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hex, hld, _, hnt1, hnp1⟩
    exact ⟨_, _, hex, rfl, hld, hnt1, hnp1, by simp only [bv32_add_ofNat_fs], rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩

private theorem c3StreamLimb2_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x08ec#32) (hx8 : c0.regs.X8 = 38#32)
    (hHi : isLocalWordAddr (c0.regs.X2 + 40#32)) (hLo : isLocalWordAddr (c0.regs.X2 + 8#32)) :
    let st := red512Step (im0.readWord ((c0.regs.X2 + 8#32).extractLsb' 2 10))
      (im0.readWord ((c0.regs.X2 + 40#32).extractLsb' 2 10)) c0.regs.X5
    ∃ c1 : BioCoreState,
      CoreIoExec 3 (purePcs ([0x08ec, 0x08ee, 0x08f0, 0x08f4, 0x08f8, 0x08fa, 0x08fc, 0x0900,
        0x0904, 0x0906].map (BitVec.ofNat 32)) ++ [(0x0908#32, .fifoPush 2 st.1)])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x090a#32 ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧ c1.regs.X5 = st.2 ∧
      c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X8 = 38#32 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X12 = c0.regs.X12 ∧ c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hx8 hHi hLo ⊢; subst tr; subst pw; subst pc'; subst hx8
  let c0' : BioCoreState :=
    ⟨0x08ec#32, ⟨x1, x2, x3, x4, x5, x6, x7, 38#32, x9, x10, x11, x12, x13, x14, x15⟩, gm, em,
      false, none⟩
  have hpre : SLBlock4Pre 3 c3StreamLimb2Ops c0' im0 [] := by
    dsimp only [SLBlock4Pre, c3StreamLimb2Ops, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0']
    exact ⟨hHi, hLo, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 3 11 0x08ec c3StreamLimb2Ops c0' im0 []
    c3Red_dec_stream.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c3StreamLimb2Ops, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex, _, _, hnt1, hnp1⟩
  exact ⟨_, hex, hnt1, hnp1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3StreamLimb3_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x090a#32) (hx8 : c0.regs.X8 = 38#32)
    (hHi : isLocalWordAddr (c0.regs.X2 + 44#32)) (hLo : isLocalWordAddr (c0.regs.X2 + 12#32)) :
    let st := red512Step (im0.readWord ((c0.regs.X2 + 12#32).extractLsb' 2 10))
      (im0.readWord ((c0.regs.X2 + 44#32).extractLsb' 2 10)) c0.regs.X5
    ∃ c1 : BioCoreState,
      CoreIoExec 3 (purePcs ([0x090a, 0x090c, 0x0910, 0x0914, 0x0916, 0x0918,
        0x091c].map (BitVec.ofNat 32)) ++
        [(0x091e#32, .fifoPush 2 st.1)] ++ purePcs ([0x0920, 0x0924, 0x0926].map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x0928#32 ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧ c1.regs.X5 = st.2 ∧
      c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X8 = 38#32 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X12 = c0.regs.X12 ∧ c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hx8 hHi hLo ⊢; subst tr; subst pw; subst pc'; subst hx8
  let c0' : BioCoreState :=
    ⟨0x090a#32, ⟨x1, x2, x3, x4, x5, x6, x7, 38#32, x9, x10, x11, x12, x13, x14, x15⟩, gm, em,
      false, none⟩
  have hpre : SLBlock4Pre 3 c3StreamLimb3Ops c0' im0 [] := by
    dsimp only [SLBlock4Pre, c3StreamLimb3Ops, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0']
    exact ⟨hHi, trivial, trivial, hLo, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 3 11 0x090a c3StreamLimb3Ops c0' im0 []
    c3Red_dec_stream.2.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c3StreamLimb3Ops, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex, _, _, hnt1, hnp1⟩
  exact ⟨_, hex, hnt1, hnp1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3StreamReg_exec (pc : Nat) (hiReg : Kraken.RISCV.Reg) (ofsLo : Int64) (fid
    : FifoId)
    (hreg : hiReg = .x3 ∨ hiReg = .x27 ∨ hiReg = .x6) (c0 : BioCoreState) (im0 : Imem)
    (hdec : decodeSLBlock4 3 pc 10 = some (c3StreamRegOps pc hiReg ofsLo fid))
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hx8 : c0.regs.X8 = 38#32)
    (hLo : isLocalWordAddr (c0.regs.X2 + ofsLo.toBitVec.setWidth 32)) :
    let st := red512Step (im0.readWord ((c0.regs.X2 + ofsLo.toBitVec.setWidth 32).extractLsb' 2 10))
      (getSReg c0 hiReg) c0.regs.X5
    ∃ c1 : BioCoreState,
      CoreIoExec 3 (purePcs ([0, 4, 8, 10, 12, 16].map (fun d => BitVec.ofNat 32 (pc + d))) ++
        [(BitVec.ofNat 32 (pc + 18), .fifoPush fid st.1)] ++
        purePcs ([20, 24, 26].map (fun d => BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 28) ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X3 = c0.regs.X3 ∧ c1.regs.X5 = st.2 ∧
      c1.regs.X6 = c0.regs.X6 ∧ c1.regs.X8 = 38#32 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X12 = c0.regs.X12 ∧ c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hx8 hLo ⊢; subst tr; subst pw; subst pc'; subst hx8
  rcases hreg with rfl | rfl | rfl
  · let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, 38#32, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hpre : SLBlock4Pre 3 (c3StreamRegOps pc .x3 ofsLo fid) c0' im0 [] := by
      dsimp only [SLBlock4Pre, c3StreamRegOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0']
      exact ⟨trivial, trivial, hLo, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial⟩
    have h := coreIoExec_of_slBlock4 3 10 pc (c3StreamRegOps pc .x3 ofsLo fid) c0' im0 []
      hdec hload rfl rfl rfl hpre
    dsimp only [evalSLBlock4, c3StreamRegOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hex, _, _, hnt1, hnp1⟩
    exact ⟨_, hex, hnt1, hnp1, by simp only [bv32_add_ofNat_fs], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩
  · let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, 38#32, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hpre : SLBlock4Pre 3 (c3StreamRegOps pc .x27 ofsLo fid) c0' im0 [] := by
      dsimp only [SLBlock4Pre, c3StreamRegOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0']
      exact ⟨trivial, trivial, hLo, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial⟩
    have h := coreIoExec_of_slBlock4 3 10 pc (c3StreamRegOps pc .x27 ofsLo fid) c0' im0 []
      hdec hload rfl rfl rfl hpre
    dsimp only [evalSLBlock4, c3StreamRegOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hex, _, _, hnt1, hnp1⟩
    exact ⟨_, hex, hnt1, hnp1, by simp only [bv32_add_ofNat_fs], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩
  · let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, 38#32, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hpre : SLBlock4Pre 3 (c3StreamRegOps pc .x6 ofsLo fid) c0' im0 [] := by
      dsimp only [SLBlock4Pre, c3StreamRegOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0']
      exact ⟨trivial, trivial, hLo, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial⟩
    have h := coreIoExec_of_slBlock4 3 10 pc (c3StreamRegOps pc .x6 ofsLo fid) c0' im0 []
      hdec hload rfl rfl rfl hpre
    dsimp only [evalSLBlock4, c3StreamRegOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0'] at h
    rcases h with ⟨hex, _, _, hnt1, hnp1⟩
    exact ⟨_, hex, hnt1, hnp1, by simp only [bv32_add_ofNat_fs], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩

private theorem c3RedTailRet_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x08e0#32) (hDst : isCoreStackAddr 3 (c0.regs.X10 + 28#32)) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 (purePcs [0x08e0#32, 0x08e2#32, 0x08e4#32, 0x08e8#32])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X10 + 28#32).extractLsb' 2 10) (c0.regs.X12 + c0.regs.X5) ∧
      coreImemLoaded 3 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 + 56#32 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X12 = c0.regs.X12 + c0.regs.X5 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hDst ⊢; subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨0x08e0#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em, false,
      none⟩
  have hpre : SLBlock4Pre 3 c3RedTailOps c0' im0 [] := by
    dsimp only [SLBlock4Pre, c3RedTailOps, Mini4Pre, execMini4, evalBinOp4, evalImmOp4, getSReg,
      setSReg, BioRegs.get, BioRegs.set, c0']
    exact ⟨trivial, hDst, trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 3 3 0x08e0 c3RedTailOps c0' im0 []
    c3Red_dec_store.2.2.2.2.2.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c3RedTailOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex1, hld1, _, hnt1, hnp1⟩
  have hex2 := coreIoExec_jalr4 3 0x08e8 .x1
    ⟨0x08e8#32, ⟨x1, x2 + (56 : Int64).toBitVec.setWidth 32, x3, x4, x5, x6, x7, x8, x9, x10, x11,
      x12 + x5, x13, x14, x15⟩, gm, em, false, none⟩
    (im0.writeWord ((x10 + (28 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) (x12 + x5))
    c3Red_dec_store.2.2.2.2.2.2 hld1 hnt1 hnp1 rfl
  have hcomp := hex1.trans hex2
  exact ⟨_, _, hcomp, rfl, hld1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3RedHead01_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x07e4#32)
    (_hspLo : coreStackBase 3 ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat + 48 ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hdLo : coreStackBase 3 ≤ c0.regs.X10.toNat) (hdHi : c0.regs.X10.toNat + 8 ≤ 0x1000)
    (hdAl : c0.regs.X10.toNat % 4 = 0)
    (hdisj : c0.regs.X10.toNat / 4 + 2 ≤ c0.regs.X2.toNat / 4 ∨
      c0.regs.X2.toNat / 4 + 12 ≤ c0.regs.X10.toNat / 4) :
    let pLo := c0.regs.X13 * 38#32
    let pHi := bv32Mulhu c0.regs.X13 38#32
    let t7 := im0.readWord ((c0.regs.X2 + 28#32).extractLsb' 2 10)
    let a4 := t7 + pLo
    let top := ((pHi + if a4.ult pLo then 1#32 else 0#32) <<< 1) ||| a4.ushiftRight 31
    let st0 := red512Step (im0.readWord (c0.regs.X2.extractLsb' 2 10))
      (im0.readWord ((c0.regs.X2 + 32#32).extractLsb' 2 10)) (top * 19#32)
    let st1 := red512Step (im0.readWord ((c0.regs.X2 + 4#32).extractLsb' 2 10))
      (im0.readWord ((c0.regs.X2 + 36#32).extractLsb' 2 10)) st0.2
    ∃ (c3 : BioCoreState) (im3 : Imem),
      CoreIoExec 3
        (purePcs ([0x07e4, 0x07e8, 0x07ec, 0x07f0, 0x07f2, 0x07f4, 0x07f8, 0x07fa, 0x07fc, 0x0800,
          0x0804, 0x0806, 0x0808, 0x080c, 0x0810, 0x0812, 0x0814, 0x0818, 0x081c, 0x081e, 0x0820,
          0x0824, 0x0828, 0x082a, 0x082c, 0x082e, 0x0830, 0x0834, 0x0838, 0x083a, 0x083c, 0x0840,
          0x0842, 0x0844, 0x0848, 0x084a, 0x084c].map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c3 ∧ im = im3) ∧
      coreImemLoaded 3 im3 ∧
      imemAgreeOutside im0 im3 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 2) ∧
      readWords im3 c0.regs.X10 2 = [st0.1, st1.1] ∧
      c3.trapped = false ∧ c3.pendingWb = none ∧
      c3.pc = (if (c0.regs.X11 != 0#32) then 0x08ec#32 else 0x0850#32) ∧
      c3.regs.X1 = c0.regs.X1 ∧ c3.regs.X2 = c0.regs.X2 ∧ c3.regs.X3 = c0.regs.X3 ∧
      c3.regs.X5 = st1.2 ∧ c3.regs.X6 = c0.regs.X6 ∧ c3.regs.X8 = 38#32 ∧
      c3.regs.X10 = c0.regs.X10 ∧ c3.regs.X11 = c0.regs.X11 ∧
      c3.regs.X12 = (a4 <<< 1).ushiftRight 1 ∧ c3.eventMask = c0.eventMask := by
  have hL : ∀ k : Nat, k < 12 → isLocalWordAddr (c0.regs.X2 + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isLocalWordAddr_ofs_fs c0.regs.X2 (4 * k) (by omega) hspAl (by omega)
  have hD : ∀ k : Nat, k < 2 → isCoreStackAddr 3 (c0.regs.X10 + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isCoreStackAddr_ofs_fs 3 c0.regs.X10 (4 * k) hdLo (by omega) hdAl (by omega)
  have he0 := c3RedHead_exec c0 im0 hload hnt hnp hpc (hL 7 (by decide))
  rcases he0 with ⟨c1, hex0, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x3, hc1_x5, hc1_x6, hc1_x8,
    hc1_x10, hc1_x11, hc1_x12, hc1_em⟩
  have he1 := c3RedLimbA_exec 0x0810 32 0 c1 im0 c3Red_dec_head.2.1 hload hnt1 hnp1 hc1_pc hc1_x8
    (by rw [hc1_x2]; exact hL 8 (by decide)) (by rw [hc1_x2]; exact hL 0 (by decide))
    (by rw [hc1_x10]; exact hD 0 (by decide))
  rcases he1 with ⟨c2, im1, hex1, him1, hld1, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x3, hc2_x5,
    hc2_x6, hc2_x8, hc2_x10, hc2_x11, hc2_x12, hc2_em⟩
  simp only [hc1_x1, hc1_x2, hc1_x3, hc1_x5, hc1_x6, hc1_x10, hc1_x11, hc1_x12,
    hc1_em] at him1 hc2_x1 hc2_x2 hc2_x3 hc2_x5 hc2_x6 hc2_x10 hc2_x11 hc2_x12 hc2_em
  have hag01 : imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 2) := by
    rw [him1]
    have h0 : ((c0.regs.X10 + (0 : Int64).toBitVec.setWidth 32).extractLsb' 2 10).toNat =
      c0.regs.X10.toNat / 4 := by
      simpa [show (0 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 0) by decide] using
        bv32_idx_ofs_fs c0.regs.X10 0 (by omega) hdAl
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have he2 := c3RedLimbB_exec 0x082e 36 4 c2 im1 c3Red_dec_head.2.2.1 hld1 hnt2 hnp2 hc2_pc hc2_x8
    (by rw [hc2_x2]; exact hL 9 (by decide)) (by rw [hc2_x2]; exact hL 1 (by decide))
    (by rw [hc2_x10]; exact hD 1 (by decide))
  rcases he2 with ⟨c2', im2, hex2, him2, hld2, hnt2', hnp2', hc2'_pc, hc2'_x1, hc2'_x2, hc2'_x3,
    hc2'_x5, hc2'_x6, hc2'_x8, hc2'_x10, hc2'_x11, hc2'_x12, hc2'_em⟩
  simp only [hc2_x1, hc2_x2, hc2_x3, hc2_x5, hc2_x6, hc2_x10, hc2_x11, hc2_x12,
    hc2_em] at him2 hc2'_x1 hc2'_x2 hc2'_x3 hc2'_x5 hc2'_x6 hc2'_x10 hc2'_x11 hc2'_x12 hc2'_em
  have hag12 : imemAgreeOutside im1 im2 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 2) := by
    rw [him2]
    have h1 : ((c0.regs.X10 + (4 : Int64).toBitVec.setWidth 32).extractLsb' 2 10).toNat =
      c0.regs.X10.toNat / 4 + 1 := by
      simpa [show (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 1) by decide] using
        bv32_idx_ofs_fs c0.regs.X10 1 (by omega) hdAl
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hex3 := coreIoExec_branch4_tgt 3 0x084c 1 .x11 .x0 160 4 0x08ec#32 0x0850#32 c2' im2
    c3Red_dec_head.2.2.2 (by decide) (by decide) hld2 hnt2' hnp2' hc2'_pc
  have hrSp1 : im1.readWord ((c0.regs.X2 + 4#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 4#32).extractLsb' 2 10) := by
    have h1 : ((c0.regs.X2 + 4#32).extractLsb' 2 10).toNat = c0.regs.X2.toNat / 4 + 1 := by
      simpa using bv32_idx_ofs_fs c0.regs.X2 1 (by omega) hspAl
    exact hag01 _ (by rcases hdisj with h | h <;> omega)
  have hrSp9 : im1.readWord ((c0.regs.X2 + 36#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 36#32).extractLsb' 2 10) := by
    have h9 : ((c0.regs.X2 + 36#32).extractLsb' 2 10).toNat = c0.regs.X2.toNat / 4 + 9 := by
      simpa using bv32_idx_ofs_fs c0.regs.X2 9 (by omega) hspAl
    exact hag01 _ (by rcases hdisj with h | h <;> omega)
  have hne01 : ((c0.regs.X10.extractLsb' 2 10) == ((c0.regs.X10 + 4#32).extractLsb' 2 10)) =
    false := by
    have h0 : (c0.regs.X10.extractLsb' 2 10).toNat = c0.regs.X10.toNat / 4 := by
      simpa using bv32_idx_ofs_fs c0.regs.X10 0 (by omega) hdAl
    have h1 : ((c0.regs.X10 + 4#32).extractLsb' 2 10).toNat = c0.regs.X10.toNat / 4 + 1 := by
      simpa using bv32_idx_ofs_fs c0.regs.X10 1 (by omega) hdAl
    cases h : ((c0.regs.X10.extractLsb' 2 10) == ((c0.regs.X10 + 4#32).extractLsb' 2 10))
    · rfl
    · exfalso; have := congrArg BitVec.toNat (eq_of_beq h); omega
  have hcomp := ((hex0.trans hex1).trans hex2).trans hex3
  refine ⟨_, im2, hcomp, hld2, hag01.trans hag12, ?_, hnt2', hnp2',
    by simp only [getSReg, BioRegs.get, hc2'_x11],
    hc2'_x1, hc2'_x2, hc2'_x3,
    by rw [hc2'_x5]; simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 by decide,
      show (32 : Int64).toBitVec.setWidth 32 = 32#32 by decide,
      show (36 : Int64).toBitVec.setWidth 32 = 36#32 by decide, BitVec.add_zero, hrSp1, hrSp9],
    hc2'_x6, hc2'_x8, hc2'_x10, hc2'_x11, hc2'_x12, hc2'_em⟩
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 by decide,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 by decide,
    show (36 : Int64).toBitVec.setWidth 32 = 36#32 by decide,
    BitVec.add_zero, hrSp1, hrSp9] at him2 hc2'_x5
  simp only [readWords, him2, him1, readWord_writeWord_ite,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 by decide,
    BitVec.add_zero, hne01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

private theorem purePcs_append_fs (a b : List (BitVec 32)) :
    purePcs a ++ purePcs b = purePcs (a ++ b) := by
  simp [purePcs, List.map_append]

private theorem map_add_ofNat32 (b : Nat) (ds : List Nat) :
    ds.map (fun d => BitVec.ofNat 32 (b + d)) = (ds.map (b + ·)).map (BitVec.ofNat 32) := by
  simp only [List.map_map]; rfl

private theorem c3Reduce512Tr_split :
    (((((purePcs ([0x07e4, 0x07e8, 0x07ec, 0x07f0, 0x07f2, 0x07f4, 0x07f8, 0x07fa,
      0x07fc, 0x0800, 0x0804, 0x0806, 0x0808, 0x080c, 0x0810, 0x0812, 0x0814, 0x0818, 0x081c,
      0x081e, 0x0820, 0x0824, 0x0828, 0x082a, 0x082c, 0x082e, 0x0830, 0x0834, 0x0838, 0x083a,
      0x083c, 0x0840, 0x0842, 0x0844, 0x0848, 0x084a, 0x084c].map (BitVec.ofNat 32)) ++
      purePcs ([0, 2, 4, 8, 12, 14, 16, 20, 24, 26, 28].map (fun d =>
        BitVec.ofNat 32 (0x0850 + d)))) ++
      purePcs ([0, 2, 6, 10, 12, 14, 18, 20, 22, 26, 28].map (fun d =>
        BitVec.ofNat 32 (0x086e + d)))) ++
      purePcs ([0, 4, 8, 10, 12, 16, 18, 20, 24, 26].map (fun d =>
        BitVec.ofNat 32 (0x088c + d)))) ++
      purePcs ([0, 4, 8, 10, 12, 16, 18, 20, 24, 26].map (fun d =>
        BitVec.ofNat 32 (0x08a8 + d)))) ++
      purePcs ([0, 4, 8, 10, 12, 16, 18, 20, 24, 26].map (fun d =>
        BitVec.ofNat 32 (0x08c4 + d)))) ++
      purePcs [0x08e0#32, 0x08e2#32, 0x08e4#32, 0x08e8#32] = c3Reduce512Tr := by
  have hTail : [0x08e0#32, 0x08e2#32, 0x08e4#32, 0x08e8#32] =
      [0x08e0, 0x08e2, 0x08e4, 0x08e8].map (BitVec.ofNat 32) := rfl
  simp only [map_add_ofNat32, hTail, purePcs_append_fs, ← List.map_append, c3Reduce512Tr]
  apply congrArg (fun l : List Nat => purePcs (l.map (BitVec.ofNat 32)))
  decide

private theorem list_app_eq_left {α : Type} {a b c : List α} (h : a ++ b = c) (d : List α) :
    a ++ (b ++ d) = c ++ d := by rw [← List.append_assoc, h]

private theorem c3FeSqrStreamTTr_split (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32) :
    purePcs [0x0984#32, 0x0988#32] ++
      (feSqrBodyTr (feSqrBodyBase 3) ++
      (purePcs [0x0e7c#32, 0x0e7e#32] ++
      ([(0x0e80#32, .pure)] ++
      (purePcs ([0x07e4, 0x07e8, 0x07ec, 0x07f0, 0x07f2, 0x07f4, 0x07f8, 0x07fa, 0x07fc, 0x0800,
        0x0804, 0x0806, 0x0808, 0x080c, 0x0810, 0x0812, 0x0814, 0x0818, 0x081c, 0x081e, 0x0820,
        0x0824, 0x0828, 0x082a, 0x082c, 0x082e, 0x0830, 0x0834, 0x0838, 0x083a, 0x083c, 0x0840,
        0x0842, 0x0844, 0x0848, 0x084a, 0x084c].map (BitVec.ofNat 32)) ++
      ((purePcs ([0x08ec, 0x08ee, 0x08f0, 0x08f4, 0x08f8, 0x08fa, 0x08fc, 0x0900, 0x0904,
        0x0906].map (BitVec.ofNat 32)) ++
        [(0x0908#32, .fifoPush 2 v2)]) ++
      ((purePcs ([0x090a, 0x090c, 0x0910, 0x0914, 0x0916, 0x0918, 0x091c].map (BitVec.ofNat 32)) ++
        [(0x091e#32, .fifoPush 2 v3)] ++
        purePcs ([0x0920, 0x0924, 0x0926].map (BitVec.ofNat 32))) ++
      ((purePcs ([0, 4, 8, 10, 12, 16].map (fun d => BitVec.ofNat 32 (0x0928 + d))) ++
        [(BitVec.ofNat 32 (0x0928 + 18), .fifoPush 2 v4)] ++
        purePcs ([20, 24, 26].map (fun d => BitVec.ofNat 32 (0x0928 + d)))) ++
      ((purePcs ([0, 4, 8, 10, 12, 16].map (fun d => BitVec.ofNat 32 (0x0944 + d))) ++
        [(BitVec.ofNat 32 (0x0944 + 18), .fifoPush 0 v5)] ++
        purePcs ([20, 24, 26].map (fun d => BitVec.ofNat 32 (0x0944 + d)))) ++
      ((purePcs ([0, 4, 8, 10, 12, 16].map (fun d => BitVec.ofNat 32 (0x0960 + d))) ++
        [(BitVec.ofNat 32 (0x0960 + 18), .fifoPush 0 v6)] ++
        purePcs ([20, 24, 26].map (fun d => BitVec.ofNat 32 (0x0960 + d)))) ++
      ([(0x097c#32, .pure), (0x097e#32, .fifoPush 0 v7)] ++
      [(0x0980#32, .pure)])))))))))) =
      c3FeSqrStreamTTr [v0, v1, v2, v3, v4, v5, v6, v7] := by
  have h1 : purePcs [0x0e7c#32, 0x0e7e#32] ++ [(0x0e80#32, .pure)] =
      purePcs [0x0e7c#32, 0x0e7e#32, 0x0e80#32] := rfl
  have h2 : purePcs ([0x0920, 0x0924, 0x0926].map (BitVec.ofNat 32)) ++
      purePcs ([0, 4, 8, 10, 12, 16].map (fun d => BitVec.ofNat 32 (0x0928 + d))) =
      purePcs ([0x0920, 0x0924, 0x0926, 0x0928, 0x092c, 0x0930, 0x0932, 0x0934, 0x0938].map
        (BitVec.ofNat 32)) := by
    rw [map_add_ofNat32, purePcs_append_fs, ← List.map_append]
    apply congrArg (fun l : List Nat => purePcs (l.map (BitVec.ofNat 32))); decide
  have h3 : purePcs ([20, 24, 26].map (fun d => BitVec.ofNat 32 (0x0928 + d))) ++
      purePcs ([0, 4, 8, 10, 12, 16].map (fun d => BitVec.ofNat 32 (0x0944 + d))) =
      purePcs ([0x093c, 0x0940, 0x0942, 0x0944, 0x0948, 0x094c, 0x094e, 0x0950, 0x0954].map
        (BitVec.ofNat 32)) := by
    rw [map_add_ofNat32, map_add_ofNat32, purePcs_append_fs, ← List.map_append]
    apply congrArg (fun l : List Nat => purePcs (l.map (BitVec.ofNat 32))); decide
  have h4 : purePcs ([20, 24, 26].map (fun d => BitVec.ofNat 32 (0x0944 + d))) ++
      purePcs ([0, 4, 8, 10, 12, 16].map (fun d => BitVec.ofNat 32 (0x0960 + d))) =
      purePcs ([0x0958, 0x095c, 0x095e, 0x0960, 0x0964, 0x0968, 0x096a, 0x096c, 0x0970].map
        (BitVec.ofNat 32)) := by
    rw [map_add_ofNat32, map_add_ofNat32, purePcs_append_fs, ← List.map_append]
    apply congrArg (fun l : List Nat => purePcs (l.map (BitVec.ofNat 32))); decide
  have h5 : purePcs ([20, 24, 26].map (fun d => BitVec.ofNat 32 (0x0960 + d))) ++
      ([(0x097c#32, .pure), (0x097e#32, .fifoPush 0 v7)] ++ [(0x0980#32, .pure)]) =
      purePcs ([0x0974, 0x0978, 0x097a, 0x097c].map (BitVec.ofNat 32)) ++
        [(0x097e#32, .fifoPush 0 v7), (0x0980#32, .pure)] := by
    have ha : purePcs ([20, 24, 26].map (fun d => BitVec.ofNat 32 (0x0960 + d))) ++
        [(0x097c#32, .pure)] = purePcs ([0x0974, 0x0978, 0x097a,
          0x097c].map (BitVec.ofNat 32)) := by
      have hc : [(0x097c#32, BioIoOp.pure)] = purePcs ([0x097c].map (BitVec.ofNat 32)) := rfl
      rw [map_add_ofNat32, hc, purePcs_append_fs, ← List.map_append]
      apply congrArg (fun l : List Nat => purePcs (l.map (BitVec.ofNat 32))); decide
    rw [show [(0x097c#32, BioIoOp.pure), (0x097e#32, .fifoPush 0 v7)] ++ [(0x0980#32, .pure)] =
        [(0x097c#32, .pure)] ++ [(0x097e#32, .fifoPush 0 v7), (0x0980#32, .pure)] from rfl,
      ← List.append_assoc, ha]
  have h93a : BitVec.ofNat 32 (0x0928 + 18) = 0x093a#32 := rfl
  have h956 : BitVec.ofNat 32 (0x0944 + 18) = 0x0956#32 := rfl
  have h972 : BitVec.ofNat 32 (0x0960 + 18) = 0x0972#32 := rfl
  rw [h93a, h956, h972, c3FeSqrStreamTTr, c3RedStreamTTr]
  simp only [List.append_assoc]
  apply congrArg (purePcs [0x0984#32, 0x0988#32] ++ ·)
  apply congrArg (feSqrBodyTr (feSqrBodyBase 3) ++ ·)
  rw [list_app_eq_left h1, list_app_eq_left h2, list_app_eq_left h3, list_app_eq_left h4, h5]

private theorem readWords_12_fs (im : Imem) (b : BitVec 32) :
    readWords im b 12 =
      [im.readWord (b.extractLsb' 2 10),
       im.readWord ((b + 4#32).extractLsb' 2 10),
       im.readWord ((b + 8#32).extractLsb' 2 10),
       im.readWord ((b + 12#32).extractLsb' 2 10),
       im.readWord ((b + 16#32).extractLsb' 2 10),
       im.readWord ((b + 20#32).extractLsb' 2 10),
       im.readWord ((b + 24#32).extractLsb' 2 10),
       im.readWord ((b + 28#32).extractLsb' 2 10),
       im.readWord ((b + 32#32).extractLsb' 2 10),
       im.readWord ((b + 36#32).extractLsb' 2 10),
       im.readWord ((b + 40#32).extractLsb' 2 10),
       im.readWord ((b + 44#32).extractLsb' 2 10)] := by
  simp only [readWords, BitVec.add_assoc]; rfl

private theorem readWords_8_fs (im : Imem) (b : BitVec 32) :
    readWords im b 8 =
      [im.readWord (b.extractLsb' 2 10),
       im.readWord ((b + 4#32).extractLsb' 2 10),
       im.readWord ((b + 8#32).extractLsb' 2 10),
       im.readWord ((b + 12#32).extractLsb' 2 10),
       im.readWord ((b + 16#32).extractLsb' 2 10),
       im.readWord ((b + 20#32).extractLsb' 2 10),
       im.readWord ((b + 24#32).extractLsb' 2 10),
       im.readWord ((b + 28#32).extractLsb' 2 10)] := by
  simp only [readWords, BitVec.add_assoc]; rfl

public section

/-- **Core 3 `.Lreduce512` (`x11 = 0`, `0x07e4..0x08e8`) Specification (Zero-Kraken-TCB).** -/
theorem c3_reduce512_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x07e4#32) (hx11 : c0.regs.X11 = 0#32)
    (hspLo : coreStackBase 3 ≤ c0.regs.X2.toNat) (hspHi : c0.regs.X2.toNat + 48 ≤ 0x1000)
    (hspAl : c0.regs.X2.toNat % 4 = 0)
    (hdLo : coreStackBase 3 ≤ c0.regs.X10.toNat) (hdHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hdAl : c0.regs.X10.toNat % 4 = 0)
    (hdisj : c0.regs.X10.toNat / 4 + 8 ≤ c0.regs.X2.toNat / 4 ∨
      c0.regs.X2.toNat / 4 + 12 ≤ c0.regs.X10.toNat / 4) :
    let t := readWords im0 c0.regs.X2 12 ++ [c0.regs.X3, c0.eventMask, c0.regs.X6, c0.regs.X13]
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 c3Reduce512Tr (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 3 im1 ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      readWords im1 c0.regs.X10 8 = reduce512_8 t ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 + 56#32 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X12 = im1.readWord ((c0.regs.X10 + 28#32).extractLsb' 2 10) := by
  have hL : ∀ k : Nat, k < 12 → isLocalWordAddr (c0.regs.X2 + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isLocalWordAddr_ofs_fs c0.regs.X2 (4 * k) (by omega) hspAl (by omega)
  have hD : ∀ k : Nat, k < 8 → isCoreStackAddr 3 (c0.regs.X10 + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isCoreStackAddr_ofs_fs 3 c0.regs.X10 (4 * k) hdLo (by omega) hdAl (by omega)
  have hspRd : ∀ (imA : Imem),
    imemAgreeOutside im0 imA (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) →
      ∀ k : Nat, k < 12 →
        imA.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
        im0.readWord ((c0.regs.X2 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) :=
          fun imA hag k hk =>
    hag _ (by have :=
      bv32_idx_ofs_fs c0.regs.X2 k (by omega) hspAl; rcases hdisj with h | h <;> omega)
  have hdNe : ∀ (j k : Nat), j < 8 → k < 8 → j ≠ k →
      (((c0.regs.X10 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) ==
       ((c0.regs.X10 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10)) = false := by
    intro j k hj hk hne
    have h1 := bv32_idx_ofs_fs c0.regs.X10 j (by omega) hdAl
    have h2 := bv32_idx_ofs_fs c0.regs.X10 k (by omega) hdAl
    cases h : (((c0.regs.X10 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) ==
        ((c0.regs.X10 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10))
    · rfl
    · exfalso; have := congrArg BitVec.toNat (eq_of_beq h); omega
  have hh := c3RedHead01_exec c0 im0 hload hnt hnp hpc hspLo hspHi hspAl hdLo (by omega) hdAl
    (by rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr h)
  rcases hh with ⟨c1, im1, hex1, hld1, hag01, hw01, hnt1, hnp1, hc1_pc, hc1_x1, hc1_x2, hc1_x3,
    hc1_x5, hc1_x6, hc1_x8, hc1_x10, _, hc1_x12, hc1_em⟩
  rw [hx11] at hc1_pc; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hc1_pc
  have hag01_8 : imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) :=
    imemAgreeOutside_mono_fs hag01 (Nat.le_refl _) (by omega)
  have he2 := c3RedLimbA_exec 0x0850 40 8 c1 im1 c3Red_dec_store.1 hld1 hnt1 hnp1 hc1_pc hc1_x8
    (by rw [hc1_x2]; exact hL 10 (by decide)) (by rw [hc1_x2]; exact hL 2 (by decide))
    (by rw [hc1_x10]; exact hD 2 (by decide))
  rcases he2 with ⟨c2, im2, hex2, him2, hld2, hnt2, hnp2, hc2_pc, hc2_x1, hc2_x2, hc2_x3, hc2_x5,
    hc2_x6, hc2_x8, hc2_x10, _, hc2_x12, hc2_em⟩
  simp only [hc1_x1, hc1_x2, hc1_x3, hc1_x6, hc1_x10, hc1_x12,
    hc1_em] at him2 hc2_x1 hc2_x2 hc2_x3 hc2_x5 hc2_x6 hc2_x10 hc2_x12 hc2_em
  have hag12 : imemAgreeOutside im1 im2 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) := by
    rw [him2]
    have h2 : ((c0.regs.X10 + (8 : Int64).toBitVec.setWidth 32).extractLsb' 2 10).toNat =
      c0.regs.X10.toNat / 4 + 2 := by
      simpa [show (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 *
        2) by decide] using bv32_idx_ofs_fs c0.regs.X10 2 (by omega) hdAl
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag02 := hag01_8.trans hag12
  have he3 := c3RedLimbB_exec 0x086e 44 12 c2 im2 c3Red_dec_store.2.1 hld2 hnt2 hnp2 hc2_pc hc2_x8
    (by rw [hc2_x2]; exact hL 11 (by decide)) (by rw [hc2_x2]; exact hL 3 (by decide))
    (by rw [hc2_x10]; exact hD 3 (by decide))
  rcases he3 with ⟨c3, im3, hex3, him3, hld3, hnt3, hnp3, hc3_pc, hc3_x1, hc3_x2, hc3_x3, hc3_x5,
    hc3_x6, hc3_x8, hc3_x10, _, hc3_x12, hc3_em⟩
  simp only [hc2_x1, hc2_x2, hc2_x3, hc2_x6, hc2_x10, hc2_x12,
    hc2_em] at him3 hc3_x1 hc3_x2 hc3_x3 hc3_x5 hc3_x6 hc3_x10 hc3_x12 hc3_em
  have hag23 : imemAgreeOutside im2 im3 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) := by
    rw [him3]
    have h3 : ((c0.regs.X10 + (12 : Int64).toBitVec.setWidth 32).extractLsb' 2 10).toNat =
      c0.regs.X10.toNat / 4 + 3 := by
      simpa [show (12 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 *
        3) by decide] using bv32_idx_ofs_fs c0.regs.X10 3 (by omega) hdAl
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag03 := hag02.trans hag23
  have he4 := c3RedLimbReg_exec 0x088c .x3 16 (Or.inl rfl) c3 im3 c3Red_dec_store.2.2.1 hld3 hnt3
    hnp3 hc3_pc hc3_x8
    (by rw [hc3_x2]; exact hL 4 (by decide)) (by rw [hc3_x10]; exact hD 4 (by decide))
  rcases he4 with ⟨c4, im4, hex4, him4, hld4, hnt4, hnp4, hc4_pc, hc4_x1, hc4_x2, hc4_x3, hc4_x5,
    hc4_x6, hc4_x8, hc4_x10, hc4_x12, hc4_em⟩
  simp only [hc3_x1, hc3_x2, hc3_x6, hc3_x10, hc3_x12,
    hc3_em] at him4 hc4_x1 hc4_x2 hc4_x5 hc4_x6 hc4_x10 hc4_x12 hc4_em
  have hag34 : imemAgreeOutside im3 im4 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) := by
    rw [him4]
    have h4 : ((c0.regs.X10 + (16 : Int64).toBitVec.setWidth 32).extractLsb' 2 10).toNat =
      c0.regs.X10.toNat / 4 + 4 := by
      simpa [show (16 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 *
        4) by decide] using bv32_idx_ofs_fs c0.regs.X10 4 (by omega) hdAl
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag04 := hag03.trans hag34
  have he5 := c3RedLimbReg_exec 0x08a8 .x27 20 (Or.inr (Or.inl rfl)) c4 im4 c3Red_dec_store.2.2.2.1
    hld4 hnt4 hnp4 hc4_pc hc4_x8
    (by rw [hc4_x2]; exact hL 5 (by decide)) (by rw [hc4_x10]; exact hD 5 (by decide))
  rcases he5 with ⟨c5, im5, hex5, him5, hld5, hnt5, hnp5, hc5_pc, hc5_x1, hc5_x2, _, hc5_x5,
    hc5_x6, hc5_x8, hc5_x10, hc5_x12, _⟩
  simp only [hc4_x1, hc4_x2, hc4_x6, hc4_x10,
    hc4_x12] at him5 hc5_x1 hc5_x2 hc5_x5 hc5_x6 hc5_x10 hc5_x12
  have hag45 : imemAgreeOutside im4 im5 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) := by
    rw [him5]
    have h5 : ((c0.regs.X10 + (20 : Int64).toBitVec.setWidth 32).extractLsb' 2 10).toNat =
      c0.regs.X10.toNat / 4 + 5 := by
      simpa [show (20 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 *
        5) by decide] using bv32_idx_ofs_fs c0.regs.X10 5 (by omega) hdAl
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag05 := hag04.trans hag45
  have he6 := c3RedLimbReg_exec 0x08c4 .x6 24 (Or.inr (Or.inr rfl)) c5 im5 c3Red_dec_store.2.2.2.2.1
    hld5 hnt5 hnp5 hc5_pc hc5_x8
    (by rw [hc5_x2]; exact hL 6 (by decide)) (by rw [hc5_x10]; exact hD 6 (by decide))
  rcases he6 with ⟨c6, im6, hex6, him6, hld6, hnt6, hnp6, hc6_pc, hc6_x1, hc6_x2, _, hc6_x5,
    _, _, hc6_x10, hc6_x12, _⟩
  simp only [hc5_x1, hc5_x2, hc5_x10, hc5_x12] at him6 hc6_x1 hc6_x2 hc6_x5 hc6_x10 hc6_x12
  have hag56 : imemAgreeOutside im5 im6 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) := by
    rw [him6]
    have h6 : ((c0.regs.X10 + (24 : Int64).toBitVec.setWidth 32).extractLsb' 2 10).toNat =
      c0.regs.X10.toNat / 4 + 6 := by
      simpa [show (24 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 *
        6) by decide] using bv32_idx_ofs_fs c0.regs.X10 6 (by omega) hdAl
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have he7 := c3RedTailRet_exec c6 im6 hld6 hnt6 hnp6 hc6_pc (by rw [hc6_x10]; exact hD 7 (by
    decide))
  rcases he7 with ⟨c7, im7, hex7, him7, hld7, hnt7, hnp7, hc7_pc, hc7_x1, hc7_x2, hc7_x10, hc7_x12⟩
  simp only [hc6_x1, hc6_x2, hc6_x10, hc6_x12] at him7 hc7_pc hc7_x1 hc7_x2 hc7_x10 hc7_x12
  have hag67 : imemAgreeOutside im6 im7 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) := by
    rw [him7]
    have h7 : ((c0.regs.X10 + 28#32).extractLsb' 2 10).toNat = c0.regs.X10.toNat / 4 + 7 := by
      simpa using bv32_idx_ofs_fs c0.regs.X10 7 (by omega) hdAl
    exact imemAgreeOutside_writeWord (by omega) (by omega) _
  have hcomp := (((((hex1.trans hex2).trans hex3).trans hex4).trans hex5).trans hex6).trans hex7
  have h8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have h12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
  have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have h20 : (20 : Int64).toBitVec.setWidth 32 = 20#32 := by decide
  have h24 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
  have h40 : (40 : Int64).toBitVec.setWidth 32 = 40#32 := by decide
  have h44 : (44 : Int64).toBitVec.setWidth 32 = 44#32 := by decide
  have hsp2 : im1.readWord ((c0.regs.X2 + 8#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 8#32).extractLsb' 2 10) := hspRd im1 hag01_8 2 (by decide)
  have hsp10 : im1.readWord ((c0.regs.X2 + 40#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 40#32).extractLsb' 2 10) := hspRd im1 hag01_8 10 (by decide)
  have hsp3 : im2.readWord ((c0.regs.X2 + 12#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 12#32).extractLsb' 2 10) := hspRd im2 hag02 3 (by decide)
  have hsp11 : im2.readWord ((c0.regs.X2 + 44#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 44#32).extractLsb' 2 10) := hspRd im2 hag02 11 (by decide)
  have hsp4 : im3.readWord ((c0.regs.X2 + 16#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 16#32).extractLsb' 2 10) := hspRd im3 hag03 4 (by decide)
  have hsp5 : im4.readWord ((c0.regs.X2 + 20#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 20#32).extractLsb' 2 10) := hspRd im4 hag04 5 (by decide)
  have hsp6 : im5.readWord ((c0.regs.X2 + 24#32).extractLsb' 2 10) =
      im0.readWord ((c0.regs.X2 + 24#32).extractLsb' 2 10) := hspRd im5 hag05 6 (by decide)
  rw [h8, h40, hsp2, hsp10] at him2 hc2_x5
  rw [h12, h44, hsp3, hsp11] at him3 hc3_x5
  rw [h16, hsp4] at him4 hc4_x5
  rw [h20, hsp5] at him5 hc5_x5
  rw [h24, hsp6] at him6 hc6_x5
  simp only [getSReg, BioRegs.get, hc3_x3] at him4 hc4_x5
  simp only [getSReg, hc4_em] at him5 hc5_x5
  simp only [getSReg, BioRegs.get, hc5_x6] at him6 hc6_x5
  rw [c3Reduce512Tr_split] at hcomp
  refine ⟨c7, im7, hcomp, hld7, (hag05.trans hag56).trans hag67, ?_, hnt7, hnp7, hc7_pc, hc7_x1,
    hc7_x2, hc7_x10, by rw [hc7_x12, him7, readWord_writeWord_ite]; simp⟩
  have h0' := hdNe 0; have h1' := hdNe 1; have h2' := hdNe 2; have h3' := hdNe 3
  have h4' := hdNe 4; have h5' := hdNe 5; have h6' := hdNe 6
  simp only [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero] at h0'
  have h01' : im1.readWord (c0.regs.X10.extractLsb' 2 10) =
      (red512Step (im0.readWord (c0.regs.X2.extractLsb' 2 10))
        (im0.readWord ((c0.regs.X2 + 32#32).extractLsb' 2 10))
        ((((bv32Mulhu c0.regs.X13 38#32 +
          if (im0.readWord ((c0.regs.X2 + 28#32).extractLsb' 2 10) + c0.regs.X13 * 38#32).ult
              (c0.regs.X13 * 38#32) then 1#32 else 0#32) <<< 1) |||
          (im0.readWord ((c0.regs.X2 + 28#32).extractLsb' 2 10) + c0.regs.X13 *
            38#32).ushiftRight 31) *
          19#32)).1 ∧
      im1.readWord ((c0.regs.X10 + 4#32).extractLsb' 2 10) =
      (red512Step (im0.readWord ((c0.regs.X2 + 4#32).extractLsb' 2 10))
        (im0.readWord ((c0.regs.X2 + 36#32).extractLsb' 2 10))
        (red512Step (im0.readWord (c0.regs.X2.extractLsb' 2 10))
          (im0.readWord ((c0.regs.X2 + 32#32).extractLsb' 2 10))
          ((((bv32Mulhu c0.regs.X13 38#32 +
            if (im0.readWord ((c0.regs.X2 + 28#32).extractLsb' 2 10) + c0.regs.X13 * 38#32).ult
                (c0.regs.X13 * 38#32) then 1#32 else 0#32) <<< 1) |||
            (im0.readWord ((c0.regs.X2 + 28#32).extractLsb' 2 10) + c0.regs.X13 *
              38#32).ushiftRight 31) *
            19#32)).2).1 := by
    simp only [readWords, List.cons.injEq, and_true] at hw01; exact hw01
  have hRw : readWords im7 c0.regs.X10 8 =
      [im1.readWord (c0.regs.X10.extractLsb' 2 10),
       im1.readWord ((c0.regs.X10 + 4#32).extractLsb' 2 10),
       (red512Step (im0.readWord ((c0.regs.X2 + 8#32).extractLsb' 2 10))
         (im0.readWord ((c0.regs.X2 + 40#32).extractLsb' 2 10)) c1.regs.X5).1,
       (red512Step (im0.readWord ((c0.regs.X2 + 12#32).extractLsb' 2 10))
         (im0.readWord ((c0.regs.X2 + 44#32).extractLsb' 2 10)) c2.regs.X5).1,
       (red512Step (im0.readWord ((c0.regs.X2 + 16#32).extractLsb' 2 10))
         c0.regs.X3 c3.regs.X5).1,
       (red512Step (im0.readWord ((c0.regs.X2 + 20#32).extractLsb' 2 10))
         c0.eventMask c4.regs.X5).1,
       (red512Step (im0.readWord ((c0.regs.X2 + 24#32).extractLsb' 2 10))
         c0.regs.X6 c5.regs.X5).1,
       ((im0.readWord ((c0.regs.X2 + 28#32).extractLsb' 2 10) + c0.regs.X13 *
         38#32) <<< 1).ushiftRight 1 +
         c6.regs.X5] := by
    simp only [readWords_8_fs, him7, him6, him5, him4, him3, him2, readWord_writeWord_ite,
      beq_self_eq_true, ↓reduceIte,
      h0' 2 (by decide) (by decide) (by decide), h0' 3 (by decide) (by decide) (by decide),
      h0' 4 (by decide) (by decide) (by decide), h0' 5 (by decide) (by decide) (by decide),
      h0' 6 (by decide) (by decide) (by decide), h0' 7 (by decide) (by decide) (by decide),
      h1' 2 (by decide) (by decide) (by decide), h1' 3 (by decide) (by decide) (by decide),
      h1' 4 (by decide) (by decide) (by decide), h1' 5 (by decide) (by decide) (by decide),
      h1' 6 (by decide) (by decide) (by decide), h1' 7 (by decide) (by decide) (by decide),
      h2' 3 (by decide) (by decide) (by decide), h2' 4 (by decide) (by decide) (by decide),
      h2' 5 (by decide) (by decide) (by decide), h2' 6 (by decide) (by decide) (by decide),
      h2' 7 (by decide) (by decide) (by decide), h3' 4 (by decide) (by decide) (by decide),
      h3' 5 (by decide) (by decide) (by decide), h3' 6 (by decide) (by decide) (by decide),
      h3' 7 (by decide) (by decide) (by decide), h4' 5 (by decide) (by decide) (by decide),
      h4' 6 (by decide) (by decide) (by decide), h4' 7 (by decide) (by decide) (by decide),
      h5' 6 (by decide) (by decide) (by decide), h5' 7 (by decide) (by decide) (by decide),
      h6' 7 (by decide) (by decide) (by decide), Bool.false_eq_true]
  rw [hRw, readWords_12_fs]
  simp only [List.cons_append, List.nil_append, reduce512_8]
  rw [h01'.1, h01'.2, ← hc1_x5, ← hc2_x5, ← hc3_x5, ← hc4_x5, ← hc5_x5, ← hc6_x5]

/-- **Core 3 `fe_sqr` + `.Lred_stream_t` (`0x0984 -> 0x0578`) Specification (Zero-Kraken-TCB).** -/
private theorem c3SqrProl_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0984#32)
    (h48 : isCoreStackAddr 3 (c0.regs.X2 + (-56 : Int64).toBitVec.setWidth 32 + 48#32)) :
    let sp' := c0.regs.X2 + (-56 : Int64).toBitVec.setWidth 32
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 (purePcs [0x0984#32, 0x0988#32])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((sp' + 48#32).extractLsb' 2 10) c0.regs.X1 ∧
      coreImemLoaded 3 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (feSqrBodyBase 3) ∧ c1.regs.X2 = sp' ∧
      [c1.regs.X11, c1.regs.X12, c1.regs.X8, c1.regs.X9,
       c1.regs.X3, c1.regs.X4, c1.gpioMask, c1.eventMask] =
      [c0.regs.X11, c0.regs.X12, c0.regs.X8, c0.regs.X9,
       c0.regs.X3, c0.regs.X4, c0.gpioMask, c0.eventMask] := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h48 ⊢; subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨0x0984#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em, false,
      none⟩
  have hpre : SLBlock4Pre 3 c3SqrProlOps c0' im0 [] := by
    dsimp only [SLBlock4Pre, c3SqrProlOps, Mini4Pre, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0']
    exact ⟨trivial, h48, trivial⟩
  have h := coreIoExec_of_slBlock4 3 2 0x0984 c3SqrProlOps c0' im0 []
    c3Red_dec_stream.2.2.2.2.2.2.2.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c3SqrProlOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex, hld, _, hnt1, hnp1⟩
  exact ⟨_, _, hex, rfl, hld, hnt1, hnp1, rfl, rfl, rfl⟩

private theorem c3SqrAfterBody_exec (c2 : BioCoreState) (im2 : Imem)
    (hload : coreImemLoaded 3 im2) (hnt : c2.trapped = false) (hnp : c2.pendingWb = none)
    (hpc : c2.pc = 0x0e7c#32) :
    ∃ c3 : BioCoreState,
      CoreIoExec 3 (purePcs [0x0e7c#32, 0x0e7e#32])
        (fun c im => c = c2 ∧ im = im2) (fun c im => c = c3 ∧ im = im2) ∧
      c3.trapped = false ∧ c3.pendingWb = none ∧ c3.pc = 0x0e80#32 ∧
      c3.regs.X2 = c2.regs.X2 ∧ c3.regs.X10 = c2.regs.X2 + 88#32 ∧ c3.regs.X11 = 1#32 ∧
      [c3.regs.X3, c3.eventMask, c3.regs.X6, c3.regs.X13] =
        [c2.regs.X3, c2.eventMask, c2.regs.X6, c2.regs.X13] := by
  rcases c2 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢; subst tr; subst pw; subst pc'
  let c2' : BioCoreState :=
    ⟨0x0e7c#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em, false,
      none⟩
  have hpre : SLBlock4Pre 3 c3SqrAfterBodyOps c2' im2 [] := by
    dsimp only [SLBlock4Pre, c3SqrAfterBodyOps, Mini4Pre, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c2']
    exact ⟨trivial, trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 3 2 0x0e7c c3SqrAfterBodyOps c2' im2 []
    c3Red_dec_stream.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c3SqrAfterBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c2'] at h
  rcases h with ⟨hex, _, _, hnt3, hnp3⟩
  exact ⟨_, hex, hnt3, hnp3, rfl, rfl, rfl, rfl, rfl⟩

private theorem c3StreamTail_exec (c6 : BioCoreState) (im5 : Imem)
    (hload : coreImemLoaded 3 im5) (hnt : c6.trapped = false) (hnp : c6.pendingWb = none)
    (hpc : c6.pc = 0x097c#32) :
    ∃ c7 : BioCoreState,
      CoreIoExec 3 [(0x097c#32, .pure), (0x097e#32, .fifoPush 0 (c6.regs.X12 + c6.regs.X5))]
        (fun c im => c = c6 ∧ im = im5) (fun c im => c = c7 ∧ im = im5) ∧
      c7.trapped = false ∧ c7.pendingWb = none ∧ c7.pc = 0x0980#32 ∧ c7.regs.X2 = c6.regs.X2 ∧
      c7.regs.X10 = c6.regs.X10 := by
  rcases c6 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ⊢; subst tr; subst pw; subst pc'
  let c6' : BioCoreState :=
    ⟨0x097c#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em, false,
      none⟩
  have hpre : SLBlock4Pre 3 c3StreamTailOps c6' im5 [] := by
    dsimp only [SLBlock4Pre, c3StreamTailOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c6']; exact ⟨trivial, trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 3 2 0x097c c3StreamTailOps c6' im5 []
    c3Red_dec_stream.2.2.2.2.2.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, c3StreamTailOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c6'] at h
  rcases h with ⟨hex, _, _, hnt7, hnp7⟩
  exact ⟨_, hex, hnt7, hnp7, rfl, rfl, rfl⟩

/-- **Core 3 `fe_sqr` + `.Lred_stream_t` (`0x0984 -> 0x0578`) Specification (Zero-Kraken-TCB).** -/
theorem c3_fe_sqr_stream_t_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0984#32)
    (hspLo : coreStackBase 3 + 56 ≤ c0.regs.X2.toNat)
    (hspHi : c0.regs.X2.toNat + 40 ≤ 0x1000) (hspAl : c0.regs.X2.toNat % 4 = 0) :
    let a := [c0.regs.X11, c0.regs.X12, c0.regs.X8, c0.regs.X9,
              c0.regs.X3, c0.regs.X4, c0.gpioMask, c0.eventMask]
    let t := reduce512_8 (combaSqr16 a)
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 (c3FeSqrStreamTTr t)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 3 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (c0.regs.X2.toNat - 56) / 4 ∨ c0.regs.X2.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < c0.regs.X2.toNat / 4 + 8 ∨ c0.regs.X2.toNat / 4 + 10 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      im1.readWord ((c0.regs.X2 + (-56 : Int64).toBitVec.setWidth 32 + 48#32).extractLsb' 2 10) =
        c0.regs.X1 ∧
      readWords im1 (c0.regs.X2 + 32#32) 2 = t.take 2 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0578#32 ∧
      c1.regs.X2 = c0.regs.X2 + (-56 : Int64).toBitVec.setWidth 32 ∧
      c1.regs.X10 = c0.regs.X2 + 32#32 := by
  have hspF := bv32_sub_frame_fs c0.regs.X2 56 (-56) (by omega) (by omega) (by decide)
  let sp' := c0.regs.X2 + (-56 : Int64).toBitVec.setWidth 32
  have hsp'Nat : sp'.toNat = c0.regs.X2.toNat - 56 := hspF.1
  have hsp'Lo : coreStackBase 3 ≤ sp'.toNat := by omega
  have hsp'Al : sp'.toNat % 4 = 0 := by omega
  have hsp'88 : sp' + 88#32 = c0.regs.X2 + 32#32 := by
    rw [show (88#32 : BitVec 32) = 56#32 + 32#32 from rfl, ← BitVec.add_assoc, hspF.2]
  have h48 := isCoreStackAddr_ofs_fs 3 sp' 48 hsp'Lo (by omega) hsp'Al (by decide)
  have hL : ∀ k : Nat, k < 12 → isLocalWordAddr (sp' + BitVec.ofNat 32 (4 * k)) :=
    fun k hk => isLocalWordAddr_ofs_fs sp' (4 * k) (by omega) hsp'Al (by omega)
  have he1 := c3SqrProl_exec c0 im0 hload hnt hnp hpc h48
  rcases he1 with ⟨c1, im1, hex1, him1, hld1, hnt1, hnp1, hc1_pc, hc1_x2, hc1_regs⟩
  change im1 = im0.writeWord ((sp' + 48#32).extractLsb' 2 10) c0.regs.X1 at him1
  change c1.regs.X2 = sp' at hc1_x2
  have hag01 : imemAgreeOutside im0 im1 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) := by
    rw [him1]
    have hi48 : ((sp' + 48#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 12 :=
      bv32_idx_ofs_fs sp' 12 (by omega) hsp'Al
    exact imemAgreeOutside_writeWord (by omega) (by omega) c0.regs.X1
  have he2 := fe_sqr_body_exec 3 c1 im1 hld1 hnt1 hnp1 hc1_pc
    (by rw [hc1_x2]; exact hsp'Lo) (by rw [hc1_x2]; omega) (by rw [hc1_x2]; exact hsp'Al)
  rcases he2 with ⟨c2, im2, hex2, hld2, hag12, hsqr2, hnt2, hnp2, hc2_pc, hc2_x2⟩
  rw [hc1_x2] at hag12 hsqr2 hc2_x2; rw [hc1_regs] at hsqr2
  have he3 := c3SqrAfterBody_exec c2 im2 hld2 hnt2 hnp2 hc2_pc
  rcases he3 with ⟨c3, hex3, hnt3, hnp3, hc3_pc, hc3_x2, hc3_x10, hc3_x11, hc3_hi⟩
  rw [hc2_x2] at hc3_x2 hc3_x10; rw [hsp'88] at hc3_x10
  have hex4 := coreIoExec_jal4_tgt 3 0x0e80 .x0 (-1692) 2 (0x0e80#32 + 2#32) 0x07e4#32 c3 im2
    c3Red_dec_stream.2.2.2.2.2.2.2.2.2 rfl (by decide) hld2 hnt3 hnp3 hc3_pc
  let c4 : BioCoreState := { setSReg c3 .x0 (0x0e80#32 + 2#32) with pc := 0x07e4#32 }
  have hc4_regs : c4.regs = c3.regs ∧ c4.eventMask = c3.eventMask := ⟨rfl, rfl⟩
  have hdToNat : (c0.regs.X2 + 32#32).toNat = c0.regs.X2.toNat + 32 := by
    rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : c0.regs.X2.toNat + 32 < 2 ^ 32)]
  have he5 := c3RedHead01_exec c4 im2 hld2 hnt3 hnp3 rfl
    (by rw [hc4_regs.1, hc3_x2]; exact hsp'Lo) (by rw [hc4_regs.1, hc3_x2]; omega)
    (by rw [hc4_regs.1, hc3_x2]; exact hsp'Al)
    (by rw [hc4_regs.1, hc3_x10, hdToNat]; omega) (by rw [hc4_regs.1, hc3_x10, hdToNat]; omega)
    (by rw [hc4_regs.1, hc3_x10, hdToNat]; omega)
    (Or.inr (by rw [hc4_regs.1, hc3_x2, hc3_x10, hdToNat]; omega))
  rcases he5 with ⟨c5, im5, hex5, hld5, hag25, hw01, hnt5, hnp5, hc5_pc, _, hc5_x2, hc5_x3, hc5_x5,
    hc5_x6, hc5_x8, hc5_x10, _, hc5_x12, hc5_em⟩
  simp only [hc4_regs.1, hc3_x2, hc3_x10,
    hc3_x11] at hag25 hw01 hc5_pc hc5_x2 hc5_x5 hc5_x10 hc5_x12
  simp only [show (1#32 != 0#32) = true by decide, ↓reduceIte] at hc5_pc
  have hsp25 : ∀ k : Nat, k < 12 →
      im5.readWord ((sp' + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      im2.readWord ((sp' + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := fun k hk =>
    hag25 _ (Or.inl (by have := bv32_idx_ofs_fs sp' k (by omega) hsp'Al; omega))
  have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have h20 : (20 : Int64).toBitVec.setWidth 32 = 20#32 := by decide
  have h24 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
  have hsp2 : im5.readWord ((sp' + 8#32).extractLsb' 2 10) =
      im2.readWord ((sp' + 8#32).extractLsb' 2 10) := hsp25 2 (by decide)
  have hsp3 : im5.readWord ((sp' + 12#32).extractLsb' 2 10) =
      im2.readWord ((sp' + 12#32).extractLsb' 2 10) := hsp25 3 (by decide)
  have hsp4 : im5.readWord ((sp' + 16#32).extractLsb' 2 10) =
      im2.readWord ((sp' + 16#32).extractLsb' 2 10) := hsp25 4 (by decide)
  have hsp5 : im5.readWord ((sp' + 20#32).extractLsb' 2 10) =
      im2.readWord ((sp' + 20#32).extractLsb' 2 10) := hsp25 5 (by decide)
  have hsp6 : im5.readWord ((sp' + 24#32).extractLsb' 2 10) =
      im2.readWord ((sp' + 24#32).extractLsb' 2 10) := hsp25 6 (by decide)
  have hsp10 : im5.readWord ((sp' + 40#32).extractLsb' 2 10) =
      im2.readWord ((sp' + 40#32).extractLsb' 2 10) := hsp25 10 (by decide)
  have hsp11 : im5.readWord ((sp' + 44#32).extractLsb' 2 10) =
      im2.readWord ((sp' + 44#32).extractLsb' 2 10) := hsp25 11 (by decide)
  have heS2 := c3StreamLimb2_exec c5 im5 hld5 hnt5 hnp5 hc5_pc hc5_x8
    (by rw [hc5_x2]; exact hL 10 (by decide)) (by rw [hc5_x2]; exact hL 2 (by decide))
  rcases heS2 with ⟨cS2, hexS2, hntS2, hnpS2, hcS2_pc, hcS2_x2, hcS2_x3, hcS2_x5, hcS2_x6, hcS2_x8,
    hcS2_x10, hcS2_x12, hcS2_em⟩
  simp only [hc5_x2, hc5_x3, hc5_x6, hc5_x10, hc5_x12, hc5_em, hsp2,
    hsp10] at hexS2 hcS2_x2 hcS2_x3 hcS2_x5 hcS2_x6 hcS2_x10 hcS2_x12 hcS2_em
  have heS3 := c3StreamLimb3_exec cS2 im5 hld5 hntS2 hnpS2 hcS2_pc hcS2_x8
    (by rw [hcS2_x2]; exact hL 11 (by decide)) (by rw [hcS2_x2]; exact hL 3 (by decide))
  rcases heS3 with ⟨cS3, hexS3, hntS3, hnpS3, hcS3_pc, hcS3_x2, hcS3_x3, hcS3_x5, hcS3_x6, hcS3_x8,
    hcS3_x10, hcS3_x12, hcS3_em⟩
  simp only [hcS2_x2, hcS2_x3, hcS2_x6, hcS2_x10, hcS2_x12, hcS2_em, hsp3,
    hsp11] at hexS3 hcS3_x2 hcS3_x3 hcS3_x5 hcS3_x6 hcS3_x10 hcS3_x12 hcS3_em
  have heS4 := c3StreamReg_exec 0x0928 .x3 16 2 (Or.inl rfl) cS3 im5 c3Red_dec_stream.2.2.1
    hld5 hntS3 hnpS3 hcS3_pc hcS3_x8 (by rw [hcS3_x2]; exact hL 4 (by decide))
  rcases heS4 with ⟨cS4, hexS4, hntS4, hnpS4, hcS4_pc, hcS4_x2, _, hcS4_x5, hcS4_x6, hcS4_x8,
    hcS4_x10, hcS4_x12, hcS4_em⟩
  simp only [h16, getSReg, BioRegs.get, hcS3_x2, hcS3_x3, hcS3_x6, hcS3_x10, hcS3_x12, hcS3_em,
    hc4_regs.1, hsp4] at hexS4 hcS4_x2 hcS4_x5 hcS4_x6 hcS4_x10 hcS4_x12 hcS4_em
  have heS5 :=
    c3StreamReg_exec 0x0944 .x27 20 0 (Or.inr (Or.inl rfl)) cS4 im5 c3Red_dec_stream.2.2.2.1
    hld5 hntS4 hnpS4 hcS4_pc hcS4_x8 (by rw [hcS4_x2]; exact hL 5 (by decide))
  rcases heS5 with ⟨cS5, hexS5, hntS5, hnpS5, hcS5_pc, hcS5_x2, _, hcS5_x5, hcS5_x6, hcS5_x8,
    hcS5_x10, hcS5_x12, _⟩
  simp only [h20, getSReg, hcS4_x2, hcS4_x6, hcS4_x10, hcS4_x12, hcS4_em, hc4_regs.2,
    hsp5] at hexS5 hcS5_x2 hcS5_x5 hcS5_x6 hcS5_x10 hcS5_x12
  have heS6 :=
    c3StreamReg_exec 0x0960 .x6 24 0 (Or.inr (Or.inr rfl)) cS5 im5 c3Red_dec_stream.2.2.2.2.1
    hld5 hntS5 hnpS5 hcS5_pc hcS5_x8 (by rw [hcS5_x2]; exact hL 6 (by decide))
  rcases heS6 with ⟨cS6, hexS6, hntS6, hnpS6, hcS6_pc, hcS6_x2, _, hcS6_x5, _, _, hcS6_x10,
    hcS6_x12, _⟩
  simp only [h24, getSReg, BioRegs.get, hcS5_x2, hcS5_x6, hcS5_x10, hcS5_x12,
    hsp6] at hexS6 hcS6_x2 hcS6_x5 hcS6_x10 hcS6_x12
  have heS7 := c3StreamTail_exec cS6 im5 hld5 hntS6 hnpS6 hcS6_pc
  rcases heS7 with ⟨cS7, hexS7, hntS7, hnpS7, hcS7_pc, hcS7_x2, hcS7_x10⟩
  rw [hcS6_x2] at hcS7_x2
  rw [hcS6_x10] at hcS7_x10
  have hexJ := coreIoExec_jal4_tgt 3 0x0980 .x0 (-1032) 2 (0x0980#32 + 2#32) 0x0578#32 cS7 im5
    c3Red_dec_stream.2.2.2.2.2.2.1 rfl (by decide) hld5 hntS7 hnpS7 hcS7_pc
  have hcomp := hex1.trans (hex2.trans (hex3.trans (hex4.trans (hex5.trans (hexS2.trans
    (hexS3.trans (hexS4.trans (hexS5.trans (hexS6.trans (hexS7.trans hexJ))))))))))
  have h48_5 : im5.readWord ((sp' + 48#32).extractLsb' 2 10) = c0.regs.X1 := by
    have hi48 : ((sp' + 48#32).extractLsb' 2 10).toNat = sp'.toNat / 4 + 12 :=
      bv32_idx_ofs_fs sp' 12 (by omega) hsp'Al
    rw [hag25 _ (Or.inl (by omega)), hag12 _ (Or.inr (by omega)), him1, readWord_writeWord_ite]
    simp only [beq_self_eq_true, ↓reduceIte]
  have hag02 : imemAgreeOutside im0 im2 (sp'.toNat / 4) (c0.regs.X2.toNat / 4) :=
    hag01.trans (imemAgreeOutside_mono_fs hag12 (Nat.le_refl _) (by omega))
  have hredEq : reduce512_8 (combaSqr16 [c0.regs.X11, c0.regs.X12, c0.regs.X8, c0.regs.X9,
      c0.regs.X3, c0.regs.X4, c0.gpioMask, c0.eventMask]) =
      reduce512_8 (readWords im2 sp' 12 ++ [c3.regs.X3, c3.eventMask, c3.regs.X6,
        c3.regs.X13]) := by
    rw [hc3_hi, hsqr2]
  let v0 := (red512Step (im2.readWord (sp'.extractLsb' 2 10)) (im2.readWord ((sp' +
    32#32).extractLsb' 2 10))
    ((((bv32Mulhu c3.regs.X13 38#32 +
      if (im2.readWord ((sp' + 28#32).extractLsb' 2 10) + c3.regs.X13 * 38#32).ult
          (c3.regs.X13 * 38#32) then 1#32 else 0#32) <<< 1) |||
      (im2.readWord ((sp' + 28#32).extractLsb' 2 10) + c3.regs.X13 * 38#32).ushiftRight 31) *
      19#32)).1
  let v1 := (red512Step (im2.readWord ((sp' + 4#32).extractLsb' 2 10)) (im2.readWord ((sp' +
    36#32).extractLsb' 2 10))
    (red512Step (im2.readWord (sp'.extractLsb' 2 10)) (im2.readWord ((sp' +
      32#32).extractLsb' 2 10))
      ((((bv32Mulhu c3.regs.X13 38#32 +
        if (im2.readWord ((sp' + 28#32).extractLsb' 2 10) + c3.regs.X13 * 38#32).ult
            (c3.regs.X13 * 38#32) then 1#32 else 0#32) <<< 1) |||
        (im2.readWord ((sp' + 28#32).extractLsb' 2 10) + c3.regs.X13 * 38#32).ushiftRight 31) *
        19#32)).2).1
  let v2 := (red512Step (im2.readWord ((sp' + 8#32).extractLsb' 2 10)) (im2.readWord ((sp' +
    40#32).extractLsb' 2 10)) c5.regs.X5).1
  let v3 := (red512Step (im2.readWord ((sp' + 12#32).extractLsb' 2 10)) (im2.readWord ((sp' +
    44#32).extractLsb' 2 10)) cS2.regs.X5).1
  let v4 := (red512Step (im2.readWord ((sp' + 16#32).extractLsb' 2 10)) c3.regs.X3 cS3.regs.X5).1
  let v5 := (red512Step (im2.readWord ((sp' + 20#32).extractLsb' 2 10)) c3.eventMask cS4.regs.X5).1
  let v6 := (red512Step (im2.readWord ((sp' + 24#32).extractLsb' 2 10)) c3.regs.X6 cS5.regs.X5).1
  let v7 := cS6.regs.X12 + cS6.regs.X5
  have hcomp' : CoreIoExec 3 (c3FeSqrStreamTTr [v0, v1, v2, v3, v4, v5, v6, v7])
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = { setSReg cS7 .x0 (0x0980#32 + 2#32) with pc := 0x0578#32 } ∧ im = im5) :=
    (c3FeSqrStreamTTr_split v0 v1 v2 v3 v4 v5 v6 v7) ▸ hcomp
  have hRedList : [v0, v1, v2, v3, v4, v5, v6, v7] =
      reduce512_8 (readWords im2 sp' 12 ++ [c3.regs.X3, c3.eventMask, c3.regs.X6,
        c3.regs.X13]) := by
    rw [readWords_12_fs]
    simp only [List.cons_append, List.nil_append, reduce512_8, v0, v1, v2, v3, v4, v5, v6, v7]
    rw [hcS6_x12, ← hc5_x5, ← hcS2_x5, ← hcS3_x5, ← hcS4_x5, ← hcS5_x5, ← hcS6_x5]
  refine ⟨{ setSReg cS7 .x0 (0x0980#32 + 2#32) with pc := 0x0578#32 }, im5, ?_, hld5,
    fun idx hspOut hdOut => ?_, h48_5, ?_, hntS7, hnpS7, rfl, hcS7_x2, hcS7_x10⟩
  · rw [hRedList, ← hredEq] at hcomp'; exact hcomp'
  · rw [hag25 idx (by rw [hdToNat]; omega), hag02 idx (by rw [hsp'Nat]; exact hspOut)]
  · rw [hredEq, ← hRedList, hw01]; rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
