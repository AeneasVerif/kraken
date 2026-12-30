/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrUtil

/-!
# Polymorphic `BlockExecSound`-Verified Memory Helpers (`Ecdh4Bio.SubrMem`)

Zero-Kraken-signature `CoreObsIoExec` theorems for `copy_w`, `copy8`, `cmov_w`, and `cmov8`
across all 4 cores (`p256_ecdh_4core_c{0,1,2,3}`):
- Works for BOTH `.rodata` sources (`const_r_mod_p`, `const_e0_mont`, `const_e0_fin`) and stack
  sources (since `src` only needs `isLocalWordAddr`).
- Preserves ALL RV32E registers outside `[.a0, .a1, .a2, .a3, .a4]` (crucial for `.Lscan_c0_lp`
  and `.Lscan_c1_lp`, which hold loop state in `s0`, `s1`, `gp`, `t0` across `cmov8`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg bv32_even_and_not1)

@[expose] public section

/-! ## 1. BitVec & Register Helpers -/

private theorem setSReg_a0m (c : BioCoreState) (v : BitVec 32) :
    setSReg c .a0 v = { c with regs := { c.regs with X10 := v } } := rfl
private theorem setSReg_a1m (c : BioCoreState) (v : BitVec 32) :
    setSReg c .a1 v = { c with regs := { c.regs with X11 := v } } := rfl
private theorem setSReg_a2m (c : BioCoreState) (v : BitVec 32) :
    setSReg c .a2 v = { c with regs := { c.regs with X12 := v } } := rfl
private theorem setSReg_a3m (c : BioCoreState) (v : BitVec 32) :
    setSReg c .a3 v = { c with regs := { c.regs with X13 := v } } := rfl
private theorem setSReg_a4m (c : BioCoreState) (v : BitVec 32) :
    setSReg c .a4 v = { c with regs := { c.regs with X14 := v } } := rfl

private theorem regsPreserved_set_a0_a1_a2_a3 (c : BioCoreState) (pc' v10 v11 v12 v13 : BitVec 32) :
    RegsPreservedExcept c
      { c with
        pc := pc',
        regs := { c.regs with X10 := v10, X11 := v11, X12 := v12, X13 := v13 } }
      [.a0, .a1, .a2, .a3] := by
  intro r hr hni
  cases r <;> first | rfl | (simp only [Reg.toNat] at hr; omega) |
    (simp only [Reg.a0, Reg.a1, Reg.a2, Reg.a3, List.mem_cons, true_or, or_true,
      not_true_eq_false] at hni)

private theorem regsPreserved_set_a0_a1_a2_a3_a4 (c : BioCoreState)
    (pc' v10 v11 v12 v13 v14 : BitVec 32) :
    RegsPreservedExcept c
      { c with
        pc := pc',
        regs := { c.regs with X10 := v10, X11 := v11, X12 := v12, X13 := v13, X14 := v14 } }
      [.a0, .a1, .a2, .a3, .a4] := by
  intro r hr hni
  cases r <;> first | rfl | (simp only [Reg.toNat] at hr; omega) |
    (simp only [Reg.a0, Reg.a1, Reg.a2, Reg.a3, Reg.a4, List.mem_cons, true_or, or_true,
      not_true_eq_false] at hni)

private theorem regsPreserved_set_a2m (c : BioCoreState) (pc' v12 : BitVec 32) (ch : List Reg)
    (hm : .a2 ∈ ch) :
    RegsPreservedExcept c { c with pc := pc', regs := { c.regs with X12 := v12 } } ch := by
  intro r hr hni
  cases r <;> first | rfl | exact absurd hm hni | (simp only [Reg.toNat] at hr; omega)

private theorem i64_neg1_w32' : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := rfl
private theorem i64_neg10_w32 : (-10 : Int64).toBitVec.setWidth 32 = 0xfffffff6#32 := rfl
private theorem i64_neg20_w32 : (-20 : Int64).toBitVec.setWidth 32 = 0xffffffec#32 := rfl

private theorem bv32_succ_add_neg1' {k : Nat} (_hk : k < 2 ^ 32) :
    BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  rw [i64_neg1_w32']
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change ((k + 1) % 2 ^ 32 + 4294967295) % 2 ^ 32 = k % 2 ^ 32
  omega

private theorem bv32_add_neg10_even {basePc : Nat} (hfit : basePc + 14 < 0x1000)
    (hev : basePc % 2 = 0) :
    (BitVec.ofNat 32 (basePc + 10) + (-10 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 basePc := by
  have h1 : BitVec.ofNat 32 (basePc + 10) + (-10 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 basePc := by
    rw [i64_neg10_w32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change ((basePc + 10) % 2 ^ 32 + 4294967286) % 2 ^ 32 = basePc % 2 ^ 32
    omega
  rw [h1]; exact bv32_even_and_not1 hev (by omega)

private theorem bv32_add_neg20_even {basePc : Nat} (hfit : basePc + 24 < 0x1000)
    (hev : basePc % 2 = 0) :
    (BitVec.ofNat 32 (basePc + 20) + (-20 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 basePc := by
  have h1 : BitVec.ofNat 32 (basePc + 20) + (-20 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 basePc := by
    rw [i64_neg20_w32]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change ((basePc + 20) % 2 ^ 32 + 4294967276) % 2 ^ 32 = basePc % 2 ^ 32
    omega
  rw [h1]; exact bv32_even_and_not1 hev (by omega)

private theorem bv32_ofNat_succ_bne_zero' {m : Nat} (hm : m + 1 < 2 ^ 32) :
    (BitVec.ofNat 32 (m + 1) != 0#32) = true := by
  rw [bne_iff_ne]
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl] at h1
  omega

private theorem bv32_cmov_word (d s mask : BitVec 32) (hm : mask = 0#32 ∨ mask = 0xffffffff#32) :
    d ^^^ ((s ^^^ d) &&& mask) = if mask = 0#32 then d else s := by
  rcases hm with rfl | rfl
  · simp only [↓reduceIte, BitVec.and_zero, BitVec.xor_zero]
  · simp only [show (0xffffffff#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hff : (0xffffffff#32 : BitVec 32).getLsbD i = true := by
      have : ∀ k : Fin 32, (0xffffffff#32 : BitVec 32).getLsbD k.val = true := by decide
      exact this ⟨i, hi⟩
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, hff, Bool.and_true]
    cases d.getLsbD i <;> cases s.getLsbD i <;> rfl

/-! ## 2. `copy_w` & `copy8` (All 4 Cores) -/

def copyWBodyOps (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc,      .lw .a3 .a0 0, 2),
   (basePc + 2,  .sw .a3 .a1 0, 2),
   (basePc + 4,  .imm .addi .a0 .a0 4, 2),
   (basePc + 6,  .imm .addi .a1 .a1 4, 2),
   (basePc + 8,  .imm .addi .a2 .a2 (-1), 2)]

def copyWLoopTrace (basePc : Nat) (src dst : BitVec 32) : Nat → List CoreStepSpec
  | 0 => []
  | k + 1 =>
    [(BitVec.ofNat 32 basePc,       some (false, src, 4), .pure),
     (BitVec.ofNat 32 (basePc + 2), some (true,  dst, 4), .pure),
     (BitVec.ofNat 32 (basePc + 4), none, .pure),
     (BitVec.ofNat 32 (basePc + 6), none, .pure),
     (BitVec.ofNat 32 (basePc + 8), none, .pure),
     (BitVec.ofNat 32 (basePc + 10), none, .pure)] ++
    copyWLoopTrace basePc (src + 4#32) (dst + 4#32) k

def copyWTrace (basePc : Nat) (src dst : BitVec 32) (n : Nat) : List CoreStepSpec :=
  copyWLoopTrace basePc src dst n ++ [(BitVec.ofNat 32 (basePc + 12), none, .pure)]

abbrev CopyWCert (cid : CoreId) (basePc : Nat) : Prop :=
  decodeSLBlock4 cid basePc 5 = some (copyWBodyOps basePc) ∧
  checkBranchAt cid (basePc + 10) 1 .a2 .x0 (-10) 2 = true ∧
  checkRetAt cid (basePc + 12) 2 = true ∧
  basePc + 14 < 0x1000 ∧ basePc % 2 = 0

private theorem copyWLoopTrace_zero (basePc : Nat) (src dst : BitVec 32) :
    copyWLoopTrace basePc src dst 0 = [] := rfl
private theorem copyWLoopTrace_succ (basePc : Nat) (src dst : BitVec 32) (k : Nat) :
    copyWLoopTrace basePc src dst (k + 1) =
      [(BitVec.ofNat 32 basePc,       some (false, src, 4), .pure),
       (BitVec.ofNat 32 (basePc + 2), some (true,  dst, 4), .pure),
       (BitVec.ofNat 32 (basePc + 4), none, .pure),
       (BitVec.ofNat 32 (basePc + 6), none, .pure),
       (BitVec.ofNat 32 (basePc + 8), none, .pure),
       (BitVec.ofNat 32 (basePc + 10), none, .pure)] ++
      copyWLoopTrace basePc (src + 4#32) (dst + 4#32) k := rfl

theorem copyW_exec {cid : CoreId} {basePc : Nat} (hc : CopyWCert cid basePc)
    {c₀ : BioCoreState} {im₀ : Imem} {src dst ra : BitVec 32} {n : Nat}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 basePc) (ha0 : c₀.regs.get .a0 = src)
    (ha1 : c₀.regs.get .a1 = dst) (ha2 : c₀.regs.get .a2 = BitVec.ofNat 32 n)
    (hra : c₀.regs.get .ra = ra) (hn1 : 1 ≤ n) (hnLt : n ≤ 64)
    (hsrc : isLocalWordAddr src ∧ src.toNat + 4 * n ≤ 0x1000)
    (hdst : isCoreStackAddr cid dst ∧ dst.toNat + 4 * n ≤ 0x1000)
    (hdisj : src.toNat / 4 + n ≤ dst.toNat / 4 ∨ dst.toNat / 4 + n ≤ src.toNat / 4) :
    CoreObsIoExec cid (copyWTrace basePc src dst n)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a0, .a1, .a2, .a3] ∧
        imemReadWords im' dst n = imemReadWords im₀ src n ∧
        imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + n)) := by
  rcases hc with ⟨hbody, hbr, hret, hfitPc, hevPc⟩
  rcases decodeSLBlock4_cons_split hbody with ⟨hd1, hb1⟩
  rcases decodeSLBlock4_cons_split hb1 with ⟨hd2, hb2⟩
  rcases decodeSLBlock4_cons_split hb2 with ⟨hd3, hb3⟩
  rcases decodeSLBlock4_cons_split hb3 with ⟨hd4, hb4⟩
  rcases decodeSLBlock4_cons_split hb4 with ⟨hd5, _⟩
  have hloop : ∀ (k : Nat) (s d : BitVec 32) (c : BioCoreState) (im : Imem),
      1 ≤ k → k ≤ 64 →
      coreImemLoaded cid im → c.trapped = false → c.pendingWb = none →
      c.pc = BitVec.ofNat 32 basePc →
      c.regs.get .a0 = s → c.regs.get .a1 = d → c.regs.get .a2 = BitVec.ofNat 32 k →
      isLocalWordAddr s → s.toNat + 4 * k ≤ 0x1000 →
      isCoreStackAddr cid d → d.toNat + 4 * k ≤ 0x1000 →
      (s.toNat / 4 + k ≤ d.toNat / 4 ∨ d.toNat / 4 + k ≤ s.toNat / 4) →
      CoreObsIoExec cid (copyWLoopTrace basePc s d k)
        (fun c1 im1 => c1 = c ∧ im1 = im)
        (fun c' im' =>
          coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = BitVec.ofNat 32 (basePc + 12) ∧
          RegsPreservedExcept c c' [.a0, .a1, .a2, .a3] ∧
          imemReadWords im' d k = imemReadWords im s k ∧
          imemAgreeOutside im im' (d.toNat / 4) (d.toNat / 4 + k)) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ h1; omega
    | succ k' ih =>
      intro s d c im _ hk64 hldC hntC hnpC hpcC hsC hdC hkC hsAl hsFit hdStk hdFit hdj
      let w0 := im.readWord (BitVec.ofNat 10 (s.toNat / 4))
      let im1 := im.writeWord (d.extractLsb' 2 10) w0
      have hr0 : im1.readWord (BitVec.ofNat 10 (d.toNat / 4)) = w0 := by
        unfold im1; rw [extractLsb_wordIdx hdStk.2.1, imemReadWord_writeWord_same]
      have hag1 : imemAgreeOutside im im1 (d.toNat / 4) (d.toNat / 4 + 1) :=
        imemAgreeOutside_writeWord_in hdStk.2.1 (by omega)
      have hcomb : CoreObsIoExec cid
          [(BitVec.ofNat 32 basePc,       some (false, s, 4), .pure),
           (BitVec.ofNat 32 (basePc + 2), some (true,  d, 4), .pure),
           (BitVec.ofNat 32 (basePc + 4), none, .pure),
           (BitVec.ofNat 32 (basePc + 6), none, .pure),
           (BitVec.ofNat 32 (basePc + 8), none, .pure),
           (BitVec.ofNat 32 (basePc + 10), none, .pure)]
          (fun c1 im1 => c1 = c ∧ im1 = im)
          (fun c6 im6 =>
            im6 = im1 ∧ coreImemLoaded cid im6 ∧ c6.trapped = false ∧ c6.pendingWb = none ∧
            c6.pc = (if k' = 0 then BitVec.ofNat 32 (basePc + 12) else BitVec.ofNat 32 basePc) ∧
            c6.regs.get .a0 = s + 4#32 ∧ c6.regs.get .a1 = d + 4#32 ∧
            c6.regs.get .a2 = BitVec.ofNat 32 k' ∧
            RegsPreservedExcept c c6 [.a0, .a1, .a2, .a3]) := by
        have h0s : s + (0 : Int64).toBitVec.setWidth 32 = s := by
          rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        have h0d : d + (0 : Int64).toBitVec.setWidth 32 = d := by
          rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        have hsub1 := bv32_succ_add_neg1' (k := k') (by omega)
        let c1 := { c with pc := BitVec.ofNat 32 (basePc + 2), regs := { c.regs with X13 := w0 } }
        let c2 := { c1 with pc := BitVec.ofNat 32 (basePc + 4) }
        let c3 :=
          { c with
            pc := BitVec.ofNat 32 (basePc + 6),
            regs := { c.regs with X10 := s + 4#32, X13 := w0 } }
        let c4 :=
          { c with
            pc := BitVec.ofNat 32 (basePc + 8),
            regs := { c.regs with X10 := s + 4#32, X11 := d + 4#32, X13 := w0 } }
        let c5 :=
          { c with
            pc := BitVec.ofNat 32 (basePc + 10),
            regs :=
              { c.regs with
                X10 := s + 4#32, X11 := d + 4#32, X12 := BitVec.ofNat 32 k', X13 := w0 } }
        have hs1 := stepMini4_exec hd1 hldC hntC hnpC hpcC
          (by simp only [Mini4Pre, getSReg, hsC, h0s]; exact hsAl)
          (c' := c1) (im' := im) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 basePc, some (false, s, 4), .pure)) (by
            simp only [execMini4, mini4MemAccess, getSReg, setSReg_a3m, hsC, h0s, hpcC,
              extractLsb_wordIdx hsAl.1, bv32_ofNat_add (by omega : basePc + 2 < 2 ^ 32)]
            rfl)
        have hs2 := stepMini4_exec hd2 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 rfl
          (by have hd1' : getSReg c1 .a1 = d := hdC; simp only [Mini4Pre, hd1', h0d]; exact hdStk)
          (c' := c2) (im' := im1) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 2), some (true, d, 4), .pure)) (by
            have hd1' : getSReg c1 .a1 = d := hdC
            simp only [execMini4, mini4MemAccess, hd1', h0d, c1, c2, im1,
              show getSReg c1 .a3 = w0 from rfl,
              bv32_ofNat_add (by omega : basePc + 2 + 2 < 2 ^ 32)])
        have hs3 := stepMini4_exec hd3 hs2.2.1 hs2.2.2.1 hs2.2.2.2.1 rfl trivial
          (c' := c3) (im' := im1) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 4), none, .pure)) (by
            have hs2' : getSReg c2 .a0 = s := hsC
            simp only [execMini4, mini4MemAccess, evalImmOp4, setSReg_a0m, hs2', c2, c3, c1,
              show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
              bv32_ofNat_add (by omega : basePc + 4 + 2 < 2 ^ 32)])
        have hs4 := stepMini4_exec hd4 hs3.2.1 hs3.2.2.1 hs3.2.2.2.1 rfl trivial
          (c' := c4) (im' := im1) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 6), none, .pure)) (by
            have hd3' : getSReg c3 .a1 = d := hdC
            simp only [execMini4, mini4MemAccess, evalImmOp4, setSReg_a1m, hd3', c3, c4,
              show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
              bv32_ofNat_add (by omega : basePc + 6 + 2 < 2 ^ 32)])
        have hs5 := stepMini4_exec hd5 hs4.2.1 hs4.2.2.1 hs4.2.2.2.1 rfl trivial
          (c' := c5) (im' := im1) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 8), none, .pure)) (by
            have hk4' : getSReg c4 .a2 = BitVec.ofNat 32 (k' + 1) := hkC
            simp only [execMini4, mini4MemAccess, evalImmOp4, setSReg_a2m, hk4', hsub1, c4, c5,
              bv32_ofNat_add (by omega : basePc + 8 + 2 < 2 ^ 32)])
        have hpres5 := regsPreserved_set_a0_a1_a2_a3 c (BitVec.ofNat 32 (basePc + 10))
          (s + 4#32) (d + 4#32) (BitVec.ofNat 32 k') w0
        have hbrStep := coreObsIoExec_branch hbr
          (P := fun cx imx => cx = c5 ∧ imx = im1)
          (Q := fun c6 im6 =>
            im6 = im1 ∧ coreImemLoaded cid im6 ∧ c6.trapped = false ∧ c6.pendingWb = none ∧
            c6.pc = (if k' = 0 then BitVec.ofNat 32 (basePc + 12) else BitVec.ofNat 32 basePc) ∧
            c6.regs.get .a0 = s + 4#32 ∧ c6.regs.get .a1 = d + 4#32 ∧
            c6.regs.get .a2 = BitVec.ofNat 32 k' ∧
            RegsPreservedExcept c c6 [.a0, .a1, .a2, .a3])
          (fun cx imx ⟨hcx, himx⟩ => by
            subst hcx himx
            have hbrCond : evalBrCond 1 (getSReg c5 .a2) (getSReg c5 .x0) = decide (k' ≠ 0) := by
              change (BitVec.ofNat 32 k' != 0#32) = decide (k' ≠ 0)
              cases k' with
              | zero => decide
              | succ m => rw [bv32_ofNat_succ_bne_zero' (by omega)]; rfl
            have htgt := bv32_add_neg10_even hfitPc hevPc
            have hfall : (BitVec.ofNat 32 (basePc + 10) + 2#32) &&& ~~~1#32 =
                BitVec.ofNat 32 (basePc + 12) := by
              rw [bv32_ofNat_add (by omega : basePc + 10 + 2 < 2 ^ 32)]
              exact bv32_even_and_not1 (by omega) (by omega)
            refine ⟨hs5.2.1, rfl, hntC, hnpC, rfl, hs5.2.1, hntC, hnpC, ?_, rfl, rfl, rfl, hpres5⟩
            rw [hbrCond, htgt, hfall]; cases k' <;> rfl)
        simpa only [List.cons_append, List.nil_append] using
          ((((hs1.1.trans hs2.1).trans hs3.1).trans hs4.1).trans hs5.1).trans hbrStep
      rw [copyWLoopTrace_succ]
      cases k' with
      | zero =>
        rw [copyWLoopTrace_zero, List.append_nil]
        refine hcomb.conseq (fun _ _ h => h) fun c6 im6 ⟨rfl, hld6, hnt6, hnp6, hpc6, _, _, _,
          hpres6⟩ =>
          ⟨hld6, hnt6, hnp6, by simp only [↓reduceIte] at hpc6; exact hpc6, hpres6,
            by simp only [imemReadWords, hr0]; rfl, hag1⟩
      | succ k'' =>
        have hs4To := bv32_add_const_toNat (a := s) (k := 4) (by omega)
        have hd4To := bv32_add_const_toNat (a := d) (k := 4) (by omega)
        have hs4Al : isLocalWordAddr (s + 4#32) := ⟨by omega, by have := hsAl.2; omega⟩
        have hd4Stk : isCoreStackAddr cid (d + 4#32) :=
          ⟨by have := hdStk.1; omega, by omega, by have := hdStk.2.2; omega⟩
        refine hcomb.trans (CoreObsIoExec.bind_state fun c6 im6 h6 => ?_)
        rcases h6 with ⟨rfl, hld6, hnt6, hnp6, hpc6, hs6, hd6, hk6, hpres6⟩
        have hpc6' : c6.pc = BitVec.ofNat 32 basePc := by
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc6; exact hpc6
        refine (ih (s + 4#32) (d + 4#32) c6 im1 (by omega) (by omega) hld6 hnt6 hnp6 hpc6'
            hs6 hd6 hk6 hs4Al (by omega) hd4Stk (by omega) (by omega)).conseq (fun _ _ h => h)
            fun cF imF h_pt => ?_
        rcases h_pt with ⟨hldF, hntF, hnpF, hpcF, hpresF, hwF, hagF⟩
        have hagAll : imemAgreeOutside im imF (d.toNat / 4) (d.toNat / 4 + (k'' + 2)) :=
          imemAgreeOutside_trans'
            (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by omega))
            (imemAgreeOutside_mono hagF (by omega) (by omega))
        have hwSrcEq : imemReadWords im1 (s + 4#32) (k'' + 1) =
            imemReadWords im (s + 4#32) (k'' + 1) :=
          imemReadWords_agreeOutside hag1 hs4Al.2 (by omega) (by omega)
        have hwAll : imemReadWords imF d (k'' + 2) = imemReadWords im s (k'' + 2) := by
          rw [imemReadWords_cons imF d (k'' + 1), imemReadWords_cons im s (k'' + 1), hwF, hwSrcEq,
            hagF (d.toNat / 4) (by omega) (.inl (by omega)), hr0]
        exact ⟨hldF, hntF, hnpF, hpcF,
          regsPreservedExcept_trans hpres6 hpresF (fun _ h => h) (fun _ h => h), hwAll, hagAll⟩
  have hstepLoop := hloop n src dst c₀ im₀ hn1 hnLt hload hnt hnp hpc ha0 ha1 ha2
    hsrc.1 hsrc.2 hdst.1 hdst.2 hdisj
  have hstepRet := coreObsIoExec_ret hret
    (P := fun c' im' =>
      coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = BitVec.ofNat 32 (basePc + 12) ∧ RegsPreservedExcept c₀ c' [.a0, .a1, .a2, .a3] ∧
      imemReadWords im' dst n = imemReadWords im₀ src n ∧
      imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + n))
    (Q := fun c' im' =>
      coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a0, .a1, .a2, .a3] ∧
      imemReadWords im' dst n = imemReadWords im₀ src n ∧
      imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + n))
    (fun c1 im1 h_pt => by
      rcases h_pt with ⟨hld1, hnt1, hnp1, hpc1, hpres1, hw1, hag1⟩
      have hra1 : c1.regs.X1 = ra :=
        (hpres1 .ra (by decide) (by simp only [Reg.ra, Reg.a0, Reg.a1, Reg.a2, Reg.a3,
          List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true])).trans hra
      exact ⟨hld1, hpc1, hnt1, hnp1, hld1, hnt1, hnp1, by rw [hra1], hpres1, hw1, hag1⟩)
  exact hstepLoop.trans hstepRet

abbrev Copy8Cert (cid : CoreId) (c8Pc cwPc : Nat) (delta : Int64) : Prop :=
  decodeMini4At cid c8Pc = some (.imm .addi .a2 .x0 8, 2) ∧
  checkJalAt cid (c8Pc + 2) .x0 delta 4 = true ∧
  (BitVec.ofNat 32 (c8Pc + 2) + delta.toBitVec.setWidth 32) &&& ~~~1#32 = BitVec.ofNat 32 cwPc ∧
  c8Pc + 6 < 0x1000 ∧ CopyWCert cid cwPc

def copy8Trace (c8Pc cwPc : Nat) (src dst : BitVec 32) : List CoreStepSpec :=
  [(BitVec.ofNat 32 c8Pc, none, .pure),
   (BitVec.ofNat 32 (c8Pc + 2), none, .pure)] ++ copyWTrace cwPc src dst 8

theorem copy8_exec {cid : CoreId} {c8Pc cwPc : Nat} {delta : Int64}
    (hc : Copy8Cert cid c8Pc cwPc delta)
    {c₀ : BioCoreState} {im₀ : Imem} {src dst ra : BitVec 32}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 c8Pc) (ha0 : c₀.regs.get .a0 = src)
    (ha1 : c₀.regs.get .a1 = dst) (hra : c₀.regs.get .ra = ra)
    (hsrc : isLocalWordAddr src ∧ src.toNat + 32 ≤ 0x1000)
    (hdst : isCoreStackAddr cid dst ∧ dst.toNat + 32 ≤ 0x1000)
    (hdisj : src.toNat / 4 + 8 ≤ dst.toNat / 4 ∨ dst.toNat / 4 + 8 ≤ src.toNat / 4) :
    CoreObsIoExec cid (copy8Trace c8Pc cwPc src dst)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a0, .a1, .a2, .a3] ∧
        imemReadWords im' dst 8 = imemReadWords im₀ src 8 ∧
        imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + 8)) := by
  rcases hc with ⟨hli, hjal, htgt, hfit, hcw⟩
  let c1 := { c₀ with pc := BitVec.ofNat 32 (c8Pc + 2), regs := { c₀.regs with X12 := 8#32 } }
  let c2 := { c1 with pc := BitVec.ofNat 32 cwPc }
  have hs1 := stepMini4_exec hli hload hnt hnp hpc trivial
    (c' := c1) (im' := im₀) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 c8Pc, none, .pure)) (by
      simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a2m, hpc,
        show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
        bv32_ofNat_add (by omega : c8Pc + 2 < 2 ^ 32)]
      rfl)
  have hj := coreObsIoExec_jal hjal
    (P := fun c im => c = c1 ∧ im = im₀) (Q := fun c im => c = c2 ∧ im = im₀)
    (fun cx imx ⟨hcx, himx⟩ => by
      subst hcx himx; refine ⟨hload, rfl, hnt, hnp, ?_, rfl⟩; rw [htgt]; rfl)
  have hpres2 := regsPreserved_set_a2m c₀ (BitVec.ofNat 32 cwPc) 8#32 [.a0, .a1, .a2, .a3]
    (by simp only [List.mem_cons, true_or, or_true])
  have hcwExec := copyW_exec hcw hload hnt hnp (c₀ := c2) (im₀ := im₀) (n := 8)
    rfl ha0 ha1 rfl hra (by decide) (by decide) hsrc hdst hdisj
  have hpost : CoreObsIoExec cid (copyWTrace cwPc src dst 8)
      (fun c im => c = c2 ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a0, .a1, .a2, .a3] ∧
        imemReadWords im' dst 8 = imemReadWords im₀ src 8 ∧
        imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + 8)) :=
    hcwExec.conseq (fun _ _ h => h) fun c' im' ⟨hld', hnt', hnp', hpc', hpres', hw', hag'⟩ =>
      ⟨hld', hnt', hnp', hpc',
        regsPreservedExcept_trans hpres2 hpres' (fun _ h => h) (fun _ h => h),
        hw', hag'⟩
  have hall := (hs1.1.trans hj).trans hpost
  simpa only [copy8Trace, List.cons_append, List.nil_append] using hall

/-! ## 3. `cmov_w` & `cmov8` (All 4 Cores) -/

noncomputable def cmovWBodyOps (basePc : Nat) : List (Nat × MiniOp4 × Nat) :=
  [(basePc,      .lw .a3 .a0 0, 2),
   (basePc + 2,  .lw .a4 .a1 0, 2),
   (basePc + 4,  .bin .xor .a4 .a4 .a3, 2),
   (basePc + 6,  .bin .and .a4 .a4 .t0, 4),
   (basePc + 10, .bin .xor .a3 .a3 .a4, 2),
   (basePc + 12, .sw .a3 .a0 0, 2),
   (basePc + 14, .imm .addi .a0 .a0 4, 2),
   (basePc + 16, .imm .addi .a1 .a1 4, 2),
   (basePc + 18, .imm .addi .a2 .a2 (-1), 2)]

def cmovWLoopTrace (basePc : Nat) (dst src : BitVec 32) : Nat → List CoreStepSpec
  | 0 => []
  | k + 1 =>
    [(BitVec.ofNat 32 basePc,       some (false, dst, 4), .pure),
     (BitVec.ofNat 32 (basePc + 2), some (false, src, 4), .pure),
     (BitVec.ofNat 32 (basePc + 4), none, .pure),
     (BitVec.ofNat 32 (basePc + 6), none, .pure),
     (BitVec.ofNat 32 (basePc + 10), none, .pure),
     (BitVec.ofNat 32 (basePc + 12), some (true, dst, 4), .pure),
     (BitVec.ofNat 32 (basePc + 14), none, .pure),
     (BitVec.ofNat 32 (basePc + 16), none, .pure),
     (BitVec.ofNat 32 (basePc + 18), none, .pure),
     (BitVec.ofNat 32 (basePc + 20), none, .pure)] ++
    cmovWLoopTrace basePc (dst + 4#32) (src + 4#32) k

def cmovWTrace (basePc : Nat) (dst src : BitVec 32) (n : Nat) : List CoreStepSpec :=
  cmovWLoopTrace basePc dst src n ++ [(BitVec.ofNat 32 (basePc + 22), none, .pure)]

abbrev CmovWCert (cid : CoreId) (basePc : Nat) : Prop :=
  decodeSLBlock4 cid basePc 9 = some (cmovWBodyOps basePc) ∧
  checkBranchAt cid (basePc + 20) 1 .a2 .x0 (-20) 2 = true ∧
  checkRetAt cid (basePc + 22) 2 = true ∧
  basePc + 24 < 0x1000 ∧ basePc % 2 = 0

private theorem cmovWLoopTrace_zero (basePc : Nat) (dst src : BitVec 32) :
    cmovWLoopTrace basePc dst src 0 = [] := rfl
private theorem cmovWLoopTrace_succ (basePc : Nat) (dst src : BitVec 32) (k : Nat) :
    cmovWLoopTrace basePc dst src (k + 1) =
      [(BitVec.ofNat 32 basePc,       some (false, dst, 4), .pure),
       (BitVec.ofNat 32 (basePc + 2), some (false, src, 4), .pure),
       (BitVec.ofNat 32 (basePc + 4), none, .pure),
       (BitVec.ofNat 32 (basePc + 6), none, .pure),
       (BitVec.ofNat 32 (basePc + 10), none, .pure),
       (BitVec.ofNat 32 (basePc + 12), some (true, dst, 4), .pure),
       (BitVec.ofNat 32 (basePc + 14), none, .pure),
       (BitVec.ofNat 32 (basePc + 16), none, .pure),
       (BitVec.ofNat 32 (basePc + 18), none, .pure),
       (BitVec.ofNat 32 (basePc + 20), none, .pure)] ++
      cmovWLoopTrace basePc (dst + 4#32) (src + 4#32) k := rfl

theorem cmovW_exec {cid : CoreId} {basePc : Nat} (hc : CmovWCert cid basePc)
    {c₀ : BioCoreState} {im₀ : Imem} {dst src mask ra : BitVec 32} {n : Nat}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 basePc) (ha0 : c₀.regs.get .a0 = dst)
    (ha1 : c₀.regs.get .a1 = src) (ha2 : c₀.regs.get .a2 = BitVec.ofNat 32 n)
    (ht0 : c₀.regs.get .t0 = mask) (hra : c₀.regs.get .ra = ra)
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32) (hn1 : 1 ≤ n) (hnLt : n ≤ 64)
    (hdst : isCoreStackAddr cid dst ∧ dst.toNat + 4 * n ≤ 0x1000)
    (hsrc : isLocalWordAddr src ∧ src.toNat + 4 * n ≤ 0x1000)
    (hdisj : dst.toNat / 4 + n ≤ src.toNat / 4 ∨ src.toNat / 4 + n ≤ dst.toNat / 4) :
    CoreObsIoExec cid (cmovWTrace basePc dst src n)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a0, .a1, .a2, .a3, .a4] ∧
        imemReadWords im' dst n =
          (if mask = 0#32 then imemReadWords im₀ dst n else imemReadWords im₀ src n) ∧
        imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + n)) := by
  rcases hc with ⟨hbody, hbr, hret, hfitPc, hevPc⟩
  rcases decodeSLBlock4_cons_split hbody with ⟨hd1, hb1⟩
  rcases decodeSLBlock4_cons_split hb1 with ⟨hd2, hb2⟩
  rcases decodeSLBlock4_cons_split hb2 with ⟨hd3, hb3⟩
  rcases decodeSLBlock4_cons_split hb3 with ⟨hd4, hb4⟩
  rcases decodeSLBlock4_cons_split hb4 with ⟨hd5, hb5⟩
  rcases decodeSLBlock4_cons_split hb5 with ⟨hd6, hb6⟩
  rcases decodeSLBlock4_cons_split hb6 with ⟨hd7, hb7⟩
  rcases decodeSLBlock4_cons_split hb7 with ⟨hd8, hb8⟩
  rcases decodeSLBlock4_cons_split hb8 with ⟨hd9, _⟩
  have hloop : ∀ (k : Nat) (d s : BitVec 32) (c : BioCoreState) (im : Imem),
      1 ≤ k → k ≤ 64 →
      coreImemLoaded cid im → c.trapped = false → c.pendingWb = none →
      c.pc = BitVec.ofNat 32 basePc →
      c.regs.get .a0 = d → c.regs.get .a1 = s → c.regs.get .a2 = BitVec.ofNat 32 k →
      c.regs.get .t0 = mask →
      isCoreStackAddr cid d → d.toNat + 4 * k ≤ 0x1000 →
      isLocalWordAddr s → s.toNat + 4 * k ≤ 0x1000 →
      (d.toNat / 4 + k ≤ s.toNat / 4 ∨ s.toNat / 4 + k ≤ d.toNat / 4) →
      CoreObsIoExec cid (cmovWLoopTrace basePc d s k)
        (fun c1 im1 => c1 = c ∧ im1 = im)
        (fun c' im' =>
          coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = BitVec.ofNat 32 (basePc + 22) ∧
          RegsPreservedExcept c c' [.a0, .a1, .a2, .a3, .a4] ∧
          imemReadWords im' d k =
            (if mask = 0#32 then imemReadWords im d k else imemReadWords im s k) ∧
          imemAgreeOutside im im' (d.toNat / 4) (d.toNat / 4 + k)) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ h1; omega
    | succ k' ih =>
      intro d s c im _ hk64 hldC hntC hnpC hpcC hdC hsC hkC ht0C hdStk hdFit hsAl hsFit hdj
      let wd := im.readWord (BitVec.ofNat 10 (d.toNat / 4))
      let ws := im.readWord (BitVec.ofNat 10 (s.toNat / 4))
      let wOut := if mask = 0#32 then wd else ws
      let im1 := im.writeWord (d.extractLsb' 2 10) wOut
      have hr0 : im1.readWord (BitVec.ofNat 10 (d.toNat / 4)) = wOut := by
        unfold im1; rw [extractLsb_wordIdx hdStk.2.1, imemReadWord_writeWord_same]
      have hag1 : imemAgreeOutside im im1 (d.toNat / 4) (d.toNat / 4 + 1) :=
        imemAgreeOutside_writeWord_in hdStk.2.1 (by omega)
      have hcomb : CoreObsIoExec cid
          [(BitVec.ofNat 32 basePc,       some (false, d, 4), .pure),
           (BitVec.ofNat 32 (basePc + 2), some (false, s, 4), .pure),
           (BitVec.ofNat 32 (basePc + 4), none, .pure),
           (BitVec.ofNat 32 (basePc + 6), none, .pure),
           (BitVec.ofNat 32 (basePc + 10), none, .pure),
           (BitVec.ofNat 32 (basePc + 12), some (true, d, 4), .pure),
           (BitVec.ofNat 32 (basePc + 14), none, .pure),
           (BitVec.ofNat 32 (basePc + 16), none, .pure),
           (BitVec.ofNat 32 (basePc + 18), none, .pure),
           (BitVec.ofNat 32 (basePc + 20), none, .pure)]
          (fun c1 im1 => c1 = c ∧ im1 = im)
          (fun c10 im10 =>
            im10 = im1 ∧ coreImemLoaded cid im10 ∧ c10.trapped = false ∧ c10.pendingWb = none ∧
            c10.pc = (if k' = 0 then BitVec.ofNat 32 (basePc + 22) else BitVec.ofNat 32 basePc) ∧
            c10.regs.get .a0 = d + 4#32 ∧ c10.regs.get .a1 = s + 4#32 ∧
            c10.regs.get .a2 = BitVec.ofNat 32 k' ∧ c10.regs.get .t0 = mask ∧
            RegsPreservedExcept c c10 [.a0, .a1, .a2, .a3, .a4]) := by
        have h0d : d + (0 : Int64).toBitVec.setWidth 32 = d := by
          rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        have h0s : s + (0 : Int64).toBitVec.setWidth 32 = s := by
          rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        have hsub1 := bv32_succ_add_neg1' (k := k') (by omega)
        have hcm := bv32_cmov_word wd ws mask hmask
        let c1 := { c with pc := BitVec.ofNat 32 (basePc + 2), regs := { c.regs with X13 := wd } }
        let c2 :=
          { c with
            pc := BitVec.ofNat 32 (basePc + 4),
            regs := { c.regs with X13 := wd, X14 := ws } }
        let c3 :=
          { c with
            pc := BitVec.ofNat 32 (basePc + 6),
            regs := { c.regs with X13 := wd, X14 := ws ^^^ wd } }
        let c4 :=
          { c with
            pc := BitVec.ofNat 32 (basePc + 10),
            regs := { c.regs with X13 := wd, X14 := (ws ^^^ wd) &&& mask } }
        let c5 :=
          { c with
            pc := BitVec.ofNat 32 (basePc + 12),
            regs := { c.regs with X13 := wOut, X14 := (ws ^^^ wd) &&& mask } }
        let c6 := { c5 with pc := BitVec.ofNat 32 (basePc + 14) }
        let c7 :=
          { c with
            pc := BitVec.ofNat 32 (basePc + 16),
            regs := { c.regs with X10 := d + 4#32, X13 := wOut, X14 := (ws ^^^ wd) &&& mask } }
        let c8 :=
          { c with
            pc := BitVec.ofNat 32 (basePc + 18),
            regs :=
              { c.regs with
                X10 := d + 4#32, X11 := s + 4#32, X13 := wOut, X14 := (ws ^^^ wd) &&& mask } }
        let c9 :=
          { c with
            pc := BitVec.ofNat 32 (basePc + 20),
            regs :=
              { c.regs with
                X10 := d + 4#32, X11 := s + 4#32, X12 := BitVec.ofNat 32 k',
                X13 := wOut, X14 := (ws ^^^ wd) &&& mask } }
        have hs1 := stepMini4_exec hd1 hldC hntC hnpC hpcC
          (by simp only [Mini4Pre, getSReg, hdC, h0d]; exact ⟨hdStk.2.1, hdStk.2.2⟩)
          (c' := c1) (im' := im) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 basePc, some (false, d, 4), .pure)) (by
            simp only [execMini4, mini4MemAccess, getSReg, setSReg_a3m, hdC, h0d, hpcC,
              extractLsb_wordIdx hdStk.2.1, bv32_ofNat_add (by omega : basePc + 2 < 2 ^ 32)]
            rfl)
        have hs2 := stepMini4_exec hd2 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 rfl
          (by have hs1' : getSReg c1 .a1 = s := hsC; simp only [Mini4Pre, hs1', h0s]; exact hsAl)
          (c' := c2) (im' := im) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 2), some (false, s, 4), .pure)) (by
            have hs1' : getSReg c1 .a1 = s := hsC
            simp only [execMini4, mini4MemAccess, setSReg_a4m, hs1', h0s, c1, c2,
              extractLsb_wordIdx hsAl.1, bv32_ofNat_add (by omega : basePc + 2 + 2 < 2 ^ 32)]
            rfl)
        have hs3 := stepMini4_exec hd3 hs2.2.1 hs2.2.2.1 hs2.2.2.2.1 rfl trivial
          (c' := c3) (im' := im) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 4), none, .pure)) (by
            simp only [execMini4, mini4MemAccess, evalBinOp4, setSReg_a4m, c2, c3,
              show getSReg c2 .a4 = ws from rfl, show getSReg c2 .a3 = wd from rfl,
              bv32_ofNat_add (by omega : basePc + 4 + 2 < 2 ^ 32)])
        have hs4 := stepMini4_exec hd4 hs3.2.1 hs3.2.2.1 hs3.2.2.2.1 rfl trivial
          (c' := c4) (im' := im) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 6), none, .pure)) (by
            have ht3' : getSReg c3 .t0 = mask := ht0C
            simp only [execMini4, mini4MemAccess, evalBinOp4, setSReg_a4m, ht3', c3, c4,
              show getSReg c3 .a4 = ws ^^^ wd from rfl,
              bv32_ofNat_add (by omega : basePc + 6 + 4 < 2 ^ 32)])
        have hs5 := stepMini4_exec hd5 hs4.2.1 hs4.2.2.1 hs4.2.2.2.1 rfl trivial
          (c' := c5) (im' := im) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 10), none, .pure)) (by
            simp only [execMini4, mini4MemAccess, evalBinOp4, setSReg_a3m, c4, c5,
              show getSReg c4 .a3 = wd from rfl,
                show getSReg c4 .a4 = (ws ^^^ wd) &&& mask from rfl,
              hcm, bv32_ofNat_add (by omega : basePc + 10 + 2 < 2 ^ 32)]
            rfl)
        have hs6 := stepMini4_exec hd6 hs5.2.1 hs5.2.2.1 hs5.2.2.2.1 rfl
          (by have hd5' : getSReg c5 .a0 = d := hdC; simp only [Mini4Pre, hd5', h0d]; exact hdStk)
          (c' := c6) (im' := im1) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 12), some (true, d, 4), .pure)) (by
            have hd5' : getSReg c5 .a0 = d := hdC
            simp only [execMini4, mini4MemAccess, hd5', h0d, c5, c6, im1,
              show getSReg c5 .a3 = wOut from rfl,
              bv32_ofNat_add (by omega : basePc + 12 + 2 < 2 ^ 32)])
        have hs7 := stepMini4_exec hd7 hs6.2.1 hs6.2.2.1 hs6.2.2.2.1 rfl trivial
          (c' := c7) (im' := im1) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 14), none, .pure)) (by
            have hd6' : getSReg c6 .a0 = d := hdC
            simp only [execMini4, mini4MemAccess, evalImmOp4, setSReg_a0m, hd6', c6, c7, c5,
              show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
              bv32_ofNat_add (by omega : basePc + 14 + 2 < 2 ^ 32)])
        have hs8 := stepMini4_exec hd8 hs7.2.1 hs7.2.2.1 hs7.2.2.2.1 rfl trivial
          (c' := c8) (im' := im1) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 16), none, .pure)) (by
            have hs7' : getSReg c7 .a1 = s := hsC
            simp only [execMini4, mini4MemAccess, evalImmOp4, setSReg_a1m, hs7', c7, c8,
              show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
              bv32_ofNat_add (by omega : basePc + 16 + 2 < 2 ^ 32)])
        have hs9 := stepMini4_exec hd9 hs8.2.1 hs8.2.2.1 hs8.2.2.2.1 rfl trivial
          (c' := c9) (im' := im1) (pops := []) (pops' := [])
          (st := (BitVec.ofNat 32 (basePc + 18), none, .pure)) (by
            have hk8' : getSReg c8 .a2 = BitVec.ofNat 32 (k' + 1) := hkC
            simp only [execMini4, mini4MemAccess, evalImmOp4, setSReg_a2m, hk8', hsub1, c8, c9,
              bv32_ofNat_add (by omega : basePc + 18 + 2 < 2 ^ 32)])
        have hpres9 := regsPreserved_set_a0_a1_a2_a3_a4 c (BitVec.ofNat 32 (basePc + 20))
          (d + 4#32) (s + 4#32) (BitVec.ofNat 32 k') wOut ((ws ^^^ wd) &&& mask)
        have hbrStep := coreObsIoExec_branch hbr
          (P := fun cx imx => cx = c9 ∧ imx = im1)
          (Q := fun c10 im10 =>
            im10 = im1 ∧ coreImemLoaded cid im10 ∧ c10.trapped = false ∧ c10.pendingWb = none ∧
            c10.pc = (if k' = 0 then BitVec.ofNat 32 (basePc + 22) else BitVec.ofNat 32 basePc) ∧
            c10.regs.get .a0 = d + 4#32 ∧ c10.regs.get .a1 = s + 4#32 ∧
            c10.regs.get .a2 = BitVec.ofNat 32 k' ∧ c10.regs.get .t0 = mask ∧
            RegsPreservedExcept c c10 [.a0, .a1, .a2, .a3, .a4])
          (fun cx imx ⟨hcx, himx⟩ => by
            subst hcx himx
            have hbrCond : evalBrCond 1 (getSReg c9 .a2) (getSReg c9 .x0) = decide (k' ≠ 0) := by
              change (BitVec.ofNat 32 k' != 0#32) = decide (k' ≠ 0)
              cases k' with
              | zero => decide
              | succ m => rw [bv32_ofNat_succ_bne_zero' (by omega)]; rfl
            have htgt := bv32_add_neg20_even hfitPc hevPc
            have hfall : (BitVec.ofNat 32 (basePc + 20) + 2#32) &&& ~~~1#32 =
                BitVec.ofNat 32 (basePc + 22) := by
              rw [bv32_ofNat_add (by omega : basePc + 20 + 2 < 2 ^ 32)]
              exact bv32_even_and_not1 (by omega) (by omega)
            refine ⟨hs9.2.1, rfl, hntC, hnpC, rfl, hs9.2.1, hntC, hnpC, ?_, rfl, rfl, rfl, ht0C,
              hpres9⟩
            rw [hbrCond, htgt, hfall]; cases k' <;> rfl)
        simpa only [List.cons_append, List.nil_append] using
          ((((((((hs1.1.trans hs2.1).trans hs3.1).trans hs4.1).trans hs5.1).trans hs6.1).trans
            hs7.1).trans hs8.1).trans hs9.1).trans hbrStep
      rw [cmovWLoopTrace_succ]
      cases k' with
      | zero =>
        rw [cmovWLoopTrace_zero, List.append_nil]
        refine hcomb.conseq (fun _ _ h => h) fun c10 im10 ⟨rfl, hld10, hnt10, hnp10, hpc10, _, _, _,
          _, hpres10⟩ =>
          ⟨hld10, hnt10, hnp10, by simp only [↓reduceIte] at hpc10; exact hpc10, hpres10,
            by simp only [imemReadWords, hr0, wOut]; split <;> rfl, hag1⟩
      | succ k'' =>
        have hd4To := bv32_add_const_toNat (a := d) (k := 4) (by omega)
        have hs4To := bv32_add_const_toNat (a := s) (k := 4) (by omega)
        have hd4Stk : isCoreStackAddr cid (d + 4#32) :=
          ⟨by have := hdStk.1; omega, by omega, by have := hdStk.2.2; omega⟩
        have hs4Al : isLocalWordAddr (s + 4#32) := ⟨by omega, by have := hsAl.2; omega⟩
        refine hcomb.trans (CoreObsIoExec.bind_state fun c10 im10 h10 => ?_)
        rcases h10 with ⟨rfl, hld10, hnt10, hnp10, hpc10, hd10, hs10, hk10, ht10, hpres10⟩
        have hpc10' : c10.pc = BitVec.ofNat 32 basePc := by
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc10; exact hpc10
        refine (ih (d + 4#32) (s + 4#32) c10 im1 (by omega) (by omega) hld10 hnt10 hnp10 hpc10'
            hd10 hs10 hk10 ht10 hd4Stk (by omega) hs4Al (by omega) (by omega)).conseq
            (fun _ _ h => h) fun cF imF h_pt => ?_
        rcases h_pt with ⟨hldF, hntF, hnpF, hpcF, hpresF, hwF, hagF⟩
        have hagAll : imemAgreeOutside im imF (d.toNat / 4) (d.toNat / 4 + (k'' + 2)) :=
          imemAgreeOutside_trans'
            (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by omega))
            (imemAgreeOutside_mono hagF (by omega) (by omega))
        have hwDstEq : imemReadWords im1 (d + 4#32) (k'' + 1) =
            imemReadWords im (d + 4#32) (k'' + 1) :=
          imemReadWords_agreeOutside hag1 hd4Stk.2.2 (by omega) (by omega)
        have hwSrcEq : imemReadWords im1 (s + 4#32) (k'' + 1) =
            imemReadWords im (s + 4#32) (k'' + 1) :=
          imemReadWords_agreeOutside hag1 hs4Al.2 (by omega) (by omega)
        have hwAll : imemReadWords imF d (k'' + 2) =
            (if mask = 0#32 then imemReadWords im d (k'' + 2) else imemReadWords im s (k'' +
              2)) := by
          rw [imemReadWords_cons, hwF, hagF (d.toNat / 4) (by omega) (.inl (by omega)), hr0]
          by_cases hm0 : mask = 0#32
          · simp only [hm0, ↓reduceIte, wOut, hwDstEq, imemReadWords_cons]; rfl
          · simp only [hm0, ↓reduceIte, wOut, hwSrcEq, imemReadWords_cons]; rfl
        exact ⟨hldF, hntF, hnpF, hpcF,
          regsPreservedExcept_trans hpres10 hpresF (fun _ h => h) (fun _ h => h), hwAll, hagAll⟩
  have hstepLoop := hloop n dst src c₀ im₀ hn1 hnLt hload hnt hnp hpc ha0 ha1 ha2 ht0
    hdst.1 hdst.2 hsrc.1 hsrc.2 hdisj
  have hstepRet := coreObsIoExec_ret hret
    (P := fun c' im' =>
      coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = BitVec.ofNat 32 (basePc + 22) ∧ RegsPreservedExcept c₀ c' [.a0, .a1, .a2, .a3, .a4] ∧
      imemReadWords im' dst n =
        (if mask = 0#32 then imemReadWords im₀ dst n else imemReadWords im₀ src n) ∧
      imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + n))
    (Q := fun c' im' =>
      coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a0, .a1, .a2, .a3, .a4] ∧
      imemReadWords im' dst n =
        (if mask = 0#32 then imemReadWords im₀ dst n else imemReadWords im₀ src n) ∧
      imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + n))
    (fun c1 im1 h_pt => by
      rcases h_pt with ⟨hld1, hnt1, hnp1, hpc1, hpres1, hw1, hag1⟩
      have hra1 : c1.regs.X1 = ra :=
        (hpres1 .ra (by decide) (by simp only [Reg.ra, Reg.a0, Reg.a1, Reg.a2, Reg.a3, Reg.a4,
          List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true])).trans hra
      exact ⟨hld1, hpc1, hnt1, hnp1, hld1, hnt1, hnp1, by rw [hra1], hpres1, hw1, hag1⟩)
  exact hstepLoop.trans hstepRet

abbrev Cmov8Cert (cid : CoreId) (c8Pc cmPc : Nat) (delta : Int64) : Prop :=
  decodeMini4At cid c8Pc = some (.imm .addi .a2 .x0 8, 2) ∧
  checkJalAt cid (c8Pc + 2) .x0 delta 4 = true ∧
  (BitVec.ofNat 32 (c8Pc + 2) + delta.toBitVec.setWidth 32) &&& ~~~1#32 = BitVec.ofNat 32 cmPc ∧
  c8Pc + 6 < 0x1000 ∧ CmovWCert cid cmPc

def cmov8Trace (c8Pc cmPc : Nat) (dst src : BitVec 32) : List CoreStepSpec :=
  [(BitVec.ofNat 32 c8Pc, none, .pure),
   (BitVec.ofNat 32 (c8Pc + 2), none, .pure)] ++ cmovWTrace cmPc dst src 8

theorem cmov8_exec {cid : CoreId} {c8Pc cmPc : Nat} {delta : Int64}
    (hc : Cmov8Cert cid c8Pc cmPc delta)
    {c₀ : BioCoreState} {im₀ : Imem} {dst src mask ra : BitVec 32}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 c8Pc) (ha0 : c₀.regs.get .a0 = dst)
    (ha1 : c₀.regs.get .a1 = src) (ht0 : c₀.regs.get .t0 = mask) (hra : c₀.regs.get .ra = ra)
    (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hdst : isCoreStackAddr cid dst ∧ dst.toNat + 32 ≤ 0x1000)
    (hsrc : isLocalWordAddr src ∧ src.toNat + 32 ≤ 0x1000)
    (hdisj : dst.toNat / 4 + 8 ≤ src.toNat / 4 ∨ src.toNat / 4 + 8 ≤ dst.toNat / 4) :
    CoreObsIoExec cid (cmov8Trace c8Pc cmPc dst src)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a0, .a1, .a2, .a3, .a4] ∧
        imemReadWords im' dst 8 =
          (if mask = 0#32 then imemReadWords im₀ dst 8 else imemReadWords im₀ src 8) ∧
        imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + 8)) := by
  rcases hc with ⟨hli, hjal, htgt, hfit, hcm⟩
  let c1 := { c₀ with pc := BitVec.ofNat 32 (c8Pc + 2), regs := { c₀.regs with X12 := 8#32 } }
  let c2 := { c1 with pc := BitVec.ofNat 32 cmPc }
  have hs1 := stepMini4_exec hli hload hnt hnp hpc trivial
    (c' := c1) (im' := im₀) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 c8Pc, none, .pure)) (by
      simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a2m, hpc,
        show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
        bv32_ofNat_add (by omega : c8Pc + 2 < 2 ^ 32)]
      rfl)
  have hj := coreObsIoExec_jal hjal
    (P := fun c im => c = c1 ∧ im = im₀) (Q := fun c im => c = c2 ∧ im = im₀)
    (fun cx imx ⟨hcx, himx⟩ => by
      subst hcx himx; refine ⟨hload, rfl, hnt, hnp, ?_, rfl⟩; rw [htgt]; rfl)
  have hpres2 := regsPreserved_set_a2m c₀ (BitVec.ofNat 32 cmPc) 8#32 [.a0, .a1, .a2, .a3, .a4]
    (by simp only [List.mem_cons, true_or, or_true])
  have hcmExec := cmovW_exec hcm hload hnt hnp (c₀ := c2) (im₀ := im₀) (n := 8)
    rfl ha0 ha1 rfl ht0 hra hmask (by decide) (by decide) hdst hsrc hdisj
  have hpost : CoreObsIoExec cid (cmovWTrace cmPc dst src 8)
      (fun c im => c = c2 ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a0, .a1, .a2, .a3, .a4] ∧
        imemReadWords im' dst 8 =
          (if mask = 0#32 then imemReadWords im₀ dst 8 else imemReadWords im₀ src 8) ∧
        imemAgreeOutside im₀ im' (dst.toNat / 4) (dst.toNat / 4 + 8)) :=
    hcmExec.conseq (fun _ _ h => h) fun c' im' ⟨hld', hnt', hnp', hpc', hpres', hw', hag'⟩ =>
      ⟨hld', hnt', hnp', hpc',
        regsPreservedExcept_trans hpres2 hpres' (fun _ h => h) (fun _ h => h),
        hw', hag'⟩
  have hall := (hs1.1.trans hj).trans hpost
  simpa only [cmov8Trace, List.cons_append, List.nil_append] using hall

/-! ## 4. All 14 Kernel-Verified Binary Certificates Across Cores 0..3 -/

theorem c0_copyW_cert : CopyWCert 0 0x0cfc := by decide +kernel
theorem c1_copyW_cert : CopyWCert 1 0x0c94 := by decide +kernel
theorem c2_copyW_cert : CopyWCert 2 0x0d8c := by decide +kernel
theorem c3_copyW_cert : CopyWCert 3 0x0d24 := by decide +kernel

theorem c0_copy8_cert : Copy8Cert 0 0x0480 0x0cfc 2170 := by decide +kernel
theorem c1_copy8_cert : Copy8Cert 1 0x0418 0x0c94 2170 := by decide +kernel
theorem c3_copy8_cert : Copy8Cert 3 0x0440 0x0d24 2274 := by decide +kernel

theorem c0_cmovW_cert : CmovWCert 0 0x0d0c := by decide +kernel
theorem c1_cmovW_cert : CmovWCert 1 0x0ca4 := by decide +kernel
theorem c2_cmovW_cert : CmovWCert 2 0x0d9c := by decide +kernel
theorem c3_cmovW_cert : CmovWCert 3 0x0d34 := by decide +kernel

theorem c0_cmov8_cert : Cmov8Cert 0 0x0486 0x0d0c 2180 := by decide +kernel
theorem c1_cmov8_cert : Cmov8Cert 1 0x041e 0x0ca4 2180 := by decide +kernel
theorem c3_cmov8_cert : Cmov8Cert 3 0x0446 0x0d34 2284 := by decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
