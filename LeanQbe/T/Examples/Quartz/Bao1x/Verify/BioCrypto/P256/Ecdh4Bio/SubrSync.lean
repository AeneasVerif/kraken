/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrUtil

/-!
# Event-Ring Advance, Barrier Sync & All-Core Concrete IO Certificates (`Ecdh4Bio.SubrSync`)

Completes the polymorphic and concrete zero-Kraken-signature `CoreObsIoExec` library for all
FIFO and 3-bank ring-event synchronization subroutines across `p256_ecdh_4core_c{0,1,2,3}`:
1. `evAdvWaitA_exec` (`c0@0x0464`, `c1@0x03e8`, `c2@0x020c`).
2. `c3AdvSetA_exec` (`c3@0x03fc`).
3. `syncAllC1_exec` (`c1@0x0404`) & `syncAllC3_exec` (`c3@0x042c`).
4. Kernel-certified concrete instances for all 21 `push8_*`/`pop8_*`, 4 `ev_wait`, 2 `ev_set`,
   3 `ev_adv_wait_a`, `c3_adv_set_a`, `sync_all_c1`, and `sync_all_c3`.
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

/-! ## 1. Compact Register-Update Helpers -/

private theorem setSReg_ra (c : BioCoreState) (v : BitVec 32) :
    setSReg c .ra v = { c with regs := { c.regs with X1 := v } } := rfl
private theorem setSReg_a3' (c : BioCoreState) (v : BitVec 32) :
    setSReg c .a3 v = { c with regs := { c.regs with X13 := v } } := rfl
private theorem setSReg_a4' (c : BioCoreState) (v : BitVec 32) :
    setSReg c .a4 v = { c with regs := { c.regs with X14 := v } } := rfl
private theorem setSReg_a5' (c : BioCoreState) (v : BitVec 32) :
    setSReg c .a5 v = { c with regs := { c.regs with X15 := v } } := rfl
private theorem setSReg_x27' (c : BioCoreState) (v : BitVec 32) :
    setSReg c .x27 v = { c with eventMask := v } := rfl

private theorem regsPreserved_set_a3_a4_a5 (c : BioCoreState) (pc' v13 v14 v15 : BitVec 32)
    (em' : BitVec 32) :
    RegsPreservedExcept c
      { c with
        pc := pc', eventMask := em',
        regs := { c.regs with X13 := v13, X14 := v14, X15 := v15 } }
      [.a3, .a4, .a5] := by
  intro r hr hni
  cases r <;> first | rfl | (simp only [Reg.toNat] at hr; omega) |
    (simp only [Reg.a3, Reg.a4, Reg.a5, List.mem_cons, true_or, or_true, not_true_eq_false] at hni)

private theorem regsPreserved_set_ra (c : BioCoreState) (pc' v1 : BitVec 32) (ch : List Reg)
    (hm : .ra ∈ ch) :
    RegsPreservedExcept c { c with pc := pc', regs := { c.regs with X1 := v1 } } ch := by
  intro r hr hni
  cases r <;> first | rfl | exact absurd hm hni | (simp only [Reg.toNat] at hr; omega)

private theorem regsPreserved_set_a3' (c : BioCoreState) (pc' v13 : BitVec 32) (ch : List Reg)
    (hm : .a3 ∈ ch) :
    RegsPreservedExcept c { c with pc := pc', regs := { c.regs with X13 := v13 } } ch := by
  intro r hr hni
  cases r <;> first | rfl | exact absurd hm hni | (simp only [Reg.toNat] at hr; omega)

private theorem bv32_add_const_even {a k : Nat} (hfit : a + k < 0x1000)
    (hev : (a + k) % 2 = 0) :
    (BitVec.ofNat 32 a + BitVec.ofNat 32 k) &&& ~~~1#32 = BitVec.ofNat 32 (a + k) := by
  rw [bv32_ofNat_add (by omega : a + k < 2 ^ 32)]
  exact bv32_even_and_not1 hev (by omega)

private theorem bv32_add_i64_6 {a : Nat} (hfit : a + 6 < 0x1000) (hev : (a + 6) % 2 = 0) :
    (BitVec.ofNat 32 a + (6 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (a + 6) := by
  rw [show (6 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 6 from rfl]
  exact bv32_add_const_even hfit hev

/-! ## 2. `ev_adv_wait_a` (`c0@0x0464`, `c1@0x03e8`, `c2@0x020c`) -/

/-- Exact trace of `ev_adv_wait_a` advancing `sh ∈ {0, 7, 14}` to `nextBank sh` and waiting
for `EV_A << nextBank sh`. -/
def evAdvWaitATrace (basePc : Nat) (shAddr : BitVec 32) (sh : Nat) : List CoreStepSpec :=
  let sh' := nextBank sh
  [(BitVec.ofNat 32 basePc, some (false, shAddr, 4), .pure),
   (BitVec.ofNat 32 (basePc + 2), none, .pure),
   (BitVec.ofNat 32 (basePc + 4), none, .pure),
   (BitVec.ofNat 32 (basePc + 6), none, .pure)] ++
  (if sh + 7 < 21 then [] else [(BitVec.ofNat 32 (basePc + 10), none, .pure)]) ++
  [(BitVec.ofNat 32 (basePc + 12), some (true, shAddr, 4), .pure),
   (BitVec.ofNat 32 (basePc + 14), none, .pure),
   (BitVec.ofNat 32 (basePc + 16), none, .pure),
   (BitVec.ofNat 32 (basePc + 20), none, .pure),
   (BitVec.ofNat 32 (basePc + 22), none, .evWait (2#32 <<< sh')),
   (BitVec.ofNat 32 (basePc + 24), none, .pure)]

theorem evAdvWaitA_exec {cid : CoreId} {basePc : Nat} {shOff : Int64}
    (hpre3 : decodeSLBlock4 cid basePc 3 = some
      [(basePc, .lw .a4 .sp shOff, 2),
       (basePc + 2, .imm .addi .a4 .a4 7, 2),
       (basePc + 4, .imm .addi .a5 .x0 21, 2)])
    (hblt : checkBranchAt cid (basePc + 6) 2 .a4 .a5 6 4 = true)
    (hzero : decodeMini4At cid (basePc + 10) = some (.imm .addi .a4 .x0 0, 2))
    (hpost4 : decodeSLBlock4 cid (basePc + 12) 4 = some
      [(basePc + 12, .sw .a4 .sp shOff, 2),
       (basePc + 14, .imm .addi .a3 .x0 2, 2),
       (basePc + 16, .bin .sll .a3 .a3 .a4, 4),
       (basePc + 20, .bin .add .x27 .x0 .a3, 2)])
    (hwait : checkEvWaitAt cid (basePc + 22) .a3 2 = true)
    (hret : checkRetAt cid (basePc + 24) 2 = true)
    (hfitPc : basePc + 26 < 0x1000) (hevPc : basePc % 2 = 0)
    {c₀ : BioCoreState} {im₀ : Imem} {sp0 ra : BitVec 32} {sh : Nat}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 basePc) (hsp : c₀.regs.get .sp = sp0)
    (hra : c₀.regs.get .ra = ra)
    (hshStk : isCoreStackAddr cid (sp0 + shOff.toBitVec.setWidth 32))
    (hshVal : im₀.readWord (BitVec.ofNat 10 ((sp0 + shOff.toBitVec.setWidth 32).toNat / 4)) =
      BitVec.ofNat 32 sh)
    (hshOk : sh = 0 ∨ sh = 7 ∨ sh = 14) :
    CoreObsIoExec cid (evAdvWaitATrace basePc (sp0 + shOff.toBitVec.setWidth 32) sh)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4, .a5] ∧
        im'.readWord (BitVec.ofNat 10 ((sp0 + shOff.toBitVec.setWidth 32).toNat / 4)) =
          BitVec.ofNat 32 (nextBank sh) ∧
        imemAgreeOutside im₀ im' ((sp0 + shOff.toBitVec.setWidth 32).toNat / 4)
          ((sp0 + shOff.toBitVec.setWidth 32).toNat / 4 + 1)) := by
  let shAddr := sp0 + shOff.toBitVec.setWidth 32
  have hshAl : isLocalWordAddr shAddr := ⟨hshStk.2.1, hshStk.2.2⟩
  rcases decodeSLBlock4_cons_split hpre3 with ⟨hd1, hb1⟩
  rcases decodeSLBlock4_cons_split hb1 with ⟨hd2, hb2⟩
  rcases decodeSLBlock4_cons_split hb2 with ⟨hd3, _⟩
  rcases decodeSLBlock4_cons_split hpost4 with ⟨hp1, hpb1⟩
  rcases decodeSLBlock4_cons_split hpb1 with ⟨hp2, hpb2⟩
  rcases decodeSLBlock4_cons_split hpb2 with ⟨hp3, hpb3⟩
  rcases decodeSLBlock4_cons_split hpb3 with ⟨hp4, _⟩
  let sh' := nextBank sh
  let im1 := im₀.writeWord (shAddr.extractLsb' 2 10) (BitVec.ofNat 32 sh')
  have hshRead : im1.readWord (BitVec.ofNat 10 (shAddr.toNat / 4)) = BitVec.ofNat 32 sh' := by
    unfold im1; rw [extractLsb_wordIdx hshStk.2.1, imemReadWord_writeWord_same]
  have hag1 : imemAgreeOutside im₀ im1 (shAddr.toNat / 4) (shAddr.toNat / 4 + 1) :=
    imemAgreeOutside_writeWord_in hshStk.2.1 (by omega)
  have hshLt : sh' < 32 := by rcases hshOk with rfl | rfl | rfl <;> decide
  have hmaskNz : (2#32 <<< sh') ≠ 0#32 := by rcases hshOk with rfl | rfl | rfl <;> decide
  have hsll : evalBinOp4 .sll 2#32 (BitVec.ofNat 32 sh') = 2#32 <<< sh' := by
    unfold evalBinOp4
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh' < 2 ^ 32),
      Nat.mod_eq_of_lt hshLt]
  let cMid := { c₀ with
    pc := BitVec.ofNat 32 (basePc + 12),
    regs := { c₀.regs with X14 := BitVec.ofNat 32 sh', X15 := 21#32 } }
  have hpreExec : CoreObsIoExec cid
      ([(BitVec.ofNat 32 basePc, some (false, shAddr, 4), .pure),
        (BitVec.ofNat 32 (basePc + 2), none, .pure),
        (BitVec.ofNat 32 (basePc + 4), none, .pure),
        (BitVec.ofNat 32 (basePc + 6), none, .pure)] ++
       if sh + 7 < 21 then [] else [(BitVec.ofNat 32 (basePc + 10), none, .pure)])
      (fun c im => c = c₀ ∧ im = im₀) (fun c im => c = cMid ∧ im = im₀) := by
    let c1 :=
      { c₀ with
        pc := BitVec.ofNat 32 (basePc + 2),
        regs := { c₀.regs with X14 := BitVec.ofNat 32 sh } }
    let c2 :=
      { c₀ with
        pc := BitVec.ofNat 32 (basePc + 4),
        regs := { c₀.regs with X14 := BitVec.ofNat 32 (sh + 7) } }
    let c3 :=
      { c₀ with
        pc := BitVec.ofNat 32 (basePc + 6),
        regs := { c₀.regs with X14 := BitVec.ofNat 32 (sh + 7), X15 := 21#32 } }
    have hadd7 : BitVec.ofNat 32 sh + (7 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (sh + 7) := by
      rcases hshOk with rfl | rfl | rfl <;> rfl
    have hs1 := stepMini4_exec hd1 hload hnt hnp hpc (by
      simp only [Mini4Pre, getSReg,
        hsp]; exact hshAl)
      (c' := c1) (im' := im₀) (pops := []) (pops' := [])
      (st := (BitVec.ofNat 32 basePc, some (false, shAddr, 4), .pure)) (by
        simp only [execMini4, mini4MemAccess, getSReg, setSReg_a4', hsp, hpc,
          extractLsb_wordIdx hshStk.2.1, hshVal, bv32_ofNat_add (by omega : basePc + 2 < 2 ^ 32)]
        rfl)
    have hs2 := stepMini4_exec hd2 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 rfl trivial
      (c' := c2) (im' := im₀) (pops := []) (pops' := [])
      (st := (BitVec.ofNat 32 (basePc + 2), none, .pure)) (by
        simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a4', c1, c2,
          show ({ c₀.regs with X14 := BitVec.ofNat 32 sh } : BioRegs).get .a4 =
            BitVec.ofNat 32 sh from rfl,
          hadd7, bv32_ofNat_add (by omega : basePc + 2 + 2 < 2 ^ 32)])
    have hs3 := stepMini4_exec hd3 hs2.2.1 hs2.2.2.1 hs2.2.2.2.1 rfl trivial
      (c' := c3) (im' := im₀) (pops := []) (pops' := [])
      (st := (BitVec.ofNat 32 (basePc + 4), none, .pure)) (by
        simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a5', c2, c3,
          show (21 : Int64).toBitVec.setWidth 32 = 21#32 from rfl,
          bv32_ofNat_add (by omega : basePc + 4 + 2 < 2 ^ 32)]
        rfl)
    have htgt := bv32_add_i64_6 (a := basePc + 6) (by omega) (by omega)
    have hfall := bv32_add_const_even (a := basePc + 6) (k := 4) (by omega) (by omega)
    rcases hshOk with rfl | rfl | rfl
    · have hbr := coreObsIoExec_branch hblt
        (P := fun c im => c = c3 ∧ im = im₀) (Q := fun c im => c = cMid ∧ im = im₀)
        (fun cx imx ⟨hcx, himx⟩ => by
          subst hcx himx
          have hc : evalBrCond 2 (getSReg c3 .a4) (getSReg c3 .a5) = true := rfl
          refine ⟨hload, rfl, hnt, hnp, ?_, rfl⟩
          rw [hc]; simp only [↓reduceIte, htgt]; rfl)
      have hc := ((hs1.1.trans hs2.1).trans hs3.1).trans hbr
      simpa only [List.cons_append, List.nil_append, List.append_nil,
        show (0 + 7 < 21) ↔ True by decide, ↓reduceIte] using hc
    · have hbr := coreObsIoExec_branch hblt
        (P := fun c im => c = c3 ∧ im = im₀) (Q := fun c im => c = cMid ∧ im = im₀)
        (fun cx imx ⟨hcx, himx⟩ => by
          subst hcx himx
          have hc : evalBrCond 2 (getSReg c3 .a4) (getSReg c3 .a5) = true := rfl
          refine ⟨hload, rfl, hnt, hnp, ?_, rfl⟩
          rw [hc]; simp only [↓reduceIte, htgt]; rfl)
      have hc := ((hs1.1.trans hs2.1).trans hs3.1).trans hbr
      simpa only [List.cons_append, List.nil_append, List.append_nil,
        show (7 + 7 < 21) ↔ True by decide, ↓reduceIte] using hc
    · let c4 := { c3 with pc := BitVec.ofNat 32 (basePc + 10) }
      have hbr := coreObsIoExec_branch hblt
        (P := fun c im => c = c3 ∧ im = im₀) (Q := fun c im => c = c4 ∧ im = im₀)
        (fun cx imx ⟨hcx, himx⟩ => by
          subst hcx himx
          have hc : evalBrCond 2 (getSReg c3 .a4) (getSReg c3 .a5) = false := rfl
          refine ⟨hload, rfl, hnt, hnp, ?_, rfl⟩
          rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte, hfall]; rfl)
      have hz := stepMini4_exec hzero hload hnt hnp (c := c4) rfl trivial
        (c' := cMid) (im' := im₀) (pops := []) (pops' := [])
        (st := (BitVec.ofNat 32 (basePc + 10), none, .pure)) (by
          simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a4', c4, cMid, c3, sh',
            nextBank, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
            bv32_ofNat_add (by omega : basePc + 10 + 2 < 2 ^ 32)]
          rfl)
      have hc := (((hs1.1.trans hs2.1).trans hs3.1).trans hbr).trans hz.1
      simpa only [List.cons_append, List.nil_append,
        show ¬(14 + 7 < 21) by decide, ↓reduceIte] using hc
  let cp1 := { cMid with pc := BitVec.ofNat 32 (basePc + 14) }
  let cp2 :=
    { cMid with
      pc := BitVec.ofNat 32 (basePc + 16),
      regs := { cMid.regs with X13 := 2#32 } }
  let cp3 :=
    { cMid with
      pc := BitVec.ofNat 32 (basePc + 20),
      regs := { cMid.regs with X13 := 2#32 <<< sh' } }
  let cp4 := { cp3 with pc := BitVec.ofNat 32 (basePc + 22), eventMask := 2#32 <<< sh' }
  have hp1e := stepMini4_exec hp1 hload hnt hnp (c := cMid) rfl
    (by have hspM : getSReg cMid .sp = sp0 := hsp; simp only [Mini4Pre, hspM]; exact hshStk)
    (c' := cp1) (im' := im1) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 (basePc + 12), some (true, shAddr, 4), .pure)) (by
      have hspM : getSReg cMid .sp = sp0 := hsp
      simp only [execMini4, mini4MemAccess, hspM, cMid, cp1, im1, shAddr,
        show getSReg cMid .a4 = BitVec.ofNat 32 sh' from rfl,
        bv32_ofNat_add (by omega : basePc + 12 + 2 < 2 ^ 32)])
  have hp2e := stepMini4_exec hp2 hp1e.2.1 hp1e.2.2.1 hp1e.2.2.2.1 rfl trivial
    (c' := cp2) (im' := im1) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 (basePc + 14), none, .pure)) (by
      simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a3', cp1, cp2,
        show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl,
        bv32_ofNat_add (by omega : basePc + 14 + 2 < 2 ^ 32)]
      rfl)
  have hp3e := stepMini4_exec hp3 hp2e.2.1 hp2e.2.2.1 hp2e.2.2.2.1 rfl trivial
    (c' := cp3) (im' := im1) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 (basePc + 16), none, .pure)) (by
      simp only [execMini4, mini4MemAccess, getSReg, setSReg_a3', cp2, cp3,
        show ({ cMid.regs with X13 := 2#32 } : BioRegs).get .a3 = 2#32 from rfl,
        show ({ cMid.regs with X13 := 2#32 } : BioRegs).get .a4 = BitVec.ofNat 32 sh' from rfl,
        hsll, bv32_ofNat_add (by omega : basePc + 16 + 4 < 2 ^ 32)])
  have hp4e := stepMini4_exec hp4 hp3e.2.1 hp3e.2.2.1 hp3e.2.2.2.1 rfl trivial
    (c' := cp4) (im' := im1) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 (basePc + 20), none, .pure)) (by
      simp only [execMini4, mini4MemAccess, evalBinOp4, getSReg, setSReg_x27', cp3, cp4,
        show ({ cMid.regs with X13 := 2#32 <<< sh' } : BioRegs).get .x0 = 0#32 from rfl,
        show ({ cMid.regs with X13 := 2#32 <<< sh' } : BioRegs).get .a3 = 2#32 <<< sh' from rfl,
        BitVec.zero_add, bv32_ofNat_add (by omega : basePc + 20 + 2 < 2 ^ 32)])
  have hp24 := bv32_add_const_even (a := basePc + 22) (k := 2) (by omega) (by omega)
  have hpres4 : RegsPreservedExcept c₀ cp4 [.a3, .a4, .a5] :=
    regsPreserved_set_a3_a4_a5 c₀ (BitVec.ofNat 32 (basePc + 22))
      (2#32 <<< sh') (BitVec.ofNat 32 sh') 21#32 (2#32 <<< sh')
  have hstepW := coreObsIoExec_evWait hwait hmaskNz
    (P := fun cx imx => cx = cp4 ∧ imx = im1)
    (Q := fun c5 im5 =>
      im5 = im1 ∧ coreImemLoaded cid im5 ∧ c5.trapped = false ∧ c5.pendingWb = none ∧
      c5.pc = BitVec.ofNat 32 (basePc + 24) ∧ RegsPreservedExcept c₀ c5 [.a3, .a4, .a5])
    (fun cx imx ⟨hcx, himx⟩ => by
      subst hcx himx
      refine ⟨hp4e.2.1, rfl, hnt, hnp, rfl, fun v => ⟨rfl, hp4e.2.1, hnt, hnp, hp24, ?_⟩⟩
      exact regsPreservedExcept_trans hpres4
        (regsPreserved_set_a3' cp4 _ v [.a3, .a4, .a5] (by simp only [List.mem_cons, true_or]))
        (fun _ h => h) (fun _ h => h))
  have hstepR := coreObsIoExec_ret hret
    (P := fun c5 im5 =>
      im5 = im1 ∧ coreImemLoaded cid im5 ∧ c5.trapped = false ∧ c5.pendingWb = none ∧
      c5.pc = BitVec.ofNat 32 (basePc + 24) ∧ RegsPreservedExcept c₀ c5 [.a3, .a4, .a5])
    (Q := fun c' im' =>
      coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4, .a5] ∧
      im'.readWord (BitVec.ofNat 10 (shAddr.toNat / 4)) = BitVec.ofNat 32 sh' ∧
      imemAgreeOutside im₀ im' (shAddr.toNat / 4) (shAddr.toNat / 4 + 1))
    (fun c5 im5 h_pt => by
      rcases h_pt with ⟨him5, hld5, hnt5, hnp5, hpc5, hpres5⟩
      subst him5
      have hra5 : c5.regs.X1 = ra :=
        (hpres5 .ra (by decide) (by simp only [Reg.ra, Reg.a3, Reg.a4, Reg.a5, List.mem_cons,
          List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true])).trans hra
      exact ⟨hld5, hpc5, hnt5, hnp5, hld5, hnt5, hnp5, by rw [hra5], hpres5, hshRead, hag1⟩)
  have hpost := ((((hp1e.1.trans hp2e.1).trans hp3e.1).trans hp4e.1).trans hstepW).trans hstepR
  have hall := hpreExec.trans hpost
  simpa only [evAdvWaitATrace, List.cons_append, List.nil_append, List.append_assoc] using hall

/-! ## 3. `c3_adv_set_a` (`c3@0x03fc`) -/

/-- Exact trace of `c3_adv_set_a`: advances `sh → sh' = nextBank sh`, clears `0xFE << nextBank sh'`,
and sets `EV_A << sh'`. -/
def c3AdvSetATrace (basePc : Nat) (sp0 : BitVec 32) (sh : Nat) : List CoreStepSpec :=
  let sh' := nextBank sh
  let sh'' := nextBank sh'
  [(BitVec.ofNat 32 basePc, some (false, sp0, 4), .pure),
   (BitVec.ofNat 32 (basePc + 2), none, .pure),
   (BitVec.ofNat 32 (basePc + 4), none, .pure),
   (BitVec.ofNat 32 (basePc + 6), none, .pure)] ++
  (if sh + 7 < 21 then [] else [(BitVec.ofNat 32 (basePc + 10), none, .pure)]) ++
  [(BitVec.ofNat 32 (basePc + 12), some (true, sp0, 4), .pure),
   (BitVec.ofNat 32 (basePc + 14), none, .pure),
   (BitVec.ofNat 32 (basePc + 16), none, .pure),
   (BitVec.ofNat 32 (basePc + 18), none, .pure),
   (BitVec.ofNat 32 (basePc + 20), none, .pure)] ++
  (if sh' + 7 < 21 then [] else [(BitVec.ofNat 32 (basePc + 24), none, .pure)]) ++
  [(BitVec.ofNat 32 (basePc + 26), none, .pure),
   (BitVec.ofNat 32 (basePc + 30), none, .pure),
   (BitVec.ofNat 32 (basePc + 32), none, .pure),
   (BitVec.ofNat 32 (basePc + 36), none, .evClr ((0xfe#32 <<< sh'').setWidth 24)),
   (BitVec.ofNat 32 (basePc + 38), none, .pure),
   (BitVec.ofNat 32 (basePc + 40), none, .pure),
   (BitVec.ofNat 32 (basePc + 44), none, .evSet ((2#32 <<< sh').setWidth 24)),
   (BitVec.ofNat 32 (basePc + 46), none, .pure)]

theorem c3AdvSetA_exec {cid : CoreId} {basePc : Nat}
    (hpre3 : decodeSLBlock4 cid basePc 3 = some
      [(basePc, .lw .a4 .sp 0, 2),
       (basePc + 2, .imm .addi .a4 .a4 7, 2),
       (basePc + 4, .imm .addi .a5 .x0 21, 2)])
    (hblt1 : checkBranchAt cid (basePc + 6) 2 .a4 .a5 6 4 = true)
    (hzero1 : decodeMini4At cid (basePc + 10) = some (.imm .addi .a4 .x0 0, 2))
    (hmid4 : decodeSLBlock4 cid (basePc + 12) 4 = some
      [(basePc + 12, .sw .a4 .sp 0, 2),
       (basePc + 14, .bin .add .a3 .x0 .a4, 2),
       (basePc + 16, .imm .addi .a3 .a3 7, 2),
       (basePc + 18, .imm .addi .a5 .x0 21, 2)])
    (hblt2 : checkBranchAt cid (basePc + 20) 2 .a3 .a5 6 4 = true)
    (hzero2 : decodeMini4At cid (basePc + 24) = some (.imm .addi .a3 .x0 0, 2))
    (hpost7 : decodeSLBlock4 cid (basePc + 26) 7 = some
      [(basePc + 26, .imm .addi .a5 .x0 127, 4),
       (basePc + 30, .imm .slli .a5 .a5 1, 2),
       (basePc + 32, .bin .sll .a5 .a5 .a3, 4),
       (basePc + 36, .evClr .a5, 2),
       (basePc + 38, .imm .addi .a5 .x0 2, 2),
       (basePc + 40, .bin .sll .a5 .a5 .a4, 4),
       (basePc + 44, .evSet .a5, 2)])
    (hret : checkRetAt cid (basePc + 46) 2 = true)
    (hfitPc : basePc + 48 < 0x1000) (hevPc : basePc % 2 = 0)
    {c₀ : BioCoreState} {im₀ : Imem} {sp0 ra : BitVec 32} {sh : Nat}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 basePc) (hsp : c₀.regs.get .sp = sp0)
    (hra : c₀.regs.get .ra = ra)
    (hshStk : isCoreStackAddr cid sp0)
    (hshVal : im₀.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 sh)
    (hshOk : sh = 0 ∨ sh = 7 ∨ sh = 14) :
    CoreObsIoExec cid (c3AdvSetATrace basePc sp0 sh)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4, .a5] ∧
        im'.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 (nextBank sh) ∧
        imemAgreeOutside im₀ im' (sp0.toNat / 4) (sp0.toNat / 4 + 1)) := by
  have hshAl : isLocalWordAddr sp0 := ⟨hshStk.2.1, hshStk.2.2⟩
  have h0 : sp0 + (0 : Int64).toBitVec.setWidth 32 = sp0 := by
    rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  rcases decodeSLBlock4_cons_split hpre3 with ⟨hd1, hb1⟩
  rcases decodeSLBlock4_cons_split hb1 with ⟨hd2, hb2⟩
  rcases decodeSLBlock4_cons_split hb2 with ⟨hd3, _⟩
  rcases decodeSLBlock4_cons_split hmid4 with ⟨hm1, hmb1⟩
  rcases decodeSLBlock4_cons_split hmb1 with ⟨hm2, hmb2⟩
  rcases decodeSLBlock4_cons_split hmb2 with ⟨hm3, hmb3⟩
  rcases decodeSLBlock4_cons_split hmb3 with ⟨hm4, _⟩
  rcases decodeSLBlock4_cons_split hpost7 with ⟨hp1, hpb1⟩
  rcases decodeSLBlock4_cons_split hpb1 with ⟨hp2, hpb2⟩
  rcases decodeSLBlock4_cons_split hpb2 with ⟨hp3, hpb3⟩
  rcases decodeSLBlock4_cons_split hpb3 with ⟨hp4, hpb4⟩
  rcases decodeSLBlock4_cons_split hpb4 with ⟨hp5, hpb5⟩
  rcases decodeSLBlock4_cons_split hpb5 with ⟨hp6, hpb6⟩
  rcases decodeSLBlock4_cons_split hpb6 with ⟨hp7, _⟩
  let sh' := nextBank sh
  let sh'' := nextBank sh'
  let im1 := im₀.writeWord (sp0.extractLsb' 2 10) (BitVec.ofNat 32 sh')
  have hshRead : im1.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 sh' := by
    unfold im1; rw [extractLsb_wordIdx hshStk.2.1, imemReadWord_writeWord_same]
  have hag1 : imemAgreeOutside im₀ im1 (sp0.toNat / 4) (sp0.toNat / 4 + 1) :=
    imemAgreeOutside_writeWord_in hshStk.2.1 (by omega)
  let cMid1 := { c₀ with
    pc := BitVec.ofNat 32 (basePc + 12),
    regs := { c₀.regs with X14 := BitVec.ofNat 32 sh', X15 := 21#32 } }
  let cMid2 := { c₀ with
    pc := BitVec.ofNat 32 (basePc + 26),
    regs := { c₀.regs with X13 := BitVec.ofNat 32 sh'', X14 := BitVec.ofNat 32 sh', X15 := 21#32 } }
  have hpart1 : CoreObsIoExec cid
      ([(BitVec.ofNat 32 basePc, some (false, sp0, 4), .pure),
        (BitVec.ofNat 32 (basePc + 2), none, .pure),
        (BitVec.ofNat 32 (basePc + 4), none, .pure),
        (BitVec.ofNat 32 (basePc + 6), none, .pure)] ++
       if sh + 7 < 21 then [] else [(BitVec.ofNat 32 (basePc + 10), none, .pure)])
      (fun c im => c = c₀ ∧ im = im₀) (fun c im => c = cMid1 ∧ im = im₀) := by
    let c1 :=
      { c₀ with
        pc := BitVec.ofNat 32 (basePc + 2),
        regs := { c₀.regs with X14 := BitVec.ofNat 32 sh } }
    let c2 :=
      { c₀ with
        pc := BitVec.ofNat 32 (basePc + 4),
        regs := { c₀.regs with X14 := BitVec.ofNat 32 (sh + 7) } }
    let c3 :=
      { c₀ with
        pc := BitVec.ofNat 32 (basePc + 6),
        regs := { c₀.regs with X14 := BitVec.ofNat 32 (sh + 7), X15 := 21#32 } }
    have hadd7 : BitVec.ofNat 32 sh + (7 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (sh + 7) := by
      rcases hshOk with rfl | rfl | rfl <;> rfl
    have hs1 := stepMini4_exec hd1 hload hnt hnp hpc (by
      simp only [Mini4Pre, getSReg, hsp,
        h0]; exact hshAl)
      (c' := c1) (im' := im₀) (pops := []) (pops' := [])
      (st := (BitVec.ofNat 32 basePc, some (false, sp0, 4), .pure)) (by
        simp only [execMini4, mini4MemAccess, getSReg, setSReg_a4', hsp, h0, hpc,
          extractLsb_wordIdx hshAl.1, hshVal, bv32_ofNat_add (by omega : basePc + 2 < 2 ^ 32)]
        rfl)
    have hs2 := stepMini4_exec hd2 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 rfl trivial
      (c' := c2) (im' := im₀) (pops := []) (pops' := [])
      (st := (BitVec.ofNat 32 (basePc + 2), none, .pure)) (by
        simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a4', c1, c2,
          show ({ c₀.regs with X14 := BitVec.ofNat 32 sh } : BioRegs).get .a4 =
            BitVec.ofNat 32 sh from rfl,
          hadd7, bv32_ofNat_add (by omega : basePc + 2 + 2 < 2 ^ 32)])
    have hs3 := stepMini4_exec hd3 hs2.2.1 hs2.2.2.1 hs2.2.2.2.1 rfl trivial
      (c' := c3) (im' := im₀) (pops := []) (pops' := [])
      (st := (BitVec.ofNat 32 (basePc + 4), none, .pure)) (by
        simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a5', c2, c3,
          show (21 : Int64).toBitVec.setWidth 32 = 21#32 from rfl,
          bv32_ofNat_add (by omega : basePc + 4 + 2 < 2 ^ 32)]
        rfl)
    have htgt := bv32_add_i64_6 (a := basePc + 6) (by omega) (by omega)
    have hfall := bv32_add_const_even (a := basePc + 6) (k := 4) (by omega) (by omega)
    rcases hshOk with rfl | rfl | rfl
    · have hbr := coreObsIoExec_branch hblt1
        (P := fun c im => c = c3 ∧ im = im₀) (Q := fun c im => c = cMid1 ∧ im = im₀)
        (fun cx imx ⟨hcx, himx⟩ => by
          subst hcx himx
          have hc : evalBrCond 2 (getSReg c3 .a4) (getSReg c3 .a5) = true := rfl
          refine ⟨hload, rfl, hnt, hnp, ?_, rfl⟩
          rw [hc]; simp only [↓reduceIte, htgt]; rfl)
      have hc := ((hs1.1.trans hs2.1).trans hs3.1).trans hbr
      simpa only [List.cons_append, List.nil_append, List.append_nil,
        show (0 + 7 < 21) ↔ True by decide, ↓reduceIte] using hc
    · have hbr := coreObsIoExec_branch hblt1
        (P := fun c im => c = c3 ∧ im = im₀) (Q := fun c im => c = cMid1 ∧ im = im₀)
        (fun cx imx ⟨hcx, himx⟩ => by
          subst hcx himx
          have hc : evalBrCond 2 (getSReg c3 .a4) (getSReg c3 .a5) = true := rfl
          refine ⟨hload, rfl, hnt, hnp, ?_, rfl⟩
          rw [hc]; simp only [↓reduceIte, htgt]; rfl)
      have hc := ((hs1.1.trans hs2.1).trans hs3.1).trans hbr
      simpa only [List.cons_append, List.nil_append, List.append_nil,
        show (7 + 7 < 21) ↔ True by decide, ↓reduceIte] using hc
    · let c4 := { c3 with pc := BitVec.ofNat 32 (basePc + 10) }
      have hbr := coreObsIoExec_branch hblt1
        (P := fun c im => c = c3 ∧ im = im₀) (Q := fun c im => c = c4 ∧ im = im₀)
        (fun cx imx ⟨hcx, himx⟩ => by
          subst hcx himx
          have hc : evalBrCond 2 (getSReg c3 .a4) (getSReg c3 .a5) = false := rfl
          refine ⟨hload, rfl, hnt, hnp, ?_, rfl⟩
          rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte, hfall]; rfl)
      have hz := stepMini4_exec hzero1 hload hnt hnp (c := c4) rfl trivial
        (c' := cMid1) (im' := im₀) (pops := []) (pops' := [])
        (st := (BitVec.ofNat 32 (basePc + 10), none, .pure)) (by
          simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a4', c4, cMid1, c3,
            sh',
            nextBank, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
            bv32_ofNat_add (by omega : basePc + 10 + 2 < 2 ^ 32)]
          rfl)
      have hc := (((hs1.1.trans hs2.1).trans hs3.1).trans hbr).trans hz.1
      simpa only [List.cons_append, List.nil_append,
        show ¬(14 + 7 < 21) by decide, ↓reduceIte] using hc
  have hload1 : coreImemLoaded cid im1 :=
    coreImemLoaded_of_stackWrite cid hload hshStk (BitVec.ofNat 32 sh')
  have hpart2 : CoreObsIoExec cid
      ([(BitVec.ofNat 32 (basePc + 12), some (true, sp0, 4), .pure),
        (BitVec.ofNat 32 (basePc + 14), none, .pure),
        (BitVec.ofNat 32 (basePc + 16), none, .pure),
        (BitVec.ofNat 32 (basePc + 18), none, .pure),
        (BitVec.ofNat 32 (basePc + 20), none, .pure)] ++
       if sh' + 7 < 21 then [] else [(BitVec.ofNat 32 (basePc + 24), none, .pure)])
      (fun c im => c = cMid1 ∧ im = im₀) (fun c im => c = cMid2 ∧ im = im1) := by
    let cm1 := { cMid1 with pc := BitVec.ofNat 32 (basePc + 14) }
    let cm2 :=
      { cMid1 with
        pc := BitVec.ofNat 32 (basePc + 16),
        regs := { cMid1.regs with X13 := BitVec.ofNat 32 sh' } }
    let cm3 :=
      { cMid1 with
        pc := BitVec.ofNat 32 (basePc + 18),
        regs := { cMid1.regs with X13 := BitVec.ofNat 32 (sh' + 7) } }
    let cm4 :=
      { cMid1 with
        pc := BitVec.ofNat 32 (basePc + 20),
        regs := { cMid1.regs with X13 := BitVec.ofNat 32 (sh' + 7), X15 := 21#32 } }
    have hadd7' : BitVec.ofNat 32 sh' + (7 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (sh' + 7) := by
      rcases hshOk with rfl | rfl | rfl <;> rfl
    have hm1e := stepMini4_exec hm1 hload hnt hnp (c := cMid1) rfl
      (by have hspM : getSReg cMid1 .sp = sp0 := hsp; simp only [Mini4Pre, hspM, h0]; exact hshStk)
      (c' := cm1) (im' := im1) (pops := []) (pops' := [])
      (st := (BitVec.ofNat 32 (basePc + 12), some (true, sp0, 4), .pure)) (by
        have hspM : getSReg cMid1 .sp = sp0 := hsp
        simp only [execMini4, mini4MemAccess, hspM, h0, cMid1, cm1, im1,
          show getSReg cMid1 .a4 = BitVec.ofNat 32 sh' from rfl,
          bv32_ofNat_add (by omega : basePc + 12 + 2 < 2 ^ 32)])
    have hm2e := stepMini4_exec hm2 hm1e.2.1 hm1e.2.2.1 hm1e.2.2.2.1 rfl trivial
      (c' := cm2) (im' := im1) (pops := []) (pops' := [])
      (st := (BitVec.ofNat 32 (basePc + 14), none, .pure)) (by
        simp only [execMini4, mini4MemAccess, evalBinOp4, getSReg, setSReg_a3', cm1, cm2,
          show cMid1.regs.get .a4 = BitVec.ofNat 32 sh' from rfl,
          show BioRegs.get cMid1.regs .x0 = 0#32 from rfl, BitVec.zero_add,
          bv32_ofNat_add (by omega : basePc + 14 + 2 < 2 ^ 32)])
    have hm3e := stepMini4_exec hm3 hm2e.2.1 hm2e.2.2.1 hm2e.2.2.2.1 rfl trivial
      (c' := cm3) (im' := im1) (pops := []) (pops' := [])
      (st := (BitVec.ofNat 32 (basePc + 16), none, .pure)) (by
        simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a3', cm2, cm3,
          show ({ cMid1.regs with X13 := BitVec.ofNat 32 sh' } : BioRegs).get .a3 =
            BitVec.ofNat 32 sh' from rfl,
          hadd7', bv32_ofNat_add (by omega : basePc + 16 + 2 < 2 ^ 32)])
    have hm4e := stepMini4_exec hm4 hm3e.2.1 hm3e.2.2.1 hm3e.2.2.2.1 rfl trivial
      (c' := cm4) (im' := im1) (pops := []) (pops' := [])
      (st := (BitVec.ofNat 32 (basePc + 18), none, .pure)) (by
        simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a5', cm3, cm4,
          show (21 : Int64).toBitVec.setWidth 32 = 21#32 from rfl,
          bv32_ofNat_add (by omega : basePc + 18 + 2 < 2 ^ 32)]
        rfl)
    have htgt := bv32_add_i64_6 (a := basePc + 20) (by omega) (by omega)
    have hfall := bv32_add_const_even (a := basePc + 20) (k := 4) (by omega) (by omega)
    rcases hshOk with rfl | rfl | rfl
    · have hbr := coreObsIoExec_branch hblt2
        (P := fun c im => c = cm4 ∧ im = im1) (Q := fun c im => c = cMid2 ∧ im = im1)
        (fun cx imx ⟨hcx, himx⟩ => by
          subst hcx himx
          have hc : evalBrCond 2 (getSReg cm4 .a3) (getSReg cm4 .a5) = true := rfl
          refine ⟨hload1, rfl, hnt, hnp, ?_, rfl⟩
          rw [hc]; simp only [↓reduceIte, htgt]; rfl)
      have hc := (((hm1e.1.trans hm2e.1).trans hm3e.1).trans hm4e.1).trans hbr
      simpa only [List.cons_append, List.nil_append, List.append_nil, sh', nextBank,
        show (0 + 7 < 21) ↔ True by decide, show (7 + 7 < 21) ↔ True by decide, ↓reduceIte] using hc
    · let cm5 := { cm4 with pc := BitVec.ofNat 32 (basePc + 24) }
      have hbr := coreObsIoExec_branch hblt2
        (P := fun c im => c = cm4 ∧ im = im1) (Q := fun c im => c = cm5 ∧ im = im1)
        (fun cx imx ⟨hcx, himx⟩ => by
          subst hcx himx
          have hc : evalBrCond 2 (getSReg cm4 .a3) (getSReg cm4 .a5) = false := rfl
          refine ⟨hload1, rfl, hnt, hnp, ?_, rfl⟩
          rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte, hfall]; rfl)
      have hz := stepMini4_exec hzero2 hload1 hnt hnp (c := cm5) rfl trivial
        (c' := cMid2) (im' := im1) (pops := []) (pops' := [])
        (st := (BitVec.ofNat 32 (basePc + 24), none, .pure)) (by
          simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a3', cm5, cMid2, cm4,
            cMid1, sh', sh'', nextBank, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
            bv32_ofNat_add (by omega : basePc + 24 + 2 < 2 ^ 32)]
          rfl)
      have hc := ((((hm1e.1.trans hm2e.1).trans hm3e.1).trans hm4e.1).trans hbr).trans hz.1
      simpa only [List.cons_append, List.nil_append, sh', nextBank,
        show (7 + 7 < 21) ↔ True by decide, show ¬(14 + 7 < 21) by decide, ↓reduceIte] using hc
    · have hbr := coreObsIoExec_branch hblt2
        (P := fun c im => c = cm4 ∧ im = im1) (Q := fun c im => c = cMid2 ∧ im = im1)
        (fun cx imx ⟨hcx, himx⟩ => by
          subst hcx himx
          have hc : evalBrCond 2 (getSReg cm4 .a3) (getSReg cm4 .a5) = true := rfl
          refine ⟨hload1, rfl, hnt, hnp, ?_, rfl⟩
          rw [hc]; simp only [↓reduceIte, htgt]; rfl)
      have hc := (((hm1e.1.trans hm2e.1).trans hm3e.1).trans hm4e.1).trans hbr
      simpa only [List.cons_append, List.nil_append, List.append_nil, sh', nextBank,
        show ¬(14 + 7 < 21) by decide, show (0 + 7 < 21) ↔ True by decide, ↓reduceIte] using hc
  have hsllFe : evalBinOp4 .sll 0xfe#32 (BitVec.ofNat 32 sh'') = 0xfe#32 <<< sh'' := by
    rcases hshOk with rfl | rfl | rfl <;> rfl
  have hsll2 : evalBinOp4 .sll 2#32 (BitVec.ofNat 32 sh') = 2#32 <<< sh' := by
    rcases hshOk with rfl | rfl | rfl <;> rfl
  let cp1 :=
    { cMid2 with
      pc := BitVec.ofNat 32 (basePc + 30),
      regs := { cMid2.regs with X15 := 127#32 } }
  let cp2 :=
    { cMid2 with
      pc := BitVec.ofNat 32 (basePc + 32),
      regs := { cMid2.regs with X15 := 0xfe#32 } }
  let cp3 :=
    { cMid2 with
      pc := BitVec.ofNat 32 (basePc + 36),
      regs := { cMid2.regs with X15 := 0xfe#32 <<< sh'' } }
  let cp4 := { cp3 with pc := BitVec.ofNat 32 (basePc + 38) }
  let cp5 :=
    { cMid2 with
      pc := BitVec.ofNat 32 (basePc + 40),
      regs := { cMid2.regs with X15 := 2#32 } }
  let cp6 :=
    { cMid2 with
      pc := BitVec.ofNat 32 (basePc + 44),
      regs := { cMid2.regs with X15 := 2#32 <<< sh' } }
  let cp7 := { cp6 with pc := BitVec.ofNat 32 (basePc + 46) }
  have hp1e := stepMini4_exec hp1 hload1 hnt hnp (c := cMid2) rfl trivial
    (c' := cp1) (im' := im1) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 (basePc + 26), none, .pure)) (by
      simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a5', cMid2, cp1,
        show (127 : Int64).toBitVec.setWidth 32 = 127#32 from rfl,
        bv32_ofNat_add (by omega : basePc + 26 + 4 < 2 ^ 32)]
      rfl)
  have hp2e := stepMini4_exec hp2 hp1e.2.1 hp1e.2.2.1 hp1e.2.2.2.1 rfl trivial
    (c' := cp2) (im' := im1) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 (basePc + 30), none, .pure)) (by
      simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a5', cp1, cp2,
        show ({ cMid2.regs with X15 := 127#32 } : BioRegs).get .a5 = 127#32 from rfl,
        show (127#32 : BitVec 32) <<< (1 : Int64).toBitVec.toNat = 0xfe#32 from rfl,
        bv32_ofNat_add (by omega : basePc + 30 + 2 < 2 ^ 32)])
  have hp3e := stepMini4_exec hp3 hp2e.2.1 hp2e.2.2.1 hp2e.2.2.2.1 rfl trivial
    (c' := cp3) (im' := im1) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 (basePc + 32), none, .pure)) (by
      simp only [execMini4, mini4MemAccess, getSReg, setSReg_a5', cp2, cp3,
        show ({ cMid2.regs with X15 := 0xfe#32 } : BioRegs).get .a5 = 0xfe#32 from rfl,
        show ({ cMid2.regs with X15 := 0xfe#32 } : BioRegs).get .a3 = BitVec.ofNat 32 sh'' from rfl,
        hsllFe, bv32_ofNat_add (by omega : basePc + 32 + 4 < 2 ^ 32)])
  have hp4e := stepMini4_exec hp4 hp3e.2.1 hp3e.2.2.1 hp3e.2.2.2.1 rfl trivial
    (c' := cp4) (im' := im1) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 (basePc + 36), none, .evClr ((0xfe#32 <<< sh'').setWidth 24))) (by
      simp only [execMini4, mini4MemAccess, cp3, cp4,
        show getSReg cp3 .a5 = 0xfe#32 <<< sh'' from rfl,
        bv32_ofNat_add (by omega : basePc + 36 + 2 < 2 ^ 32)])
  have hp5e := stepMini4_exec hp5 hp4e.2.1 hp4e.2.2.1 hp4e.2.2.2.1 rfl trivial
    (c' := cp5) (im' := im1) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 (basePc + 38), none, .pure)) (by
      simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a5', cp4, cp5, cp3,
        show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl,
        bv32_ofNat_add (by omega : basePc + 38 + 2 < 2 ^ 32)]
      rfl)
  have hp6e := stepMini4_exec hp6 hp5e.2.1 hp5e.2.2.1 hp5e.2.2.2.1 rfl trivial
    (c' := cp6) (im' := im1) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 (basePc + 40), none, .pure)) (by
      simp only [execMini4, mini4MemAccess, getSReg, setSReg_a5', cp5, cp6,
        show ({ cMid2.regs with X15 := 2#32 } : BioRegs).get .a5 = 2#32 from rfl,
        show ({ cMid2.regs with X15 := 2#32 } : BioRegs).get .a4 = BitVec.ofNat 32 sh' from rfl,
        hsll2, bv32_ofNat_add (by omega : basePc + 40 + 4 < 2 ^ 32)])
  have hp7e := stepMini4_exec hp7 hp6e.2.1 hp6e.2.2.1 hp6e.2.2.2.1 rfl trivial
    (c' := cp7) (im' := im1) (pops := []) (pops' := [])
    (st := (BitVec.ofNat 32 (basePc + 44), none, .evSet ((2#32 <<< sh').setWidth 24))) (by
      simp only [execMini4, mini4MemAccess, cp6, cp7,
        show getSReg cp6 .a5 = 2#32 <<< sh' from rfl,
        bv32_ofNat_add (by omega : basePc + 44 + 2 < 2 ^ 32)])
  have hpres7 : RegsPreservedExcept c₀ cp7 [.a3, .a4, .a5] :=
    regsPreserved_set_a3_a4_a5 c₀ (BitVec.ofNat 32 (basePc + 46))
      (BitVec.ofNat 32 sh'') (BitVec.ofNat 32 sh') (2#32 <<< sh') c₀.eventMask
  have hstepR := coreObsIoExec_ret hret
    (P := fun cx imx => cx = cp7 ∧ imx = im1)
    (Q := fun c' im' =>
      coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4, .a5] ∧
      im'.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 sh' ∧
      imemAgreeOutside im₀ im' (sp0.toNat / 4) (sp0.toNat / 4 + 1))
    (fun cx imx ⟨hcx, himx⟩ => by
      subst hcx himx
      have hra7 : cp7.regs.X1 = ra :=
        (hpres7 .ra (by decide) (by simp only [Reg.ra, Reg.a3, Reg.a4, Reg.a5, List.mem_cons,
          List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true])).trans hra
      exact ⟨hload1, rfl, hnt, hnp, hload1, hnt, hnp, by rw [hra7], hpres7, hshRead, hag1⟩)
  have hpart3 := ((((((hp1e.1.trans hp2e.1).trans hp3e.1).trans hp4e.1).trans hp5e.1).trans
    hp6e.1).trans hp7e.1).trans hstepR
  have hall := (hpart1.trans hpart2).trans hpart3
  simpa only [c3AdvSetATrace, List.cons_append, List.nil_append, List.append_assoc] using hall

/-! ## 4. Concrete Certified Wrappers for All 4 Cores -/

/-- Bundled binary decode certificate for `DEF_PUSH8`. -/
abbrev Push8Cert (cid : CoreId) (fid : FifoId) (basePc : Nat) : Prop :=
  decodeMini4At cid basePc = some (.imm .addi .a3 .x0 4, 2) ∧
  decodeSLBlock4 cid (basePc + 2) 6 = some (push8BodyOps basePc fid) ∧
  checkBranchAt cid (basePc + 14) 1 .a3 .x0 (-12) 2 = true ∧
  checkRetAt cid (basePc + 16) 2 = true ∧
  basePc + 18 < 0x1000 ∧ basePc % 2 = 0

/-- Bundled binary decode certificate for `DEF_POP8`. -/
abbrev Pop8Cert (cid : CoreId) (fid : FifoId) (basePc : Nat) : Prop :=
  decodeMini4At cid basePc = some (.imm .addi .a3 .x0 4, 2) ∧
  decodeSLBlock4 cid (basePc + 2) 6 = some (pop8BodyOps basePc fid) ∧
  checkBranchAt cid (basePc + 14) 1 .a3 .x0 (-12) 2 = true ∧
  checkRetAt cid (basePc + 16) 2 = true ∧
  basePc + 18 < 0x1000 ∧ basePc % 2 = 0

/-- Bundled binary decode certificate for `ev_wait`. -/
abbrev EvWaitCert (cid : CoreId) (basePc : Nat) (shOff : Int64) : Prop :=
  decodeSLBlock4 cid basePc 3 = some
    [(basePc, .lw .a4 .sp shOff, 2), (basePc + 2, .bin .sll .a3 .a3 .a4, 4),
     (basePc + 6, .bin .add .x27 .x0 .a3, 2)] ∧
  checkEvWaitAt cid (basePc + 8) .a3 2 = true ∧
  checkRetAt cid (basePc + 10) 2 = true ∧
  basePc + 12 < 0x1000 ∧ basePc % 2 = 0

/-- Bundled binary decode certificate for `ev_set`. -/
abbrev EvSetCert (cid : CoreId) (basePc : Nat) : Prop :=
  decodeSLBlock4 cid basePc 3 = some
    [(basePc, .lw .a4 .sp 0, 2), (basePc + 2, .bin .sll .a3 .a3 .a4, 4),
     (basePc + 6, .evSet .a3, 2)] ∧
  checkRetAt cid (basePc + 8) 2 = true ∧
  basePc + 10 < 0x1000

/-- Bundled binary decode certificate for `ev_adv_wait_a`. -/
abbrev EvAdvWaitACert (cid : CoreId) (basePc : Nat) (shOff : Int64) : Prop :=
  decodeSLBlock4 cid basePc 3 = some
    [(basePc, .lw .a4 .sp shOff, 2), (basePc + 2, .imm .addi .a4 .a4 7, 2),
     (basePc + 4, .imm .addi .a5 .x0 21, 2)] ∧
  checkBranchAt cid (basePc + 6) 2 .a4 .a5 6 4 = true ∧
  decodeMini4At cid (basePc + 10) = some (.imm .addi .a4 .x0 0, 2) ∧
  decodeSLBlock4 cid (basePc + 12) 4 = some
    [(basePc + 12, .sw .a4 .sp shOff, 2), (basePc + 14, .imm .addi .a3 .x0 2, 2),
     (basePc + 16, .bin .sll .a3 .a3 .a4, 4), (basePc + 20, .bin .add .x27 .x0 .a3, 2)] ∧
  checkEvWaitAt cid (basePc + 22) .a3 2 = true ∧
  checkRetAt cid (basePc + 24) 2 = true ∧
  basePc + 26 < 0x1000 ∧ basePc % 2 = 0

theorem push8_of_cert {cid : CoreId} {fid : FifoId} {basePc : Nat}
    (hc : Push8Cert cid fid basePc) {c₀ : BioCoreState} {im₀ : Imem} {ptr ra : BitVec 32}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 basePc) (ha0 : c₀.regs.get .a0 = ptr)
    (hra : c₀.regs.get .ra = ra) (hptr : isLocalWordAddr ptr ∧ ptr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec cid (push8Trace basePc fid ptr (imemReadWords im₀ ptr 8))
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a0, .a3, .a4]) :=
  push8_exec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 hload hnt hnp hpc ha0 hra
    hptr

theorem pop8_of_cert {cid : CoreId} {fid : FifoId} {basePc : Nat}
    (hc : Pop8Cert cid fid basePc) {c₀ : BioCoreState} {im₀ : Imem} {ptr ra : BitVec 32}
    {ws : List (BitVec 32)}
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
        imemAgreeOutside im₀ im' (ptr.toNat / 4) (ptr.toNat / 4 + 8)) :=
  pop8_exec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 hload hnt hnp hpc ha0 hra hws
    hptr

theorem evWait_of_cert {cid : CoreId} {basePc : Nat} {shOff : Int64}
    (hc : EvWaitCert cid basePc shOff) {c₀ : BioCoreState} {im₀ : Imem}
    {sp0 evConst ra : BitVec 32} {sh : Nat}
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
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4]) :=
  evWait_exec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hload hnt hnp hpc hsp ha3 hra hshAl hshVal
    hshLt hmaskNz

theorem evSet_of_cert {cid : CoreId} {basePc : Nat}
    (hc : EvSetCert cid basePc) {c₀ : BioCoreState} {im₀ : Imem}
    {sp0 evConst ra : BitVec 32} {sh : Nat}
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
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4]) :=
  evSet_exec hc.1 hc.2.1 hc.2.2 hload hnt hnp hpc hsp ha3 hra hshAl hshVal hshLt

theorem evAdvWaitA_of_cert {cid : CoreId} {basePc : Nat} {shOff : Int64}
    (hc : EvAdvWaitACert cid basePc shOff) {c₀ : BioCoreState} {im₀ : Imem}
    {sp0 ra : BitVec 32} {sh : Nat}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = BitVec.ofNat 32 basePc) (hsp : c₀.regs.get .sp = sp0)
    (hra : c₀.regs.get .ra = ra)
    (hshStk : isCoreStackAddr cid (sp0 + shOff.toBitVec.setWidth 32))
    (hshVal : im₀.readWord (BitVec.ofNat 10 ((sp0 + shOff.toBitVec.setWidth 32).toNat / 4)) =
      BitVec.ofNat 32 sh)
    (hshOk : sh = 0 ∨ sh = 7 ∨ sh = 14) :
    CoreObsIoExec cid (evAdvWaitATrace basePc (sp0 + shOff.toBitVec.setWidth 32) sh)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4, .a5] ∧
        im'.readWord (BitVec.ofNat 10 ((sp0 + shOff.toBitVec.setWidth 32).toNat / 4)) =
          BitVec.ofNat 32 (nextBank sh) ∧
        imemAgreeOutside im₀ im' ((sp0 + shOff.toBitVec.setWidth 32).toNat / 4)
          ((sp0 + shOff.toBitVec.setWidth 32).toNat / 4 + 1)) :=
  evAdvWaitA_exec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1
    hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2 hload hnt hnp hpc hsp hra hshStk hshVal hshOk

-- All 31 kernel-verified binary decode certificates
theorem c0_push8_f0_cert : Push8Cert 0 0 0x03e0 := by decide +kernel
theorem c0_push8_f2_cert : Push8Cert 0 2 0x03f4 := by decide +kernel
theorem c0_pop8_f0_cert : Pop8Cert 0 0 0x0408 := by decide +kernel
theorem c0_pop8_f1_cert : Pop8Cert 0 1 0x041c := by decide +kernel
theorem c0_pop8_f2_cert : Pop8Cert 0 2 0x0430 := by decide +kernel
theorem c0_pop8_f3_cert : Pop8Cert 0 3 0x0444 := by decide +kernel
theorem c0_evWait_cert : EvWaitCert 0 0x0458 0 := by decide +kernel
theorem c0_evAdvWaitA_cert : EvAdvWaitACert 0 0x0464 0 := by decide +kernel

theorem c1_push8_f1_cert : Push8Cert 1 1 0x036c := by decide +kernel
theorem c1_push8_f2_cert : Push8Cert 1 2 0x0380 := by decide +kernel
theorem c1_pop8_f0_cert : Pop8Cert 1 0 0x0394 := by decide +kernel
theorem c1_pop8_f2_cert : Pop8Cert 1 2 0x03a8 := by decide +kernel
theorem c1_pop8_f3_cert : Pop8Cert 1 3 0x03bc := by decide +kernel
theorem c1_evWait_cert : EvWaitCert 1 0x03d0 0 := by decide +kernel
theorem c1_evSet_cert : EvSetCert 1 0x03dc := by decide +kernel
theorem c1_evAdvWaitA_cert : EvAdvWaitACert 1 0x03e8 0 := by decide +kernel

theorem c2_push8_f1_cert : Push8Cert 2 1 0x01b0 := by decide +kernel
theorem c2_push8_f2_cert : Push8Cert 2 2 0x01c4 := by decide +kernel
theorem c2_pop8_f2_cert : Pop8Cert 2 2 0x01d8 := by decide +kernel
theorem c2_pop8_f3_cert : Pop8Cert 2 3 0x01ec := by decide +kernel
theorem c2_evWait_cert : EvWaitCert 2 0x0200 96 := by decide +kernel
theorem c2_evAdvWaitA_cert : EvAdvWaitACert 2 0x020c 96 := by decide +kernel

theorem c3_push8_f0_cert : Push8Cert 3 0 0x036c := by decide +kernel
theorem c3_push8_f1_cert : Push8Cert 3 1 0x0380 := by decide +kernel
theorem c3_push8_f2_cert : Push8Cert 3 2 0x0394 := by decide +kernel
theorem c3_push8_f3_cert : Push8Cert 3 3 0x03a8 := by decide +kernel
theorem c3_pop8_f1_cert : Pop8Cert 3 1 0x03bc := by decide +kernel
theorem c3_pop8_f2_cert : Pop8Cert 3 2 0x03d0 := by decide +kernel
theorem c3_evWait_cert : EvWaitCert 3 0x03e4 0 := by decide +kernel
theorem c3_evSet_cert : EvSetCert 3 0x03f0 := by decide +kernel

private theorem c3_advSetA_cert :
    decodeSLBlock4 3 0x03fc 3 = some
      [(0x03fc, .lw .a4 .sp 0, 2), (0x03fc + 2, .imm .addi .a4 .a4 7, 2),
       (0x03fc + 4, .imm .addi .a5 .x0 21, 2)] ∧
    checkBranchAt 3 (0x03fc + 6) 2 .a4 .a5 6 4 = true ∧
    decodeMini4At 3 (0x03fc + 10) = some (.imm .addi .a4 .x0 0, 2) ∧
    decodeSLBlock4 3 (0x03fc + 12) 4 = some
      [(0x03fc + 12, .sw .a4 .sp 0, 2), (0x03fc + 14, .bin .add .a3 .x0 .a4, 2),
       (0x03fc + 16, .imm .addi .a3 .a3 7, 2), (0x03fc + 18, .imm .addi .a5 .x0 21, 2)] ∧
    checkBranchAt 3 (0x03fc + 20) 2 .a3 .a5 6 4 = true ∧
    decodeMini4At 3 (0x03fc + 24) = some (.imm .addi .a3 .x0 0, 2) ∧
    decodeSLBlock4 3 (0x03fc + 26) 7 = some
      [(0x03fc + 26, .imm .addi .a5 .x0 127, 4), (0x03fc + 30, .imm .slli .a5 .a5 1, 2),
       (0x03fc + 32, .bin .sll .a5 .a5 .a3, 4), (0x03fc + 36, .evClr .a5, 2),
       (0x03fc + 38, .imm .addi .a5 .x0 2, 2), (0x03fc + 40, .bin .sll .a5 .a5 .a4, 4),
       (0x03fc + 44, .evSet .a5, 2)] ∧
    checkRetAt 3 (0x03fc + 46) 2 = true := by decide +kernel

theorem c3AdvSetA_c3_exec {c₀ : BioCoreState} {im₀ : Imem} {sp0 ra : BitVec 32} {sh : Nat}
    (hload : coreImemLoaded 3 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x03fc#32) (hsp : c₀.regs.get .sp = sp0) (hra : c₀.regs.get .ra = ra)
    (hshStk : isCoreStackAddr 3 sp0)
    (hshVal : im₀.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 sh)
    (hshOk : sh = 0 ∨ sh = 7 ∨ sh = 14) :
    CoreObsIoExec 3 (c3AdvSetATrace 0x03fc sp0 sh)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4, .a5] ∧
        im'.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 (nextBank sh) ∧
        imemAgreeOutside im₀ im' (sp0.toNat / 4) (sp0.toNat / 4 + 1)) :=
  c3AdvSetA_exec c3_advSetA_cert.1 c3_advSetA_cert.2.1 c3_advSetA_cert.2.2.1
    c3_advSetA_cert.2.2.2.1 c3_advSetA_cert.2.2.2.2.1 c3_advSetA_cert.2.2.2.2.2.1
    c3_advSetA_cert.2.2.2.2.2.2.1 c3_advSetA_cert.2.2.2.2.2.2.2 (by decide) (by decide)
    hload hnt hnp hpc hsp hra hshStk hshVal hshOk

/-! ## 5. `sync_all_c1` (`c1@0x0404`) & `sync_all_c3` (`c3@0x042c`) -/

private theorem syncAllC1_cert :
    decodeSLBlock4 1 0x0404 2 = some
      [(0x0404, .sw .ra .sp 24, 2), (0x0406, .imm .addi .a3 .x0 64, 4)] ∧
    checkJalAt 1 0x040a .ra (-58) 2 = true ∧
    decodeMini4At 1 0x040c = some (.imm .addi .a3 .x0 128, 4) ∧
    checkJalAt 1 0x0410 .ra (-52) 2 = true ∧
    decodeMini4At 1 0x0412 = some (.lw .ra .sp 24, 2) ∧
    checkJalAt 1 0x0414 .x0 (-44) 2 = true := by decide +kernel

def syncAllC1Trace (sp0 : BitVec 32) (sh : Nat) : List CoreStepSpec :=
  [(0x0404#32, some (true, sp0 + 24#32, 4), .pure),
   (0x0406#32, none, .pure),
   (0x040a#32, none, .pure)] ++
  evWaitTrace 0x03d0 sp0 (64#32 <<< sh) ++
  [(0x040c#32, none, .pure),
   (0x0410#32, none, .pure)] ++
  evSetTrace 0x03dc sp0 ((128#32 <<< sh).setWidth 24) ++
  [(0x0412#32, some (false, sp0 + 24#32, 4), .pure),
   (0x0414#32, none, .pure)] ++
  evAdvWaitATrace 0x03e8 sp0 sh

theorem syncAllC1_exec {c₀ : BioCoreState} {im₀ : Imem} {sp0 ra : BitVec 32} {sh : Nat}
    (hload : coreImemLoaded 1 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0404#32) (hsp : c₀.regs.get .sp = sp0) (hra : c₀.regs.get .ra = ra)
    (hshStk : isCoreStackAddr 1 sp0) (hraStk : isCoreStackAddr 1 (sp0 + 24#32))
    (hshVal : im₀.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 sh)
    (hshOk : sh = 0 ∨ sh = 7 ∨ sh = 14) :
    CoreObsIoExec 1 (syncAllC1Trace sp0 sh)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 1 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4, .a5] ∧
        im'.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 (nextBank sh) ∧
        imemAgreeOutside im₀ im' (sp0.toNat / 4) (sp0.toNat / 4 + 7)) := by
  rcases decodeSLBlock4_cons_split syncAllC1_cert.1 with ⟨hd1, hb1⟩
  rcases decodeSLBlock4_cons_split hb1 with ⟨hd2, _⟩
  have h24 : sp0 + (24 : Int64).toBitVec.setWidth 32 = sp0 + 24#32 := rfl
  have h0 : sp0 + (0 : Int64).toBitVec.setWidth 32 = sp0 := by
    rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  have hsp24 : (sp0 + 24#32).toNat = sp0.toNat + 24 :=
    bv32_add_const_toNat (by have := hraStk.2.1; have := hshStk.2.1; omega)
  let im1 := im₀.writeWord ((sp0 + 24#32).extractLsb' 2 10) ra
  have hshVal1 : im1.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 sh := by
    unfold im1
    rw [extractLsb_wordIdx hraStk.2.1, imemReadWord_writeWord_ne _ (by
      intro h; have h1 := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by have := hraStk.2.1; omega),
        Nat.mod_eq_of_lt (by have := hshStk.2.1; omega)] at h1; omega), hshVal]
  have hraRead1 : im1.readWord (BitVec.ofNat 10 ((sp0 + 24#32).toNat / 4)) = ra := by
    unfold im1; rw [extractLsb_wordIdx hraStk.2.1, imemReadWord_writeWord_same]
  have hag1 : imemAgreeOutside im₀ im1 (sp0.toNat / 4) (sp0.toNat / 4 + 7) :=
    imemAgreeOutside_writeWord_in hraStk.2.1 (by omega)
  let c1 := { c₀ with pc := 0x0406#32 }
  let c2 := { c₀ with pc := 0x040a#32, regs := { c₀.regs with X13 := 64#32 } }
  let c3 := { c2 with pc := 0x03d0#32, regs := { c2.regs with X1 := 0x040c#32 } }
  have hs1 := stepMini4_exec hd1 hload hnt hnp hpc
    (by simp only [Mini4Pre, getSReg, hsp, h24]; exact hraStk)
    (c' := c1) (im' := im1) (pops := []) (pops' := [])
    (st := (0x0404#32, some (true, sp0 + 24#32, 4), .pure)) (by
      simp only [execMini4, mini4MemAccess, getSReg, hsp, hra, h24, hpc, c1, im1]
      rfl)
  have hs2 := stepMini4_exec hd2 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 rfl trivial
    (c' := c2) (im' := im1) (pops := []) (pops' := [])
    (st := (0x0406#32, none, .pure)) (by
      simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg, c1, c2,
        show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl]
      rfl)
  have hj1 := coreObsIoExec_jal syncAllC1_cert.2.1
    (P := fun c im => c = c2 ∧ im = im1) (Q := fun c im => c = c3 ∧ im = im1)
    (fun cx imx ⟨hcx, himx⟩ => by
      subst hcx himx
      refine ⟨hs2.2.1, rfl, hnt, hnp, ?_, rfl⟩
      have h1 : (0x040a#32 + (-58 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = 0x03d0#32 := rfl
      rw [h1]; rfl)
  have hshLt : sh < 32 := by rcases hshOk with rfl | rfl | rfl <;> decide
  have hm64 : (64#32 <<< sh) ≠ 0#32 := by rcases hshOk with rfl | rfl | rfl <;> decide
  have hpres3 : RegsPreservedExcept c₀ c3 [.ra, .a3, .a4, .a5] :=
    regsPreservedExcept_trans
      (regsPreserved_set_a3' c₀ 0x040a#32 64#32 [.ra, .a3, .a4,
        .a5] (by simp only [List.mem_cons, true_or, or_true]))
      (regsPreserved_set_ra c2 0x03d0#32 0x040c#32 [.ra, .a3, .a4,
        .a5] (by simp only [List.mem_cons, true_or]))
      (fun _ h => h) (fun _ h => h)
  have hw := evWait_of_cert c1_evWait_cert hs2.2.1 hnt hnp (c₀ := c3) (im₀ := im1) (sp0 := sp0)
    (evConst := 64#32) (ra := 0x040c#32) (sh := sh) rfl hsp rfl rfl
    (by rw [h0]; exact ⟨hshStk.2.1, hshStk.2.2⟩) (by rw [h0]; exact hshVal1) hshLt hm64
  rw [h0] at hw
  have hstepMid : CoreObsIoExec 1
      ([(0x040c#32, none, .pure), (0x0410#32, none, .pure)] ++
       evSetTrace 0x03dc sp0 ((128#32 <<< sh).setWidth 24) ++
       [(0x0412#32, some (false, sp0 + 24#32, 4), .pure), (0x0414#32, none, .pure)] ++
       evAdvWaitATrace 0x03e8 sp0 sh)
      (fun c' im' =>
        im' = im1 ∧ coreImemLoaded 1 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x040c#32 &&& ~~~1#32 ∧ RegsPreservedExcept c3 c' [.a3, .a4])
      (fun c' im' =>
        coreImemLoaded 1 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4, .a5] ∧
        im'.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 (nextBank sh) ∧
        imemAgreeOutside im₀ im' (sp0.toNat / 4) (sp0.toNat / 4 + 7)) := by
    refine CoreObsIoExec.bind_state fun c4 im4 h_pt => ?_
    rcases h_pt with ⟨him4, hld4, hnt4, hnp4, hpc4, hpres4⟩
    subst him4
    have hpc4' : c4.pc = 0x040c#32 := hpc4
    have hsp4 : c4.regs.get .sp = sp0 := (hpres4 .sp (by decide) (by simp only [Reg.sp, Reg.a3,
      Reg.a4, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        not_false_eq_true])).trans hsp
    let c5 := { c4 with pc := 0x0410#32, regs := { c4.regs with X13 := 128#32 } }
    let c6 := { c5 with pc := 0x03dc#32, regs := { c5.regs with X1 := 0x0412#32 } }
    have hs5 := stepMini4_exec syncAllC1_cert.2.2.1 hld4 hnt4 hnp4 hpc4' trivial
      (c' := c5) (im' := im1) (pops := []) (pops' := [])
      (st := (0x040c#32, none, .pure)) (by
        simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a3', hpc4', c5,
          show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl]
        rfl)
    have hj2 := coreObsIoExec_jal syncAllC1_cert.2.2.2.1
      (P := fun c im => c = c5 ∧ im = im1) (Q := fun c im => c = c6 ∧ im = im1)
      (fun cx imx ⟨hcx, himx⟩ => by
        subst hcx himx
        refine ⟨hld4, rfl, hnt4, hnp4, ?_, rfl⟩
        have h1 : (0x0410#32 + (-52 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = 0x03dc#32 := rfl
        rw [h1]; rfl)
    have hset := evSet_of_cert c1_evSet_cert hld4 hnt4 hnp4 (c₀ := c6) (im₀ := im1) (sp0 := sp0)
      (evConst := 128#32) (ra := 0x0412#32) (sh := sh) rfl hsp4 rfl rfl ⟨hshStk.2.1, hshStk.2.2⟩
      hshVal1 hshLt
    have hpres06 : RegsPreservedExcept c₀ c6 [.ra, .a3, .a4, .a5] :=
      regsPreservedExcept_trans
        (regsPreservedExcept_trans hpres3 hpres4 (fun _ h => h)
          (fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hr
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hr with rfl | hr
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · cases hr))
        (regsPreservedExcept_trans
          (regsPreserved_set_a3' c4 0x0410#32 128#32 [.ra, .a3, .a4,
            .a5] (by simp only [List.mem_cons, true_or, or_true]))
          (regsPreserved_set_ra c5 0x03dc#32 0x0412#32 [.ra, .a3, .a4,
            .a5] (by simp only [List.mem_cons, true_or]))
          (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    have htail : CoreObsIoExec 1
        ([(0x0412#32, some (false, sp0 + 24#32, 4), .pure), (0x0414#32, none, .pure)] ++
         evAdvWaitATrace 0x03e8 sp0 sh)
        (fun c' im' =>
          im' = im1 ∧ coreImemLoaded 1 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x0412#32 &&& ~~~1#32 ∧ RegsPreservedExcept c6 c' [.a3, .a4])
        (fun c' im' =>
          coreImemLoaded 1 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4, .a5] ∧
          im'.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 (nextBank sh) ∧
          imemAgreeOutside im₀ im' (sp0.toNat / 4) (sp0.toNat / 4 + 7)) := by
      refine CoreObsIoExec.bind_state fun c7 im7 h_pt => ?_
      rcases h_pt with ⟨him7, hld7, hnt7, hnp7, hpc7, hpres7⟩
      subst him7
      have hpc7' : c7.pc = 0x0412#32 := hpc7
      have hsp7 : c7.regs.get .sp = sp0 := (hpres7 .sp (by decide) (by simp only [Reg.sp, Reg.a3,
        Reg.a4, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
          not_false_eq_true])).trans hsp4
      let c8 := { c7 with pc := 0x0414#32, regs := { c7.regs with X1 := ra } }
      let c9 := { c8 with pc := 0x03e8#32 }
      have hs8 := stepMini4_exec syncAllC1_cert.2.2.2.2.1 hld7 hnt7 hnp7 hpc7'
        (by simp only [Mini4Pre, getSReg, hsp7, h24]; exact ⟨hraStk.2.1, hraStk.2.2⟩)
        (c' := c8) (im' := im1) (pops := []) (pops' := [])
        (st := (0x0412#32, some (false, sp0 + 24#32, 4), .pure)) (by
          simp only [execMini4, mini4MemAccess, getSReg, setSReg_ra, hsp7, h24, hpc7',
            extractLsb_wordIdx hraStk.2.1, hraRead1, c8]
          rfl)
      have hj3 := coreObsIoExec_jal syncAllC1_cert.2.2.2.2.2
        (P := fun c im => c = c8 ∧ im = im1) (Q := fun c im => c = c9 ∧ im = im1)
        (fun cx imx ⟨hcx, himx⟩ => by
          subst hcx himx
          refine ⟨hld7, rfl, hnt7, hnp7, ?_, rfl⟩
          have h1 : (0x0414#32 + (-44 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = 0x03e8#32 := rfl
          rw [h1]; rfl)
      have hadv := evAdvWaitA_of_cert c1_evAdvWaitA_cert hld7 hnt7 hnp7 (c₀ := c9) (im₀ := im1)
        (sp0 := sp0) (ra := ra) (sh := sh) rfl hsp7 rfl (by rw [h0]; exact hshStk)
        (by rw [h0]; exact hshVal1) hshOk
      rw [h0] at hadv
      have hpres09 : RegsPreservedExcept c₀ c9 [.a3, .a4, .a5] := fun r hr hni => by
        by_cases hraR : r = .ra
        · subst hraR; exact hra.symm
        · have h1 : c9.regs.get r = c7.regs.get r := by
            cases r <;> first | rfl | exact absurd rfl hraR
          have h2 : c7.regs.get r = c6.regs.get r :=
            hpres7 r hr (fun hm => hni (by
              rcases List.mem_cons.mp hm with rfl | hm
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp hm with rfl | hm
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · cases hm))
          have h3 : c6.regs.get r = c₀.regs.get r :=
            hpres06 r hr (fun hm => by
              rcases List.mem_cons.mp hm with rfl | hm
              · exact hraR rfl
              · exact hni hm)
          exact h1.trans (h2.trans h3)
      have hpostAdv : CoreObsIoExec 1 (evAdvWaitATrace 0x03e8 sp0 sh)
          (fun c im => c = c9 ∧ im = im1)
          (fun c' im' =>
            coreImemLoaded 1 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
            c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4, .a5] ∧
            im'.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 (nextBank sh) ∧
            imemAgreeOutside im₀ im' (sp0.toNat / 4) (sp0.toNat / 4 + 7)) :=
        hadv.conseq (fun _ _ h => h) fun cF imF ⟨hldF, hntF, hnpF, hpcF, hpresF, hshF, hagF⟩ =>
          ⟨hldF, hntF, hnpF, hpcF,
            regsPreservedExcept_trans hpres09 hpresF (fun _ h => h) (fun _ h => h), hshF,
            imemAgreeOutside_trans' hag1 (imemAgreeOutside_mono hagF (Nat.le_refl _) (by omega))⟩
      have hc := (hs8.1.trans hj3).trans hpostAdv
      simpa only [List.cons_append, List.nil_append] using hc
    have hmid := ((hs5.1.trans hj2).trans hset).trans htail
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using hmid
  have hall := (((hs1.1.trans hs2.1).trans hj1).trans hw).trans hstepMid
  simpa only [syncAllC1Trace, List.cons_append, List.nil_append, List.append_assoc] using hall

private theorem syncAllC3_cert :
    decodeSLBlock4 3 0x042c 2 = some
      [(0x042c, .sw .ra .sp 16, 2), (0x042e, .imm .addi .a3 .x0 64, 4)] ∧
    checkJalAt 3 0x0432 .ra (-66) 2 = true ∧
    decodeMini4At 3 0x0434 = some (.imm .addi .a3 .x0 128, 4) ∧
    checkJalAt 3 0x0438 .ra (-84) 2 = true ∧
    decodeMini4At 3 0x043a = some (.lw .ra .sp 16, 2) ∧
    checkJalAt 3 0x043c .x0 (-64) 2 = true := by decide +kernel

def syncAllC3Trace (sp0 : BitVec 32) (sh : Nat) : List CoreStepSpec :=
  [(0x042c#32, some (true, sp0 + 16#32, 4), .pure),
   (0x042e#32, none, .pure),
   (0x0432#32, none, .pure)] ++
  evSetTrace 0x03f0 sp0 ((64#32 <<< sh).setWidth 24) ++
  [(0x0434#32, none, .pure),
   (0x0438#32, none, .pure)] ++
  evWaitTrace 0x03e4 sp0 (128#32 <<< sh) ++
  [(0x043a#32, some (false, sp0 + 16#32, 4), .pure),
   (0x043c#32, none, .pure)] ++
  c3AdvSetATrace 0x03fc sp0 sh

theorem syncAllC3_exec {c₀ : BioCoreState} {im₀ : Imem} {sp0 ra : BitVec 32} {sh : Nat}
    (hload : coreImemLoaded 3 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x042c#32) (hsp : c₀.regs.get .sp = sp0) (hra : c₀.regs.get .ra = ra)
    (hshStk : isCoreStackAddr 3 sp0) (hraStk : isCoreStackAddr 3 (sp0 + 16#32))
    (hshVal : im₀.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 sh)
    (hshOk : sh = 0 ∨ sh = 7 ∨ sh = 14) :
    CoreObsIoExec 3 (syncAllC3Trace sp0 sh)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4, .a5] ∧
        im'.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 (nextBank sh) ∧
        imemAgreeOutside im₀ im' (sp0.toNat / 4) (sp0.toNat / 4 + 5)) := by
  rcases decodeSLBlock4_cons_split syncAllC3_cert.1 with ⟨hd1, hb1⟩
  rcases decodeSLBlock4_cons_split hb1 with ⟨hd2, _⟩
  have h16 : sp0 + (16 : Int64).toBitVec.setWidth 32 = sp0 + 16#32 := rfl
  have h0 : sp0 + (0 : Int64).toBitVec.setWidth 32 = sp0 := by
    rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  have hsp16 : (sp0 + 16#32).toNat = sp0.toNat + 16 :=
    bv32_add_const_toNat (by have := hraStk.2.1; have := hshStk.2.1; omega)
  let im1 := im₀.writeWord ((sp0 + 16#32).extractLsb' 2 10) ra
  have hshVal1 : im1.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 sh := by
    unfold im1
    rw [extractLsb_wordIdx hraStk.2.1, imemReadWord_writeWord_ne _ (by
      intro h; have h1 := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by have := hraStk.2.1; omega),
        Nat.mod_eq_of_lt (by have := hshStk.2.1; omega)] at h1; omega), hshVal]
  have hraRead1 : im1.readWord (BitVec.ofNat 10 ((sp0 + 16#32).toNat / 4)) = ra := by
    unfold im1; rw [extractLsb_wordIdx hraStk.2.1, imemReadWord_writeWord_same]
  have hag1 : imemAgreeOutside im₀ im1 (sp0.toNat / 4) (sp0.toNat / 4 + 5) :=
    imemAgreeOutside_writeWord_in hraStk.2.1 (by omega)
  let c1 := { c₀ with pc := 0x042e#32 }
  let c2 := { c₀ with pc := 0x0432#32, regs := { c₀.regs with X13 := 64#32 } }
  let c3 := { c2 with pc := 0x03f0#32, regs := { c2.regs with X1 := 0x0434#32 } }
  have hs1 := stepMini4_exec hd1 hload hnt hnp hpc
    (by simp only [Mini4Pre, getSReg, hsp, h16]; exact hraStk)
    (c' := c1) (im' := im1) (pops := []) (pops' := [])
    (st := (0x042c#32, some (true, sp0 + 16#32, 4), .pure)) (by
      simp only [execMini4, mini4MemAccess, getSReg, hsp, hra, h16, hpc, c1, im1]
      rfl)
  have hs2 := stepMini4_exec hd2 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 rfl trivial
    (c' := c2) (im' := im1) (pops := []) (pops' := [])
    (st := (0x042e#32, none, .pure)) (by
      simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg, c1, c2,
        show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl]
      rfl)
  have hj1 := coreObsIoExec_jal syncAllC3_cert.2.1
    (P := fun c im => c = c2 ∧ im = im1) (Q := fun c im => c = c3 ∧ im = im1)
    (fun cx imx ⟨hcx, himx⟩ => by
      subst hcx himx
      refine ⟨hs2.2.1, rfl, hnt, hnp, ?_, rfl⟩
      have h1 : (0x0432#32 + (-66 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = 0x03f0#32 := rfl
      rw [h1]; rfl)
  have hshLt : sh < 32 := by rcases hshOk with rfl | rfl | rfl <;> decide
  have hm128 : (128#32 <<< sh) ≠ 0#32 := by rcases hshOk with rfl | rfl | rfl <;> decide
  have hpres3 : RegsPreservedExcept c₀ c3 [.ra, .a3, .a4, .a5] :=
    regsPreservedExcept_trans
      (regsPreserved_set_a3' c₀ 0x0432#32 64#32 [.ra, .a3, .a4,
        .a5] (by simp only [List.mem_cons, true_or, or_true]))
      (regsPreserved_set_ra c2 0x03f0#32 0x0434#32 [.ra, .a3, .a4,
        .a5] (by simp only [List.mem_cons, true_or]))
      (fun _ h => h) (fun _ h => h)
  have hset := evSet_of_cert c3_evSet_cert hs2.2.1 hnt hnp (c₀ := c3) (im₀ := im1) (sp0 := sp0)
    (evConst := 64#32) (ra := 0x0434#32) (sh := sh) rfl hsp rfl rfl
    ⟨hshStk.2.1, hshStk.2.2⟩ hshVal1 hshLt
  have hstepMid : CoreObsIoExec 3
      ([(0x0434#32, none, .pure), (0x0438#32, none, .pure)] ++
       evWaitTrace 0x03e4 sp0 (128#32 <<< sh) ++
       [(0x043a#32, some (false, sp0 + 16#32, 4), .pure), (0x043c#32, none, .pure)] ++
       c3AdvSetATrace 0x03fc sp0 sh)
      (fun c' im' =>
        im' = im1 ∧ coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0434#32 &&& ~~~1#32 ∧ RegsPreservedExcept c3 c' [.a3, .a4])
      (fun c' im' =>
        coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4, .a5] ∧
        im'.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 (nextBank sh) ∧
        imemAgreeOutside im₀ im' (sp0.toNat / 4) (sp0.toNat / 4 + 5)) := by
    refine CoreObsIoExec.bind_state fun c4 im4 h_pt => ?_
    rcases h_pt with ⟨him4, hld4, hnt4, hnp4, hpc4, hpres4⟩
    subst him4
    have hpc4' : c4.pc = 0x0434#32 := hpc4
    have hsp4 : c4.regs.get .sp = sp0 := (hpres4 .sp (by decide) (by simp only [Reg.sp, Reg.a3,
      Reg.a4, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        not_false_eq_true])).trans hsp
    let c5 := { c4 with pc := 0x0438#32, regs := { c4.regs with X13 := 128#32 } }
    let c6 := { c5 with pc := 0x03e4#32, regs := { c5.regs with X1 := 0x043a#32 } }
    have hs5 := stepMini4_exec syncAllC3_cert.2.2.1 hld4 hnt4 hnp4 hpc4' trivial
      (c' := c5) (im' := im1) (pops := []) (pops' := [])
      (st := (0x0434#32, none, .pure)) (by
        simp only [execMini4, mini4MemAccess, evalImmOp4, getSReg, setSReg_a3', hpc4', c5,
          show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl]
        rfl)
    have hj2 := coreObsIoExec_jal syncAllC3_cert.2.2.2.1
      (P := fun c im => c = c5 ∧ im = im1) (Q := fun c im => c = c6 ∧ im = im1)
      (fun cx imx ⟨hcx, himx⟩ => by
        subst hcx himx
        refine ⟨hld4, rfl, hnt4, hnp4, ?_, rfl⟩
        have h1 : (0x0438#32 + (-84 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = 0x03e4#32 := rfl
        rw [h1]; rfl)
    have hw := evWait_of_cert c3_evWait_cert hld4 hnt4 hnp4 (c₀ := c6) (im₀ := im1) (sp0 := sp0)
      (evConst := 128#32) (ra := 0x043a#32) (sh := sh) rfl hsp4 rfl rfl
      (by rw [h0]; exact ⟨hshStk.2.1, hshStk.2.2⟩) (by rw [h0]; exact hshVal1) hshLt hm128
    rw [h0] at hw
    have hpres06 : RegsPreservedExcept c₀ c6 [.ra, .a3, .a4, .a5] :=
      regsPreservedExcept_trans
        (regsPreservedExcept_trans hpres3 hpres4 (fun _ h => h)
          (fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hr
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hr with rfl | hr
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · cases hr))
        (regsPreservedExcept_trans
          (regsPreserved_set_a3' c4 0x0438#32 128#32 [.ra, .a3, .a4,
            .a5] (by simp only [List.mem_cons, true_or, or_true]))
          (regsPreserved_set_ra c5 0x03e4#32 0x043a#32 [.ra, .a3, .a4,
            .a5] (by simp only [List.mem_cons, true_or]))
          (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h)
    have htail : CoreObsIoExec 3
        ([(0x043a#32, some (false, sp0 + 16#32, 4), .pure), (0x043c#32, none, .pure)] ++
         c3AdvSetATrace 0x03fc sp0 sh)
        (fun c' im' =>
          im' = im1 ∧ coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = 0x043a#32 &&& ~~~1#32 ∧ RegsPreservedExcept c6 c' [.a3, .a4])
        (fun c' im' =>
          coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4, .a5] ∧
          im'.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 (nextBank sh) ∧
          imemAgreeOutside im₀ im' (sp0.toNat / 4) (sp0.toNat / 4 + 5)) := by
      refine CoreObsIoExec.bind_state fun c7 im7 h_pt => ?_
      rcases h_pt with ⟨him7, hld7, hnt7, hnp7, hpc7, hpres7⟩
      subst him7
      have hpc7' : c7.pc = 0x043a#32 := hpc7
      have hsp7 : c7.regs.get .sp = sp0 := (hpres7 .sp (by decide) (by simp only [Reg.sp, Reg.a3,
        Reg.a4, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
          not_false_eq_true])).trans hsp4
      let c8 := { c7 with pc := 0x043c#32, regs := { c7.regs with X1 := ra } }
      let c9 := { c8 with pc := 0x03fc#32 }
      have hs8 := stepMini4_exec syncAllC3_cert.2.2.2.2.1 hld7 hnt7 hnp7 hpc7'
        (by simp only [Mini4Pre, getSReg, hsp7, h16]; exact ⟨hraStk.2.1, hraStk.2.2⟩)
        (c' := c8) (im' := im1) (pops := []) (pops' := [])
        (st := (0x043a#32, some (false, sp0 + 16#32, 4), .pure)) (by
          simp only [execMini4, mini4MemAccess, getSReg, setSReg_ra, hsp7, h16, hpc7',
            extractLsb_wordIdx hraStk.2.1, hraRead1, c8]
          rfl)
      have hj3 := coreObsIoExec_jal syncAllC3_cert.2.2.2.2.2
        (P := fun c im => c = c8 ∧ im = im1) (Q := fun c im => c = c9 ∧ im = im1)
        (fun cx imx ⟨hcx, himx⟩ => by
          subst hcx himx
          refine ⟨hld7, rfl, hnt7, hnp7, ?_, rfl⟩
          have h1 : (0x043c#32 + (-64 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = 0x03fc#32 := rfl
          rw [h1]; rfl)
      have hadv := c3AdvSetA_c3_exec hld7 hnt7 hnp7 (c₀ := c9) (im₀ := im1) (sp0 := sp0)
        (ra := ra) (sh := sh) rfl hsp7 rfl hshStk hshVal1 hshOk
      have hpres09 : RegsPreservedExcept c₀ c9 [.a3, .a4, .a5] := fun r hr hni => by
        by_cases hraR : r = .ra
        · subst hraR; exact hra.symm
        · have h1 : c9.regs.get r = c7.regs.get r := by
            cases r <;> first | rfl | exact absurd rfl hraR
          have h2 : c7.regs.get r = c6.regs.get r :=
            hpres7 r hr (fun hm => hni (by
              rcases List.mem_cons.mp hm with rfl | hm
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp hm with rfl | hm
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · cases hm))
          have h3 : c6.regs.get r = c₀.regs.get r :=
            hpres06 r hr (fun hm => by
              rcases List.mem_cons.mp hm with rfl | hm
              · exact hraR rfl
              · exact hni hm)
          exact h1.trans (h2.trans h3)
      have hpostAdv : CoreObsIoExec 3 (c3AdvSetATrace 0x03fc sp0 sh)
          (fun c im => c = c9 ∧ im = im1)
          (fun c' im' =>
            coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
            c'.pc = ra &&& ~~~1#32 ∧ RegsPreservedExcept c₀ c' [.a3, .a4, .a5] ∧
            im'.readWord (BitVec.ofNat 10 (sp0.toNat / 4)) = BitVec.ofNat 32 (nextBank sh) ∧
            imemAgreeOutside im₀ im' (sp0.toNat / 4) (sp0.toNat / 4 + 5)) :=
        hadv.conseq (fun _ _ h => h) fun cF imF ⟨hldF, hntF, hnpF, hpcF, hpresF, hshF, hagF⟩ =>
          ⟨hldF, hntF, hnpF, hpcF,
            regsPreservedExcept_trans hpres09 hpresF (fun _ h => h) (fun _ h => h), hshF,
            imemAgreeOutside_trans' hag1 (imemAgreeOutside_mono hagF (Nat.le_refl _) (by omega))⟩
      have hc := (hs8.1.trans hj3).trans hpostAdv
      simpa only [List.cons_append, List.nil_append] using hc
    have hmid := ((hs5.1.trans hj2).trans hw).trans htail
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using hmid
  have hall := (((hs1.1.trans hs2.1).trans hj1).trans hset).trans hstepMid
  simpa only [syncAllC3Trace, List.cons_append, List.nil_append, List.append_assoc] using hall

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
