/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Spec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoSymV2

/-!
# Machine-Code Verification of Ed25519 / Curve25519 Primitives & Gates in `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CodeProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom universal RV32IMC machine-code
proofs directly over `Boot0Steps` on the exact `93,296`-byte `bao1x-boot0.img` binary:

1. **Universal Machine-Code Proofs of Curve25519 / Ed25519 Leaf & Algebraic Primitives:**
   - `bao1xBoot0_subtle_black_box_correct` (`0x6000_df28`, 5 RV32IMC insns)
   - `bao1xBoot0_fe2625_ct_assign_correct` (`0x6001_1078`, 86 branchless RV32IMC insns)
   - `bao1xBoot0_scalar29_to_bytes_correct` (`0x6000_dff0`, 104 branchless RV32IMC insns)
   - `bao1xBoot0_fe2625_reduce_mod_p25519` (`0x6000_f326`, 178 branchless RV32IMC insns,
     universal `fe2625Val out % p25519 = fe2625Val64 limbs % p25519`)
   - `bao1xBoot0_fe2625_neg_mod_p25519` (`0x6001_0fd0`, 231 `Boot0Steps`, `feNeg`)
   - `bao1xBoot0_fe2625_sub_mod_p25519` (`0x6000_f556`, 252 `Boot0Steps`, `feSub`)
   - `bao1xBoot0_memcmp_correct` (`0x6001_3dd4`, 12 insns, inductive over all `n`)
2. **Universal Machine-Code Proofs of Ed25519 Verification Gates & `COMBOHASH` MMIO:**
   - `bao1xBoot0_scalar_highbit_check_exact` (`InternalSignature::try_from` `0x6001_1c42`)
   - `bao1xBoot0_verify_prehashed_gates` (`VerifyingKey::verify_prehashed` `0x6000_6c72`)
   - `bao1xBoot0_verify_strict_gates` (`VerifyingKey::verify_strict` `0x6001_3816`)
   - `bao1xBoot0_verify_raw_domain_and_combohash` (`0x6001_2cfe`, M0 MMIO `SFR_OPT2 := 4` +
     `"SigEd25519 no Ed25519 collisions"` `0x6001_4624` + `phflag = 1, s1 = 34`)
   - `bao1xBoot0_is_small_order_calls_exact` (`EdwardsPoint::is_small_order` `0x6001_1ad8`)
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

/-! ## 2. Verified Machine-Code Traces Directly on `bao1x-boot0.img` -/

@[expose] public def PC_SUBTLE_BLACK_BOX  : BitVec 32 := 0x6000_df28#32
@[expose] public def PC_SCALAR29_TO_BYTES : BitVec 32 := 0x6000_dff0#32
@[expose] public def PC_FE2625_REDUCE     : BitVec 32 := 0x6000_f326#32
@[expose] public def PC_FE2625_SUB_ASSIGN : BitVec 32 := 0x6000_f556#32
@[expose] public def PC_FE2625_NEG        : BitVec 32 := 0x6001_0fd0#32
@[expose] public def PC_FE2625_CT_ASSIGN  : BitVec 32 := 0x6001_1078#32
@[expose] public def PC_SIG_TRY_FROM      : BitVec 32 := 0x6001_1c42#32
@[expose] public def PC_VERIFY_RAW        : BitVec 32 := 0x6001_2cfe#32

/-! ### 3-Region V2-Backed Reflective Basic-Block Adapter (`cryptoSymRun`) -/

public abbrev CryptoRegs : Type := CryptoRegsV2

@[expose] public section
structure CryptoSymState where
  pc   : BitVec 32
  regs : CryptoRegsV2
  mem  : CryptoMem
end

@[expose] public def CryptoSymState.toV2 : CryptoSymState → CryptoSymStateV2
  | ⟨pc, regs, mem⟩ => ⟨pc, regs, mem.toV2⟩

@[expose] public def CryptoSymStateV2.toV1 (d0 d1 d2 : CryptoRegion) :
    CryptoSymStateV2 → CryptoSymState
  | ⟨pc, regs, ⟨r0, r1, r2, _, _, _⟩⟩ => ⟨pc, regs, ⟨r0.toV1D d0, r1.toV1D d1, r2.toV1D d2⟩⟩

private theorem CryptoMem.toV2_baseOf (m : CryptoMem) (tag : Nat) :
    m.toV2.baseOf tag = m.baseOf tag := by
  rcases m with ⟨r0, r1, r2⟩
  match tag with
  | 0 => cases r0 <;> rfl
  | 1 => cases r1 <;> rfl
  | 2 => cases r2 <;> rfl
  | 3 | 4 | 5 | _ + 6 => rfl

private theorem RVal.validV2_toV2_iff (m : CryptoMem) (rv : RVal) :
    rv.ValidV2 m.toV2 ↔ rv.Valid m := by
  cases rv with
  | val _ => exact Iff.rfl
  | ptr tag base _ => dsimp only [RVal.ValidV2, RVal.Valid]; rw [CryptoMem.toV2_baseOf]

@[expose] public def CryptoRegsV2.agreesV1 (m : CryptoMem) (cr : CryptoRegsV2)
    (rf : RegFile 32) : Prop :=
  cr.agrees m.toV2 rf

public theorem CryptoRegsV2.ofRegFile_agreesV1 (m : CryptoMem) (rf : RegFile 32) :
    (CryptoRegsV2.ofRegFile rf).agreesV1 m rf :=
  CryptoRegsV2.ofRegFile_agrees m.toV2 rf

@[expose] public def mkCryptoRegs (rf : RegFile 32) (ovs : List (Reg × RVal)) : CryptoRegsV2 :=
  mkCryptoRegsV2 rf ovs

public theorem mkCryptoRegs_agrees (m : CryptoMem) (rf : RegFile 32)
    (ovs : List (Reg × RVal))
    (hOvs : ∀ p ∈ ovs, p.1 ≠ .x0 ∧ rf.get p.1 = p.2.eval ∧ p.2.Valid m) :
    (mkCryptoRegs rf ovs).agreesV1 m rf :=
  mkCryptoRegsV2_agrees m.toV2 rf ovs fun p hp =>
    let ⟨h1, h2, h3⟩ := hOvs p hp
    ⟨h1, h2, (RVal.validV2_toV2_iff m p.2).mpr h3⟩

@[expose] public def CryptoSymState.Matches (cs : CryptoSymState) (frame : Mem 32 → Prop)
    (st : MmioState 32) : Prop :=
  st.mach.pc = pc64 cs.pc ∧
  cs.regs.agreesV1 cs.mem st.mach.data.regs ∧
  cs.mem.Matches frame st.mach.data.dmem

@[expose] public def cryptoSymRun (n : Nat) (cs : CryptoSymState) : Option CryptoSymState :=
  (cryptoSymRunV2 n cs.toV2).map (CryptoSymStateV2.toV1 cs.mem.r0 cs.mem.r1 cs.mem.r2)

private def CryptoRegionV2.isV1 : CryptoRegionV2 → Bool
  | .word .. | .byte .. => true
  | _ => false

private def CryptoRegionV2.isEmpty : CryptoRegionV2 → Bool
  | .empty => true
  | _ => false

private def CryptoMemV2.isV1Compat (m : CryptoMemV2) : Bool :=
  m.r0.isV1 && m.r1.isV1 && m.r2.isV1 && m.r3.isEmpty && m.r4.isEmpty && m.r5.isEmpty

private theorem CryptoRegionV2.eq_empty_of_isEmpty {r : CryptoRegionV2} (h : r.isEmpty = true) :
    r = .empty := by
  cases r <;> first | rfl | cases h

private theorem CryptoMem.toV2_isV1Compat (m : CryptoMem) : m.toV2.isV1Compat = true := by
  rcases m with ⟨r0, r1, r2⟩; cases r0 <;> cases r1 <;> cases r2 <;> rfl

private theorem CryptoMemV2.toV1_toV2_eq {m : CryptoMemV2} (d0 d1 d2 : CryptoRegion)
    (h : m.isV1Compat = true) :
    (CryptoMem.mk (m.r0.toV1D d0) (m.r1.toV1D d1) (m.r2.toV1D d2)).toV2 = m := by
  rcases m with ⟨r0, r1, r2, r3, r4, r5⟩
  unfold CryptoMemV2.isV1Compat at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  have hr0 : (r0.toV1D d0).toV2 = r0 := by cases r0 <;> first | rfl | cases h0
  have hr1 : (r1.toV1D d1).toV2 = r1 := by cases r1 <;> first | rfl | cases h1
  have hr2 : (r2.toV1D d2).toV2 = r2 := by cases r2 <;> first | rfl | cases h2
  rw [CryptoRegionV2.eq_empty_of_isEmpty h3, CryptoRegionV2.eq_empty_of_isEmpty h4,
      CryptoRegionV2.eq_empty_of_isEmpty h5]
  dsimp only [CryptoMem.toV2]; rw [hr0, hr1, hr2]

private theorem CryptoMemV2.get_isV1_or_empty {m : CryptoMemV2} {tag : Nat} {r : CryptoRegionV2}
    (hC : m.isV1Compat = true) (hG : m.get tag = some r) : r.isV1 = true ∨ r = .empty := by
  rcases m with ⟨r0, r1, r2, r3, r4, r5⟩
  unfold CryptoMemV2.isV1Compat at hC
  simp only [Bool.and_eq_true] at hC
  rcases hC with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  match tag with
  | 0 => injection hG with e; subst e; exact Or.inl h0
  | 1 => injection hG with e; subst e; exact Or.inl h1
  | 2 => injection hG with e; subst e; exact Or.inl h2
  | 3 => injection hG with e; subst e; exact Or.inr (CryptoRegionV2.eq_empty_of_isEmpty h3)
  | 4 => injection hG with e; subst e; exact Or.inr (CryptoRegionV2.eq_empty_of_isEmpty h4)
  | 5 => injection hG with e; subst e; exact Or.inr (CryptoRegionV2.eq_empty_of_isEmpty h5)
  | _ + 6 => cases hG

private theorem CryptoMemV2.set_isV1Compat {m : CryptoMemV2} {tag : Nat} {r r' : CryptoRegionV2}
    (hC : m.isV1Compat = true) (hGet : m.get tag = some r)
    (hR : r ≠ .empty) (hR' : r'.isV1 = true) :
    (m.set tag r').isV1Compat = true := by
  rcases m with ⟨r0, r1, r2, r3, r4, r5⟩
  unfold CryptoMemV2.isV1Compat at hC ⊢
  simp only [Bool.and_eq_true] at hC ⊢
  rcases hC with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  match tag with
  | 0 => exact ⟨⟨⟨⟨⟨hR', h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  | 1 => exact ⟨⟨⟨⟨⟨h0, hR'⟩, h2⟩, h3⟩, h4⟩, h5⟩
  | 2 => exact ⟨⟨⟨⟨⟨h0, h1⟩, hR'⟩, h3⟩, h4⟩, h5⟩
  | 3 =>
    injection hGet with e; exact absurd (e.symm.trans (CryptoRegionV2.eq_empty_of_isEmpty h3)) hR
  | 4 =>
    injection hGet with e; exact absurd (e.symm.trans (CryptoRegionV2.eq_empty_of_isEmpty h4)) hR
  | 5 =>
    injection hGet with e; exact absurd (e.symm.trans (CryptoRegionV2.eq_empty_of_isEmpty h5)) hR
  | _ + 6 => exact ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩

private theorem ite_ws_mem_eq {b : Bool} {regs : CryptoRegsV2} {rd : Reg} {v : RVal}
    {npc : BitVec 32} {mem : CryptoMemV2} {cs' : CryptoSymStateV2}
    (h : (if b = true then regs.withSet rd v (fun r' => some ⟨npc, r', mem⟩) else none) =
      some cs') : cs'.mem = mem := by
  cases b with
  | false => cases h
  | true => rw [ite_eq_left rfl, CryptoRegsV2.withSet_eq] at h; injection h with he; subst he; rfl

private theorem ite_store_isV1Compat {b : Bool} {v : RVal} {mem : CryptoMemV2} {tag : Nat}
    {r : CryptoRegionV2} {f : BitVec 32 → CryptoRegionV2} {npc : BitVec 32}
    {regs : CryptoRegsV2} {cs' : CryptoSymStateV2}
    (hC : mem.isV1Compat = true) (hG : mem.get tag = some r) (hR : r ≠ .empty)
    (hF : ∀ x, (f x).isV1 = true)
    (h : (if b = true then
            withVal1 v (fun x => mem.withSet tag (f x) (fun m' => some ⟨npc, regs, m'⟩))
          else none) = some cs') : cs'.mem.isV1Compat = true := by
  cases b with
  | false => cases h
  | true =>
    rw [ite_eq_left rfl] at h
    cases v <;> (
      dsimp only [withVal1] at h
      rw [CryptoMemV2.withSet_eq] at h
      injection h with he; subst he
      exact CryptoMemV2.set_isV1Compat hC hG hR (hF _))

private theorem cryptoSymMemV2_lw_compat {sz : Nat} {rd : Reg} {me : MemExpr}
    {cpc : BitVec 32} {regs : CryptoRegsV2} {mem : CryptoMemV2} {cs' : CryptoSymStateV2}
    (hC : mem.isV1Compat = true)
    (hStep : cryptoSymMemV2 sz (.LW rd me) ⟨cpc, regs, mem⟩ = some cs') :
    cs'.mem.isV1Compat = true := by
  rcases me with ⟨breg, off⟩; cases off <;> try cases hStep
  unfold cryptoSymMemV2 at hStep; dsimp only at hStep
  cases hR : regs.get breg <;> (rw [hR] at hStep; try cases hStep)
  rename_i tag _ _; dsimp only at hStep
  cases hG : mem.get tag <;> (rw [hG] at hStep; try cases hStep)
  rename_i reg; cases reg with
  | word _ _ _ | wordTree _ _ _ _ | rodata _ _ => exact (ite_ws_mem_eq hStep).symm ▸ hC
  | _ => cases hStep

private theorem cryptoSymMemV2_sw_compat {sz : Nat} {rs2 : Reg} {me : MemExpr}
    {cpc : BitVec 32} {regs : CryptoRegsV2} {mem : CryptoMemV2} {cs' : CryptoSymStateV2}
    (hC : mem.isV1Compat = true)
    (hStep : cryptoSymMemV2 sz (.SW rs2 me) ⟨cpc, regs, mem⟩ = some cs') :
    cs'.mem.isV1Compat = true := by
  rcases me with ⟨breg, off⟩; cases off <;> try cases hStep
  unfold cryptoSymMemV2 at hStep; dsimp only at hStep
  cases hR : regs.get breg <;> (rw [hR] at hStep; try cases hStep)
  rename_i tag _ _; dsimp only at hStep
  cases hG : mem.get tag <;> (rw [hG] at hStep; try cases hStep)
  rename_i reg; cases reg with
  | word _ _ _ => exact ite_store_isV1Compat hC hG (fun h => by cases h) (fun _ => rfl) hStep
  | wordTree _ _ _ _ =>
    rcases CryptoMemV2.get_isV1_or_empty hC hG with hV | hE
    · cases hV
    · cases hE
  | _ => cases hStep

private theorem cryptoSymMemV2_lbu_compat {sz : Nat} {rd : Reg} {me : MemExpr}
    {cpc : BitVec 32} {regs : CryptoRegsV2} {mem : CryptoMemV2} {cs' : CryptoSymStateV2}
    (hC : mem.isV1Compat = true)
    (hStep : cryptoSymMemV2 sz (.LBU rd me) ⟨cpc, regs, mem⟩ = some cs') :
    cs'.mem.isV1Compat = true := by
  rcases me with ⟨breg, off⟩; cases off <;> try cases hStep
  unfold cryptoSymMemV2 at hStep; dsimp only at hStep
  cases hR : regs.get breg <;> (rw [hR] at hStep; try cases hStep)
  rename_i tag _ _; dsimp only at hStep
  cases hG : mem.get tag <;> (rw [hG] at hStep; try cases hStep)
  rename_i reg; cases reg with
  | byte _ _ _ | rodata _ _ => exact (ite_ws_mem_eq hStep).symm ▸ hC
  | _ => cases hStep

private theorem cryptoSymMemV2_lb_compat {sz : Nat} {rd : Reg} {me : MemExpr}
    {cpc : BitVec 32} {regs : CryptoRegsV2} {mem : CryptoMemV2} {cs' : CryptoSymStateV2}
    (hC : mem.isV1Compat = true)
    (hStep : cryptoSymMemV2 sz (.LB rd me) ⟨cpc, regs, mem⟩ = some cs') :
    cs'.mem.isV1Compat = true := by
  rcases me with ⟨breg, off⟩; cases off <;> try cases hStep
  unfold cryptoSymMemV2 at hStep; dsimp only at hStep
  cases hR : regs.get breg <;> (rw [hR] at hStep; try cases hStep)
  rename_i tag _ _; dsimp only at hStep
  cases hG : mem.get tag <;> (rw [hG] at hStep; try cases hStep)
  rename_i reg; cases reg with
  | byte _ _ _ | rodata _ _ => exact (ite_ws_mem_eq hStep).symm ▸ hC
  | _ => cases hStep

private theorem cryptoSymMemV2_sb_compat {sz : Nat} {rs2 : Reg} {me : MemExpr}
    {cpc : BitVec 32} {regs : CryptoRegsV2} {mem : CryptoMemV2} {cs' : CryptoSymStateV2}
    (hC : mem.isV1Compat = true)
    (hStep : cryptoSymMemV2 sz (.SB rs2 me) ⟨cpc, regs, mem⟩ = some cs') :
    cs'.mem.isV1Compat = true := by
  rcases me with ⟨breg, off⟩; cases off <;> try cases hStep
  unfold cryptoSymMemV2 at hStep; dsimp only at hStep
  cases hR : regs.get breg <;> (rw [hR] at hStep; try cases hStep)
  rename_i tag _ _; dsimp only at hStep
  cases hG : mem.get tag <;> (rw [hG] at hStep; try cases hStep)
  rename_i reg; cases reg with
  | byte _ _ _ => exact ite_store_isV1Compat hC hG (fun h => by cases h) (fun _ => rfl) hStep
  | _ => cases hStep

private theorem cryptoSymMemV2_isV1Compat {sz : Nat} {op : Operation}
    {cpc : BitVec 32} {regs : CryptoRegsV2} {mem : CryptoMemV2} {cs' : CryptoSymStateV2}
    (hC : mem.isV1Compat = true) (hStep : cryptoSymMemV2 sz op ⟨cpc, regs, mem⟩ = some cs') :
    cs'.mem.isV1Compat = true := by
  cases op with
  | LW _ _ => exact cryptoSymMemV2_lw_compat hC hStep
  | SW _ _ => exact cryptoSymMemV2_sw_compat hC hStep
  | LBU _ _ => exact cryptoSymMemV2_lbu_compat hC hStep
  | LB _ _ => exact cryptoSymMemV2_lb_compat hC hStep
  | SB _ _ => exact cryptoSymMemV2_sb_compat hC hStep
  | _ => cases hStep

private theorem cryptoSymOpV2_isV1Compat {sz : Nat} {op : Operation} {cs cs' : CryptoSymStateV2}
    (hC : cs.mem.isV1Compat = true) (hStep : cryptoSymOpV2 sz op cs = some cs') :
    cs'.mem.isV1Compat = true := by
  rcases cs with ⟨cpc, regs, mem⟩
  unfold cryptoSymOpV2 at hStep
  cases hA : cryptoSymAluV2 sz op ⟨cpc, regs, mem⟩ with
  | some sA =>
    rw [hA] at hStep; injection hStep with hE; subst hE
    exact (cryptoSymAluV2_mem_eq hA).2.symm ▸ hC
  | none =>
    rw [hA] at hStep; exact cryptoSymMemV2_isV1Compat hC hStep

private theorem cryptoSymRunChunk_isV1Compat :
    ∀ (n : Nat) {cs cs' : CryptoSymStateV2},
      cs.mem.isV1Compat = true → cryptoSymRunChunk n cs = some cs' → cs'.mem.isV1Compat = true
  | 0, _, _, hC, hRun => by
    unfold cryptoSymRunChunk at hRun; injection hRun with hE; subst hE; exact hC
  | n + 1, ⟨cpc, regs, mem⟩, cs', hC, hRun => by
    unfold cryptoSymRunChunk at hRun
    cases hDec : boot0FetchDecodeB cpc with
    | none => rw [hDec] at hRun; cases hRun
    | some p =>
      rcases p with ⟨sz, ⟨op⟩⟩; rw [hDec] at hRun; dsimp only at hRun
      cases h1 : cryptoSymOpV2 sz op ⟨cpc, regs, mem⟩ with
      | none => rw [h1] at hRun; cases hRun
      | some cs1 =>
        rw [h1] at hRun
        exact cryptoSymRunChunk_isV1Compat n (cryptoSymOpV2_isV1Compat hC h1) hRun

public theorem cryptoSymRun_sound (env : MmioEnv 32) (n : Nat)
    {cs cs' : CryptoSymState} {frame : Mem 32 → Prop} {st : MmioState 32}
    (hRun : cryptoSymRun n cs = some cs') (hMatch : cs.Matches frame st) :
    ∃ st', Boot0Steps env n st st' ∧ st'.mmioLog = st.mmioLog ∧ cs'.Matches frame st' := by
  unfold cryptoSymRun at hRun
  rcases option_map_some_exists hRun with ⟨csV2', hRunV2, rfl⟩
  rcases hMatch with ⟨hPc, hAg, hMem⟩
  have hMV2 : cs.toV2.Matches frame st :=
    ⟨hPc, hAg, (CryptoMem.matches_iff_toV2 cs.mem frame st.mach.data.dmem).mp hMem⟩
  rcases cryptoSymRunV2_sound env n hRunV2 hMV2 with ⟨st', hSteps, hLog, hPc', hAg', hMemV2'⟩
  rw [cryptoSymRunV2_eq_chunk] at hRunV2
  have hCompat' := cryptoSymRunChunk_isV1Compat n (CryptoMem.toV2_isV1Compat cs.mem) hRunV2
  have hToV2Eq := CryptoMemV2.toV1_toV2_eq cs.mem.r0 cs.mem.r1 cs.mem.r2 hCompat'
  refine ⟨st', hSteps, hLog, hPc', ?_, ?_⟩
  · dsimp only [CryptoSymStateV2.toV1, CryptoRegsV2.agreesV1]; rw [hToV2Eq]; exact hAg'
  · dsimp only [CryptoSymStateV2.toV1]
    exact (CryptoMem.matches_iff_toV2 _ frame st'.mach.data.dmem).mpr (hToV2Eq.symm ▸ hMemV2')

public theorem cryptoSymRun_sound_of_isSome (env : MmioEnv 32) (n : Nat)
    {cs : CryptoSymState} {frame : Mem 32 → Prop} {st : MmioState 32}
    (hOk : (cryptoSymRun n cs).isSome = true) (hMatch : cs.Matches frame st) :
    let cs' := (cryptoSymRun n cs).get hOk
    ∃ st', Boot0Steps env n st st' ∧ st'.mmioLog = st.mmioLog ∧ cs'.Matches frame st' :=
  cryptoSymRun_sound env n (Option.some_get hOk).symm hMatch

private def isWordReg : CryptoRegion → Bool
  | .word _ _ _ => true
  | .byte _ _ _ => false

private def isByteReg : CryptoRegion → Bool
  | .byte _ _ _ => true
  | .word _ _ _ => false

private def getWordFn (d : Nat → BitVec 32) : CryptoRegion → Nat → BitVec 32
  | .word _ _ w => w
  | _ => d

private def getByteFn (d : Nat → UInt8) : CryptoRegion → Nat → UInt8
  | .byte _ _ f => f
  | _ => d

private theorem CryptoRegion.toV2_toV1D (r : CryptoRegion) : r.toV2.toV1D r = r := by
  cases r <;> rfl

private theorem list_getD_range_map {α : Type} (n i : Nat) (f : Nat → α) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp only [List.getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]

private theorem fin10_cases {P : Fin 10 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩)
    (h6 : P ⟨6, by decide⟩) (h7 : P ⟨7, by decide⟩) (h8 : P ⟨8, by decide⟩)
    (h9 : P ⟨9, by decide⟩) : ∀ i : Fin 10, P i := by
  intro ⟨k, hk⟩
  cases k with | zero => exact h0 | succ k =>
  cases k with | zero => exact h1 | succ k =>
  cases k with | zero => exact h2 | succ k =>
  cases k with | zero => exact h3 | succ k =>
  cases k with | zero => exact h4 | succ k =>
  cases k with | zero => exact h5 | succ k =>
  cases k with | zero => exact h6 | succ k =>
  cases k with | zero => exact h7 | succ k =>
  cases k with | zero => exact h8 | succ k =>
  cases k with | zero => exact h9 | succ k =>
  exact absurd hk (Nat.not_lt.mpr (Nat.le_add_left 10 k))

private theorem fin10_list_eq {α : Type} (f : Nat → α) (g : Fin 10 → α)
    (h : (List.range 10).map f =
      [g ⟨0, by decide⟩, g ⟨1, by decide⟩, g ⟨2, by decide⟩, g ⟨3, by decide⟩, g ⟨4, by decide⟩,
       g ⟨5, by decide⟩, g ⟨6, by decide⟩, g ⟨7, by decide⟩, g ⟨8, by decide⟩, g ⟨9, by decide⟩]) :
    ∀ i : Fin 10, f i.val = g i := by
  have hk : ∀ (i : Fin 10), f i.val =
      [g ⟨0, by decide⟩, g ⟨1, by decide⟩, g ⟨2, by decide⟩, g ⟨3, by decide⟩, g ⟨4, by decide⟩,
       g ⟨5, by decide⟩, g ⟨6, by decide⟩, g ⟨7, by decide⟩, g ⟨8, by decide⟩,
       g ⟨9, by decide⟩].getD i.val (f 0) := fun ⟨k, hlt⟩ => by
    have hget := congrArg (fun l => l.getD k (f 0)) h
    rwa [list_getD_range_map 10 k f (f 0) hlt] at hget
  exact fin10_cases (hk ⟨0, by decide⟩) (hk ⟨1, by decide⟩) (hk ⟨2, by decide⟩)
    (hk ⟨3, by decide⟩) (hk ⟨4, by decide⟩) (hk ⟨5, by decide⟩) (hk ⟨6, by decide⟩)
    (hk ⟨7, by decide⟩) (hk ⟨8, by decide⟩) (hk ⟨9, by decide⟩)

private theorem boot0_lbu_13dd6 :
    boot0FetchDecode 0x6001_3dd6#32 = some (4, ⟨.LBU .a3 ⟨.a0, .int64 0⟩⟩) := by decide
private theorem boot0_lbu_13dda :
    boot0FetchDecode 0x6001_3dda#32 = some (4, ⟨.LBU .a4 ⟨.a1, .int64 0⟩⟩) := by decide

private theorem boot0_ret_at_df34 :
    boot0FetchDecode 0x6000_df34#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
private theorem boot0_ret_at_1117e :
    boot0FetchDecode 0x6001_117e#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
private theorem boot0_ret_at_e162 :
    boot0FetchDecode 0x6000_e162#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
private theorem boot0_ret_at_f554 :
    boot0FetchDecode 0x6000_f554#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
private theorem boot0_ret_at_13dec :
    boot0FetchDecode 0x6001_3dec#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
private theorem boot0_ret_at_13df2 :
    boot0FetchDecode 0x6001_3df2#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

/-! ## 3. Universal Machine-Code Proofs of Curve25519 / Ed25519 Primitives (`Boot0Steps`) -/

/-! ### 3.1 `subtle::black_box` (`0x6000_df28..0x6000_df34`, 5 RV32IMC insns) -/

/-- **Machine-Code Proof of `subtle::black_box` (`0x6000_df28`) Directly on `bao1x-boot0.img`:**
Executes 5 `Boot0Steps`, emits ZERO MMIO events, restores `sp`, returns to `ra`, and returns
`a0 = x &&& 0xff#32`. -/
public theorem bao1xBoot0_subtle_black_box_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase : BitVec 32) (stackBytes : Nat → UInt8) (dummy1 dummy2 : CryptoRegion)
    (x ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_SUBTLE_BLACK_BOX)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = x)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hMem : (CryptoMem.mk (.byte spBase 16 stackBytes) dummy1 dummy2).Matches
      frame st.mach.data.dmem) :
    ∃ st', Boot0Steps env 5 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      st'.mach.data.regs.get .a0 = x &&& 0xff#32 := by
  let m0 : CryptoMem := ⟨.byte spBase 16 stackBytes, dummy1, dummy2⟩
  let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
    [(.sp, .ptr 0 spBase 16#32), (.a0, .val x), (.ra, .val ra)]
  let cs0 : CryptoSymState := ⟨PC_SUBTLE_BLACK_BOX, r0, m0⟩
  have hAg0 : r0.agreesV1 m0 st.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hSp, rfl⟩
    · exact ⟨Reg.noConfusion, hA0, trivial⟩
    · exact ⟨Reg.noConfusion, hRa, trivial⟩
  have hOk : (cryptoSymRun 4 cs0).isSome = true := rfl
  let cs4 : CryptoSymState := (cryptoSymRun 4 cs0).get hOk
  have hPc4 : cs4.pc = 0x6000_df34#32 := rfl
  have hSp4 : (cs4.regs.get .sp).eval = spBase + 16#32 := rfl
  have hRa4 : (cs4.regs.get .ra).eval = ra := rfl
  have hA04 : (cs4.regs.get .a0).eval = (x.setWidth 8).zeroExtend 32 := rfl
  rcases cryptoSymRun_sound_of_isSome env 4 hOk ⟨hPc, hAg0, hMem⟩ with
    ⟨st4, hB4, hLog4, hM4Pc, hM4Regs, _⟩
  rcases boot0Step_ret env (hM4Pc.trans (congrArg pc64 hPc4))
    ((hM4Regs .ra).1.trans hRa4) hRaAl boot0_ret_at_df34 with
    ⟨st5, hRet, hLog5, hPc5, hRegs5, _⟩
  have hMask : (x.setWidth 8).zeroExtend 32 = x &&& 0xff#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((x.setWidth 8).setWidth 32).getLsbD i = (x &&& 0xff#32).getLsbD i
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
    have hff : (0xff#32).getLsbD i = decide (i < 8) := by
      rw [BitVec.getLsbD, show (0xff#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl,
          Nat.testBit_two_pow_sub_one]
    rw [hff, decide_eq_true hi, Bool.true_and, Bool.and_comm]
  exact ⟨st5, hB4.trans (.step hRet (.refl (cfg := bao1xCfg) st5)),
         hLog5.trans hLog4, hPc5,
         by rw [hRegs5, (hM4Regs .sp).1, hSp4],
         by rw [hRegs5, (hM4Regs .a0).1, hA04, hMask]⟩

/-! ### 3.2 `FieldElement2625::conditional_assign` (`0x6001_1078..0x6001_117e`, 86 RV32IMC insns) -/

private theorem cryptoRegion_eq_word {r : CryptoRegion} {b : BitVec 32} (n : Nat)
    (w0 : Nat → BitVec 32) (hb : r.base = b) (hs : r.size = 4 * n) (hk : isWordReg r = true) :
    r = .word b n (getWordFn w0 r) := by
  cases r with
  | byte _ _ _ => cases hk
  | word b' n' w' =>
    dsimp only [CryptoRegion.base, CryptoRegion.size] at hb hs
    have hn : n' = n := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hs
    subst hb; subst hn; rfl

private theorem cryptoRegion_eq_byte {r : CryptoRegion} {b : BitVec 32} (n : Nat)
    (f0 : Nat → UInt8) (hb : r.base = b) (hs : r.size = n) (hk : isByteReg r = true) :
    r = .byte b n (getByteFn f0 r) := by
  cases r with
  | word _ _ _ => cases hk
  | byte b' n' f' =>
    dsimp only [CryptoRegion.base, CryptoRegion.size] at hb hs
    subst hb; subst hs; rfl

private theorem cryptoMem_eq {m : CryptoMem} {a b c : CryptoRegion}
    (h0 : m.r0 = a) (h1 : m.r1 = b) (h2 : m.r2 = c) : m = ⟨a, b, c⟩ := by
  cases m; dsimp only at h0 h1 h2; rw [h0, h1, h2]

private theorem bv32_ct_select_zero (a b : BitVec 32) :
    (((b ^^^ a) &&& (0#32 - 0#32)) ^^^ a) = a := by
  have h0 : (0#32 - 0#32 : BitVec 32) = 0#32 := rfl
  rw [h0, BitVec.and_zero, BitVec.zero_xor]

private theorem bv32_ct_select_one (a b : BitVec 32) :
    (((b ^^^ a) &&& (0#32 - 1#32)) ^^^ a) = b := by
  have h1 : (0#32 - 1#32 : BitVec 32) = BitVec.allOnes 32 := rfl
  rw [h1, BitVec.and_allOnes]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

/-- **Universal Branchless Constant-Time Machine-Code Proof of
`FieldElement2625::conditional_assign` (`0x6001_1078..0x6001_117e`, 86 RV32IMC insns):**
Executes 86 strictly branchless `Boot0Steps` (zero branches, zero MMIO), restores `sp` and
`s0..s10`, leaves `b` unmodified, and updates `aOut := if choice = 1 then b else a`. -/
public theorem bao1xBoot0_fe2625_ct_assign_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pA pB : BitVec 32) (stackW a b : Nat → BitVec 32) (choice ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_CT_ASSIGN)
    (hSp : st.mach.data.regs.get .sp = spBase + 48#32)
    (hA0 : st.mach.data.regs.get .a0 = pA) (hA1 : st.mach.data.regs.get .a1 = pB)
    (hA2 : st.mach.data.regs.get .a2 = choice) (hRa : st.mach.data.regs.get .ra = ra)
    (hRaAl : ra.toNat % 2 = 0)
    (hMem : (CryptoMem.mk (.word spBase 12 stackW) (.word pA 10 a) (.word pB 10 b)).Matches
      frame st.mach.data.dmem) :
    ∃ (st' : MmioState 32) (stackW' aOut : Nat → BitVec 32),
      Boot0Steps env 86 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 48#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (CryptoMem.mk (.word spBase 12 stackW') (.word pA 10 aOut) (.word pB 10 b)).Matches
        frame st'.mach.data.dmem ∧
      (choice = 0#32 → ∀ i < 10, aOut i = a i) ∧
      (choice = 1#32 → ∀ i < 10, aOut i = b i) := by
  let m0 : CryptoMem := ⟨.word spBase 12 stackW, .word pA 10 a, .word pB 10 b⟩
  let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
    [(.sp, .ptr 0 spBase 48#32), (.a0, .ptr 1 pA 0#32), (.a1, .ptr 2 pB 0#32),
     (.a2, .val choice), (.ra, .val ra)]
  let cs0 : CryptoSymState := ⟨PC_FE2625_CT_ASSIGN, r0, m0⟩
  have hAg0 : r0.agreesV1 m0 st.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hSp, rfl⟩
    · exact ⟨Reg.noConfusion, hA0.trans (BitVec.add_zero pA).symm, rfl⟩
    · exact ⟨Reg.noConfusion, hA1.trans (BitVec.add_zero pB).symm, rfl⟩
    · exact ⟨Reg.noConfusion, hA2, trivial⟩
    · exact ⟨Reg.noConfusion, hRa, trivial⟩
  let mask := 0#32 - choice
  let ev (s : CryptoSymState) (r : Reg) := (s.regs.get r).eval
  let summary (s : CryptoSymState) :=
    ((s.pc, ev s .sp, ev s .ra,
      ((ev s .s0, ev s .s1, ev s .s2, ev s .s3), (ev s .s4, ev s .s5, ev s .s6, ev s .s7),
       (ev s .s8, ev s .s9, ev s .s10))),
     (s.mem.r0.base, s.mem.r0.size, isWordReg s.mem.r0, s.mem.r1.base),
     (s.mem.r1.size, isWordReg s.mem.r1, s.mem.r2, (List.range 10).map (getWordFn a s.mem.r1)))
  let rf := st.mach.data.regs
  let exp :=
    ((0x6001_117e#32, spBase + 48#32, ra,
      ((rf.get .s0, rf.get .s1, rf.get .s2, rf.get .s3),
       (rf.get .s4, rf.get .s5, rf.get .s6, rf.get .s7),
       (rf.get .s8, rf.get .s9, rf.get .s10))),
     (spBase, 48, true, pA),
     (40, true, CryptoRegion.word pB 10 b,
      (List.range 10).map (fun i => (((b i ^^^ a i) &&& mask) ^^^ a i))))
  have hSum : (cryptoSymRun 85 cs0).map summary = some exp := rfl
  rcases option_map_some_exists hSum with ⟨cs85, hTrace85, hRes⟩
  let stackW' := getWordFn stackW cs85.mem.r0
  let aOut := getWordFn a cs85.mem.r1
  have hOutL : (List.range 10).map aOut =
      (List.range 10).map (fun i => (((b i ^^^ a i) &&& mask) ^^^ a i)) :=
    congrArg (fun x => x.2.2.2.2.2) hRes
  have hCallee85 : ∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10],
      (cs85.regs.get r).eval = st.mach.data.regs.get r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact congrArg (fun x => x.1.2.2.2.1.1) hRes
    · exact congrArg (fun x => x.1.2.2.2.1.2.1) hRes
    · exact congrArg (fun x => x.1.2.2.2.1.2.2.1) hRes
    · exact congrArg (fun x => x.1.2.2.2.1.2.2.2) hRes
    · exact congrArg (fun x => x.1.2.2.2.2.1.1) hRes
    · exact congrArg (fun x => x.1.2.2.2.2.1.2.1) hRes
    · exact congrArg (fun x => x.1.2.2.2.2.1.2.2.1) hRes
    · exact congrArg (fun x => x.1.2.2.2.2.1.2.2.2) hRes
    · exact congrArg (fun x => x.1.2.2.2.2.2.1) hRes
    · exact congrArg (fun x => x.1.2.2.2.2.2.2.1) hRes
    · exact congrArg (fun x => x.1.2.2.2.2.2.2.2) hRes
  have hMem85 : cs85.mem = ⟨.word spBase 12 stackW', .word pA 10 aOut, .word pB 10 b⟩ :=
    cryptoMem_eq
      (cryptoRegion_eq_word 12 stackW (congrArg (fun x => x.2.1.1) hRes)
        (congrArg (fun x => x.2.1.2.1) hRes) (congrArg (fun x => x.2.1.2.2.1) hRes))
      (cryptoRegion_eq_word 10 a (congrArg (fun x => x.2.1.2.2.2) hRes)
        (congrArg (fun x => x.2.2.1) hRes) (congrArg (fun x => x.2.2.2.1) hRes))
      (congrArg (fun x => x.2.2.2.2.1) hRes)
  have hOutEq : ∀ i < 10, aOut i = (((b i ^^^ a i) &&& mask) ^^^ a i) := by
    intro i hi; have hget := congrArg (fun l => l.getD i 0#32) hOutL
    rw [list_getD_range_map 10 i aOut 0#32 hi,
        list_getD_range_map 10 i (fun j => (((b j ^^^ a j) &&& mask) ^^^ a j)) 0#32 hi] at hget
    exact hget
  rcases cryptoSymRun_sound env 85 hTrace85 ⟨hPc, hAg0, hMem⟩ with
    ⟨st85, hB85, hLog85, hM85Pc, hM85Regs, hM85Mem⟩
  rcases boot0Step_ret env (hM85Pc.trans (congrArg pc64 (congrArg (fun x => x.1.1) hRes)))
    ((hM85Regs .ra).1.trans (congrArg (fun x => x.1.2.2.1) hRes)) hRaAl boot0_ret_at_1117e with
    ⟨st86, hRet, hLog86, hPc86, hRegs86, hDmem86⟩
  refine ⟨st86, stackW', aOut, hB85.trans (.step hRet (.refl (cfg := bao1xCfg) st86)),
          hLog86.trans hLog85, hPc86,
          by rw [hRegs86, (hM85Regs .sp).1]; exact congrArg (fun x => x.1.2.1) hRes,
          fun r hr => by rw [hRegs86, (hM85Regs r).1]; exact hCallee85 r hr,
          by rw [hDmem86]; exact hMem85 ▸ hM85Mem,
          fun hc0 i hi => by
            rw [hOutEq i hi]; dsimp only [mask]; rw [hc0]; exact bv32_ct_select_zero (a i) (b i),
          fun hc1 i hi => by
            rw [hOutEq i hi]; dsimp only [mask]; rw [hc1]; exact bv32_ct_select_one (a i) (b i)⟩

/-! ### 3.3 `Scalar29::to_bytes` (`0x6000_dff0..0x6000_e162`, 104 RV32IMC insns) -/

private theorem bv32_or_shift_byte (a b : BitVec 32) (sh : Nat) (hsh : sh < 8)
    (ha : a.toNat < 2 ^ sh) :
    (((b <<< sh) ||| a).setWidth 8).toNat = a.toNat + 2 ^ sh * (b.toNat % 2 ^ (8 - sh)) := by
  have hshLe : sh ≤ 8 := Nat.le_of_lt hsh
  have hshAdd : sh + (8 - sh) = 8 := Nat.add_sub_of_le hshLe
  have hpow : (2 : Nat) ^ 8 = 2 ^ sh * 2 ^ (8 - sh) := by rw [← Nat.pow_add, hshAdd]
  have hDisj : ∀ i < 8, ¬(((b <<< sh).getLsbD i = true) ∧ (a.getLsbD i = true)) := by
    intro i _ ⟨hb, ha'⟩
    by_cases hlt : i < sh
    · rw [BitVec.getLsbD_shiftLeft] at hb; simp [hlt] at hb
    · rw [BitVec.getLsbD] at ha'
      have hf := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt)))
      rw [hf] at ha'; cases ha'
  have h2 : ((b <<< sh).setWidth 8).toNat = 2 ^ sh * (b.toNat % 2 ^ (8 - sh)) := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft]
    have h32 : 2 ^ 8 ∣ 2 ^ 32 := ⟨2 ^ 24, by decide⟩
    rw [Nat.mod_mod_of_dvd _ h32, Nat.shiftLeft_eq, Nat.mul_comm b.toNat (2 ^ sh), hpow,
        Nat.mul_mod_mul_left]
  have h3 : (a.setWidth 8).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hshLe))
  have hEq : (((b <<< sh) ||| a).setWidth 8) = ((b <<< sh).setWidth 8) + (a.setWidth 8) := by
    have hOr : ((b <<< sh) ||| a).setWidth 8 = (b <<< sh).setWidth 8 ||| a.setWidth 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [hOr]
    have hAnd0 : ((b <<< sh).setWidth 8 &&& a.setWidth 8) = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
      simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
      cases h1 : (b <<< sh).getLsbD i <;> cases h2' : a.getLsbD i <;> simp
      exact absurd ⟨h1, h2'⟩ (hDisj i hi)
    exact (BitVec.add_eq_or_of_and_eq_zero _ _ hAnd0).symm
  have h2lt : 2 ^ sh * (b.toNat % 2 ^ (8 - sh)) + a.toNat < 2 ^ 8 := by
    have h1 : 2 ^ sh * (b.toNat % 2 ^ (8 - sh)) + a.toNat <
        2 ^ sh * (b.toNat % 2 ^ (8 - sh) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_left ha _
    have h2' : 2 ^ sh * (b.toNat % 2 ^ (8 - sh) + 1) ≤ 2 ^ 8 := by
      rw [hpow]; exact Nat.mul_le_mul_left _ (Nat.mod_lt b.toNat (Nat.two_pow_pos (8 - sh)))
    exact Nat.lt_of_lt_of_le h1 h2'
  rw [hEq, BitVec.toNat_add, h2, h3, Nat.mod_eq_of_lt h2lt, Nat.add_comm]

private theorem pack_div_mod (x d r : Nat) :
    x % d + d * (x / d + r) = x + d * r := by
  rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_comm (x % d), Nat.div_add_mod]

private theorem pack2_bytes (x k r : Nat) :
    x / 2 ^ k % 256 + 256 * (x / 2 ^ (k + 8) % 256 + 256 * (x / 2 ^ (k + 16) + r)) =
    x / 2 ^ k + 2 ^ 16 * r := by
  have h256 : (256 : Nat) = 2 ^ 8 := rfl
  have hd1 : x / 2 ^ (k + 8) / 256 = x / 2 ^ (k + 16) := by
    rw [h256, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_assoc]
  have hd2 : x / 2 ^ k / 256 = x / 2 ^ (k + 8) := by
    rw [h256, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [← hd1, pack_div_mod, ← hd2, pack_div_mod, ← Nat.mul_assoc]

private theorem pack3_bytes (x k r : Nat) :
    x / 2 ^ k % 256 + 256 * (x / 2 ^ (k + 8) % 256 +
      256 * (x / 2 ^ (k + 16) % 256 + 256 * (x / 2 ^ (k + 24) + r))) =
    x / 2 ^ k + 2 ^ 24 * r := by
  have h256 : (256 : Nat) = 2 ^ 8 := rfl
  have hd1 : x / 2 ^ (k + 16) / 256 = x / 2 ^ (k + 24) := by
    rw [h256, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_assoc]
  have hd2 : x / 2 ^ (k + 8) / 256 = x / 2 ^ (k + 16) := by
    rw [h256, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_assoc]
  have hd3 : x / 2 ^ k / 256 = x / 2 ^ (k + 8) := by
    rw [h256, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [← hd1, pack_div_mod, ← hd2, pack_div_mod, ← hd3, pack_div_mod,
      ← Nat.mul_assoc, ← Nat.mul_assoc]

private theorem pack_split_step (y acc a b : Nat) (hab : a + b = 8) :
    2 ^ a * (y % 2 ^ b) + 256 * (y / 2 ^ b + 2 ^ (29 - b) * acc) =
    2 ^ a * (y + 2 ^ 29 * acc) := by
  have h256 : (256 : Nat) = 2 ^ a * 2 ^ b := by rw [← Nat.pow_add, hab]
  have hb29 : b ≤ 29 := Nat.le_trans (hab ▸ Nat.le_add_left b a) (by decide : 8 ≤ 29)
  have h29 : b + (29 - b) = 29 := Nat.add_sub_of_le hb29
  rw [h256, Nat.mul_assoc (2 ^ a), ← Nat.mul_add, pack_div_mod,
      ← Nat.mul_assoc, ← Nat.pow_add, h29]

private theorem pack_limb3 (x y acc k a b : Nat) (hab : a + b = 8) :
    x / 2 ^ k % 256 + 256 * (x / 2 ^ (k + 8) % 256 +
      256 * (x / 2 ^ (k + 16) % 256 + 256 * (x / 2 ^ (k + 24) +
      2 ^ a * (y % 2 ^ b) + 256 * (y / 2 ^ b + 2 ^ (29 - b) * acc)))) =
    x / 2 ^ k + 2 ^ (24 + a) * (y + 2 ^ 29 * acc) := by
  rw [Nat.add_assoc (x / 2 ^ (k + 24)), pack_split_step y acc a b hab,
      pack3_bytes, ← Nat.mul_assoc, ← Nat.pow_add]

private theorem pack_limb2 (x y acc k a b : Nat) (hab : a + b = 8) :
    x / 2 ^ k % 256 + 256 * (x / 2 ^ (k + 8) % 256 +
      256 * (x / 2 ^ (k + 16) +
      2 ^ a * (y % 2 ^ b) + 256 * (y / 2 ^ b + 2 ^ (29 - b) * acc))) =
    x / 2 ^ k + 2 ^ (16 + a) * (y + 2 ^ 29 * acc) := by
  rw [Nat.add_assoc (x / 2 ^ (k + 16)), pack_split_step y acc a b hab,
      pack2_bytes, ← Nat.mul_assoc, ← Nat.pow_add]

private theorem bv32_ushiftRight_lt_pow {x : BitVec 32} {k m : Nat}
    (hx : x.toNat < 2 ^ (k + m)) : (x.ushiftRight k).toNat < 2 ^ m := by
  rw [bv32_ushiftRight_toNat]
  exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hx)

/-- **Universal Machine-Code Proof of `Scalar29::to_bytes` (`0x6000_dff0..0x6000_e162`, 104 RV32IMC
insns directly on `bao1x-boot0.img`):**
Executes 104 strictly branchless `Boot0Steps`, emits zero MMIO, restores `sp` and `s0..s7`,
and writes 32 little-endian bytes whose integer value equals `scalar29Val`. -/
public theorem bao1xBoot0_scalar29_to_bytes_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn : BitVec 32) (stackW : Nat → BitVec 32)
    (initOut : Nat → UInt8) (s : Nat → BitVec 32) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_SCALAR29_TO_BYTES)
    (hSp : st.mach.data.regs.get .sp = spBase + 32#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hBnd : ∀ i < 8, (s i).toNat < 2 ^ 29) (hBnd8 : (s 8).toNat < 2 ^ 24)
    (hMem : (CryptoMem.mk (.word spBase 8 stackW) (.byte pOut 32 initOut) (.word pIn 9 s)).Matches
      frame st.mach.data.dmem) :
    ∃ (st' : MmioState 32) (stackW' : Nat → BitVec 32) (outBytes : Nat → UInt8),
      Boot0Steps env 104 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 32#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (CryptoMem.mk (.word spBase 8 stackW') (.byte pOut 32 outBytes) (.word pIn 9 s)).Matches
        frame st'.mach.data.dmem ∧
      leBytesToNat ((List.range 32).map outBytes) = scalar29Val (fun i => s i.val) := by
  let m0 : CryptoMem := ⟨.word spBase 8 stackW, .byte pOut 32 initOut, .word pIn 9 s⟩
  let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
    [(.sp, .ptr 0 spBase 32#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32), (.ra, .val ra)]
  let cs0 : CryptoSymState := ⟨PC_SCALAR29_TO_BYTES, r0, m0⟩
  have hAg0 : r0.agreesV1 m0 st.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hSp, rfl⟩
    · exact ⟨Reg.noConfusion, hA0.trans (BitVec.add_zero pOut).symm, rfl⟩
    · exact ⟨Reg.noConfusion, hA1.trans (BitVec.add_zero pIn).symm, rfl⟩
    · exact ⟨Reg.noConfusion, hRa, trivial⟩
  let expBytes : List UInt8 :=
    [ UInt8.ofBitVec ((s 0).setWidth 8), UInt8.ofBitVec (((s 0).ushiftRight 8).setWidth 8),
      UInt8.ofBitVec (((s 0).ushiftRight 16).setWidth 8),
      UInt8.ofBitVec ((((s 1 <<< 5) ||| ((s 0).ushiftRight 24))).setWidth 8),
      UInt8.ofBitVec (((s 1).ushiftRight 3).setWidth 8),
      UInt8.ofBitVec (((s 1).ushiftRight 11).setWidth 8),
      UInt8.ofBitVec (((s 1).ushiftRight 19).setWidth 8),
      UInt8.ofBitVec ((((s 2 <<< 2) ||| ((s 1).ushiftRight 27))).setWidth 8),
      UInt8.ofBitVec (((s 2).ushiftRight 6).setWidth 8),
      UInt8.ofBitVec (((s 2).ushiftRight 14).setWidth 8),
      UInt8.ofBitVec ((((s 3 <<< 7) ||| ((s 2).ushiftRight 22))).setWidth 8),
      UInt8.ofBitVec (((s 3).ushiftRight 1).setWidth 8),
      UInt8.ofBitVec (((s 3).ushiftRight 9).setWidth 8),
      UInt8.ofBitVec (((s 3).ushiftRight 17).setWidth 8),
      UInt8.ofBitVec ((((s 4 <<< 4) ||| ((s 3).ushiftRight 25))).setWidth 8),
      UInt8.ofBitVec (((s 4).ushiftRight 4).setWidth 8),
      UInt8.ofBitVec (((s 4).ushiftRight 12).setWidth 8),
      UInt8.ofBitVec (((s 4).ushiftRight 20).setWidth 8),
      UInt8.ofBitVec ((((s 5 <<< 1) ||| ((s 4).ushiftRight 28))).setWidth 8),
      UInt8.ofBitVec (((s 5).ushiftRight 7).setWidth 8),
      UInt8.ofBitVec (((s 5).ushiftRight 15).setWidth 8),
      UInt8.ofBitVec ((((s 6 <<< 6) ||| ((s 5).ushiftRight 23))).setWidth 8),
      UInt8.ofBitVec (((s 6).ushiftRight 2).setWidth 8),
      UInt8.ofBitVec (((s 6).ushiftRight 10).setWidth 8),
      UInt8.ofBitVec (((s 6).ushiftRight 18).setWidth 8),
      UInt8.ofBitVec ((((s 7 <<< 3) ||| ((s 6).ushiftRight 26))).setWidth 8),
      UInt8.ofBitVec (((s 7).ushiftRight 5).setWidth 8),
      UInt8.ofBitVec (((s 7).ushiftRight 13).setWidth 8),
      UInt8.ofBitVec (((s 7).ushiftRight 21).setWidth 8),
      UInt8.ofBitVec ((s 8).setWidth 8), UInt8.ofBitVec (((s 8).ushiftRight 8).setWidth 8),
      UInt8.ofBitVec (((s 8).ushiftRight 16).setWidth 8) ]
  let rf := st.mach.data.regs
  let ev (s : CryptoSymState) (r : Reg) := (s.regs.get r).eval
  let summary (s : CryptoSymState) :=
    ((s.pc, ev s .sp, ev s .ra,
      ((ev s .s0, ev s .s1, ev s .s2, ev s .s3), (ev s .s4, ev s .s5, ev s .s6, ev s .s7))),
     (s.mem.r0.base, s.mem.r0.size, isWordReg s.mem.r0, s.mem.r1.base),
     (s.mem.r1.size, isByteReg s.mem.r1, s.mem.r2,
      (List.range 32).map (getByteFn initOut s.mem.r1)))
  let exp :=
    ((0x6000_e162#32, spBase + 32#32, ra,
      ((rf.get .s0, rf.get .s1, rf.get .s2, rf.get .s3),
       (rf.get .s4, rf.get .s5, rf.get .s6, rf.get .s7))),
     (spBase, 32, true, pOut),
     (32, true, CryptoRegion.word pIn 9 s, expBytes))
  have hSum : (cryptoSymRun 103 cs0).map summary = some exp := rfl
  rcases option_map_some_exists hSum with ⟨cs103, hTrace103, hRes⟩
  let stackW' := getWordFn stackW cs103.mem.r0
  let outBytes := getByteFn initOut cs103.mem.r1
  have hOutL : (List.range 32).map outBytes = expBytes := congrArg (fun x => x.2.2.2.2.2) hRes
  have hCallee103 : ∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
      (cs103.regs.get r).eval = st.mach.data.regs.get r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact congrArg (fun x => x.1.2.2.2.1.1) hRes
    · exact congrArg (fun x => x.1.2.2.2.1.2.1) hRes
    · exact congrArg (fun x => x.1.2.2.2.1.2.2.1) hRes
    · exact congrArg (fun x => x.1.2.2.2.1.2.2.2) hRes
    · exact congrArg (fun x => x.1.2.2.2.2.1) hRes
    · exact congrArg (fun x => x.1.2.2.2.2.2.1) hRes
    · exact congrArg (fun x => x.1.2.2.2.2.2.2.1) hRes
    · exact congrArg (fun x => x.1.2.2.2.2.2.2.2) hRes
  have hMem103 : cs103.mem = ⟨.word spBase 8 stackW', .byte pOut 32 outBytes, .word pIn 9 s⟩ :=
    cryptoMem_eq
      (cryptoRegion_eq_word 8 stackW (congrArg (fun x => x.2.1.1) hRes)
        (congrArg (fun x => x.2.1.2.1) hRes) (congrArg (fun x => x.2.1.2.2.1) hRes))
      (cryptoRegion_eq_byte 32 initOut (congrArg (fun x => x.2.1.2.2.2) hRes)
        (congrArg (fun x => x.2.2.1) hRes) (congrArg (fun x => x.2.2.2.1) hRes))
      (congrArg (fun x => x.2.2.2.2.1) hRes)
  rcases cryptoSymRun_sound env 103 hTrace103 ⟨hPc, hAg0, hMem⟩ with
    ⟨st103, hB103, hLog103, hM103Pc, hM103Regs, hM103Mem⟩
  rcases boot0Step_ret env (hM103Pc.trans (congrArg pc64 (congrArg (fun x => x.1.1) hRes)))
    ((hM103Regs .ra).1.trans (congrArg (fun x => x.1.2.2.1) hRes)) hRaAl boot0_ret_at_e162 with
    ⟨st104, hRet, hLog104, hPc104, hRegs104, hDmem104⟩
  have hPack : leBytesToNat ((List.range 32).map outBytes) = scalar29Val (fun i => s i.val) := by
    rw [hOutL]
    have h0 := hBnd 0 (by decide); have h1 := hBnd 1 (by decide)
    have h2 := hBnd 2 (by decide); have h3 := hBnd 3 (by decide)
    have h4 := hBnd 4 (by decide); have h5 := hBnd 5 (by decide)
    have h6 := hBnd 6 (by decide); have h7 := hBnd 7 (by decide)
    have hs0 : ((s 0).ushiftRight 24).toNat < 2 ^ 5 := bv32_ushiftRight_lt_pow h0
    have hs1 : ((s 1).ushiftRight 27).toNat < 2 ^ 2 := bv32_ushiftRight_lt_pow h1
    have hs2 : ((s 2).ushiftRight 22).toNat < 2 ^ 7 := bv32_ushiftRight_lt_pow h2
    have hs3 : ((s 3).ushiftRight 25).toNat < 2 ^ 4 := bv32_ushiftRight_lt_pow h3
    have hs4 : ((s 4).ushiftRight 28).toNat < 2 ^ 1 := bv32_ushiftRight_lt_pow h4
    have hs5 : ((s 5).ushiftRight 23).toNat < 2 ^ 6 := bv32_ushiftRight_lt_pow h5
    have hs6 : ((s 6).ushiftRight 26).toNat < 2 ^ 3 := bv32_ushiftRight_lt_pow h6
    have hU : ∀ x : BitVec 8, (UInt8.ofBitVec x).toNat = x.toNat := fun _ => rfl
    have hSh : ∀ (x : BitVec 32) (k : Nat),
        ((x.ushiftRight k).setWidth 8).toNat = (x.toNat / 2 ^ k) % 256 := fun x k => by
      rw [BitVec.toNat_setWidth, bv32_ushiftRight_toNat]
    have hCons : ∀ (b : UInt8) (bs : List UInt8),
        leBytesToNat (b :: bs) = b.toNat + 256 * leBytesToNat bs := fun _ _ => rfl
    dsimp only [expBytes]; simp only [hCons, hU, hSh]
    rw [bv32_or_shift_byte _ _ 5 (by decide) hs0, bv32_or_shift_byte _ _ 2 (by decide) hs1,
        bv32_or_shift_byte _ _ 7 (by decide) hs2, bv32_or_shift_byte _ _ 4 (by decide) hs3,
        bv32_or_shift_byte _ _ 1 (by decide) hs4, bv32_or_shift_byte _ _ 6 (by decide) hs5,
        bv32_or_shift_byte _ _ 3 (by decide) hs6]
    simp only [BitVec.toNat_setWidth, bv32_ushiftRight_toNat, leBytesToNat]
    have t8 : (s 8).toNat % 256 + 256 * ((s 8).toNat / 2 ^ 8 % 256 +
        256 * ((s 8).toNat / 2 ^ 16 % 256 + 256 * 0)) = (s 8).toNat := by
      have h := pack3_bytes (s 8).toNat 0 0
      change (s 8).toNat / 1 % 256 + 256 * ((s 8).toNat / 2 ^ 8 % 256 +
          256 * ((s 8).toNat / 2 ^ 16 % 256 + 256 * ((s 8).toNat / 2 ^ 24 + 0))) =
          (s 8).toNat / 1 + 0 at h
      rw [Nat.div_one, Nat.div_eq_of_lt hBnd8, Nat.add_zero] at h; exact h
    have t7 : ∀ acc, (s 7).toNat / 2 ^ 5 % 256 + 256 * ((s 7).toNat / 2 ^ 13 % 256 +
        256 * ((s 7).toNat / 2 ^ 21 % 256 + 256 * acc)) = (s 7).toNat / 2 ^ 5 + 2 ^ 24 * acc := by
      intro acc; have h := pack3_bytes (s 7).toNat 5 acc
      change (s 7).toNat / 2 ^ 5 % 256 + 256 * ((s 7).toNat / 2 ^ 13 % 256 +
          256 * ((s 7).toNat / 2 ^ 21 % 256 + 256 * ((s 7).toNat / 2 ^ 29 + acc))) =
          (s 7).toNat / 2 ^ 5 + 2 ^ 24 * acc at h
      rw [Nat.div_eq_of_lt h7, Nat.zero_add] at h; exact h
    have t6 : ∀ acc, (s 6).toNat / 2 ^ 2 % 256 + 256 * ((s 6).toNat / 2 ^ 10 % 256 +
        256 * ((s 6).toNat / 2 ^ 18 % 256 + 256 * ((s 6).toNat / 2 ^ 26 +
        2 ^ 3 * ((s 7).toNat % 2 ^ 5) + 256 * ((s 7).toNat / 2 ^ 5 + 2 ^ 24 * acc)))) =
        (s 6).toNat / 2 ^ 2 + 2 ^ 27 * ((s 7).toNat + 2 ^ 29 * acc) :=
      fun acc => pack_limb3 (s 6).toNat (s 7).toNat acc 2 3 5 rfl
    have t5 : ∀ acc, (s 5).toNat / 2 ^ 7 % 256 + 256 * ((s 5).toNat / 2 ^ 15 % 256 +
        256 * ((s 5).toNat / 2 ^ 23 + 2 ^ 6 * ((s 6).toNat % 2 ^ 2) +
        256 * ((s 6).toNat / 2 ^ 2 + 2 ^ 27 * acc))) =
        (s 5).toNat / 2 ^ 7 + 2 ^ 22 * ((s 6).toNat + 2 ^ 29 * acc) :=
      fun acc => pack_limb2 (s 5).toNat (s 6).toNat acc 7 6 2 rfl
    have t4 : ∀ acc, (s 4).toNat / 2 ^ 4 % 256 + 256 * ((s 4).toNat / 2 ^ 12 % 256 +
        256 * ((s 4).toNat / 2 ^ 20 % 256 + 256 * ((s 4).toNat / 2 ^ 28 +
        2 ^ 1 * ((s 5).toNat % 2 ^ 7) + 256 * ((s 5).toNat / 2 ^ 7 + 2 ^ 22 * acc)))) =
        (s 4).toNat / 2 ^ 4 + 2 ^ 25 * ((s 5).toNat + 2 ^ 29 * acc) :=
      fun acc => pack_limb3 (s 4).toNat (s 5).toNat acc 4 1 7 rfl
    have t3 : ∀ acc, (s 3).toNat / 2 ^ 1 % 256 + 256 * ((s 3).toNat / 2 ^ 9 % 256 +
        256 * ((s 3).toNat / 2 ^ 17 % 256 + 256 * ((s 3).toNat / 2 ^ 25 +
        2 ^ 4 * ((s 4).toNat % 2 ^ 4) + 256 * ((s 4).toNat / 2 ^ 4 + 2 ^ 25 * acc)))) =
        (s 3).toNat / 2 ^ 1 + 2 ^ 28 * ((s 4).toNat + 2 ^ 29 * acc) :=
      fun acc => pack_limb3 (s 3).toNat (s 4).toNat acc 1 4 4 rfl
    have t2 : ∀ acc, (s 2).toNat / 2 ^ 6 % 256 + 256 * ((s 2).toNat / 2 ^ 14 % 256 +
        256 * ((s 2).toNat / 2 ^ 22 + 2 ^ 7 * ((s 3).toNat % 2 ^ 1) +
        256 * ((s 3).toNat / 2 ^ 1 + 2 ^ 28 * acc))) =
        (s 2).toNat / 2 ^ 6 + 2 ^ 23 * ((s 3).toNat + 2 ^ 29 * acc) :=
      fun acc => pack_limb2 (s 2).toNat (s 3).toNat acc 6 7 1 rfl
    have t1 : ∀ acc, (s 1).toNat / 2 ^ 3 % 256 + 256 * ((s 1).toNat / 2 ^ 11 % 256 +
        256 * ((s 1).toNat / 2 ^ 19 % 256 + 256 * ((s 1).toNat / 2 ^ 27 +
        2 ^ 2 * ((s 2).toNat % 2 ^ 6) + 256 * ((s 2).toNat / 2 ^ 6 + 2 ^ 23 * acc)))) =
        (s 1).toNat / 2 ^ 3 + 2 ^ 26 * ((s 2).toNat + 2 ^ 29 * acc) :=
      fun acc => pack_limb3 (s 1).toNat (s 2).toNat acc 3 2 6 rfl
    have t0 : ∀ acc, (s 0).toNat % 256 + 256 * ((s 0).toNat / 2 ^ 8 % 256 +
        256 * ((s 0).toNat / 2 ^ 16 % 256 + 256 * ((s 0).toNat / 2 ^ 24 +
        2 ^ 5 * ((s 1).toNat % 2 ^ 3) + 256 * ((s 1).toNat / 2 ^ 3 + 2 ^ 26 * acc)))) =
        (s 0).toNat + 2 ^ 29 * ((s 1).toNat + 2 ^ 29 * acc) := by
      intro acc; have h := pack_limb3 (s 0).toNat (s 1).toNat acc 0 5 3 rfl
      rw [Nat.pow_zero, Nat.div_one] at h; exact h
    rw [t8, t7, t6, t5, t4, t3, t2, t1, t0]; unfold scalar29Val
    have hH : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Nat),
        a0 + 2 ^ 29 * (a1 + 2 ^ 29 * (a2 + 2 ^ 29 * (a3 + 2 ^ 29 * (a4 + 2 ^ 29 * (a5 +
          2 ^ 29 * (a6 + 2 ^ 29 * (a7 + 2 ^ 29 * a8))))))) =
        a0 + a1 * 2 ^ 29 + a2 * 2 ^ 58 + a3 * 2 ^ 87 + a4 * 2 ^ 116 +
        a5 * 2 ^ 145 + a6 * 2 ^ 174 + a7 * 2 ^ 203 + a8 * 2 ^ 232 := by
      intro a0 a1 a2 a3 a4 a5 a6 a7 a8
      simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
      rw [Nat.mul_comm ((2 : Nat) ^ 29), Nat.mul_comm ((2 : Nat) ^ 58),
          Nat.mul_comm ((2 : Nat) ^ 87), Nat.mul_comm ((2 : Nat) ^ 116),
          Nat.mul_comm ((2 : Nat) ^ 145), Nat.mul_comm ((2 : Nat) ^ 174),
          Nat.mul_comm ((2 : Nat) ^ 203), Nat.mul_comm ((2 : Nat) ^ 232)]
    exact hH _ _ _ _ _ _ _ _ _
  exact ⟨st104, stackW', outBytes, hB103.trans (.step hRet (.refl (cfg := bao1xCfg) st104)),
         hLog104.trans hLog103, hPc104,
         by rw [hRegs104, (hM103Regs .sp).1]; exact congrArg (fun x => x.1.2.1) hRes,
         fun r hr => by rw [hRegs104, (hM103Regs r).1]; exact hCallee103 r hr,
         by rw [hDmem104]; exact hMem103 ▸ hM103Mem, hPack⟩

/-! ### 3.4 Inductive Machine-Code Proof of `memcmp` (`0x6001_3dd4..0x6001_3df2`, 12 insns) -/

private theorem boot0_beqz_13dd4 :
    boot0FetchDecode 0x6001_3dd4#32 = some (2, ⟨.BEQ .a2 .x0 (.int64 22)⟩) := by decide
private theorem boot0_bne_13dde :
    boot0FetchDecode 0x6001_3dde#32 = some (4, ⟨.BNE .a3 .a4 (.int64 16)⟩) := by decide
private theorem boot0_bnez_13de8 :
    boot0FetchDecode 0x6001_3de8#32 = some (2, ⟨.BNE .a2 .x0 (.int64 (-18))⟩) := by decide

private theorem u8_zext32_inj (x y : UInt8) :
    x.toBitVec.zeroExtend 32 = y.toBitVec.zeroExtend 32 ↔ x = y := by
  constructor
  · intro h
    have hn : (x.toBitVec.setWidth 32).toNat = (y.toBitVec.setWidth 32).toNat :=
      congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at hn
    have hx : x.toBitVec.toNat < 2 ^ 32 := Nat.lt_trans x.toNat_lt (by decide)
    have hy : y.toBitVec.toNat < 2 ^ 32 := Nat.lt_trans y.toNat_lt (by decide)
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hn
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
  · intro h; subst h; rfl

private theorem memcmp_load_2steps (env : MmioEnv 32)
    (frame : Mem 32 → Prop) (dummy0 : CryptoRegion)
    (p1 p2 : BitVec 32) (n rem off : Nat) (b1 b2 : Nat → UInt8) (ra : BitVec 32)
    (st : MmioState 32) (hn : n < 2 ^ 32) (hOffLtN : off < n)
    (hPc : st.mach.pc = pc64 0x6001_3dd6#32)
    (hA0 : st.mach.data.regs.get .a0 = p1 + BitVec.ofNat 32 off)
    (hA1 : st.mach.data.regs.get .a1 = p2 + BitVec.ofNat 32 off)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 (rem + 1))
    (hRa : st.mach.data.regs.get .ra = ra)
    (hMem : (CryptoMem.mk dummy0 (.byte p1 n b1) (.byte p2 n b2)).Matches frame st.mach.data.dmem) :
    let m0 : CryptoMem := ⟨dummy0, .byte p1 n b1, .byte p2 n b2⟩
    let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
      [(.a0, .ptr 1 p1 (BitVec.ofNat 32 off)), (.a1, .ptr 2 p2 (BitVec.ofNat 32 off)),
       (.a2, .val (BitVec.ofNat 32 (rem + 1))), (.ra, .val ra)]
    let r2 : CryptoRegs :=
      (r0.set .a3 (.val ((b1 off).toBitVec.zeroExtend 32))).set .a4
        (.val ((b2 off).toBitVec.zeroExtend 32))
    ∃ st2, Boot0Steps env 2 st st2 ∧ st2.mmioLog = st.mmioLog ∧
      st2.mach.pc = pc64 0x6001_3dde#32 ∧
      r2.agreesV1 m0 st2.mach.data.regs ∧
      m0.Matches frame st2.mach.data.dmem := by
  let m0 : CryptoMem := ⟨dummy0, .byte p1 n b1, .byte p2 n b2⟩
  let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
    [(.a0, .ptr 1 p1 (BitVec.ofNat 32 off)), (.a1, .ptr 2 p2 (BitVec.ofNat 32 off)),
     (.a2, .val (BitVec.ofNat 32 (rem + 1))), (.ra, .val ra)]
  let cs0 : CryptoSymState := ⟨0x6001_3dd6#32, r0, m0⟩
  have hAg0 : r0.agreesV1 m0 st.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hA0, rfl⟩
    · exact ⟨Reg.noConfusion, hA1, rfl⟩
    · exact ⟨Reg.noConfusion, hA2, trivial⟩
    · exact ⟨Reg.noConfusion, hRa, trivial⟩
  let eff : BitVec 32 := BitVec.ofNat 32 off + (0 : Int64).toBitVec.setWidth 32
  have hOffMod : eff.toNat = off := by
    dsimp only [eff]
    have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
    rw [h0, BitVec.add_zero, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hOffLtN hn)
  have hCond : Nat.blt eff.toNat n = true := by rw [hOffMod]; exact Nat.blt_eq.mpr hOffLtN
  let r1 : CryptoRegs := r0.set .a3 (.val ((b1 off).toBitVec.zeroExtend 32))
  have hStep1 : cryptoSymOpV2 4 (.LBU .a3 ⟨.a0, .int64 0⟩) ⟨0x6001_3dd6#32, r0, m0.toV2⟩ =
      some ⟨0x6001_3dda#32, r1, m0.toV2⟩ := by
    unfold cryptoSymOpV2
    rw [show cryptoSymAluV2 4 (.LBU .a3 ⟨.a0, .int64 0⟩) ⟨0x6001_3dd6#32, r0, m0.toV2⟩ = none
        from rfl]
    change (if Nat.blt eff.toNat n then
              r0.withSet .a3 (.val ((b1 eff.toNat).toBitVec.zeroExtend 32))
                fun r' => some (CryptoSymStateV2.mk 0x6001_3dda#32 r' m0.toV2)
            else none) = _
    rw [hCond, hOffMod, ite_eq_left rfl, CryptoRegsV2.withSet_eq]
  have hStep2 : cryptoSymOpV2 4 (.LBU .a4 ⟨.a1, .int64 0⟩) ⟨0x6001_3dda#32, r1, m0.toV2⟩ =
      some ⟨0x6001_3dde#32, r1.set .a4 (.val ((b2 off).toBitVec.zeroExtend 32)), m0.toV2⟩ := by
    unfold cryptoSymOpV2
    rw [show cryptoSymAluV2 4 (.LBU .a4 ⟨.a1, .int64 0⟩) ⟨0x6001_3dda#32, r1, m0.toV2⟩ = none
        from rfl]
    change (if Nat.blt eff.toNat n then
              r1.withSet .a4 (.val ((b2 eff.toNat).toBitVec.zeroExtend 32))
                fun r' => some (CryptoSymStateV2.mk 0x6001_3dde#32 r' m0.toV2)
            else none) = _
    rw [hCond, hOffMod, ite_eq_left rfl, CryptoRegsV2.withSet_eq]
  have hLoadV2 : cryptoSymRunV2 2 cs0.toV2 =
      some ⟨0x6001_3dde#32,
            (r0.set .a3 (.val ((b1 off).toBitVec.zeroExtend 32))).set .a4
              (.val ((b2 off).toBitVec.zeroExtend 32)), m0.toV2⟩ :=
    (cryptoSymRunV2_succ_some (n := 1) boot0_lbu_13dd6 hStep1).trans
      (cryptoSymRunV2_succ_some (n := 0) boot0_lbu_13dda hStep2)
  rcases cryptoSymRunV2_sound env 2 hLoadV2
    ⟨hPc, hAg0, (CryptoMem.matches_iff_toV2 m0 frame st.mach.data.dmem).mp hMem⟩ with
    ⟨st2, hB2, hLog2, hM2Pc, hM2Regs, hM2MemV2⟩
  exact ⟨st2, hB2, hLog2, hM2Pc, hM2Regs,
    (CryptoMem.matches_iff_toV2 m0 frame st2.mach.data.dmem).mpr hM2MemV2⟩

private theorem memcmp_exit_zero (env : MmioEnv 32) (frame : Mem 32 → Prop)
    (dummy0 : CryptoRegion) (p1 p2 : BitVec 32) (n : Nat) (b1 b2 : Nat → UInt8)
    (regs : CryptoRegs) (ra sp0 : BitVec 32) (st : MmioState 32) (hRaAl : ra.toNat % 2 = 0)
    (hRaV : (regs.get .ra).eval = ra) (hSpV : (regs.get .sp).eval = sp0)
    (hPc : st.mach.pc = pc64 0x6001_3dea#32)
    (hAg : regs.agreesV1 ⟨dummy0, .byte p1 n b1, .byte p2 n b2⟩ st.mach.data.regs)
    (hMem : (CryptoMem.mk dummy0 (.byte p1 n b1) (.byte p2 n b2)).Matches frame st.mach.data.dmem) :
    ∃ st', Boot0Steps env 2 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = sp0 ∧
      (CryptoMem.mk dummy0 (.byte p1 n b1) (.byte p2 n b2)).Matches frame st'.mach.data.dmem ∧
      st'.mach.data.regs.get .a0 = 0#32 := by
  let cs : CryptoSymState := ⟨0x6001_3dea#32, regs, ⟨dummy0, .byte p1 n b1, .byte p2 n b2⟩⟩
  have hOk : (cryptoSymRun 1 cs).isSome = true := rfl
  rcases cryptoSymRun_sound_of_isSome env 1 hOk ⟨hPc, hAg, hMem⟩ with
    ⟨st1, hB1, hLog1, hM1Pc, hM1Regs, hM1Mem⟩
  have hMemEq :
      ((cryptoSymRun 1 cs).get hOk).mem = ⟨dummy0, .byte p1 n b1, .byte p2 n b2⟩ := by
    change CryptoMem.mk (dummy0.toV2.toV1D dummy0) (.byte p1 n b1) (.byte p2 n b2) = _
    rw [CryptoRegion.toV2_toV1D]
  have hRa1 : st1.mach.data.regs.get .ra = ra := by rw [(hM1Regs .ra).1]; exact hRaV
  rcases boot0Step_ret env hM1Pc hRa1 hRaAl boot0_ret_at_13dec with
    ⟨st2, hRet, hLog2, hPc2, hRegs2, hDmem2⟩
  exact ⟨st2, hB1.trans (.step hRet (.refl (cfg := bao1xCfg) st2)),
    hLog2.trans hLog1, hPc2,
    by rw [hRegs2, (hM1Regs .sp).1]; exact hSpV,
    by rw [hDmem2]; exact hMemEq ▸ hM1Mem,
    by rw [hRegs2, (hM1Regs .a0).1]; rfl⟩

private theorem memcmp_exit_diff (env : MmioEnv 32) (frame : Mem 32 → Prop)
    (dummy0 : CryptoRegion) (p1 p2 : BitVec 32) (n : Nat) (b1 b2 : Nat → UInt8)
    (rBase : CryptoRegs) (ra sp0 : BitVec 32) (x y : UInt8) (st : MmioState 32)
    (hRaAl : ra.toNat % 2 = 0) (hNe : x ≠ y)
    (hRaV : (rBase.get .ra).eval = ra) (hSpV : (rBase.get .sp).eval = sp0)
    (hPc : st.mach.pc = pc64 0x6001_3dee#32)
    (hAg : ((rBase.set .a3 (.val (x.toBitVec.zeroExtend 32))).set .a4
      (.val (y.toBitVec.zeroExtend 32))).agreesV1
      ⟨dummy0, .byte p1 n b1, .byte p2 n b2⟩ st.mach.data.regs)
    (hMem : (CryptoMem.mk dummy0 (.byte p1 n b1) (.byte p2 n b2)).Matches frame st.mach.data.dmem) :
    ∃ st', Boot0Steps env 2 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = sp0 ∧
      (CryptoMem.mk dummy0 (.byte p1 n b1) (.byte p2 n b2)).Matches frame st'.mach.data.dmem ∧
      st'.mach.data.regs.get .a0 ≠ 0#32 := by
  let regs : CryptoRegs :=
    (rBase.set .a3 (.val (x.toBitVec.zeroExtend 32))).set .a4 (.val (y.toBitVec.zeroExtend 32))
  let cs : CryptoSymState := ⟨0x6001_3dee#32, regs, ⟨dummy0, .byte p1 n b1, .byte p2 n b2⟩⟩
  have hOk : (cryptoSymRun 1 cs).isSome = true := rfl
  rcases cryptoSymRun_sound_of_isSome env 1 hOk ⟨hPc, hAg, hMem⟩ with
    ⟨st1, hB1, hLog1, hM1Pc, hM1Regs, hM1Mem⟩
  have hMemEq :
      ((cryptoSymRun 1 cs).get hOk).mem = ⟨dummy0, .byte p1 n b1, .byte p2 n b2⟩ := by
    change CryptoMem.mk (dummy0.toV2.toV1D dummy0) (.byte p1 n b1) (.byte p2 n b2) = _
    rw [CryptoRegion.toV2_toV1D]
  have hRa1 : st1.mach.data.regs.get .ra = ra := by rw [(hM1Regs .ra).1]; exact hRaV
  rcases boot0Step_ret env hM1Pc hRa1 hRaAl boot0_ret_at_13df2 with
    ⟨st2, hRet, hLog2, hPc2, hRegs2, hDmem2⟩
  have hDiffNZ : st2.mach.data.regs.get .a0 ≠ 0#32 := by
    rw [hRegs2, (hM1Regs .a0).1]
    change x.toBitVec.zeroExtend 32 - y.toBitVec.zeroExtend 32 ≠ 0#32
    intro hSub
    have hAdd := congrArg (· + y.toBitVec.zeroExtend 32) hSub
    rw [BitVec.sub_add_cancel, BitVec.zero_add] at hAdd
    exact hNe ((u8_zext32_inj _ _).mp hAdd)
  exact ⟨st2, hB1.trans (.step hRet (.refl (cfg := bao1xCfg) st2)),
    hLog2.trans hLog1, hPc2,
    by rw [hRegs2, (hM1Regs .sp).1]; exact hSpV,
    by rw [hDmem2]; exact hMemEq ▸ hM1Mem, hDiffNZ⟩

private theorem memcmp_step3 (env : MmioEnv 32) (frame : Mem 32 → Prop)
    (dummy0 : CryptoRegion) (p1 p2 : BitVec 32) (n rem off : Nat) (b1 b2 : Nat → UInt8)
    (rf0 : RegFile 32) (ra : BitVec 32) (st3 : MmioState 32)
    (hPc3 : st3.mach.pc = pc64 0x6001_3de2#32)
    (hAg3 : (((mkCryptoRegs rf0
      [(.a0, .ptr 1 p1 (BitVec.ofNat 32 off)), (.a1, .ptr 2 p2 (BitVec.ofNat 32 off)),
       (.a2, .val (BitVec.ofNat 32 (rem + 1))), (.ra, .val ra)]).set
      .a3 (.val ((b1 off).toBitVec.zeroExtend 32))).set
      .a4 (.val ((b2 off).toBitVec.zeroExtend 32))).agreesV1
      ⟨dummy0, .byte p1 n b1, .byte p2 n b2⟩ st3.mach.data.regs)
    (hMem3 : (CryptoMem.mk dummy0 (.byte p1 n b1) (.byte p2 n b2)).Matches
      frame st3.mach.data.dmem) :
    ∃ (st6 : MmioState 32) (cr6 : CryptoRegs),
      Boot0Steps env 3 st3 st6 ∧ st6.mmioLog = st3.mmioLog ∧
      st6.mach.pc = pc64 0x6001_3de8#32 ∧
      cr6.agreesV1 ⟨dummy0, .byte p1 n b1, .byte p2 n b2⟩ st6.mach.data.regs ∧
      (CryptoMem.mk dummy0 (.byte p1 n b1) (.byte p2 n b2)).Matches frame st6.mach.data.dmem ∧
      (cr6.get .ra).eval = ra ∧ (cr6.get .sp).eval = rf0.get .sp ∧
      st6.mach.data.regs.get .a2 = BitVec.ofNat 32 rem ∧
      st6.mach.data.regs.get .a0 = p1 + BitVec.ofNat 32 (off + 1) ∧
      st6.mach.data.regs.get .a1 = p2 + BitVec.ofNat 32 (off + 1) ∧
      st6.mach.data.regs.get .ra = ra ∧
      st6.mach.data.regs.get .sp = rf0.get .sp := by
  let m0 : CryptoMem := ⟨dummy0, .byte p1 n b1, .byte p2 n b2⟩
  let r2 : CryptoRegs :=
    ((mkCryptoRegs rf0
      [(.a0, .ptr 1 p1 (BitVec.ofNat 32 off)), (.a1, .ptr 2 p2 (BitVec.ofNat 32 off)),
       (.a2, .val (BitVec.ofNat 32 (rem + 1))), (.ra, .val ra)]).set
      .a3 (.val ((b1 off).toBitVec.zeroExtend 32))).set
      .a4 (.val ((b2 off).toBitVec.zeroExtend 32))
  let cs3 : CryptoSymState := ⟨0x6001_3de2#32, r2, m0⟩
  have hStepOk : (cryptoSymRun 3 cs3).isSome = true := rfl
  let cs6 := (cryptoSymRun 3 cs3).get hStepOk
  rcases cryptoSymRun_sound_of_isSome env 3 hStepOk ⟨hPc3, hAg3, hMem3⟩ with
    ⟨st6, hB6, hLog6, hM6Pc, hM6Regs, hM6Mem⟩
  have hCs6Mem : cs6.mem = ⟨dummy0, .byte p1 n b1, .byte p2 n b2⟩ := by
    change CryptoMem.mk (dummy0.toV2.toV1D dummy0) (.byte p1 n b1) (.byte p2 n b2) = _
    rw [CryptoRegion.toV2_toV1D]
  have hA2_6 : st6.mach.data.regs.get .a2 = BitVec.ofNat 32 rem := by
    rw [(hM6Regs .a2).1]
    change BitVec.ofNat 32 (rem + 1) + (-1 : Int64).toBitVec.setWidth 32 = _
    rw [BitVec.ofNat_add, BitVec.add_assoc,
        show BitVec.ofNat 32 1 + (-1 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        BitVec.add_zero]
  have hA0_6 : st6.mach.data.regs.get .a0 = p1 + BitVec.ofNat 32 (off + 1) := by
    rw [(hM6Regs .a0).1]
    change p1 + (BitVec.ofNat 32 off + (1 : Int64).toBitVec.setWidth 32) = _
    rw [show (1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]
  have hA1_6 : st6.mach.data.regs.get .a1 = p2 + BitVec.ofNat 32 (off + 1) := by
    rw [(hM6Regs .a1).1]
    change p2 + (BitVec.ofNat 32 off + (1 : Int64).toBitVec.setWidth 32) = _
    rw [show (1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]
  exact ⟨st6, cs6.regs, hB6, hLog6, hM6Pc, hCs6Mem ▸ hM6Regs, hCs6Mem ▸ hM6Mem, rfl, rfl,
    hA2_6, hA0_6, hA1_6, (hM6Regs .ra).1, (hM6Regs .sp).1⟩

private theorem memcmp_loop_correct (env : MmioEnv 32)
    (frame : Mem 32 → Prop) (dummy0 : CryptoRegion)
    (p1 p2 : BitVec 32) (n : Nat) (b1 b2 : Nat → UInt8) (ra : BitVec 32)
    (hn : n < 2 ^ 32) (hRaAl : ra.toNat % 2 = 0) :
    ∀ (rem : Nat) (off : Nat) (st : MmioState 32),
      0 < rem → off + rem ≤ n →
      st.mach.pc = pc64 0x6001_3dd6#32 →
      st.mach.data.regs.get .a0 = p1 + BitVec.ofNat 32 off →
      st.mach.data.regs.get .a1 = p2 + BitVec.ofNat 32 off →
      st.mach.data.regs.get .a2 = BitVec.ofNat 32 rem →
      st.mach.data.regs.get .ra = ra →
      (CryptoMem.mk dummy0 (.byte p1 n b1) (.byte p2 n b2)).Matches frame st.mach.data.dmem →
      ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
        st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
        (CryptoMem.mk dummy0 (.byte p1 n b1) (.byte p2 n b2)).Matches frame st'.mach.data.dmem ∧
        (st'.mach.data.regs.get .a0 = 0#32 ↔ ∀ i < rem, b1 (off + i) = b2 (off + i))
  | 0, _, _, hPos, _, _, _, _, _, _, _ => absurd hPos (Nat.lt_irrefl 0)
  | rem + 1, off, st, _, hBnd, hPc, hA0, hA1, hA2, hRa, hMem => by
    have hOffLtN : off < n :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos rem)) hBnd
    rcases memcmp_load_2steps env frame dummy0 p1 p2 n rem off b1 b2 ra st
      hn hOffLtN hPc hA0 hA1 hA2 hRa hMem with
      ⟨st2, hB2, hLog2, hPc2, hM2Regs, hM2Mem⟩
    have hA3 : st2.mach.data.regs.get .a3 = (b1 off).toBitVec.zeroExtend 32 := (hM2Regs .a3).1
    have hA4 : st2.mach.data.regs.get .a4 = (b2 off).toBitVec.zeroExtend 32 := (hM2Regs .a4).1
    rcases boot0Step_bne env hPc2 boot0_bne_13dde (by decide) with
      ⟨st3, hBne, hLog3, hPc3, hRegs3, hDmem3⟩
    by_cases hEqB : b1 off = b2 off
    · have hNeF : (st2.mach.data.regs.get .a3 != st2.mach.data.regs.get .a4) = false := by
        rw [hA3, hA4, hEqB]; exact bne_self_eq_false _
      simp only [hNeF, Bool.false_eq_true, ↓reduceIte] at hPc3
      rcases memcmp_step3 env frame dummy0 p1 p2 n rem off b1 b2 st.mach.data.regs ra st3 hPc3
        (by rw [hRegs3]; exact hM2Regs) (by rw [hDmem3]; exact hM2Mem) with
        ⟨st6, cr6, hB6, hLog6, hPc6, hM6Regs, hM6Mem, hRa6V, hSp6V,
         hA2_6, hA0_6, hA1_6, hRa6, hSp6⟩
      rcases boot0Step_bne env hPc6 boot0_bnez_13de8 (by decide) with
        ⟨st7, hBnez, hLog7, hPc7, hRegs7, hDmem7⟩
      cases rem with
      | zero =>
        have hZero : (st6.mach.data.regs.get .a2 != st6.mach.data.regs.get .x0) = false := by
          rw [hA2_6]; rfl
        simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hPc7
        rcases memcmp_exit_zero env frame dummy0 p1 p2 n b1 b2 cr6 ra
          (st.mach.data.regs.get .sp) st7 hRaAl hRa6V hSp6V hPc7
          (by rw [hRegs7]; exact hM6Regs) (by rw [hDmem7]; exact hM6Mem) with
          ⟨st9, hB9, hLog9, hPc9, hSp9, hMem9, hA0_9⟩
        exact ⟨_, st9, hB2.trans (.step hBne (hB6.trans (.step hBnez hB9))),
          by rw [hLog9, hLog7, hLog6, hLog3, hLog2], hPc9, hSp9, hMem9,
          fun _ i hi => by
            rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi), Nat.add_zero]; exact hEqB,
          fun _ => hA0_9⟩
      | succ rem' =>
        have hRem1Lt : rem' + 1 < 2 ^ 32 :=
          Nat.lt_trans (Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ off)) hBnd) hn
        have hNZ : (st6.mach.data.regs.get .a2 != st6.mach.data.regs.get .x0) = true := by
          rw [hA2_6, bne_iff_ne]
          intro hEq; have hTN := congrArg BitVec.toNat hEq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRem1Lt] at hTN
          exact Nat.succ_ne_zero rem' hTN
        simp only [hNZ, ↓reduceIte] at hPc7
        have hPc7' : st7.mach.pc = pc64 0x6001_3dd6#32 := hPc7
        have hBndNext : off + 1 + (rem' + 1) ≤ n := by
          rw [Nat.add_assoc, Nat.add_comm 1 (rem' + 1)]; exact hBnd
        rcases memcmp_loop_correct env frame dummy0 p1 p2 n b1 b2 ra hn hRaAl
          (rem' + 1) (off + 1) st7 (Nat.succ_pos rem') hBndNext hPc7'
          (by rw [hRegs7]; exact hA0_6) (by rw [hRegs7]; exact hA1_6)
          (by rw [hRegs7]; exact hA2_6) (by rw [hRegs7]; exact hRa6)
          (by rw [hDmem7]; exact hM6Mem) with
          ⟨k, stF, hBF, hLogF, hPcF, hSpF, hMemF, hIffF⟩
        refine ⟨_, stF, hB2.trans (.step hBne (hB6.trans (.step hBnez hBF))),
                by rw [hLogF, hLog7, hLog6, hLog3, hLog2], hPcF,
                by rw [hSpF, hRegs7, hSp6], hMemF, ?_⟩
        rw [hIffF]; constructor
        · intro hRest i hi
          cases i with
          | zero => rw [Nat.add_zero]; exact hEqB
          | succ j =>
            have h := hRest j (Nat.lt_of_succ_lt_succ hi)
            rwa [Nat.add_assoc, Nat.add_comm 1 j] at h
        · intro hAll j hj
          have h := hAll (j + 1) (Nat.succ_lt_succ hj)
          rwa [Nat.add_comm j 1, ← Nat.add_assoc] at h
    · have hNeT : (st2.mach.data.regs.get .a3 != st2.mach.data.regs.get .a4) = true := by
        rw [hA3, hA4, bne_iff_ne]; intro h; exact hEqB ((u8_zext32_inj _ _).mp h)
      simp only [hNeT, ↓reduceIte] at hPc3
      let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
        [(.a0, .ptr 1 p1 (BitVec.ofNat 32 off)), (.a1, .ptr 2 p2 (BitVec.ofNat 32 off)),
         (.a2, .val (BitVec.ofNat 32 (rem + 1))), (.ra, .val ra)]
      rcases memcmp_exit_diff env frame dummy0 p1 p2 n b1 b2 r0 ra
        (st.mach.data.regs.get .sp) (b1 off) (b2 off) st3 hRaAl hEqB rfl rfl hPc3
        (by rw [hRegs3]; exact hM2Regs) (by rw [hDmem3]; exact hM2Mem) with
        ⟨st5, hB5, hLog5, hPc5, hSp5, hMem5, hDiffNZ⟩
      exact ⟨_, st5, hB2.trans (.step hBne hB5), by rw [hLog5, hLog3, hLog2], hPc5, hSp5, hMem5,
        fun h0 => absurd h0 hDiffNZ, fun hAll => by
          have h0 := hAll 0 (Nat.succ_pos rem); rw [Nat.add_zero] at h0; exact absurd h0 hEqB⟩

/-- **Universal Inductive Machine-Code Proof of `memcmp` (`0x6001_3dd4..0x6001_3df2`):**
For ALL `n < 2^32`, ALL byte buffers `b1, b2`, and ALL environments `env`, `memcmp`
terminates in `Boot0Steps`, emits zero MMIO, preserves both buffers, returns to `ra`,
and returns **`a0 = 0#32 ↔ ∀ i < n, b1 i = b2 i`** (used by `verify_prehashed` and
`verify_strict` at `0x6000_6ce6` and `0x6001_38be` to compare 32-byte `R` encodings!). -/
public theorem bao1xBoot0_memcmp_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop) (dummy0 : CryptoRegion)
    (p1 p2 : BitVec 32) (n : Nat) (b1 b2 : Nat → UInt8) (ra : BitVec 32)
    (hn : n < 2 ^ 32) (hPc : st.mach.pc = pc64 PC_MEMCMP)
    (hA0 : st.mach.data.regs.get .a0 = p1) (hA1 : st.mach.data.regs.get .a1 = p2)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 n)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hMem : (CryptoMem.mk dummy0 (.byte p1 n b1) (.byte p2 n b2)).Matches frame st.mach.data.dmem) :
    ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      (CryptoMem.mk dummy0 (.byte p1 n b1) (.byte p2 n b2)).Matches frame st'.mach.data.dmem ∧
      (st'.mach.data.regs.get .a0 = 0#32 ↔ ∀ i < n, b1 i = b2 i) := by
  rcases boot0Step_beq env hPc boot0_beqz_13dd4 (by decide) with
    ⟨st1, hBeqz, hLog1, hPc1, hRegs1, hDmem1⟩
  cases n with
  | zero =>
    have hZ : (st.mach.data.regs.get .a2 == st.mach.data.regs.get .x0) = true := by
      rw [hA2]; rfl
    simp only [hZ, ↓reduceIte] at hPc1
    rcases memcmp_exit_zero env frame dummy0 p1 p2 0 b1 b2
      (CryptoRegsV2.ofRegFile st1.mach.data.regs) ra (st.mach.data.regs.get .sp) st1 hRaAl
      (by change st1.mach.data.regs.get .ra = ra; rw [hRegs1]; exact hRa)
      (by change st1.mach.data.regs.get .sp = _; rw [hRegs1]) hPc1
      (CryptoRegsV2.ofRegFile_agreesV1 ⟨dummy0, .byte p1 0 b1, .byte p2 0 b2⟩ _)
      (by rw [hDmem1]; exact hMem) with ⟨st3, hB3, hLog3, hPc3, hSp3, hMem3, hA0_3⟩
    exact ⟨_, st3, .step hBeqz hB3, hLog3.trans hLog1, hPc3, hSp3, hMem3,
      fun _ _ hi => absurd hi (Nat.not_lt_zero _), fun _ => hA0_3⟩
  | succ k =>
    have hNZ : (st.mach.data.regs.get .a2 == st.mach.data.regs.get .x0) = false := by
      rw [hA2, beq_eq_false_iff_ne]
      intro hEq; have hTN := congrArg BitVec.toNat hEq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hTN
      exact Nat.succ_ne_zero k hTN
    simp only [hNZ, Bool.false_eq_true, ↓reduceIte] at hPc1
    rcases memcmp_loop_correct env frame dummy0 p1 p2 (k + 1) b1 b2 ra hn hRaAl (k + 1) 0 st1
      (Nat.succ_pos k) (by rw [Nat.zero_add]; exact Nat.le_refl _) hPc1
      (by rw [hRegs1, hA0]; exact (BitVec.add_zero p1).symm)
      (by rw [hRegs1, hA1]; exact (BitVec.add_zero p2).symm)
      (by rw [hRegs1]; exact hA2) (by rw [hRegs1]; exact hRa) (by rw [hDmem1]; exact hMem) with
      ⟨steps, stF, hBF, hLogF, hPcF, hSpF, hMemF, hIffF⟩
    refine ⟨_, stF, .step hBeqz hBF, by rw [hLogF, hLog1], hPcF,
            by rw [hSpF, hRegs1], hMemF, ?_⟩
    simp only [Nat.zero_add] at hIffF; exact hIffF

/-! ### 3.5 `FieldElement2625::reduce` (`0x6000_f326..0x6000_f554`, 178 branchless RV32IMC insns) -/

private theorem div_pow2_lt {x k m : Nat} (hx : x < 2 ^ (k + m)) : x / 2 ^ k < 2 ^ m :=
  Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hx)

private theorem pow2_add_self_lt {a b : Nat} (ha : a < b) : 2 ^ b + 2 ^ a < 2 ^ (b + 1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide) ha) _

private theorem u64Hi_toNat (x : BitVec 64) : (u64Hi x).toNat = x.toNat / 2 ^ 32 := by
  unfold u64Hi; simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (div_pow2_lt (k := 32) (m := 32) x.isLt)

private theorem u64_shr_lo (x : BitVec 64) (k : Nat) (_hk : 0 < k) (hk32 : k < 32) :
    (u64Lo x).ushiftRight k ||| (u64Hi x <<< (32 - k)) = u64Lo (x.ushiftRight k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or]
  change ((u64Lo x >>> k).getLsbD i || (u64Hi x <<< (32 - k)).getLsbD i) =
      (u64Lo (x >>> k)).getLsbD i
  unfold u64Lo u64Hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
  simp only [hi, decide_true, Bool.true_and, Nat.zero_add]
  have hki64 : k + i < 64 := Nat.add_lt_add hk32 hi
  have h32 : k + (32 - k) = 32 := Nat.add_sub_of_le (Nat.le_of_lt hk32)
  by_cases hlt : i < 32 - k
  · have hki32 : k + i < 32 := by
      rw [← h32]; exact Nat.add_lt_add_left hlt k
    simp [hlt, hki32, hki64]
  · have hge : 32 - k ≤ i := Nat.le_of_not_lt hlt
    have hnot32 : ¬(k + i < 32) := Nat.not_lt.mpr (by rw [← h32]; exact Nat.add_le_add_left hge k)
    have hsub32 : i - (32 - k) < 32 := Nat.lt_of_le_of_lt (Nat.sub_le i (32 - k)) hi
    have hsum : 32 + (i - (32 - k)) = k + i :=
      calc 32 + (i - (32 - k)) = k + (32 - k) + (i - (32 - k)) := by rw [h32]
        _ = k + (32 - k + (i - (32 - k))) := Nat.add_assoc _ _ _
        _ = k + i := by rw [Nat.add_sub_of_le hge]
    simp [hlt, hnot32, hsub32, hsum, hki64]

private theorem u64_shr_lo' (x : BitVec 64) (k : Nat) (hk : 0 < k) (hk32 : k < 32) :
    (u64Hi x <<< (32 - k)) ||| (u64Lo x).ushiftRight k = u64Lo (x.ushiftRight k) := by
  rw [BitVec.or_comm]; exact u64_shr_lo x k hk hk32

private theorem u64_shr_hi (x : BitVec 64) (k : Nat) (_hk32 : k < 32) :
    (u64Hi x).ushiftRight k = u64Hi (x.ushiftRight k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (u64Hi x >>> k).getLsbD i = (u64Hi (x >>> k)).getLsbD i
  unfold u64Hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_ushiftRight]
  simp only [hi, decide_true, Bool.true_and]
  have heq : 32 + (k + i) = k + (32 + i) := Nat.add_left_comm 32 k i
  rw [heq]
  by_cases hlt : k + i < 32
  · have h64 : k + (32 + i) < 64 := by rw [← heq]; exact Nat.add_lt_add_left hlt 32
    simp [hlt, h64]
  · simp only [hlt, decide_false, Bool.false_and]
    rw [BitVec.getLsbD]
    have h64 : 64 ≤ k + (32 + i) := by
      rw [← heq]; exact Nat.add_le_add_left (Nat.le_of_not_lt hlt) 32
    exact (Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h64))).symm

private theorem u64_add_lo (x y : BitVec 64) : u64Lo x + u64Lo y = u64Lo (x + y) :=
  u64_add_lo_v2 x y

private theorem u64_add_hi (x y : BitVec 64) :
    (if (u64Lo x + u64Lo y).ult (u64Lo x) then 1#32 else 0#32) + (u64Hi x + u64Hi y) =
      u64Hi (x + y) :=
  u64_add_hi_v2 x y

private theorem u64_add_hi_r (x y : BitVec 64) :
    (u64Hi x + u64Hi y) + (if (u64Lo x + u64Lo y).ult (u64Lo x) then 1#32 else 0#32) =
      u64Hi (x + y) := by
  rw [BitVec.add_comm]; exact u64_add_hi x y

private theorem u64_add_hi_c (x y : BitVec 64) :
    (if (u64Lo x + u64Lo y).ult (u64Lo y) then 1#32 else 0#32) + (u64Hi y + u64Hi x) =
      u64Hi (x + y) := by
  rw [BitVec.add_comm x y, BitVec.add_comm (u64Lo x) (u64Lo y)]; exact u64_add_hi y x

private theorem u64_mul_lo (x : BitVec 64) (c : BitVec 32) :
    u64Lo x * c = u64Lo (x * c.zeroExtend 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, u64Lo_toNat, u64Lo_toNat, BitVec.toNat_mul]
  have hc : (c.zeroExtend 64).toNat = c.toNat := by
    change (c.setWidth 64).toNat = c.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans c.isLt (by decide))
  have hdvd : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  rw [hc, Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem u64_mul_hi (x : BitVec 64) (c : BitVec 32) :
    u64Hi x * c + rvMulhu (u64Lo x) c = u64Hi (x * c.zeroExtend 64) := by
  apply BitVec.eq_of_toNat_eq
  have hc : (c.zeroExtend 64).toNat = c.toNat := by
    change (c.setWidth 64).toNat = c.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans c.isLt (by decide))
  have hmulhu : (rvMulhu (u64Lo x) c).toNat = ((x.toNat % 2 ^ 32) * c.toNat) / 2 ^ 32 := by
    have h0 : rvMulhu (u64Lo x) c = u64Hi ((u64Lo x).zeroExtend 64 * c.zeroExtend 64) := rfl
    rw [h0, u64Hi_toNat, BitVec.toNat_mul, hc]
    have hlo : ((u64Lo x).zeroExtend 64).toNat = x.toNat % 2 ^ 32 := by
      change ((u64Lo x).setWidth 64).toNat = _
      rw [BitVec.toNat_setWidth, u64Lo_toNat]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    rw [hlo, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul'' (Nat.mod_lt _ (by decide)) c.isLt) (by decide))]
  rw [BitVec.toNat_add, BitVec.toNat_mul, u64Hi_toNat, u64Hi_toNat, BitVec.toNat_mul, hc, hmulhu]
  have hx := Nat.div_add_mod x.toNat (2 ^ 32)
  have hprod : x.toNat * c.toNat =
      (x.toNat / 2 ^ 32 * c.toNat) * 2 ^ 32 + (x.toNat % 2 ^ 32) * c.toNat := by
    conv => lhs; rw [← hx]
    rw [Nat.add_mul, Nat.mul_comm (2 ^ 32) _, Nat.mul_assoc, Nat.mul_comm (2 ^ 32) c.toNat,
        ← Nat.mul_assoc]
  rw [hprod]
  have h264 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  rw [h264, Nat.mod_mul_left_div_self]
  have hdiv : ((x.toNat / 2 ^ 32 * c.toNat) * 2 ^ 32 + (x.toNat % 2 ^ 32) * c.toNat) / 2 ^ 32 =
      x.toNat / 2 ^ 32 * c.toNat + ((x.toNat % 2 ^ 32) * c.toNat) / 2 ^ 32 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.add_comm]
  rw [hdiv]
  exact Nat.mod_add_mod _ _ _

private theorem u64_and_mask (x : BitVec 64) (m : BitVec 32) :
    u64Lo x &&& m = u64Lo (x &&& m.zeroExtend 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold u64Lo
  change ((x.extractLsb' 0 32) &&& m).getLsbD i = ((x &&& m.setWidth 64).extractLsb' 0 32).getLsbD i
  simp [hi, Nat.lt_trans hi (by decide : 32 < 64)]

private theorem u64_and_mask_hi (x : BitVec 64) (m : BitVec 32) :
    u64Hi (x &&& m.zeroExtend 64) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold u64Hi
  change ((x &&& m.setWidth 64).extractLsb' 32 32).getLsbD i = (0#32).getLsbD i
  simp [hi]

/-- Pure functional specification of `curve25519-dalek` `FieldElement2625::reduce`
(12 carry propagations + `19 * c9` wrap-around mod `2^255 - 19`). -/
@[expose] public def dalekReduceSpec (L : Fin 10 → BitVec 64) : Fin 10 → BitVec 32 :=
  let m26 : BitVec 64 := 0x03ffffff#64
  let m25 : BitVec 64 := 0x01ffffff#64
  let l0_0 := L ⟨0, by decide⟩; let l1_0 := L ⟨1, by decide⟩; let l2_0 := L ⟨2, by decide⟩
  let l3_0 := L ⟨3, by decide⟩; let l4_0 := L ⟨4, by decide⟩; let l5_0 := L ⟨5, by decide⟩
  let l6_0 := L ⟨6, by decide⟩; let l7_0 := L ⟨7, by decide⟩; let l8_0 := L ⟨8, by decide⟩
  let l9_0 := L ⟨9, by decide⟩
  let l0_1 := l0_0 &&& m26; let l1_1 := l1_0 + l0_0.ushiftRight 26
  let l4_1 := l4_0 &&& m26; let l5_1 := l5_0 + l4_0.ushiftRight 26
  let l1_2 := l1_1 &&& m25; let l2_1 := l2_0 + l1_1.ushiftRight 25
  let l5_2 := l5_1 &&& m25; let l6_1 := l6_0 + l5_1.ushiftRight 25
  let l2_2 := l2_1 &&& m26; let l3_1 := l3_0 + l2_1.ushiftRight 26
  let l6_2 := l6_1 &&& m26; let l7_1 := l7_0 + l6_1.ushiftRight 26
  let l3_2 := l3_1 &&& m25; let l4_2 := l4_1 + l3_1.ushiftRight 25
  let l7_2 := l7_1 &&& m25; let l8_1 := l8_0 + l7_1.ushiftRight 25
  let l4_3 := l4_2 &&& m26; let l5_3 := l5_2 + l4_2.ushiftRight 26
  let l8_2 := l8_1 &&& m26; let l9_1 := l9_0 + l8_1.ushiftRight 26
  let l9_2 := l9_1 &&& m25; let l0_2 := l0_1 + l9_1.ushiftRight 25 * 19#64
  let l0_3 := l0_2 &&& m26; let l1_3 := l1_2 + l0_2.ushiftRight 26
  fun i => match i.val with
  | 0 => u64Lo l0_3 | 1 => u64Lo l1_3 | 2 => u64Lo l2_2 | 3 => u64Lo l3_2 | 4 => u64Lo l4_3
  | 5 => u64Lo l5_3 | 6 => u64Lo l6_2 | 7 => u64Lo l7_2 | 8 => u64Lo l8_2 | _ => u64Lo l9_2

private theorem carry_add26_lt61 {a b : Nat} (ha : a < 2 ^ 60) (hb : b < 2 ^ 61) :
    a + b / 2 ^ 26 < 2 ^ 61 :=
  Nat.lt_trans (Nat.add_lt_add ha (div_pow2_lt (k := 26) (m := 35) hb))
    (pow2_add_self_lt (by decide : 35 < 60))

private theorem carry_add25_lt61 {a b : Nat} (ha : a < 2 ^ 60) (hb : b < 2 ^ 61) :
    a + b / 2 ^ 25 < 2 ^ 61 :=
  Nat.lt_trans (Nat.add_lt_add ha (div_pow2_lt (k := 25) (m := 36) hb))
    (pow2_add_self_lt (by decide : 36 < 60))

private theorem carry_mod_add_lt37 {a b : Nat} (hb : b < 2 ^ 61) :
    a % 2 ^ 26 + b / 2 ^ 25 < 2 ^ 37 :=
  Nat.lt_trans
    (Nat.add_lt_add (Nat.mod_lt a (Nat.two_pow_pos 26)) (div_pow2_lt (k := 25) (m := 36) hb))
    (by rw [Nat.add_comm]; exact pow2_add_self_lt (by decide : 26 < 36))

private theorem carry_mod25_add_lt26 {a b : Nat} (hb : b < 2 ^ 42) :
    a % 2 ^ 25 + b / 2 ^ 26 < 2 ^ 26 :=
  Nat.lt_trans
    (Nat.add_lt_add (Nat.mod_lt a (Nat.two_pow_pos 25)) (div_pow2_lt (k := 26) (m := 16) hb))
    (pow2_add_self_lt (by decide : 16 < 25))

private theorem carry_wrap19_lt42 {a b : Nat} (hb : b < 2 ^ 61) :
    a % 2 ^ 26 + b / 2 ^ 25 * 19 < 2 ^ 42 := by
  have hd : b / 2 ^ 25 < 2 ^ 36 := div_pow2_lt (k := 25) (m := 36) hb
  have hm : b / 2 ^ 25 * 19 < 2 ^ 41 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hd (by decide : 0 < 19))
      (by rw [show (41 : Nat) = 36 + 5 from rfl, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_left (by decide : 19 < 2 ^ 5) (Nat.two_pow_pos 36))
  exact Nat.lt_trans (Nat.add_lt_add (Nat.mod_lt a (Nat.two_pow_pos 26)) hm)
    (by rw [Nat.add_comm]; exact pow2_add_self_lt (by decide : 26 < 41))

private theorem reduce_telescope
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 c k19
     b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
     x1 x2 x3 x4 x5 x6 x7 x8 x9 n0m x1m x4m x5m : Nat}
    (hc9 : a9 + c = x9)
    (hs89 : a8 + x9 = x8 + b9) (hs78 : a7 + x8 = x7 + b8) (hs67 : a6 + x7 = x6 + b7)
    (hs45 : a4 + a5 = x4 + x5m) (hs56 : x5m + x6 = x5 + b6)
    (hs34 : a3 + x4 = x3 + x4m) (hs40 : x4m + x5 = b4 + b5)
    (hs23 : a2 + x3 = x2 + b3) (heq0 : a0 + a1 = n0m + x1m + k19)
    (hs12 : x1m + x2 = x1 + b2) (hs01 : n0m + x1 = b0 + b1) :
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) + c =
    (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9) + k19 := by
  rw [Nat.add_assoc (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8), hc9,
      Nat.add_assoc (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7), hs89,
      ← Nat.add_assoc (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7),
      Nat.add_assoc (a0 + a1 + a2 + a3 + a4 + a5 + a6), hs78,
      ← Nat.add_assoc (a0 + a1 + a2 + a3 + a4 + a5 + a6),
      Nat.add_assoc (a0 + a1 + a2 + a3 + a4 + a5), hs67,
      ← Nat.add_assoc (a0 + a1 + a2 + a3 + a4 + a5),
      Nat.add_assoc (a0 + a1 + a2 + a3), hs45,
      ← Nat.add_assoc (a0 + a1 + a2 + a3),
      Nat.add_assoc (a0 + a1 + a2), hs34,
      ← Nat.add_assoc (a0 + a1 + a2),
      Nat.add_assoc (a0 + a1 + a2 + x3 + x4m), hs56,
      ← Nat.add_assoc (a0 + a1 + a2 + x3 + x4m),
      Nat.add_assoc (a0 + a1 + a2 + x3), hs40,
      ← Nat.add_assoc (a0 + a1 + a2 + x3),
      Nat.add_assoc (a0 + a1), hs23, heq0,
      Nat.add_right_comm (n0m + x1m) k19,
      Nat.add_assoc n0m, ← Nat.add_assoc x1m, hs12,
      ← Nat.add_assoc n0m, ← Nat.add_assoc n0m, hs01,
      Nat.add_right_comm _ k19 b4, Nat.add_right_comm _ k19 b5,
      Nat.add_right_comm _ k19 b6, Nat.add_right_comm _ k19 b7,
      Nat.add_right_comm _ k19 b8, Nat.add_right_comm _ k19 b9]

private theorem mod_p25519_of_wrap (p A B c : Nat) (hpos : 0 < p) (hp : 2 ^ 255 = p + 19)
    (hEq : A + c * 2 ^ 255 = B + 19 * c) : A % p = B % p := by
  have hA : (A + c * p + 19 * c) % p = (B + 19 * c) % p := by
    rw [← hEq, hp, Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm c 19]
  rw [Nat.add_right_comm A (c * p) (19 * c), Nat.add_mul_mod_self_right] at hA
  have h1' : (A % p + (19 * c) % p) % p = (B % p + (19 * c) % p) % p := by
    rw [← Nat.add_mod, ← Nat.add_mod]; exact hA
  have hCancel : ∀ a b d, a < p → b < p → d < p → (a + d) % p = (b + d) % p → a = b := by
    intro a b d ha hb hd he
    have hSub : ∀ x, x < p → ¬(x + d < p) → (x + d) % p = x + d - p ∧ x + d - p < d :=
      fun x hx hge =>
        have hle := Nat.le_of_not_lt hge
        have h1 : x + d - p < d :=
          Nat.sub_lt_left_of_lt_add hle (Nat.add_lt_add_right hx d)
        ⟨by rw [Nat.mod_eq_sub_mod hle]; exact Nat.mod_eq_of_lt (Nat.lt_trans h1 hd), h1⟩
    by_cases c1 : a + d < p <;> by_cases c2 : b + d < p
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at he; exact Nat.add_right_cancel he
    · rcases hSub b hb c2 with ⟨hm, hlt⟩
      rw [Nat.mod_eq_of_lt c1, hm] at he
      exact absurd (he ▸ Nat.le_add_left d a) (Nat.not_le_of_lt hlt)
    · rcases hSub a ha c1 with ⟨hm, hlt⟩
      rw [hm, Nat.mod_eq_of_lt c2] at he
      exact absurd (he.symm ▸ Nat.le_add_left d b) (Nat.not_le_of_lt hlt)
    · rcases hSub a ha c1 with ⟨hm1, _⟩
      rcases hSub b hb c2 with ⟨hm2, _⟩
      rw [hm1, hm2] at he
      have h2 := congrArg (· + p) he
      rw [Nat.sub_add_cancel (Nat.le_of_not_lt c1),
          Nat.sub_add_cancel (Nat.le_of_not_lt c2)] at h2
      exact Nat.add_right_cancel h2
  exact hCancel _ _ _ (Nat.mod_lt A hpos) (Nat.mod_lt B hpos) (Nat.mod_lt (19 * c) hpos) h1'

/-- **Pure Algebraic Soundness of `dalekReduceSpec` (`<= std3`):**
For ALL 10-limb 64-bit inputs with `∀ i, (L i).toNat < 2 ^ 60`, `dalekReduceSpec L` is exact
modulo `p25519 = 2 ^ 255 - 19`, and every output limb fits cleanly within `< 2 ^ 26`! -/
private theorem dalekReduceSpec_mod_p25519 (L : Fin 10 → BitVec 64)
    (hBnd : ∀ i : Fin 10, (L i).toNat < 2 ^ 60) :
    fe2625Val (dalekReduceSpec L) % p25519 = fe2625Val64 L % p25519 ∧
    ∀ i : Fin 10, (dalekReduceSpec L i).toNat < 2 ^ 26 := by
  let l0 := L ⟨0, by decide⟩; let l1 := L ⟨1, by decide⟩; let l2 := L ⟨2, by decide⟩
  let l3 := L ⟨3, by decide⟩; let l4 := L ⟨4, by decide⟩; let l5 := L ⟨5, by decide⟩
  let l6 := L ⟨6, by decide⟩; let l7 := L ⟨7, by decide⟩; let l8 := L ⟨8, by decide⟩
  let l9 := L ⟨9, by decide⟩
  let b1_1 := l1 + l0.ushiftRight 26; let b5_1 := l5 + l4.ushiftRight 26
  let b2_1 := l2 + b1_1.ushiftRight 25; let b6_1 := l6 + b5_1.ushiftRight 25
  let b3_1 := l3 + b2_1.ushiftRight 26; let b7_1 := l7 + b6_1.ushiftRight 26
  let b4_2 := (l4 &&& 0x03ffffff#64) + b3_1.ushiftRight 25
  let b8_1 := l8 + b7_1.ushiftRight 25
  let b5_3 := (b5_1 &&& 0x01ffffff#64) + b4_2.ushiftRight 26
  let b9_1 := l9 + b8_1.ushiftRight 26
  let b0_2 := (l0 &&& 0x03ffffff#64) + b9_1.ushiftRight 25 * 19#64
  let b1_3 := (b1_1 &&& 0x01ffffff#64) + b0_2.ushiftRight 26
  let n0 := l0.toNat; let n1 := l1.toNat; let n2 := l2.toNat; let n3 := l3.toNat
  let n4 := l4.toNat; let n5 := l5.toNat; let n6 := l6.toNat; let n7 := l7.toNat
  let n8 := l8.toNat; let n9 := l9.toNat
  have b0 : n0 < 2 ^ 60 := hBnd ⟨0, by decide⟩; have b1 : n1 < 2 ^ 60 := hBnd ⟨1, by decide⟩
  have b2 : n2 < 2 ^ 60 := hBnd ⟨2, by decide⟩; have b3 : n3 < 2 ^ 60 := hBnd ⟨3, by decide⟩
  have b4 : n4 < 2 ^ 60 := hBnd ⟨4, by decide⟩; have b5 : n5 < 2 ^ 60 := hBnd ⟨5, by decide⟩
  have b6 : n6 < 2 ^ 60 := hBnd ⟨6, by decide⟩; have b7 : n7 < 2 ^ 60 := hBnd ⟨7, by decide⟩
  have b8 : n8 < 2 ^ 60 := hBnd ⟨8, by decide⟩; have b9 : n9 < 2 ^ 60 := hBnd ⟨9, by decide⟩
  let m1_1 := n1 + n0 / 2 ^ 26; let m5_1 := n5 + n4 / 2 ^ 26
  let m2_1 := n2 + m1_1 / 2 ^ 25; let m6_1 := n6 + m5_1 / 2 ^ 25
  let m3_1 := n3 + m2_1 / 2 ^ 26; let m7_1 := n7 + m6_1 / 2 ^ 26
  let m4_2 := n4 % 2 ^ 26 + m3_1 / 2 ^ 25; let m8_1 := n8 + m7_1 / 2 ^ 25
  let m5_3 := m5_1 % 2 ^ 25 + m4_2 / 2 ^ 26; let m9_1 := n9 + m8_1 / 2 ^ 26
  let m0_2 := n0 % 2 ^ 26 + m9_1 / 2 ^ 25 * 19; let m1_3 := m1_1 % 2 ^ 25 + m0_2 / 2 ^ 26
  have u1_1 : m1_1 < 2 ^ 61 := carry_add26_lt61 b1 (Nat.lt_trans b0 (by decide : 2 ^ 60 < 2 ^ 61))
  have u5_1 : m5_1 < 2 ^ 61 := carry_add26_lt61 b5 (Nat.lt_trans b4 (by decide : 2 ^ 60 < 2 ^ 61))
  have u2_1 := carry_add25_lt61 b2 u1_1; have u6_1 := carry_add25_lt61 b6 u5_1
  have u3_1 := carry_add26_lt61 b3 u2_1; have u7_1 := carry_add26_lt61 b7 u6_1
  have u4_2 := carry_mod_add_lt37 (a := n4) u3_1; have u8_1 := carry_add25_lt61 b8 u7_1
  have u5_3 := carry_mod25_add_lt26 (a := m5_1) (Nat.lt_trans u4_2 (by decide : 2 ^ 37 < 2 ^ 42))
  have u9_1 := carry_add26_lt61 b9 u8_1; have u0_2 := carry_wrap19_lt42 (a := n0) u9_1
  have u1_3 := carry_mod25_add_lt26 (a := m1_1) u0_2
  have lt64 : ∀ {x}, x < 2 ^ 61 → x < 2 ^ 64 := fun h => Nat.lt_trans h (by decide)
  have lt32 : ∀ {x}, x < 2 ^ 26 → x < 2 ^ 32 := fun h => Nat.lt_trans h (by decide)
  have hAS : ∀ {a b : BitVec 64} {k na nb : Nat},
      a.toNat = na → b.toNat = nb → na + nb / 2 ^ k < 2 ^ 61 →
      (a + b.ushiftRight k).toNat = na + nb / 2 ^ k := fun ha hb hu => by
    rw [BitVec.toNat_add, bv64_ushiftRight_toNat, ha, hb, Nat.mod_eq_of_lt (lt64 hu)]
  have h1_1 : b1_1.toNat = m1_1 := hAS rfl rfl u1_1
  have h5_1 : b5_1.toNat = m5_1 := hAS rfl rfl u5_1
  have h2_1 : b2_1.toNat = m2_1 := hAS rfl h1_1 u2_1
  have h6_1 : b6_1.toNat = m6_1 := hAS rfl h5_1 u6_1
  have h3_1 : b3_1.toNat = m3_1 := hAS rfl h2_1 u3_1
  have h7_1 : b7_1.toNat = m7_1 := hAS rfl h6_1 u7_1
  have h4_2 : b4_2.toNat = m4_2 := by
    rw [BitVec.toNat_add, bv64_and_m26_toNat, bv64_ushiftRight_toNat, h3_1,
        Nat.mod_eq_of_lt (Nat.lt_trans u4_2 (by decide : 2 ^ 37 < 2 ^ 64))]
  have h8_1 : b8_1.toNat = m8_1 := hAS rfl h7_1 u8_1
  have h5_3 : b5_3.toNat = m5_3 := by
    rw [BitVec.toNat_add, bv64_and_m25_toNat, h5_1, bv64_ushiftRight_toNat, h4_2,
        Nat.mod_eq_of_lt (Nat.lt_trans u5_3 (by decide : 2 ^ 26 < 2 ^ 64))]
  have h9_1 : b9_1.toNat = m9_1 := hAS rfl h8_1 u9_1
  have h0_2 : b0_2.toNat = m0_2 := by
    have hu64 : m0_2 < 2 ^ 64 := Nat.lt_trans u0_2 (by decide : 2 ^ 42 < 2 ^ 64)
    have hmul : m9_1 / 2 ^ 25 * 19 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_left (m9_1 / 2 ^ 25 * 19) (n0 % 2 ^ 26)) hu64
    rw [BitVec.toNat_add, bv64_and_m26_toNat, BitVec.toNat_mul, bv64_ushiftRight_toNat, h9_1,
        show (19#64 : BitVec 64).toNat = 19 from rfl, Nat.mod_eq_of_lt hmul, Nat.mod_eq_of_lt hu64]
  have h1_3 : b1_3.toNat = m1_3 := by
    rw [BitVec.toNat_add, bv64_and_m25_toNat, h1_1, bv64_ushiftRight_toNat, h0_2,
        Nat.mod_eq_of_lt (Nat.lt_trans u1_3 (by decide : 2 ^ 26 < 2 ^ 64))]
  have om26 : ∀ {x : BitVec 64} {m : Nat}, x.toNat = m →
      (u64Lo (x &&& 0x03ffffff#64)).toNat = m % 2 ^ 26 := fun h => by
    rw [u64Lo_toNat, bv64_and_m26_toNat, h,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 26)) (by decide))]
  have om25 : ∀ {x : BitVec 64} {m : Nat}, x.toNat = m →
      (u64Lo (x &&& 0x01ffffff#64)).toNat = m % 2 ^ 25 := fun h => by
    rw [u64Lo_toNat, bv64_and_m25_toNat, h,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 25)) (by decide))]
  have o0 : (dalekReduceSpec L ⟨0, by decide⟩).toNat = m0_2 % 2 ^ 26 := om26 h0_2
  have o1 : (dalekReduceSpec L ⟨1, by decide⟩).toNat = m1_3 := by
    change (u64Lo b1_3).toNat = _; rw [u64Lo_toNat, h1_3, Nat.mod_eq_of_lt (lt32 u1_3)]
  have o2 : (dalekReduceSpec L ⟨2, by decide⟩).toNat = m2_1 % 2 ^ 26 := om26 h2_1
  have o3 : (dalekReduceSpec L ⟨3, by decide⟩).toNat = m3_1 % 2 ^ 25 := om25 h3_1
  have o4 : (dalekReduceSpec L ⟨4, by decide⟩).toNat = m4_2 % 2 ^ 26 := om26 h4_2
  have o5 : (dalekReduceSpec L ⟨5, by decide⟩).toNat = m5_3 := by
    change (u64Lo b5_3).toNat = _; rw [u64Lo_toNat, h5_3, Nat.mod_eq_of_lt (lt32 u5_3)]
  have o6 : (dalekReduceSpec L ⟨6, by decide⟩).toNat = m6_1 % 2 ^ 26 := om26 h6_1
  have o7 : (dalekReduceSpec L ⟨7, by decide⟩).toNat = m7_1 % 2 ^ 25 := om25 h7_1
  have o8 : (dalekReduceSpec L ⟨8, by decide⟩).toNat = m8_1 % 2 ^ 26 := om26 h8_1
  have o9 : (dalekReduceSpec L ⟨9, by decide⟩).toNat = m9_1 % 2 ^ 25 := om25 h9_1
  constructor
  · unfold fe2625Val fe2625Val64
    rw [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9]
    have hNoSub :
        (m0_2 % 2 ^ 26 + m1_3 * 2 ^ 26 + m2_1 % 2 ^ 26 * 2 ^ 51 + m3_1 % 2 ^ 25 * 2 ^ 77 +
         m4_2 % 2 ^ 26 * 2 ^ 102 + m5_3 * 2 ^ 128 + m6_1 % 2 ^ 26 * 2 ^ 153 +
         m7_1 % 2 ^ 25 * 2 ^ 179 + m8_1 % 2 ^ 26 * 2 ^ 204 + m9_1 % 2 ^ 25 * 2 ^ 230) +
        (m9_1 / 2 ^ 25) * 2 ^ 255 =
        (n0 + n1 * 2 ^ 26 + n2 * 2 ^ 51 + n3 * 2 ^ 77 + n4 * 2 ^ 102 + n5 * 2 ^ 128 +
         n6 * 2 ^ 153 + n7 * 2 ^ 179 + n8 * 2 ^ 204 + n9 * 2 ^ 230) + 19 * (m9_1 / 2 ^ 25) := by
      have c9 : m9_1 % 2 ^ 25 * 2 ^ 230 + m9_1 / 2 ^ 25 * 2 ^ 255 = m9_1 * 2 ^ 230 := by
        have := Nat.div_add_mod m9_1 (2 ^ 25)
        have hp : (2 : Nat) ^ 255 = 2 ^ 25 * 2 ^ 230 := by decide
        rw [hp, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm (m9_1 / 2 ^ 25) (2 ^ 25),
            Nat.add_comm (m9_1 % 2 ^ 25) _, this]
      have eq0 : m0_2 % 2 ^ 26 + m1_3 * 2 ^ 26 =
          n0 % 2 ^ 26 + m1_1 % 2 ^ 25 * 2 ^ 26 + 19 * (m9_1 / 2 ^ 25) := by
        have c0 : m0_2 % 2 ^ 26 + m1_3 * 2 ^ 26 = m0_2 + m1_1 % 2 ^ 25 * 2 ^ 26 :=
          carry_preserves m0_2 (m1_1 % 2 ^ 25) 26
        rw [c0]; dsimp only [m0_2]
        rw [Nat.mul_comm (m9_1 / 2 ^ 25) 19, Nat.add_right_comm]
      have hScale : ∀ (x y k s : Nat),
          x % 2 ^ k * 2 ^ s + (y + x / 2 ^ k) * 2 ^ (k + s) = x * 2 ^ s + y * 2 ^ (k + s) := by
        intro x y k s
        calc x % 2 ^ k * 2 ^ s + (y + x / 2 ^ k) * 2 ^ (k + s)
            = (x % 2 ^ k + (y + x / 2 ^ k) * 2 ^ k) * 2 ^ s := by
                rw [Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul]
          _ = (x + y * 2 ^ k) * 2 ^ s := by rw [carry_preserves]
          _ = x * 2 ^ s + y * 2 ^ (k + s) := by rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
      exact reduce_telescope c9 (hScale m8_1 n9 26 204) (hScale m7_1 n8 25 179)
        (hScale m6_1 n7 26 153) (hScale m4_2 (m5_1 % 2 ^ 25) 26 102) (hScale m5_1 n6 25 128)
        (hScale m3_1 (n4 % 2 ^ 26) 25 77) (hScale n4 n5 26 102) (hScale m2_1 n3 26 51)
        eq0 (hScale m1_1 n2 25 26) (carry_preserves n0 n1 26)
    exact mod_p25519_of_wrap p25519 _ _ (m9_1 / 2 ^ 25) p25519_pos (by decide) hNoSub
  · exact fin10_cases
      (by rw [o0]; exact Nat.mod_lt _ (Nat.two_pow_pos 26)) (by rw [o1]; exact u1_3)
      (by rw [o2]; exact Nat.mod_lt _ (Nat.two_pow_pos 26))
      (by rw [o3]; exact Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 25)) (by decide))
      (by rw [o4]; exact Nat.mod_lt _ (Nat.two_pow_pos 26)) (by rw [o5]; exact u5_3)
      (by rw [o6]; exact Nat.mod_lt _ (Nat.two_pow_pos 26))
      (by rw [o7]; exact Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 25)) (by decide))
      (by rw [o8]; exact Nat.mod_lt _ (Nat.two_pow_pos 26))
      (by rw [o9]; exact Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 25)) (by decide))

/-- Tight radix-`25.5` output limb bound (`even < 2 ^ 26`, `odd < 3 * 2 ^ 24`) for
`dalekReduceSpec L`, unconditional for all `L : Fin 10 → BitVec 64`. -/
public theorem dalekReduceSpec_tight (L : Fin 10 → BitVec 64) :
    ∀ i : Fin 10, (dalekReduceSpec L i).toNat < if i.val % 2 = 0 then 2 ^ 26 else 3 * 2 ^ 24 := by
  let l0 := L ⟨0, by decide⟩; let l1 := L ⟨1, by decide⟩; let l2 := L ⟨2, by decide⟩
  let l3 := L ⟨3, by decide⟩; let l4 := L ⟨4, by decide⟩; let l5 := L ⟨5, by decide⟩
  let l6 := L ⟨6, by decide⟩; let l7 := L ⟨7, by decide⟩; let l8 := L ⟨8, by decide⟩
  let l9 := L ⟨9, by decide⟩
  let b1_1 := l1 + l0.ushiftRight 26; let b5_1 := l5 + l4.ushiftRight 26
  let b2_1 := l2 + b1_1.ushiftRight 25; let b6_1 := l6 + b5_1.ushiftRight 25
  let b3_1 := l3 + b2_1.ushiftRight 26; let b7_1 := l7 + b6_1.ushiftRight 26
  let b4_2 := (l4 &&& 0x03ffffff#64) + b3_1.ushiftRight 25
  let b8_1 := l8 + b7_1.ushiftRight 25; let b9_1 := l9 + b8_1.ushiftRight 26
  let b0_2 := (l0 &&& 0x03ffffff#64) + b9_1.ushiftRight 25 * 19#64
  have h3_24_lt32 : 3 * 2 ^ 24 < 2 ^ 32 := by
    have h1 : 3 * 2 ^ 24 < 2 ^ 2 * 2 ^ 24 :=
      Nat.mul_lt_mul_of_pos_right (by decide : 3 < 2 ^ 2) (Nat.two_pow_pos 24)
    rw [← Nat.pow_add] at h1
    exact Nat.lt_trans h1 (Nat.pow_lt_pow_right (by decide) (by decide : 2 + 24 < 32))
  have h26 : ∀ x : BitVec 64, (u64Lo (x &&& 0x03ffffff#64)).toNat < 2 ^ 26 := fun x => by
    have hm : x.toNat % 2 ^ 26 < 2 ^ 26 := Nat.mod_lt _ (Nat.two_pow_pos 26)
    have hlt32 : x.toNat % 2 ^ 26 < 2 ^ 32 :=
      Nat.lt_trans hm (Nat.pow_lt_pow_right (by decide) (by decide : 26 < 32))
    rw [u64Lo_toNat, bv64_and_m26_toNat, Nat.mod_eq_of_lt hlt32]; exact hm
  have h25 : ∀ x : BitVec 64, (u64Lo (x &&& 0x01ffffff#64)).toNat < 3 * 2 ^ 24 := fun x => by
    have hm : x.toNat % 2 ^ 25 < 2 ^ 25 := Nat.mod_lt _ (Nat.two_pow_pos 25)
    have hlt32 : x.toNat % 2 ^ 25 < 2 ^ 32 :=
      Nat.lt_trans hm (Nat.pow_lt_pow_right (by decide) (by decide : 25 < 32))
    have hlt3 : 2 ^ 25 < 3 * 2 ^ 24 := by
      rw [show (25 : Nat) = 1 + 24 from rfl, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right (by decide : 2 ^ 1 < 3) (Nat.two_pow_pos 24)
    rw [u64Lo_toNat, bv64_and_m25_toNat, Nat.mod_eq_of_lt hlt32]; exact Nat.lt_trans hm hlt3
  have hAdd : ∀ x y : BitVec 64, y.toNat < 2 ^ 44 →
      (u64Lo ((x &&& 0x01ffffff#64) + y.ushiftRight 26)).toNat < 3 * 2 ^ 24 := fun x y hy => by
    have hm : x.toNat % 2 ^ 25 < 2 ^ 25 := Nat.mod_lt _ (Nat.two_pow_pos 25)
    have hd : y.toNat / 2 ^ 26 < 2 ^ 18 := div_pow2_lt (k := 26) (m := 18) hy
    have hsum : x.toNat % 2 ^ 25 + y.toNat / 2 ^ 26 < 3 * 2 ^ 24 := by
      have h1 : x.toNat % 2 ^ 25 + y.toNat / 2 ^ 26 < 2 ^ 25 + 2 ^ 24 :=
        Nat.add_lt_add hm (Nat.lt_trans hd (Nat.pow_lt_pow_right (by decide) (by decide : 18 < 24)))
      have h2 : 2 ^ 25 + 2 ^ 24 = 3 * 2 ^ 24 := by
        rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul, Nat.one_mul,
            Nat.mul_comm 2 (2 ^ 24), ← Nat.pow_succ]
      rwa [h2] at h1
    have hlt32 : x.toNat % 2 ^ 25 + y.toNat / 2 ^ 26 < 2 ^ 32 := Nat.lt_trans hsum h3_24_lt32
    have hlt64 : x.toNat % 2 ^ 25 + y.toNat / 2 ^ 26 < 2 ^ 64 :=
      Nat.lt_trans hlt32 (Nat.pow_lt_pow_right (by decide) (by decide : 32 < 64))
    rw [u64Lo_toNat, BitVec.toNat_add, bv64_and_m25_toNat, bv64_ushiftRight_toNat,
        Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hlt32]
    exact hsum
  have hb42 : b4_2.toNat < 2 ^ 44 := by
    have h3 : (b3_1.ushiftRight 25).toNat < 2 ^ 39 := by
      rw [bv64_ushiftRight_toNat]; exact div_pow2_lt (k := 25) (m := 39) b3_1.isLt
    have hsum : l4.toNat % 2 ^ 26 + (b3_1.ushiftRight 25).toNat < 2 ^ 44 :=
      Nat.lt_trans
        (Nat.add_lt_add (Nat.mod_lt _ (Nat.two_pow_pos 26)) h3)
        (Nat.lt_trans (by rw [Nat.add_comm]; exact pow2_add_self_lt (by decide : 26 < 39))
          (Nat.pow_lt_pow_right (by decide) (by decide : 40 < 44)))
    have hlt64 : l4.toNat % 2 ^ 26 + (b3_1.ushiftRight 25).toNat < 2 ^ 64 :=
      Nat.lt_trans hsum (Nat.pow_lt_pow_right (by decide) (by decide : 44 < 64))
    rw [BitVec.toNat_add, bv64_and_m26_toNat, Nat.mod_eq_of_lt hlt64]; exact hsum
  have hb02 : b0_2.toNat < 2 ^ 44 := by
    have h9 : (b9_1.ushiftRight 25).toNat < 2 ^ 39 := by
      rw [bv64_ushiftRight_toNat]; exact div_pow2_lt (k := 25) (m := 39) b9_1.isLt
    have hm : (b9_1.ushiftRight 25 * 19#64).toNat < 2 ^ 44 - 2 ^ 26 := by
      have hp : (b9_1.ushiftRight 25).toNat * 19 < 19 * 2 ^ 39 := by
        rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left h9 (by decide)
      have hp44 : 19 * 2 ^ 39 < 2 ^ 44 := by
        rw [show (44 : Nat) = 5 + 39 from rfl, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right (by decide : 19 < 2 ^ 5) (Nat.two_pow_pos 39)
      have hp64 : (b9_1.ushiftRight 25).toNat * 19 < 2 ^ 64 :=
        Nat.lt_trans (Nat.lt_trans hp hp44) (Nat.pow_lt_pow_right (by decide) (by decide : 44 < 64))
      rw [BitVec.toNat_mul, show (19#64 : BitVec 64).toNat = 19 from rfl, Nat.mod_eq_of_lt hp64]
      have h19 : 19 * 2 ^ 39 + 2 ^ 26 ≤ 2 ^ 44 := by
        have h26 : 2 ^ 26 ≤ 13 * 2 ^ 39 :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide : 26 ≤ 39))
            (Nat.le_mul_of_pos_left _ (by decide : 0 < 13))
        have hsum : 19 * 2 ^ 39 + 13 * 2 ^ 39 = 2 ^ 44 := by
          rw [← Nat.add_mul, show (19 + 13 : Nat) = 2 ^ 5 from rfl, ← Nat.pow_add]
        exact hsum ▸ Nat.add_le_add_left h26 _
      exact Nat.lt_of_lt_of_le hp (Nat.le_sub_of_add_le h19)
    have hsum : l0.toNat % 2 ^ 26 + (b9_1.ushiftRight 25 * 19#64).toNat < 2 ^ 44 := by
      have h26le : 2 ^ 26 ≤ 2 ^ 44 := Nat.pow_le_pow_right (by decide) (by decide : 26 ≤ 44)
      have h1 := Nat.add_lt_add (Nat.mod_lt l0.toNat (Nat.two_pow_pos 26)) hm
      rwa [Nat.add_sub_of_le h26le] at h1
    have hlt64 : l0.toNat % 2 ^ 26 + (b9_1.ushiftRight 25 * 19#64).toNat < 2 ^ 64 :=
      Nat.lt_trans hsum (Nat.pow_lt_pow_right (by decide) (by decide : 44 < 64))
    rw [BitVec.toNat_add, bv64_and_m26_toNat, Nat.mod_eq_of_lt hlt64]; exact hsum
  exact fin10_cases
    (by dsimp only; rw [ite_eq_left rfl]; exact h26 b0_2)
    (by dsimp only; rw [ite_eq_right (by decide)]; exact hAdd b1_1 b0_2 hb02)
    (by dsimp only; rw [ite_eq_left rfl]; exact h26 b2_1)
    (by dsimp only; rw [ite_eq_right (by decide)]; exact h25 b3_1)
    (by dsimp only; rw [ite_eq_left rfl]; exact h26 b4_2)
    (by dsimp only; rw [ite_eq_right (by decide)]; exact hAdd b5_1 b4_2 hb42)
    (by dsimp only; rw [ite_eq_left rfl]; exact h26 b6_1)
    (by dsimp only; rw [ite_eq_right (by decide)]; exact h25 b7_1)
    (by dsimp only; rw [ite_eq_left rfl]; exact h26 b8_1)
    (by dsimp only; rw [ite_eq_right (by decide)]; exact h25 b9_1)

public theorem dalekReduceSpec_limb9_lt (L : Fin 10 → BitVec 64) :
    (dalekReduceSpec L ⟨9, by decide⟩).toNat < 2 ^ 25 := by
  have h : ∀ x : BitVec 64, (u64Lo (x &&& 0x01ffffff#64)).toNat < 2 ^ 25 := fun x => by
    have hm : x.toNat % 2 ^ 25 < 2 ^ 25 := Nat.mod_lt _ (Nat.two_pow_pos 25)
    have hlt32 : x.toNat % 2 ^ 25 < 2 ^ 32 :=
      Nat.lt_trans hm (Nat.pow_lt_pow_right (by decide) (by decide : 25 < 32))
    rw [u64Lo_toNat, bv64_and_m25_toNat, Nat.mod_eq_of_lt hlt32]; exact hm
  exact h _

private theorem u64_and_m26 (x : BitVec 64) :
    u64Lo x &&& 0x03ffffff#32 = u64Lo (x &&& 0x03ffffff#64) :=
  u64_and_mask x 0x03ffffff#32

private theorem u64_and_m25 (x : BitVec 64) :
    u64Lo x &&& 0x01ffffff#32 = u64Lo (x &&& 0x01ffffff#64) :=
  u64_and_mask x 0x01ffffff#32

private theorem u64_and_m26_hi (x : BitVec 64) : u64Hi (x &&& 0x03ffffff#64) = 0#32 :=
  u64_and_mask_hi x 0x03ffffff#32

private theorem u64_add_hi_comm_sum (x y : BitVec 64) :
    (u64Hi y + u64Hi x) + (if (u64Lo x + u64Lo y).ult (u64Lo x) then 1#32 else 0#32) =
      u64Hi (x + y) := by
  rw [BitVec.add_comm (u64Hi y) (u64Hi x)]; exact u64_add_hi_r x y

private theorem u64_add_hi_comm_inner (x y : BitVec 64) :
    (if (u64Lo x + u64Lo y).ult (u64Lo x) then 1#32 else 0#32) + (u64Hi y + u64Hi x) =
      u64Hi (x + y) := by
  rw [BitVec.add_comm (u64Hi y) (u64Hi x)]; exact u64_add_hi x y

private theorem fe2625_reduce_chunks12 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn : BitVec 32) (stackW outInit inW : Nat → BitVec 32)
    (L : Fin 10 → BitVec 64) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_REDUCE)
    (hSp : st.mach.data.regs.get .sp = spBase + 32#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hInLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hInHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i))
    (hMem : (CryptoMem.mk (.word spBase 8 stackW) (.word pOut 10 outInit)
      (.word pIn 20 inW)).Matches frame st.mach.data.dmem) :
    let l0 := L ⟨0, by decide⟩; let l1 := L ⟨1, by decide⟩; let l2 := L ⟨2, by decide⟩
    let l3 := L ⟨3, by decide⟩; let l4 := L ⟨4, by decide⟩; let l5 := L ⟨5, by decide⟩
    let l6 := L ⟨6, by decide⟩; let l7 := L ⟨7, by decide⟩
    let l1_1 := l1 + l0.ushiftRight 26; let l5_1 := l5 + l4.ushiftRight 26
    let l2_1 := l2 + l1_1.ushiftRight 25; let l6_1 := l6 + l5_1.ushiftRight 25
    let l3_1 := l3 + l2_1.ushiftRight 26; let l7_1 := l7 + l6_1.ushiftRight 26
    ∃ (st2b : MmioState 32) (stackW1 : Nat → BitVec 32),
      Boot0Steps env 79 st st2b ∧ st2b.mmioLog = st.mmioLog ∧
      st2b.mach.pc = pc64 0x6000_f41c#32 ∧
      (CryptoMem.mk (.word spBase 8 stackW1) (.word pOut 10 outInit)
        (.word pIn 20 inW)).Matches frame st2b.mach.data.dmem ∧
      (List.range 8).map stackW1 =
        [st.mach.data.regs.get .s7, st.mach.data.regs.get .s6, st.mach.data.regs.get .s5,
         st.mach.data.regs.get .s4, st.mach.data.regs.get .s3, st.mach.data.regs.get .s2,
         st.mach.data.regs.get .s1, st.mach.data.regs.get .s0] ∧
      st2b.mach.data.regs.get .sp = spBase + 0#32 ∧
      st2b.mach.data.regs.get .a0 = pOut + 0#32 ∧
      st2b.mach.data.regs.get .a1 = pIn + 0#32 ∧
      st2b.mach.data.regs.get .ra = ra ∧
      st2b.mach.data.regs.get .t0 = u64Lo l1_1 ∧ st2b.mach.data.regs.get .t1 = u64Lo l5_1 ∧
      st2b.mach.data.regs.get .a6 = u64Lo l0 ∧ st2b.mach.data.regs.get .a7 = u64Lo l4 ∧
      st2b.mach.data.regs.get .t2 = u64Lo l2_1 ∧ st2b.mach.data.regs.get .t6 = u64Lo l6_1 ∧
      st2b.mach.data.regs.get .s5 = u64Lo l3_1 ∧ st2b.mach.data.regs.get .a2 = u64Hi l3_1 ∧
      st2b.mach.data.regs.get .s3 = u64Lo l7_1 ∧ st2b.mach.data.regs.get .s4 = u64Hi l7_1 ∧
      st2b.mach.data.regs.get .t3 = u64Lo (l3_1.ushiftRight 25) ∧
      st2b.mach.data.regs.get .t4 = u64Lo (l7_1.ushiftRight 25) ∧
      (st2b.mach.data.regs.get .s8, st2b.mach.data.regs.get .s9,
       st2b.mach.data.regs.get .s10, st2b.mach.data.regs.get .s11) =
      (st.mach.data.regs.get .s8, st.mach.data.regs.get .s9,
       st.mach.data.regs.get .s10, st.mach.data.regs.get .s11) := by
  let l0 := L ⟨0, by decide⟩; let l1 := L ⟨1, by decide⟩; let l2 := L ⟨2, by decide⟩
  let l3 := L ⟨3, by decide⟩; let l4 := L ⟨4, by decide⟩; let l5 := L ⟨5, by decide⟩
  let l6 := L ⟨6, by decide⟩; let l7 := L ⟨7, by decide⟩
  have hi0 : inW 0 = u64Lo l0 := hInLo ⟨0, by decide⟩
  have hi1 : inW 1 = u64Hi l0 := hInHi ⟨0, by decide⟩
  have hi2 : inW 2 = u64Lo l1 := hInLo ⟨1, by decide⟩
  have hi3 : inW 3 = u64Hi l1 := hInHi ⟨1, by decide⟩
  have hi4 : inW 4 = u64Lo l2 := hInLo ⟨2, by decide⟩
  have hi5 : inW 5 = u64Hi l2 := hInHi ⟨2, by decide⟩
  have hi6 : inW 6 = u64Lo l3 := hInLo ⟨3, by decide⟩
  have hi7 : inW 7 = u64Hi l3 := hInHi ⟨3, by decide⟩
  have hi8 : inW 8 = u64Lo l4 := hInLo ⟨4, by decide⟩
  have hi9 : inW 9 = u64Hi l4 := hInHi ⟨4, by decide⟩
  have hi10 : inW 10 = u64Lo l5 := hInLo ⟨5, by decide⟩
  have hi11 : inW 11 = u64Hi l5 := hInHi ⟨5, by decide⟩
  have hi12 : inW 12 = u64Lo l6 := hInLo ⟨6, by decide⟩
  have hi13 : inW 13 = u64Hi l6 := hInHi ⟨6, by decide⟩
  have hi14 : inW 14 = u64Lo l7 := hInLo ⟨7, by decide⟩
  have hi15 : inW 15 = u64Hi l7 := hInHi ⟨7, by decide⟩
  let l1_1 := l1 + l0.ushiftRight 26; let l5_1 := l5 + l4.ushiftRight 26
  let l2_1 := l2 + l1_1.ushiftRight 25; let l6_1 := l6 + l5_1.ushiftRight 25
  let l3_1 := l3 + l2_1.ushiftRight 26; let l7_1 := l7 + l6_1.ushiftRight 26
  let m0 : CryptoMem := ⟨.word spBase 8 stackW, .word pOut 10 outInit, .word pIn 20 inW⟩
  let r0 : CryptoRegs := mkCryptoRegs st.mach.data.regs
    [(.sp, .ptr 0 spBase 32#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32), (.ra, .val ra)]
  have hAg0 : r0.agreesV1 m0 st.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, hSp, rfl⟩
    · exact ⟨Reg.noConfusion, hA0.trans (BitVec.add_zero pOut).symm, rfl⟩
    · exact ⟨Reg.noConfusion, hA1.trans (BitVec.add_zero pIn).symm, rfl⟩
    · exact ⟨Reg.noConfusion, hRa, trivial⟩
  let e1Lo := inW 2 + ((inW 0).ushiftRight 26 ||| (inW 1 <<< 6))
  let e5Lo := inW 10 + ((inW 8).ushiftRight 26 ||| (inW 9 <<< 6))
  let hiOf (r : CryptoRegs) :=
    ((r.get .s8).eval, (r.get .s9).eval, (r.get .s10).eval, (r.get .s11).eval)
  let hiRf (rf : RegFile 32) := (rf.get .s8, rf.get .s9, rf.get .s10, rf.get .s11)
  let ev (s : CryptoSymState) (r : Reg) := (s.regs.get r).eval
  let sum1 (s : CryptoSymState) :=
    (((s.pc, hiOf s.regs), (ev s .sp, ev s .a0, ev s .a1, ev s .ra)),
     ((ev s .t0, ev s .a4, ev s .a2, ev s .t1), (ev s .a5, ev s .a6, ev s .a7, ev s .t4),
      (ev s .t2, ev s .s2, ev s .t5, ev s .s0)),
     ((ev s .s5, ev s .s6, ev s .s4, (List.range 8).map (getWordFn stackW s.mem.r0)),
      (s.mem.r0.base, s.mem.r0.size, isWordReg s.mem.r0, (s.mem.r1, s.mem.r2))))
  let rf0 := st.mach.data.regs
  let exp1 :=
    (((0x6000_f3a8#32, hiRf rf0), (spBase + 0#32, pOut + 0#32, pIn + 0#32, ra)),
     ((e1Lo, (if e1Lo.ult (inW 2) then 1#32 else 0#32) + ((inW 1).ushiftRight 26 + inW 3),
       e1Lo.ushiftRight 25, e5Lo),
      (((inW 9).ushiftRight 26 + inW 11) + (if e5Lo.ult (inW 10) then 1#32 else 0#32),
       inW 0, inW 8, inW 4),
      (inW 5, inW 6, inW 7, inW 12)),
     ((inW 13, inW 14, inW 15,
       [rf0.get .s7, rf0.get .s6, rf0.get .s5, rf0.get .s4,
        rf0.get .s3, rf0.get .s2, rf0.get .s1, rf0.get .s0]),
      (spBase, 32, true, (CryptoRegion.word pOut 10 outInit, CryptoRegion.word pIn 20 inW))))
  have hSum1 : (cryptoSymRun 42 ⟨PC_FE2625_REDUCE, r0, m0⟩).map sum1 = some exp1 := rfl
  rcases option_map_some_exists hSum1 with ⟨cs1, hTr1, hR1⟩
  let stackW1 := getWordFn stackW cs1.mem.r0
  rcases cryptoSymRun_sound env 42 hTr1 ⟨hPc, hAg0, hMem⟩ with
    ⟨st1, hB1, hLog1, hPc1, hRegs1, hMem1⟩
  have hStack1Eq : cs1.mem = ⟨.word spBase 8 stackW1, .word pOut 10 outInit, .word pIn 20 inW⟩ :=
    cryptoMem_eq
      (cryptoRegion_eq_word 8 stackW (congrArg (fun x => x.2.2.2.1) hR1)
        (congrArg (fun x => x.2.2.2.2.1) hR1) (congrArg (fun x => x.2.2.2.2.2.1) hR1))
      (congrArg (fun x => x.2.2.2.2.2.2.1) hR1) (congrArg (fun x => x.2.2.2.2.2.2.2) hR1)
  have he1Lo : e1Lo = u64Lo l1 + u64Lo (l0.ushiftRight 26) := by
    dsimp only [e1Lo]; rw [hi0, hi1, hi2, u64_shr_lo l0 26 (by decide) (by decide)]
  have he5Lo : e5Lo = u64Lo l5 + u64Lo (l4.ushiftRight 26) := by
    dsimp only [e5Lo]; rw [hi8, hi9, hi10, u64_shr_lo l4 26 (by decide) (by decide)]
  have h1_t0 : st1.mach.data.regs.get .t0 = u64Lo l1_1 := by
    rw [(hRegs1 .t0).1, show (cs1.regs.get .t0).eval = e1Lo from congrArg (fun x => x.2.1.1.1) hR1,
        he1Lo, u64_add_lo]
  have h1_a4 : st1.mach.data.regs.get .a4 = u64Hi l1_1 := by
    rw [(hRegs1 .a4).1, show (cs1.regs.get .a4).eval = _ from congrArg (·.2.1.1.2.1) hR1]
    dsimp only [exp1]
    rw [he1Lo, hi1, hi2, hi3, u64_shr_hi l0 26 (by decide), u64_add_hi_comm_inner]
  have h1_a2 : st1.mach.data.regs.get .a2 = (u64Lo l1_1).ushiftRight 25 := by
    rw [(hRegs1 .a2).1, show (cs1.regs.get .a2).eval = _ from congrArg (·.2.1.1.2.2.1) hR1]
    dsimp only [exp1]; rw [he1Lo, u64_add_lo]
  have h1_t1 : st1.mach.data.regs.get .t1 = u64Lo l5_1 := by
    rw [(hRegs1 .t1).1, show (cs1.regs.get .t1).eval = e5Lo from congrArg (·.2.1.1.2.2.2) hR1,
        he5Lo, u64_add_lo]
  have h1_a5 : st1.mach.data.regs.get .a5 = u64Hi l5_1 := by
    rw [(hRegs1 .a5).1, show (cs1.regs.get .a5).eval = _ from congrArg (·.2.1.2.1.1) hR1]
    dsimp only [exp1]
    rw [he5Lo, hi9, hi10, hi11, u64_shr_hi l4 26 (by decide), u64_add_hi_comm_sum]
  let m1 : CryptoMem := ⟨.word spBase 8 stackW1, .word pOut 10 outInit, .word pIn 20 inW⟩
  let r1c : CryptoRegs := mkCryptoRegs st1.mach.data.regs
    [(.sp, .ptr 0 spBase 0#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32), (.ra, .val ra),
     (.t0, .val (u64Lo l1_1)), (.a4, .val (u64Hi l1_1)), (.a2, .val ((u64Lo l1_1).ushiftRight 25)),
     (.t1, .val (u64Lo l5_1)), (.a5, .val (u64Hi l5_1)),
     (.a6, .val (u64Lo l0)), (.a7, .val (u64Lo l4)),
     (.t4, .val (u64Lo l2)), (.t2, .val (u64Hi l2)), (.s2, .val (u64Lo l3)), (.t5, .val (u64Hi l3)),
     (.s0, .val (u64Lo l6)), (.s5, .val (u64Hi l6)), (.s6, .val (u64Lo l7)), (.s4, .val (u64Hi l7))]
  have hAg1c : r1c.agreesV1 m1 st1.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, (hRegs1 .sp).1.trans (congrArg (fun x => x.1.2.1) hR1), rfl⟩
    · exact ⟨Reg.noConfusion, (hRegs1 .a0).1.trans (congrArg (fun x => x.1.2.2.1) hR1), rfl⟩
    · exact ⟨Reg.noConfusion, (hRegs1 .a1).1.trans (congrArg (fun x => x.1.2.2.2.1) hR1), rfl⟩
    · exact ⟨Reg.noConfusion, (hRegs1 .ra).1.trans (congrArg (fun x => x.1.2.2.2.2) hR1), trivial⟩
    · exact ⟨Reg.noConfusion, h1_t0, trivial⟩
    · exact ⟨Reg.noConfusion, h1_a4, trivial⟩
    · exact ⟨Reg.noConfusion, h1_a2, trivial⟩
    · exact ⟨Reg.noConfusion, h1_t1, trivial⟩
    · exact ⟨Reg.noConfusion, h1_a5, trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs1 .a6).1.trans ((congrArg (·.2.1.2.1.2.1) hR1).trans hi0),
        trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs1 .a7).1.trans ((congrArg (·.2.1.2.1.2.2.1) hR1).trans hi8),
        trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs1 .t4).1.trans ((congrArg (·.2.1.2.1.2.2.2) hR1).trans hi4),
        trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs1 .t2).1.trans ((congrArg (·.2.1.2.2.1) hR1).trans hi5),
        trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs1 .s2).1.trans ((congrArg (·.2.1.2.2.2.1) hR1).trans hi6),
        trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs1 .t5).1.trans ((congrArg (·.2.1.2.2.2.2.1) hR1).trans hi7),
        trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs1 .s0).1.trans ((congrArg (·.2.1.2.2.2.2.2) hR1).trans hi12),
        trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs1 .s5).1.trans ((congrArg (·.2.2.1.1) hR1).trans hi13), trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs1 .s6).1.trans ((congrArg (·.2.2.1.2.1) hR1).trans hi14),
        trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs1 .s4).1.trans ((congrArg (·.2.2.1.2.2.1) hR1).trans hi15),
        trivial⟩
  let e2Lo := u64Lo l2 + ((u64Lo l1_1).ushiftRight 25 ||| (u64Hi l1_1 <<< 7))
  let e6Lo := u64Lo l6 + ((u64Lo l5_1).ushiftRight 25 ||| (u64Hi l5_1 <<< 7))
  let sum2a (s : CryptoSymState) :=
    (((s.pc, hiOf s.regs), (ev s .sp, ev s .a0, ev s .a1, ev s .ra)),
     ((ev s .t0, ev s .t1, ev s .a6, ev s .a7), (ev s .s2, ev s .t5, ev s .s6, ev s .s4)),
     ((ev s .t2, ev s .a2, ev s .s0, ev s .t6), (ev s .a5, ev s .a3, s.mem)))
  let exp2a :=
    (((0x6000_f3dc#32, hiRf st1.mach.data.regs), (spBase + 0#32, pOut + 0#32, pIn + 0#32, ra)),
     ((u64Lo l1_1, u64Lo l5_1, u64Lo l0, u64Lo l4),
      (u64Lo l3, u64Hi l3, u64Lo l7, u64Hi l7)),
     ((e2Lo,
       (if e2Lo.ult (u64Lo l2) then 1#32 else 0#32) + ((u64Hi l1_1).ushiftRight 25 + u64Hi l2),
       e2Lo.ushiftRight 26, e6Lo),
      (((u64Hi l5_1).ushiftRight 25 + u64Hi l6) + (if e6Lo.ult (u64Lo l6) then 1#32 else 0#32),
       e6Lo.ushiftRight 26, m1)))
  have hSum2a : (cryptoSymRun 17 ⟨0x6000_f3a8#32, r1c, m1⟩).map sum2a = some exp2a := rfl
  rcases option_map_some_exists hSum2a with ⟨cs2a, hTr2a, hR2a⟩
  rcases cryptoSymRun_sound env 17 hTr2a
    ⟨hPc1.trans (congrArg pc64 (congrArg (fun x => x.1.1.1) hR1)), hAg1c, hStack1Eq ▸ hMem1⟩ with
    ⟨st2a, hB2a, hLog2a, hPc2a, hRegs2a, hMem2a⟩
  have he2Lo : e2Lo = u64Lo l2 + u64Lo (l1_1.ushiftRight 25) := by
    dsimp only [e2Lo]; rw [u64_shr_lo l1_1 25 (by decide) (by decide)]
  have he6Lo : e6Lo = u64Lo l6 + u64Lo (l5_1.ushiftRight 25) := by
    dsimp only [e6Lo]; rw [u64_shr_lo l5_1 25 (by decide) (by decide)]
  have h2a_t2 : st2a.mach.data.regs.get .t2 = u64Lo l2_1 := by
    rw [(hRegs2a .t2).1, show (cs2a.regs.get .t2).eval = e2Lo from
        congrArg (fun x => x.2.2.1.1) hR2a, he2Lo, u64_add_lo]
  have h2a_a2 : st2a.mach.data.regs.get .a2 = u64Hi l2_1 := by
    rw [(hRegs2a .a2).1, show (cs2a.regs.get .a2).eval = _ from
        congrArg (fun x => x.2.2.1.2.1) hR2a]
    dsimp only [exp2a]; rw [he2Lo, u64_shr_hi l1_1 25 (by decide), u64_add_hi_comm_inner]
  have h2a_s0 : st2a.mach.data.regs.get .s0 = (u64Lo l2_1).ushiftRight 26 := by
    rw [(hRegs2a .s0).1, show (cs2a.regs.get .s0).eval = _ from
        congrArg (fun x => x.2.2.1.2.2.1) hR2a]
    dsimp only [exp2a]; rw [he2Lo, u64_add_lo]
  have h2a_t6 : st2a.mach.data.regs.get .t6 = u64Lo l6_1 := by
    rw [(hRegs2a .t6).1, show (cs2a.regs.get .t6).eval = e6Lo from
        congrArg (fun x => x.2.2.1.2.2.2) hR2a, he6Lo, u64_add_lo]
  have h2a_a5 : st2a.mach.data.regs.get .a5 = u64Hi l6_1 := by
    rw [(hRegs2a .a5).1, show (cs2a.regs.get .a5).eval = _ from
        congrArg (fun x => x.2.2.2.1) hR2a]
    dsimp only [exp2a]; rw [he6Lo, u64_shr_hi l5_1 25 (by decide), u64_add_hi_comm_sum]
  have h2a_a3 : st2a.mach.data.regs.get .a3 = (u64Lo l6_1).ushiftRight 26 := by
    rw [(hRegs2a .a3).1, show (cs2a.regs.get .a3).eval = _ from
        congrArg (fun x => x.2.2.2.2.1) hR2a]
    dsimp only [exp2a]; rw [he6Lo, u64_add_lo]
  let r2ac : CryptoRegs := mkCryptoRegs st2a.mach.data.regs
    [(.sp, .ptr 0 spBase 0#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32), (.ra, .val ra),
     (.t0, .val (u64Lo l1_1)), (.t1, .val (u64Lo l5_1)), (.a6, .val (u64Lo l0)),
     (.a7, .val (u64Lo l4)), (.s2, .val (u64Lo l3)), (.t5, .val (u64Hi l3)),
     (.s6, .val (u64Lo l7)), (.s4, .val (u64Hi l7)),
     (.t2, .val (u64Lo l2_1)), (.a2, .val (u64Hi l2_1)), (.s0, .val ((u64Lo l2_1).ushiftRight 26)),
     (.t6, .val (u64Lo l6_1)), (.a5, .val (u64Hi l6_1)), (.a3, .val ((u64Lo l6_1).ushiftRight 26))]
  have hAg2ac : r2ac.agreesV1 m1 st2a.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, (hRegs2a .sp).1.trans (congrArg (·.1.2.1) hR2a), rfl⟩
    · exact ⟨Reg.noConfusion, (hRegs2a .a0).1.trans (congrArg (·.1.2.2.1) hR2a), rfl⟩
    · exact ⟨Reg.noConfusion, (hRegs2a .a1).1.trans (congrArg (·.1.2.2.2.1) hR2a), rfl⟩
    · exact ⟨Reg.noConfusion, (hRegs2a .ra).1.trans (congrArg (·.1.2.2.2.2) hR2a), trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs2a .t0).1.trans (congrArg (·.2.1.1.1) hR2a), trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs2a .t1).1.trans (congrArg (·.2.1.1.2.1) hR2a), trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs2a .a6).1.trans (congrArg (·.2.1.1.2.2.1) hR2a), trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs2a .a7).1.trans (congrArg (·.2.1.1.2.2.2) hR2a), trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs2a .s2).1.trans (congrArg (·.2.1.2.1) hR2a), trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs2a .t5).1.trans (congrArg (·.2.1.2.2.1) hR2a), trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs2a .s6).1.trans (congrArg (·.2.1.2.2.2.1) hR2a), trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs2a .s4).1.trans (congrArg (·.2.1.2.2.2.2) hR2a), trivial⟩
    · exact ⟨Reg.noConfusion, h2a_t2, trivial⟩
    · exact ⟨Reg.noConfusion, h2a_a2, trivial⟩
    · exact ⟨Reg.noConfusion, h2a_s0, trivial⟩
    · exact ⟨Reg.noConfusion, h2a_t6, trivial⟩
    · exact ⟨Reg.noConfusion, h2a_a5, trivial⟩
    · exact ⟨Reg.noConfusion, h2a_a3, trivial⟩
  let e3Lo := u64Lo l3 + ((u64Hi l2_1 <<< 6) ||| (u64Lo l2_1).ushiftRight 26)
  let e3Hi := ((u64Hi l2_1).ushiftRight 26 + u64Hi l3) +
    (if e3Lo.ult (u64Lo l3) then 1#32 else 0#32)
  let e7Lo := u64Lo l7 + ((u64Lo l6_1).ushiftRight 26 ||| (u64Hi l6_1 <<< 6))
  let e7Hi := (u64Hi l7 + (u64Hi l6_1).ushiftRight 26) +
    (if e7Lo.ult (u64Lo l7) then 1#32 else 0#32)
  let sum2b (s : CryptoSymState) :=
    (((s.pc, hiOf s.regs), (ev s .sp, ev s .a0, ev s .a1, ev s .ra)),
     ((ev s .t0, ev s .t1, ev s .a6, ev s .a7), (ev s .t2, ev s .t6, ev s .s5, ev s .a2)),
     ((ev s .s3, ev s .s4, ev s .t3, ev s .t4), s.mem))
  let exp2b :=
    (((0x6000_f41c#32, hiRf st2a.mach.data.regs), (spBase + 0#32, pOut + 0#32, pIn + 0#32, ra)),
     ((u64Lo l1_1, u64Lo l5_1, u64Lo l0, u64Lo l4),
      (u64Lo l2_1, u64Lo l6_1, e3Lo, e3Hi)),
     ((e7Lo, e7Hi, e3Lo.ushiftRight 25 ||| (e3Hi <<< 7), e7Lo.ushiftRight 25 ||| (e7Hi <<< 7)), m1))
  have hSum2b : (cryptoSymRun 20 ⟨0x6000_f3dc#32, r2ac, m1⟩).map sum2b = some exp2b := rfl
  rcases option_map_some_exists hSum2b with ⟨cs2b, hTr2b, hR2b⟩
  have c2aMem : cs2a.mem = m1 := congrArg (fun x => x.2.2.2.2.2) hR2a
  have c2bMem : cs2b.mem = m1 := congrArg (fun x => x.2.2.2) hR2b
  rcases cryptoSymRun_sound env 20 hTr2b
    ⟨hPc2a.trans (congrArg pc64 (congrArg (fun x => x.1.1.1) hR2a)), hAg2ac, c2aMem ▸ hMem2a⟩ with
    ⟨st2b, hB2b, hLog2b, hPc2b, hRegs2b, hMem2b⟩
  have he3Lo' : e3Lo = u64Lo l3 + u64Lo (l2_1.ushiftRight 26) := by
    dsimp only [e3Lo]; rw [u64_shr_lo' l2_1 26 (by decide) (by decide)]
  have he3Lo : e3Lo = u64Lo l3_1 := by rw [he3Lo', u64_add_lo]
  have he3Hi : e3Hi = u64Hi l3_1 := by
    dsimp only [e3Hi]; rw [he3Lo', u64_shr_hi l2_1 26 (by decide), u64_add_hi_comm_sum]
  have he7Lo' : e7Lo = u64Lo l7 + u64Lo (l6_1.ushiftRight 26) := by
    dsimp only [e7Lo]; rw [u64_shr_lo l6_1 26 (by decide) (by decide)]
  have he7Lo : e7Lo = u64Lo l7_1 := by rw [he7Lo', u64_add_lo]
  have he7Hi : e7Hi = u64Hi l7_1 := by
    dsimp only [e7Hi]; rw [he7Lo', u64_shr_hi l6_1 26 (by decide), u64_add_hi_r]
  have hiStep : ∀ {m : CryptoMem} {cr : CryptoRegs} {rf rf0 : RegFile 32},
      cr.agreesV1 m rf → hiOf cr = hiRf rf0 → hiRf rf = hiRf rf0 := fun hAg hEq => by
    dsimp only [hiOf] at hEq
    rw [← (hAg .s8).1, ← (hAg .s9).1, ← (hAg .s10).1, ← (hAg .s11).1] at hEq; exact hEq
  refine ⟨st2b, stackW1, hB1.trans (hB2a.trans hB2b), by rw [hLog2b, hLog2a, hLog1],
    hPc2b.trans (congrArg pc64 (congrArg (fun x => x.1.1.1) hR2b)),
    by rw [c2bMem] at hMem2b; exact hMem2b, congrArg (fun x => x.2.2.1.2.2.2) hR1,
    (hRegs2b .sp).1.trans (congrArg (fun x => x.1.2.1) hR2b),
    (hRegs2b .a0).1.trans (congrArg (fun x => x.1.2.2.1) hR2b),
    (hRegs2b .a1).1.trans (congrArg (fun x => x.1.2.2.2.1) hR2b),
    (hRegs2b .ra).1.trans (congrArg (fun x => x.1.2.2.2.2) hR2b),
    (hRegs2b .t0).1.trans (congrArg (fun x => x.2.1.1.1) hR2b),
    (hRegs2b .t1).1.trans (congrArg (fun x => x.2.1.1.2.1) hR2b),
    (hRegs2b .a6).1.trans (congrArg (fun x => x.2.1.1.2.2.1) hR2b),
    (hRegs2b .a7).1.trans (congrArg (fun x => x.2.1.1.2.2.2) hR2b),
    (hRegs2b .t2).1.trans (congrArg (fun x => x.2.1.2.1) hR2b),
    (hRegs2b .t6).1.trans (congrArg (fun x => x.2.1.2.2.1) hR2b),
    (hRegs2b .s5).1.trans ((congrArg (fun x => x.2.1.2.2.2.1) hR2b).trans he3Lo),
    (hRegs2b .a2).1.trans ((congrArg (fun x => x.2.1.2.2.2.2) hR2b).trans he3Hi),
    (hRegs2b .s3).1.trans ((congrArg (fun x => x.2.2.1.1) hR2b).trans he7Lo),
    (hRegs2b .s4).1.trans ((congrArg (fun x => x.2.2.1.2.1) hR2b).trans he7Hi),
    by rw [(hRegs2b .t3).1, show (cs2b.regs.get .t3).eval = _ from
        congrArg (fun x => x.2.2.1.2.2.1) hR2b]; dsimp only [exp2b]
       rw [he3Lo, he3Hi, u64_shr_lo l3_1 25 (by decide) (by decide)],
    by rw [(hRegs2b .t4).1, show (cs2b.regs.get .t4).eval = _ from
        congrArg (fun x => x.2.2.1.2.2.2) hR2b]; dsimp only [exp2b]
       rw [he7Lo, he7Hi, u64_shr_lo l7_1 25 (by decide) (by decide)],
    ((hiStep hRegs2b (congrArg (fun x => x.1.1.2) hR2b)).trans
      (hiStep hRegs2a (congrArg (fun x => x.1.1.2) hR2a))).trans
      (hiStep hRegs1 (congrArg (fun x => x.1.1.2) hR1))⟩

/-- Unconditional 178-step machine-code execution of `FieldElement2625::reduce` (`0x6000_f326`),
matching `dalekReduceSpec L` limb-for-limb for ALL 64-bit inputs `L` without limb bounds. -/
public theorem bao1xBoot0_fe2625_reduce_raw (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn : BitVec 32) (stackW outInit inW : Nat → BitVec 32)
    (L : Fin 10 → BitVec 64) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_REDUCE)
    (hSp : st.mach.data.regs.get .sp = spBase + 32#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hInLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hInHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i))
    (hMem : (CryptoMem.mk (.word spBase 8 stackW) (.word pOut 10 outInit)
      (.word pIn 20 inW)).Matches frame st.mach.data.dmem) :
    ∃ (st' : MmioState 32) (stackW' outW inW' : Nat → BitVec 32),
      Boot0Steps env 178 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 32#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (CryptoMem.mk (.word spBase 8 stackW') (.word pOut 10 outW) (.word pIn 20 inW')).Matches
        frame st'.mach.data.dmem ∧
      (∀ i : Fin 10, outW i.val = dalekReduceSpec L i) := by
  let l0 := L ⟨0, by decide⟩; let l1 := L ⟨1, by decide⟩; let l2 := L ⟨2, by decide⟩
  let l3 := L ⟨3, by decide⟩; let l4 := L ⟨4, by decide⟩; let l5 := L ⟨5, by decide⟩
  let l6 := L ⟨6, by decide⟩; let l7 := L ⟨7, by decide⟩; let l8 := L ⟨8, by decide⟩
  let l9 := L ⟨9, by decide⟩
  have hi16 : inW 16 = u64Lo l8 := hInLo ⟨8, by decide⟩
  have hi17 : inW 17 = u64Hi l8 := hInHi ⟨8, by decide⟩
  have hi18 : inW 18 = u64Lo l9 := hInLo ⟨9, by decide⟩
  have hi19 : inW 19 = u64Hi l9 := hInHi ⟨9, by decide⟩
  let m26 : BitVec 32 := 0x03ffffff#32; let m25 : BitVec 32 := 0x01ffffff#32
  let l0_1 := l0 &&& 0x03ffffff#64; let l1_1 := l1 + l0.ushiftRight 26
  let l4_1 := l4 &&& 0x03ffffff#64; let l5_1 := l5 + l4.ushiftRight 26
  let l1_2 := l1_1 &&& 0x01ffffff#64; let l2_1 := l2 + l1_1.ushiftRight 25
  let l5_2 := l5_1 &&& 0x01ffffff#64; let l6_1 := l6 + l5_1.ushiftRight 25
  let l2_2 := l2_1 &&& 0x03ffffff#64; let l3_1 := l3 + l2_1.ushiftRight 26
  let l6_2 := l6_1 &&& 0x03ffffff#64; let l7_1 := l7 + l6_1.ushiftRight 26
  let l3_2 := l3_1 &&& 0x01ffffff#64; let l4_2 := l4_1 + l3_1.ushiftRight 25
  let l7_2 := l7_1 &&& 0x01ffffff#64; let l8_1 := l8 + l7_1.ushiftRight 25
  let l4_3 := l4_2 &&& 0x03ffffff#64; let l5_3 := l5_2 + l4_2.ushiftRight 26
  let l8_2 := l8_1 &&& 0x03ffffff#64; let l9_1 := l9 + l8_1.ushiftRight 26
  let l9_2 := l9_1 &&& 0x01ffffff#64; let l0_2 := l0_1 + l9_1.ushiftRight 25 * 19#64
  let l0_3 := l0_2 &&& 0x03ffffff#64; let l1_3 := l1_2 + l0_2.ushiftRight 26
  rcases fe2625_reduce_chunks12 env st frame spBase pOut pIn stackW outInit inW L ra
      hPc hSp hA0 hA1 hRa hInLo hInHi hMem with
    ⟨st2b, stackW1, hB12, hLog12, hPc2b, hMem2b, hStackVals,
     h2bSp, h2bA0, h2bA1, h2bRa, h2bT0, h2bT1, h2bA6, h2bA7, h2bT2, h2bT6,
     h2bS5, h2bA2, h2bS3, h2bS4, h2bT3, h2bT4, h2bHi⟩
  let m1 : CryptoMem := ⟨.word spBase 8 stackW1, .word pOut 10 outInit, .word pIn 20 inW⟩
  let r2bc : CryptoRegs := mkCryptoRegs st2b.mach.data.regs
    [(.sp, .ptr 0 spBase 0#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32), (.ra, .val ra),
     (.t0, .val (u64Lo l1_1)), (.t1, .val (u64Lo l5_1)), (.a6, .val (u64Lo l0)),
     (.a7, .val (u64Lo l4)), (.t2, .val (u64Lo l2_1)), (.t6, .val (u64Lo l6_1)),
     (.s5, .val (u64Lo l3_1)), (.a2, .val (u64Hi l3_1)),
     (.s3, .val (u64Lo l7_1)), (.s4, .val (u64Hi l7_1)),
     (.t3, .val (u64Lo (l3_1.ushiftRight 25))), (.t4, .val (u64Lo (l7_1.ushiftRight 25)))]
  have hAg2bc : r2bc.agreesV1 m1 st2b.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
      first | exact ⟨Reg.noConfusion, h2bSp, rfl⟩ | exact ⟨Reg.noConfusion, h2bA0, rfl⟩
            | exact ⟨Reg.noConfusion, h2bA1, rfl⟩ | exact ⟨Reg.noConfusion, h2bRa, trivial⟩
            | exact ⟨Reg.noConfusion, h2bT0, trivial⟩ | exact ⟨Reg.noConfusion, h2bT1, trivial⟩
            | exact ⟨Reg.noConfusion, h2bA6, trivial⟩ | exact ⟨Reg.noConfusion, h2bA7, trivial⟩
            | exact ⟨Reg.noConfusion, h2bT2, trivial⟩ | exact ⟨Reg.noConfusion, h2bT6, trivial⟩
            | exact ⟨Reg.noConfusion, h2bS5, trivial⟩ | exact ⟨Reg.noConfusion, h2bA2, trivial⟩
            | exact ⟨Reg.noConfusion, h2bS3, trivial⟩ | exact ⟨Reg.noConfusion, h2bS4, trivial⟩
            | exact ⟨Reg.noConfusion, h2bT3, trivial⟩ | exact ⟨Reg.noConfusion, h2bT4, trivial⟩
  let m26Expr : BitVec 32 := ((0x4000 : Int64).toBitVec.setWidth 32 <<< 12) +
    ((-1 : Int64).toBitVec.setWidth 32)
  let m25Expr : BitVec 32 := ((0x2000 : Int64).toBitVec.setWidth 32 <<< 12) +
    ((-1 : Int64).toBitVec.setWidth 32)
  let e8Lo := inW 16 + u64Lo (l7_1.ushiftRight 25)
  let e8Hi := (if e8Lo.ult (inW 16) then 1#32 else 0#32) +
    (inW 17 + (u64Hi l7_1).ushiftRight 25)
  let e9Lo := (e8Lo.ushiftRight 26 ||| (e8Hi <<< 6)) + inW 18
  let e4Lo := (u64Lo l4 &&& m26Expr) + u64Lo (l3_1.ushiftRight 25)
  let e4Hi := (u64Hi l3_1).ushiftRight 25 +
    (if e4Lo.ult (u64Lo l4 &&& m26Expr) then 1#32 else 0#32)
  let hiOf (r : CryptoRegs) :=
    ((r.get .s8).eval, (r.get .s9).eval, (r.get .s10).eval, (r.get .s11).eval)
  let hiRf (rf : RegFile 32) := (rf.get .s8, rf.get .s9, rf.get .s10, rf.get .s11)
  let ev (s : CryptoSymState) (r : Reg) := (s.regs.get r).eval
  let sum3 (s : CryptoSymState) :=
    let w1 := getWordFn outInit s.mem.r1
    (((s.pc, hiOf s.regs), (ev s .sp, ev s .a0, ev s .a1, ev s .ra)),
     ((ev s .a4, ev s .t5, ev s .t4, ev s .a7), (ev s .a6, ev s .t0, ev s .t1, ev s .a5),
      (ev s .t2, ev s .s0, s.mem.r0, s.mem.r1.base)),
     ((s.mem.r1.size, isWordReg s.mem.r1, s.mem.r2.base, s.mem.r2.size),
      (isWordReg s.mem.r2, w1 4, w1 5, (w1 6, w1 7))))
  let exp3 :=
    (((0x6000_f4f0#32, hiRf st2b.mach.data.regs), (spBase + 0#32, pOut + 0#32, pIn + 0#32, ra)),
     ((m26Expr, 0#32 + (19 : Int64).toBitVec.setWidth 32,
       u64Lo l0 &&& m26Expr, u64Lo l1_1 &&& m25Expr),
      (u64Lo l2_1 &&& m26Expr, u64Lo l3_1 &&& m25Expr,
       e8Lo &&& m26Expr, e9Lo &&& m25Expr),
      ((if e9Lo.ult (inW 18) then 1#32 else 0#32) + (e8Hi.ushiftRight 26 + inW 19),
       e9Lo.ushiftRight 25, CryptoRegion.word spBase 8 stackW1, pOut)),
     ((40, true, pIn, 80),
      (true, e4Lo &&& m26Expr,
       (e4Lo.ushiftRight 26 ||| (e4Hi <<< 6)) + (u64Lo l5_1 &&& m25Expr),
       (u64Lo l6_1 &&& m26Expr, u64Lo l7_1 &&& m25Expr))))
  have hSum3 : (cryptoSymRun 63 ⟨0x6000_f41c#32, r2bc, m1⟩).map sum3 = some exp3 := rfl
  rcases option_map_some_exists hSum3 with ⟨cs3, hTr3, hR3⟩
  let outW3 := getWordFn outInit cs3.mem.r1
  let inW3 := getWordFn inW cs3.mem.r2
  rcases cryptoSymRun_sound env 63 hTr3 ⟨hPc2b, hAg2bc, hMem2b⟩ with
    ⟨st3, hB3, hLog3, hPc3, hRegs3, hMem3⟩
  have hm26Eq : m26Expr = m26 := rfl
  have hm25Eq : m25Expr = m25 := rfl
  have h19Eq : (0#32 : BitVec 32) + (19 : Int64).toBitVec.setWidth 32 = 19#32 := rfl
  have he8Lo : e8Lo = u64Lo l8_1 := by dsimp only [e8Lo]; rw [hi16, u64_add_lo]
  have he8Hi : e8Hi = u64Hi l8_1 := by
    simp only [e8Hi, e8Lo, hi16, hi17, u64_shr_hi l7_1 25 (by decide)]
    exact u64_add_hi l8 (l7_1.ushiftRight 25)
  have he9Lo : e9Lo = u64Lo l9_1 := by
    dsimp only [e9Lo]; rw [he8Lo, he8Hi, u64_shr_lo l8_1 26 (by decide) (by decide),
      hi18, BitVec.add_comm, u64_add_lo]
  have he4Lo : e4Lo = u64Lo l4_2 := by
    dsimp only [e4Lo]; rw [hm26Eq]; dsimp only [m26]; rw [u64_and_m26 l4, u64_add_lo]
  have he4Hi : e4Hi = u64Hi l4_2 := by
    dsimp only [e4Hi, e4Lo]
    simp only [hm26Eq, m26, u64_and_m26 l4, u64_shr_hi l3_1 25 (by decide)]
    have hZ : u64Hi l4_1 = 0#32 := u64_and_m26_hi l4
    have hAdd : u64Hi (l3_1.ushiftRight 25) = u64Hi l4_1 + u64Hi (l3_1.ushiftRight 25) := by
      rw [hZ, BitVec.zero_add]
    rw [hAdd]; exact u64_add_hi_r l4_1 (l3_1.ushiftRight 25)
  have h3_t2 : st3.mach.data.regs.get .t2 = u64Hi l9_1 := by
    rw [(hRegs3 .t2).1, show (cs3.regs.get .t2).eval = _ from congrArg (fun x => x.2.1.2.2.1) hR3]
    dsimp only [exp3]; rw [he9Lo, he8Hi, hi18, hi19, u64_shr_hi l8_1 26 (by decide)]
    have h1 : u64Lo l9_1 = u64Lo l9 + u64Lo (l8_1.ushiftRight 26) := (u64_add_lo _ _).symm
    rw [h1]; exact u64_add_hi_comm_inner l9 (l8_1.ushiftRight 26)
  have hMem3Eq : cs3.mem = ⟨.word spBase 8 stackW1, .word pOut 10 outW3, .word pIn 20 inW3⟩ :=
    cryptoMem_eq (congrArg (fun x => x.2.1.2.2.2.2.1) hR3)
      (cryptoRegion_eq_word 10 outInit (congrArg (fun x => x.2.1.2.2.2.2.2) hR3)
        (congrArg (fun x => x.2.2.1.1) hR3) (congrArg (fun x => x.2.2.1.2.1) hR3))
      (cryptoRegion_eq_word 20 inW (congrArg (fun x => x.2.2.1.2.2.1) hR3)
        (congrArg (fun x => x.2.2.1.2.2.2) hR3) (congrArg (fun x => x.2.2.2.1) hR3))
  have ho4 : outW3 4 = u64Lo l4_3 := by
    dsimp only [outW3]
    rw [show getWordFn outInit cs3.mem.r1 4 = _ from congrArg (fun x => x.2.2.2.2.1) hR3]
    dsimp only [exp3]; rw [he4Lo, hm26Eq]; exact u64_and_m26 l4_2
  have ho5 : outW3 5 = u64Lo l5_3 := by
    dsimp only [outW3]
    rw [show getWordFn outInit cs3.mem.r1 5 = _ from congrArg (fun x => x.2.2.2.2.2.1) hR3]
    dsimp only [exp3]
    rw [he4Lo, he4Hi, hm25Eq, u64_shr_lo l4_2 26 (by decide) (by decide), u64_and_m25 l5_1,
        BitVec.add_comm (u64Lo (l4_2.ushiftRight 26)) (u64Lo l5_2), u64_add_lo]
  have ho6 : outW3 6 = u64Lo l6_2 := by
    dsimp only [outW3]
    rw [show getWordFn outInit cs3.mem.r1 6 = _ from congrArg (fun x => x.2.2.2.2.2.2.1) hR3]
    dsimp only [exp3]; rw [hm26Eq]; exact u64_and_m26 l6_1
  have ho7 : outW3 7 = u64Lo l7_2 := by
    dsimp only [outW3]
    rw [show getWordFn outInit cs3.mem.r1 7 = _ from congrArg (fun x => x.2.2.2.2.2.2.2) hR3]
    dsimp only [exp3]; rw [hm25Eq]; exact u64_and_m25 l7_1
  let m3 : CryptoMem := ⟨.word spBase 8 stackW1, .word pOut 10 outW3, .word pIn 20 inW3⟩
  let r3c : CryptoRegs := mkCryptoRegs st3.mach.data.regs
    [(.sp, .ptr 0 spBase 0#32), (.a0, .ptr 1 pOut 0#32), (.a1, .ptr 2 pIn 0#32), (.ra, .val ra),
     (.a4, .val m26), (.t5, .val 19#32),
     (.t4, .val (u64Lo l0_1)), (.a7, .val (u64Lo l1_2)), (.a6, .val (u64Lo l2_2)),
     (.t0, .val (u64Lo l3_2)), (.t1, .val (u64Lo l8_2)), (.a5, .val (u64Lo l9_2)),
     (.t2, .val (u64Hi l9_1)), (.s0, .val ((u64Lo l9_1).ushiftRight 25))]
  have hAg3c : r3c.agreesV1 m3 st3.mach.data.regs := by
    apply mkCryptoRegs_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Reg.noConfusion, (hRegs3 .sp).1.trans (congrArg (·.1.2.1) hR3), rfl⟩
    · exact ⟨Reg.noConfusion, (hRegs3 .a0).1.trans (congrArg (·.1.2.2.1) hR3), rfl⟩
    · exact ⟨Reg.noConfusion, (hRegs3 .a1).1.trans (congrArg (·.1.2.2.2.1) hR3), rfl⟩
    · exact ⟨Reg.noConfusion, (hRegs3 .ra).1.trans (congrArg (·.1.2.2.2.2) hR3), trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs3 .a4).1.trans ((congrArg (·.2.1.1.1) hR3).trans hm26Eq),
        trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs3 .t5).1.trans ((congrArg (·.2.1.1.2.1) hR3).trans h19Eq),
        trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs3 .t4).1.trans ((congrArg (·.2.1.1.2.2.1) hR3).trans
        (by dsimp only [exp3]; rw [hm26Eq]; exact u64_and_m26 l0)), trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs3 .a7).1.trans ((congrArg (·.2.1.1.2.2.2) hR3).trans
        (by dsimp only [exp3]; rw [hm25Eq]; exact u64_and_m25 l1_1)), trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs3 .a6).1.trans ((congrArg (·.2.1.2.1.1) hR3).trans
        (by dsimp only [exp3]; rw [hm26Eq]; exact u64_and_m26 l2_1)), trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs3 .t0).1.trans ((congrArg (·.2.1.2.1.2.1) hR3).trans
        (by dsimp only [exp3]; rw [hm25Eq]; exact u64_and_m25 l3_1)), trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs3 .t1).1.trans ((congrArg (·.2.1.2.1.2.2.1) hR3).trans
        (by dsimp only [exp3]; rw [he8Lo, hm26Eq]; exact u64_and_m26 l8_1)), trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs3 .a5).1.trans ((congrArg (·.2.1.2.1.2.2.2) hR3).trans
        (by dsimp only [exp3]; rw [he9Lo, hm25Eq]; exact u64_and_m25 l9_1)), trivial⟩
    · exact ⟨Reg.noConfusion, h3_t2, trivial⟩
    · exact ⟨Reg.noConfusion, (hRegs3 .s0).1.trans ((congrArg (·.2.1.2.2.2.1) hR3).trans
        (congrArg (·.ushiftRight 25) he9Lo)), trivial⟩
  let c9Lo := (u64Hi l9_1 <<< 7) ||| (u64Lo l9_1).ushiftRight 25
  let p19Lo := c9Lo * 19#32
  let p19Hi := (u64Hi l9_1).ushiftRight 25 * 19#32 + rvMulhu c9Lo 19#32
  let e0Lo := u64Lo l0_1 + p19Lo
  let e0Hi := (if e0Lo.ult p19Lo then 1#32 else 0#32) + p19Hi
  let sum4 (s : CryptoSymState) :=
    ((s.pc, ev s .sp, ev s .ra,
      ((ev s .s0, ev s .s1, ev s .s2, ev s .s3),
       (ev s .s4, ev s .s5, ev s .s6, ev s .s7), hiOf s.regs)),
     (s.mem.r0, s.mem.r1.base, s.mem.r1.size, isWordReg s.mem.r1),
     (s.mem.r2.base, s.mem.r2.size, isWordReg s.mem.r2,
      (List.range 10).map (getWordFn outW3 s.mem.r1)))
  let exp4 :=
    ((0x6000_f554#32, spBase + 32#32, ra,
      ((stackW1 7, stackW1 6, stackW1 5, stackW1 4),
       (stackW1 3, stackW1 2, stackW1 1, stackW1 0),
       hiRf st3.mach.data.regs)),
     (CryptoRegion.word spBase 8 stackW1, pOut, 40, true),
     (pIn, 80, true,
      [e0Lo &&& m26, u64Lo l1_2 + ((e0Hi <<< 6) ||| e0Lo.ushiftRight 26),
       u64Lo l2_2, u64Lo l3_2, outW3 4, outW3 5, outW3 6, outW3 7,
       u64Lo l8_2, u64Lo l9_2]))
  have hSum4 : (cryptoSymRun 35 ⟨0x6000_f4f0#32, r3c, m3⟩).map sum4 = some exp4 := rfl
  rcases option_map_some_exists hSum4 with ⟨cs4, hTr4, hR4⟩
  let outW := getWordFn outW3 cs4.mem.r1
  let inW' := getWordFn inW3 cs4.mem.r2
  rcases cryptoSymRun_sound env 35 hTr4
    ⟨hPc3.trans (congrArg pc64 (congrArg (fun x => x.1.1.1) hR3)), hAg3c, hMem3Eq ▸ hMem3⟩ with
    ⟨st4, hB4, hLog4, hPc4, hRegs4, hMem4⟩
  rcases boot0Step_ret env (hPc4.trans (congrArg pc64 (congrArg (fun x => x.1.1) hR4)))
    ((hRegs4 .ra).1.trans (congrArg (fun x => x.1.2.2.1) hR4)) hRaAl boot0_ret_at_f554 with
    ⟨st5, hRet, hLog5, hPc5, hRegs5, hDmem5⟩
  have hMem4Eq : cs4.mem = ⟨.word spBase 8 stackW1, .word pOut 10 outW, .word pIn 20 inW'⟩ :=
    cryptoMem_eq (congrArg (fun x => x.2.1.1) hR4)
      (cryptoRegion_eq_word 10 outW3 (congrArg (fun x => x.2.1.2.1) hR4)
        (congrArg (fun x => x.2.1.2.2.1) hR4) (congrArg (fun x => x.2.1.2.2.2) hR4))
      (cryptoRegion_eq_word 20 inW3 (congrArg (fun x => x.2.2.1) hR4)
        (congrArg (fun x => x.2.2.2.1) hR4) (congrArg (fun x => x.2.2.2.2.1) hR4))
  have hc9Lo : c9Lo = u64Lo (l9_1.ushiftRight 25) := u64_shr_lo' l9_1 25 (by decide) (by decide)
  have hp19Lo : p19Lo = u64Lo (l9_1.ushiftRight 25 * 19#64) := by
    dsimp only [p19Lo]; rw [hc9Lo, u64_mul_lo]; rfl
  have hp19Hi : p19Hi = u64Hi (l9_1.ushiftRight 25 * 19#64) := by
    dsimp only [p19Hi]; rw [hc9Lo, u64_shr_hi l9_1 25 (by decide), u64_mul_hi]; rfl
  have he0Lo : e0Lo = u64Lo l0_2 := by dsimp only [e0Lo]; rw [hp19Lo, u64_add_lo]
  have he0Hi : e0Hi = u64Hi l0_2 := by
    simp only [e0Hi, e0Lo, hp19Lo, hp19Hi]
    have hZ : u64Hi l0_1 = 0#32 := u64_and_m26_hi l0
    have hAdd : u64Hi (l9_1.ushiftRight 25 * 19#64) =
        u64Hi (l9_1.ushiftRight 25 * 19#64) + u64Hi l0_1 := by rw [hZ, BitVec.add_zero]
    rw [hAdd]; exact u64_add_hi_c l0_1 (l9_1.ushiftRight 25 * 19#64)
  have hOutEq : ∀ i : Fin 10, outW i.val = dalekReduceSpec L i := by
    apply fin10_list_eq outW (dalekReduceSpec L)
    change (List.range 10).map outW =
      [u64Lo l0_3, u64Lo l1_3, u64Lo l2_2, u64Lo l3_2,
       u64Lo l4_3, u64Lo l5_3, u64Lo l6_2, u64Lo l7_2,
       u64Lo l8_2, u64Lo l9_2]
    rw [show (List.range 10).map outW = _ from congrArg (fun x => x.2.2.2.2.2) hR4]
    dsimp only [exp4]; rw [ho4, ho5, ho6, ho7, he0Lo, he0Hi]; dsimp only [m26]
    rw [u64_and_m26 l0_2, u64_shr_lo' l0_2 26 (by decide) (by decide), u64_add_lo]
  have hCalEq : ∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
      st5.mach.data.regs.get r = st.mach.data.regs.get r := by
    have hS8 : [stackW1 0, stackW1 1, stackW1 2, stackW1 3, stackW1 4, stackW1 5,
                stackW1 6, stackW1 7] =
        [st.mach.data.regs.get .s7, st.mach.data.regs.get .s6, st.mach.data.regs.get .s5,
         st.mach.data.regs.get .s4, st.mach.data.regs.get .s3, st.mach.data.regs.get .s2,
         st.mach.data.regs.get .s1, st.mach.data.regs.get .s0] := hStackVals
    simp only [List.cons.injEq, and_true] at hS8
    rcases hS8 with ⟨s7e, s6e, s5e, s4e, s3e, s2e, s1e, s0e⟩
    have h3Hi : (st3.mach.data.regs.get .s8, st3.mach.data.regs.get .s9,
        st3.mach.data.regs.get .s10, st3.mach.data.regs.get .s11) =
        (st.mach.data.regs.get .s8, st.mach.data.regs.get .s9,
         st.mach.data.regs.get .s10, st.mach.data.regs.get .s11) := by
      have h : hiOf cs3.regs = hiRf st2b.mach.data.regs := congrArg (fun x => x.1.1.2) hR3
      dsimp only [hiOf, hiRf] at h
      rw [← (hRegs3 .s8).1, ← (hRegs3 .s9).1, ← (hRegs3 .s10).1, ← (hRegs3 .s11).1] at h
      exact h.trans h2bHi
    have h4Hi : hiOf cs4.regs = hiRf st.mach.data.regs :=
      (congrArg (fun x => x.1.2.2.2.2.2) hR4).trans h3Hi
    intro r hr; rw [hRegs5, (hRegs4 r).1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (congrArg (fun x => x.1.2.2.2.1.1) hR4).trans s0e
    · exact (congrArg (fun x => x.1.2.2.2.1.2.1) hR4).trans s1e
    · exact (congrArg (fun x => x.1.2.2.2.1.2.2.1) hR4).trans s2e
    · exact (congrArg (fun x => x.1.2.2.2.1.2.2.2) hR4).trans s3e
    · exact (congrArg (fun x => x.1.2.2.2.2.1.1) hR4).trans s4e
    · exact (congrArg (fun x => x.1.2.2.2.2.1.2.1) hR4).trans s5e
    · exact (congrArg (fun x => x.1.2.2.2.2.1.2.2.1) hR4).trans s6e
    · exact (congrArg (fun x => x.1.2.2.2.2.1.2.2.2) hR4).trans s7e
    · exact congrArg Prod.fst h4Hi
    · exact congrArg (fun x => x.2.1) h4Hi
    · exact congrArg (fun x => x.2.2.1) h4Hi
    · exact congrArg (fun x => x.2.2.2) h4Hi
  refine ⟨st5, stackW1, outW, inW',
          hB12.trans (hB3.trans (hB4.trans (.step hRet (.refl (cfg := bao1xCfg) st5)))),
          by rw [hLog5, hLog4, hLog3, hLog12], hPc5,
          by rw [hRegs5, (hRegs4 .sp).1, show (cs4.regs.get .sp).eval = _ from
              congrArg (fun x => x.1.2.1) hR4],
          hCalEq, by rw [hDmem5]; exact hMem4Eq ▸ hMem4, hOutEq⟩

/-- **Universal 178-Step Machine-Code Proof of `FieldElement2625::reduce` (`0x6000_f326`):**
Composes `bao1xBoot0_fe2625_reduce_raw` with `dalekReduceSpec_mod_p25519` (`< 2 ^ 60`). -/
public theorem bao1xBoot0_fe2625_reduce_mod_p25519 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase pOut pIn : BitVec 32) (stackW outInit inW : Nat → BitVec 32)
    (L : Fin 10 → BitVec 64) (ra : BitVec 32)
    (hPc : st.mach.pc = pc64 PC_FE2625_REDUCE)
    (hSp : st.mach.data.regs.get .sp = spBase + 32#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hInLo : ∀ i : Fin 10, inW (2 * i.val) = u64Lo (L i))
    (hInHi : ∀ i : Fin 10, inW (2 * i.val + 1) = u64Hi (L i))
    (hBnd : ∀ i : Fin 10, (L i).toNat < 2 ^ 60)
    (hMem : (CryptoMem.mk (.word spBase 8 stackW) (.word pOut 10 outInit)
      (.word pIn 20 inW)).Matches frame st.mach.data.dmem) :
    ∃ (st' : MmioState 32) (stackW' outW inW' : Nat → BitVec 32),
      Boot0Steps env 178 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 32#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (CryptoMem.mk (.word spBase 8 stackW') (.word pOut 10 outW) (.word pIn 20 inW')).Matches
        frame st'.mach.data.dmem ∧
      (∀ i : Fin 10, outW i.val = dalekReduceSpec L i) ∧
      fe2625Val (fun i => outW i.val) % p25519 = fe2625Val64 L % p25519 ∧
      (∀ i < 10, (outW i).toNat < 2 ^ 26) := by
  rcases bao1xBoot0_fe2625_reduce_raw env st frame spBase pOut pIn stackW outInit inW L ra
      hPc hSp hA0 hA1 hRa hRaAl hInLo hInHi hMem with
    ⟨st', sw', outW, iw', hB, hL, hP, hS, hC, hM, hO⟩
  rcases dalekReduceSpec_mod_p25519 L hBnd with ⟨hMod, hBndOut⟩
  exact ⟨st', sw', outW, iw', hB, hL, hP, hS, hC, hM, hO,
    by rw [show (fun i : Fin 10 => outW i.val) = dalekReduceSpec L from funext hO]; exact hMod,
    fun i hi => by rw [hO ⟨i, hi⟩]; exact hBndOut ⟨i, hi⟩⟩

/-! ## Axiom Audit (`<= std3`: strictly `propext`, `Classical.choice`, `Quot.sound`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_subtle_black_box_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_subtle_black_box_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_ct_assign_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_ct_assign_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_scalar29_to_bytes_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_scalar29_to_bytes_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memcmp_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memcmp_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_fe2625_reduce_mod_p25519'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_fe2625_reduce_mod_p25519

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
