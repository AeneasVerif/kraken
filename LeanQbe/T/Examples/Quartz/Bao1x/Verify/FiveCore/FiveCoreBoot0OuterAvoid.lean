/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0VerifyAvoid
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Certified Outer-Wrapper Avoidance for `VERIFY_PH` & `VERIFY_ST` (`FiveCoreBoot0OuterAvoid`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) proving `Boot0StepsAvoids isCryptoPcB`,
`Boot0NoBioMmio`, full `rvCalleeSaved` restoration, memory preservation outside
`[0x611f_c000, 0x611f_f42c)`, and trace-scoped `PrehashedMmioConsistent`/`StrictMmioConsistent`
with causal `COMBOHASH` digest patching for:
1. `fiveCore_verify_ph_from_c9a_avoid` (`0x6000_6c9a → 0x6000_b66a`, unconditional post-`try_from`),
2. `fiveCore_verify_ph_avoid` (`0x6000_6c72 → 0x6000_b66a`),
3. `fiveCore_verify_st_avoid` (`0x6001_3816 → 0x6000_b5c4`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Crypto.Sha512.Spec

/-! ## 1. `VERIFY_PH` (`0x6000_6c72 → 0x6000_b66a`) & `VERIFY_ST` (`0x6001_3816 → 0x6000_b5c4`) -/

private def vaPhCfg : AvCfg :=
  { stkBytes := 992
  , argSize := fun t => if t == 0 then 192 else if t == 1 then 168 else if t == 2 then 64 else 0
  , argWritable := fun _ => false, argAlign4 := fun t => t == 0 || t == 1 || t == 2 }

private def vaPhInit : AvState :=
  ⟨0x6000_6c72#32, false, avRegsInit 992 (.argPtr 0 0) (.argPtr 1 0) (.argPtr 2 0), .leaf .unk⟩

private def vaPhSumms : List AvSummary := avTryFromSummary :: avBaseSumms

private def vaEpiCfg (isPh : Bool) : AvCfg :=
  { stkBytes := if isPh then 320 else 416
  , argSize := fun _ => 0, argWritable := fun _ => false, argAlign4 := fun _ => false }

private def vaEpiStk (isPh : Bool) : AvStk :=
  if isPh then
    (((Tree4.leaf AvVal.unk).set 6 79 .symRa).set 6 78 (.symCal .s0)).set 6 77 (.symCal .s1)
  else
    ((((Tree4.leaf AvVal.unk).set 6 103 .symRa).set 6 102 (.symCal .s0)).set 6 101 (.symCal .s1))
      |>.set 6 100 (.symCal .s2)

private def vaEpiInit (isPh : Bool) : AvState :=
  let r0 := (avRegsInit 0 .unk .unk .unk).set .ra .unk
  let r1 := ((r0.set .s0 .unk).set .s1 .unk)
  let r2 := if isPh then r1 else r1.set .s2 .unk
  ⟨if isPh then 0x6000_6cee#32 else 0x6001_38c6#32, false, r2, vaEpiStk isPh⟩

private theorem va_mem_s2s11 {r : Reg}
    (h : r ∈ [Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11]) : r ∈ rvCalleeSaved := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rvCalleeSaved]

private theorem va_mem_s3s11 {r : Reg}
    (h : r ∈ [Reg.s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11]) : r ∈ rvCalleeSaved :=
  va_mem_s2s11 (List.mem_cons_of_mem _ h)

private theorem oa_out_sub {a lo hi lo' hi' : Nat} (h : a < lo ∨ hi ≤ a)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : a < lo' ∨ hi' ≤ a :=
  h.imp (fun hlt => Nat.lt_of_lt_of_le hlt h1) (Nat.le_trans h2)

private theorem oa_out_not_in {a lo hi : Nat} (h : ¬(lo ≤ a ∧ a ≤ hi)) : a < lo ∨ hi < a :=
  match Nat.lt_or_ge a lo with
  | Or.inl hlt => Or.inl hlt
  | Or.inr hge => Or.inr (Nat.lt_of_not_ge fun hle => h ⟨hge, hle⟩)

private theorem oa_ne_of_out {a b lo hi : Nat} (hOut : a < lo ∨ hi < a)
    (h1 : lo ≤ b) (h2 : b ≤ hi) : b ≠ a := fun hEq => by
  subst hEq
  rcases hOut with h | h
  · exact Nat.not_lt.mpr h1 h
  · exact Nat.not_lt.mpr h2 h

private theorem oa_enum3 {lo x : Nat} (h1 : lo ≤ x) (h2 : x ≤ lo + 2) :
    x = lo + 2 ∨ x = lo + 1 ∨ x = lo := by
  have hk : x - lo ≤ 2 := Nat.sub_le_of_le_add (Nat.add_comm _ _ ▸ h2)
  have hx : x = lo + (x - lo) := (Nat.add_sub_of_le h1).symm
  match h : x - lo, hk with
  | 2, _ => exact Or.inl (hx.trans (congrArg (lo + ·) h))
  | 1, _ => exact Or.inr (Or.inl (hx.trans (congrArg (lo + ·) h)))
  | 0, _ => exact Or.inr (Or.inr (hx.trans (congrArg (lo + ·) h)))
  | n + 3, hLe =>
    exact absurd hLe (Nat.not_le.mpr
      (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 n)))

private theorem oa_enum4 {lo x : Nat} (h1 : lo ≤ x) (h2 : x ≤ lo + 3) :
    x = lo + 3 ∨ x = lo + 2 ∨ x = lo + 1 ∨ x = lo := by
  have hk : x - lo ≤ 3 := Nat.sub_le_of_le_add (Nat.add_comm _ _ ▸ h2)
  have hx : x = lo + (x - lo) := (Nat.add_sub_of_le h1).symm
  match h : x - lo, hk with
  | 3, _ => exact Or.inl (hx.trans (congrArg (lo + ·) h))
  | 2, _ => exact Or.inr (Or.inl (hx.trans (congrArg (lo + ·) h)))
  | 1, _ => exact Or.inr (Or.inr (Or.inl (hx.trans (congrArg (lo + ·) h))))
  | 0, _ => exact Or.inr (Or.inr (Or.inr (hx.trans (congrArg (lo + ·) h))))
  | n + 4, hLe =>
    exact absurd hLe (Nat.not_le.mpr
      (Nat.lt_of_lt_of_le (by decide : 3 < 4) (Nat.le_add_left 4 n)))

private theorem oa_idx_lt_4096 {idx n : Nat} (hIdx : 4 * idx + 4 ≤ n) (hn : n ≤ 4096) :
    idx < 4096 :=
  Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left idx (by decide : 0 < 4))
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) (Nat.le_trans hIdx hn))

private theorem oa_bv32_add2 {base : BitVec 32} {bVal o1 o2 : Nat}
    (hB : base.toNat = bVal) (hNw : bVal + o1 + o2 < 2 ^ 32) :
    (base + BitVec.ofNat 32 o1 + BitVec.ofNat 32 o2).toNat = bVal + o1 + o2 := by
  have h1 : (base + BitVec.ofNat 32 o1).toNat = bVal + o1 := by
    rw [vc_bv32_add_ofNat (hB ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ o2) hNw), hB]
  rw [vc_bv32_add_ofNat (h1 ▸ hNw), h1]

private theorem va_epiStk_out (isPh : Bool) {idx : Nat} (hLt : idx < 4096)
    (hOut : if isPh then idx < 77 ∨ 79 < idx else idx < 100 ∨ 103 < idx) :
    (vaEpiStk isPh).get 6 idx = .unk := by
  cases isPh <;> simp only [vaEpiStk, Bool.false_eq_true, ↓reduceIte] at hOut ⊢
  · rw [Tree4.get_set_ne 6 _ 100 idx _ (by decide) hLt (oa_ne_of_out hOut (by decide) (by decide)),
        Tree4.get_set_ne 6 _ 101 idx _ (by decide) hLt (oa_ne_of_out hOut (by decide) (by decide)),
        Tree4.get_set_ne 6 _ 102 idx _ (by decide) hLt (oa_ne_of_out hOut (by decide) (by decide)),
        Tree4.get_set_ne 6 _ 103 idx _ (by decide) hLt (oa_ne_of_out hOut (by decide) (by decide))]
    exact vc_tree4_get_leaf AvVal.unk 6 idx
  · rw [Tree4.get_set_ne 6 _ 77 idx _ (by decide) hLt (oa_ne_of_out hOut (by decide) (by decide)),
        Tree4.get_set_ne 6 _ 78 idx _ (by decide) hLt (oa_ne_of_out hOut (by decide) (by decide)),
        Tree4.get_set_ne 6 _ 79 idx _ (by decide) hLt (oa_ne_of_out hOut (by decide) (by decide))]
    exact vc_tree4_get_leaf AvVal.unk 6 idx

private theorem va_post_vr_memcmp_ret (env : MmioEnv 32) {x : BitVec 32} (isPh : Bool)
    (st : MmioState 32) (rfOuter : RegFile 32) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 (vaVrRa isPh))
    (hSp : st.mach.data.regs.get .sp = vaVrSp isPh)
    (hOuterRa : Mem.loadInt st.mach.data.dmem 0x611f_f428#32 4 =
      some ((vaVrOuterRa isPh).toNat : Int))
    (hOuterS0 : Mem.loadInt st.mach.data.dmem 0x611f_f424#32 4 =
      some ((rfOuter.get .s0).toNat : Int))
    (hOuterS1 : Mem.loadInt st.mach.data.dmem 0x611f_f420#32 4 =
      some ((rfOuter.get .s1).toNat : Int))
    (hOuterS2 : isPh = false → Mem.loadInt st.mach.data.dmem 0x611f_f41c#32 4 =
      some ((rfOuter.get .s2).toNat : Int))
    (hCalIn : ∀ r ∈ (if isPh then [Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11]
        else [.s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11]),
      st.mach.data.regs.get r = rfOuter.get r) :
    ∃ n st', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
      st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 (vaVrOuterRa isPh) ∧ st'.mach.data.regs.get .sp = 0x611f_f42c#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = rfOuter.get r) ∧
      (∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  let spV := vaVrSp isPh; let mcRet := if isPh then 0x6000_6cee#32 else 0x6001_38c6#32
  let s3Init : AvState :=
    ⟨vaVrRa isPh, false,
      ((avRegsInit 0 .unk .unk .unk).set .ra .unk).set .sp (.lit spV), .leaf .unk⟩
  have h3M : ∀ r : Reg, (s3Init.regs.get r).Matches
      { spBase := 0x611f_c000#32, stkBytes := 0, ra := 0#32, rf0 := st.mach.data.regs
      , argBase := fun _ => 0#32, argSize := fun _ => 0, argWritable := fun _ => false
      , argAlign4 := fun _ => false } (st.mach.data.regs.get r) := by
    have hG : ∀ r : Reg, s3Init.regs.get r = match r with
      | .x0 => .lit 0#32 | .x2 => .lit spV | .x8 => .symCal .s0 | .x9 => .symCal .s1
      | .x18 => .symCal .s2 | .x19 => .symCal .s3 | .x20 => .symCal .s4 | .x21 => .symCal .s5
      | .x22 => .symCal .s6 | .x23 => .symCal .s7 | .x24 => .symCal .s8 | .x25 => .symCal .s9
      | .x26 => .symCal .s10 | .x27 => .symCal .s11 | _ => .unk := by intro r; cases r <;> rfl
    intro r; rw [hG r]; cases r with
    | x0 => exact regFile_get_x0 _ | x2 => exact hSp
    | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | _ => trivial
  have h3Dec : (avRun vaVrRoCfg [] isCryptoPcB 5 s3Init).map (fun s =>
    !s.done && (s.pc == 0x6001_3dd4#32) && (s.regs.get .sp == .lit spV) &&
    (s.regs.get .ra == .lit mcRet) && (s.regs.get .a0 == .lit (vaVrOut isPh)) &&
    (s.regs.get .a1 == .lit (vaVrSig isPh)) && (s.regs.get .a2 == .lit 32#32) &&
    (rvCalleeSaved.all fun r => s.regs.get r == .symCal r)) = some true := by
    cases isPh <;> decide +kernel
  cases h3 : avRun vaVrRoCfg [] isCryptoPcB 5 s3Init with
  | none => rw [h3] at h3Dec; cases h3Dec
  | some s3 =>
    rw [h3] at h3Dec; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at h3Dec
    rcases h3Dec with ⟨⟨⟨⟨⟨⟨⟨h3D, h3Pc⟩, h3Sp⟩, h3Ra⟩, h3A0⟩, h3A1⟩, h3A2⟩, h3Cal⟩
    obtain ⟨n3, st3, hB3, hL3, hInv3, hNs3, hD3, hPc3, hM3⟩ :=
      va_run_ro_steps env 5 _ s3 st hInv hPc rfl h3D (fun i => vc_tree4_get_leaf _ 6 i) h3M h3
    obtain ⟨nMc, stMc, hBMc, hLMc, hDMc, hPcMc, hSpMc, hCalMc⟩ :=
      fiveCore_memcmp_avoid env st3 (vaVrOut isPh) (vaVrSig isPh) mcRet 32 hInv3 (h3Pc ▸ hPc3)
        (by have h := hM3 .a0; rw [h3A0] at h; exact h)
        (by have h := hM3 .a1; rw [h3A1] at h; exact h)
        (by have h := hM3 .a2; rw [h3A2] at h; exact h)
        (by have h := hM3 .ra; rw [h3Ra] at h; exact h)
        (by cases isPh <;> decide)
        (by cases isPh <;> exact Or.inl ⟨by decide, by decide⟩)
        (by cases isPh <;> exact Or.inl ⟨by decide, by decide⟩)
    have hSpMc' : stMc.mach.data.regs.get .sp = spV := by
      rw [hSpMc]; have h := hM3 .sp; rw [h3Sp] at h; exact h
    have hCalMcOut : ∀ r ∈ (if isPh then [Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11]
        else [.s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11]),
        stMc.mach.data.regs.get r = rfOuter.get r := fun r hr => by
      have hIn : r ∈ rvCalleeSaved := by
        cases isPh
        · exact va_mem_s3s11 hr
        · exact va_mem_s2s11 hr
      have h3r := hM3 r; rw [h3Cal r hIn] at h3r
      exact (hCalMc r hIn).trans (h3r.trans (hCalIn r hr))
    let e4 : AvEnv :=
      { spBase := spV, stkBytes := if isPh then 320 else 416, ra := vaVrOuterRa isPh, rf0 := rfOuter
      , argBase := fun _ => 0#32, argSize := fun _ => 0
      , argWritable := fun _ => false, argAlign4 := fun _ => false }
    have hE4 : AvEnvValid e4 :=
      ⟨by change spV.toNat % 4 = 0; cases isPh <;> decide,
       by change (if isPh then 320 else 416) % 4 = 0; cases isPh <;> decide,
       by change (if isPh then 320 else 416) ≤ 16384; cases isPh <;> decide,
       ⟨by change SRAM_BASE.toNat ≤ spV.toNat; cases isPh <;> decide,
        by change spV.toNat + (if isPh then 320 else 416) ≤ SRAM_TOP.toNat; cases isPh <;> decide⟩,
       by change (vaVrOuterRa isPh).toNat % 2 = 0; cases isPh <;> decide,
       fun _ _ h => by simp [e4] at h⟩
    have hLoadMc : ∀ addr : BitVec 32,
        Mem.loadInt stMc.mach.data.dmem addr 4 = Mem.loadInt st.mach.data.dmem addr 4 := fun a => by
      rw [hDMc]; exact va_loadWord_of_bytes (fun j _ => hD3 _)
    have hM4 : AvStateMatches e4 (vaEpiInit isPh) stMc := by
      refine ⟨hPcMc, fun r => ?_, fun idx hIdx hNe => ?_⟩
      · have hG : ∀ r : Reg, (vaEpiInit isPh).regs.get r = match r with
          | .x0 => .lit 0#32 | .x2 => .spOff 0
          | .x18 => if isPh then .symCal .s2 else .unk
          | .x19 => .symCal .s3 | .x20 => .symCal .s4 | .x21 => .symCal .s5
          | .x22 => .symCal .s6 | .x23 => .symCal .s7 | .x24 => .symCal .s8
          | .x25 => .symCal .s9 | .x26 => .symCal .s10 | .x27 => .symCal .s11
          | _ => .unk := by intro r; cases isPh <;> cases r <;> rfl
        rw [hG r]; cases r with
        | x0 => exact regFile_get_x0 _
        | x2 => exact ⟨Nat.zero_le _, by rw [hSpMc']; exact (BitVec.add_zero _).symm⟩
        | x18 => cases isPh; trivial; exact hCalMcOut .s2 (by simp)
        | x19 => cases isPh <;> exact hCalMcOut .s3 (by simp)
        | x20 => cases isPh <;> exact hCalMcOut .s4 (by simp)
        | x21 => cases isPh <;> exact hCalMcOut .s5 (by simp)
        | x22 => cases isPh <;> exact hCalMcOut .s6 (by simp)
        | x23 => cases isPh <;> exact hCalMcOut .s7 (by simp)
        | x24 => cases isPh <;> exact hCalMcOut .s8 (by simp)
        | x25 => cases isPh <;> exact hCalMcOut .s9 (by simp)
        | x26 => cases isPh <;> exact hCalMcOut .s10 (by simp)
        | x27 => cases isPh <;> exact hCalMcOut .s11 (by simp)
        | _ => trivial
      · dsimp only [e4] at hIdx
        cases isPh with
        | true =>
          simp only [↓reduceIte] at hIdx
          by_cases hIn : 77 ≤ idx ∧ idx ≤ 79
          · have hDec : idx = 79 ∨ idx = 78 ∨ idx = 77 := oa_enum3 hIn.1 hIn.2
            rcases hDec with rfl | rfl | rfl
            · have hG : (vaEpiInit true).stk.get 6 79 = .symRa := by decide
              rw [hG]; exact ⟨0x6000_b66a#32, (hLoadMc _).trans hOuterRa, rfl⟩
            · have hG : (vaEpiInit true).stk.get 6 78 = .symCal .s0 := by decide
              rw [hG]; exact ⟨rfOuter.get .s0, (hLoadMc _).trans hOuterS0, rfl⟩
            · have hG : (vaEpiInit true).stk.get 6 77 = .symCal .s1 := by decide
              rw [hG]; exact ⟨rfOuter.get .s1, (hLoadMc _).trans hOuterS1, rfl⟩
          · exact absurd (va_epiStk_out true (oa_idx_lt_4096 hIdx (by decide))
              (oa_out_not_in hIn)) hNe
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hIdx
          by_cases hIn : 100 ≤ idx ∧ idx ≤ 103
          · have hDec : idx = 103 ∨ idx = 102 ∨ idx = 101 ∨ idx = 100 := oa_enum4 hIn.1 hIn.2
            rcases hDec with rfl | rfl | rfl | rfl
            · have hG : (vaEpiInit false).stk.get 6 103 = .symRa := by decide
              rw [hG]; exact ⟨0x6000_b5c4#32, (hLoadMc _).trans hOuterRa, rfl⟩
            · have hG : (vaEpiInit false).stk.get 6 102 = .symCal .s0 := by decide
              rw [hG]; exact ⟨rfOuter.get .s0, (hLoadMc _).trans hOuterS0, rfl⟩
            · have hG : (vaEpiInit false).stk.get 6 101 = .symCal .s1 := by decide
              rw [hG]; exact ⟨rfOuter.get .s1, (hLoadMc _).trans hOuterS1, rfl⟩
            · have hG : (vaEpiInit false).stk.get 6 100 = .symCal .s2 := by decide
              rw [hG]; exact ⟨rfOuter.get .s2, (hLoadMc _).trans (hOuterS2 rfl), rfl⟩
          · exact absurd (va_epiStk_out false (oa_idx_lt_4096 hIdx (by decide))
              (oa_out_not_in hIn)) hNe
    have h4Dec : (avRun (vaEpiCfg isPh) [] isCryptoPcB (if isPh then 6 else 8) (vaEpiInit isPh)).map
        (fun s => s.done && (s.regs.get .sp == .spOff (if isPh then 320 else 416)) &&
          (rvCalleeSaved.all fun r => s.regs.get r == .symCal r)) = some true := by
      cases isPh <;> decide +kernel
    cases h4 : avRun (vaEpiCfg isPh) [] isCryptoPcB (if isPh then 6 else 8) (vaEpiInit isPh) with
    | none => rw [h4] at h4Dec; cases h4Dec
    | some s4 =>
      rw [h4] at h4Dec; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
        beq_iff_eq, List.all_eq_true] at h4Dec
      obtain ⟨n4, st4, hB4, hL4, hInv4, hNs4, hPres4, hM4'⟩ :=
        avRun_sound env hE4 (fun _ h => by cases h) (if isPh then 6 else 8)
          (hDMc.symm ▸ hInv3) hM4 h4
      refine ⟨_, st4, vc_b_tr (vc_b_tr hB3 hBMc) hB4,
        hL4.trans (hLMc.trans hL3), hInv4,
        nonSramEq_trans hNs3 (by rw [hDMc] at hNs4; exact hNs4),
        by have h := hM4'.1; rw [h4Dec.1.1] at h; exact h,
        by have h := hM4'.2.1 .sp; rw [h4Dec.1.2] at h; cases isPh <;> exact h.2,
        fun r hr => by have h := hM4'.2.1 r; rw [h4Dec.2 r hr] at h; exact h,
        fun a hOut => ?_⟩
      have hB1 : 0x611f_c000 ≤ spV.toNat := by cases isPh <;> decide
      have hB2 : spV.toNat + (if isPh then 320 else 416) = 0x611f_f42c := by cases isPh <;> decide
      have hP4 :=
        hPres4 a (oa_out_sub hOut hB1 (hB2 ▸ Nat.le_refl _))
        (fun _ _ hw => by simp [e4] at hw)
      rw [hP4, hDMc, hD3]

private def vaPhC9aStk : AvStk :=
  (((Tree4.leaf AvVal.unk).set 6 247 .symRa).set 6 246 (.symCal .s0)).set 6 245 (.symCal .s1)

private def vaPhC9aInit : AvState :=
  let r0 :=
    (((avRegsInit 672 .unk .unk .unk).set .ra .unk).set .s0 (.argPtr 0 0)).set .s1 (.argPtr 1 0)
  ⟨0x6000_6c9a#32, false, r0, vaPhC9aStk⟩

private theorem va_phC9aStk_out {idx : Nat} (hLt : idx < 4096) (hOut : idx < 245 ∨ 247 < idx) :
    vaPhC9aStk.get 6 idx = .unk := by
  unfold vaPhC9aStk
  rw [Tree4.get_set_ne 6 _ 245 idx _ (by decide) hLt (oa_ne_of_out hOut (by decide) (by decide)),
      Tree4.get_set_ne 6 _ 246 idx _ (by decide) hLt (oa_ne_of_out hOut (by decide) (by decide)),
      Tree4.get_set_ne 6 _ 247 idx _ (by decide) hLt (oa_ne_of_out hOut (by decide) (by decide))]
  exact vc_tree4_get_leaf AvVal.unk 6 idx

/-- Unconditional `VERIFY_PH` post-`try_from` avoidance (`0x6000_6c9a → 0x6000_b66a`): runs
`memcpy_unaligned`, `memcpy_aligned(168)`, `sha512_finalize`, `verify_raw`, `memcmp`, and the
epilogue, causally patching `env0` for `payload` and `hMsg` and proving unconditional
`PrehashedMmioConsistent`, `countOpt2Ifstart = 1`, `countDigestReads = 32`, full `rvCalleeSaved`
restoration to `rfOuter`, and memory preservation outside `[0x611f_c000, 0x611f_f42c)`. -/
public theorem fiveCore_verify_ph_from_c9a_avoid (env0 : MmioEnv 32) {x : BitVec 32}
    (payload hMsg : List UInt8) (st : MmioState 32) (rfOuter : RegFile 32)
    (hCh : VaChReady env0) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6000_6c9a#32)
    (hSp : st.mach.data.regs.get .sp = 0x611f_f2ec#32)
    (hS0 : st.mach.data.regs.get .s0 = 0x611f_f5c4#32)
    (hS1 : st.mach.data.regs.get .s1 = 0x611f_f754#32)
    (hOuterRa : Mem.loadInt st.mach.data.dmem 0x611f_f428#32 4 =
      some ((0x6000_b66a#32 : BitVec 32).toNat : Int))
    (hOuterS0 : Mem.loadInt st.mach.data.dmem 0x611f_f424#32 4 =
      some ((rfOuter.get .s0).toNat : Int))
    (hOuterS1 : Mem.loadInt st.mach.data.dmem 0x611f_f420#32 4 =
      some ((rfOuter.get .s1).toNat : Int))
    (hCalIn : ∀ r ∈ [Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11],
      st.mach.data.regs.get r = rfOuter.get r)
    (hHdr : ∀ p ∈ vaSha512Hdr924,
      Mem.loadInt st.mach.data.dmem (0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
        some (p.2.toNat : Int))
    (hPos : st.mach.data.dmem.get? (0x611f_f754#32 + 160#32) = some 28) :
    ∃ env' n st',
      (∀ t < st.tick, ∀ addr w, env'.mmioRead t addr w = env0.mmioRead t addr w) ∧
      EnvNonDigestEq env' env0 ∧
      Boot0StepsAvoids env' (fun p => isCryptoPcB p = true) n st st' ∧
      Boot0NoBioMmio st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 0x6000_b66a#32 ∧ st'.mach.data.regs.get .sp = 0x611f_f42c#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = rfOuter.get r) ∧
      (∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
      PrehashedMmioConsistent st st' payload hMsg ∧
      ∃ pfx, st'.mmioLog = pfx ++ st.mmioLog ∧
        countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32 := by
  let env1 := withDigestFrom st.tick env0 payload
  have hNd1 : EnvNonDigestEq env1 env0 := withDigestFrom_nonDigestEq st.tick env0 payload
  have hCh1 : VaChReady env1 := vaChReady_of_nonDigestEq hNd1 hCh
  have hDig1 : EnvDigestFrom st.tick env1 payload :=
    withDigestFrom_envDigestFrom st.tick env0 payload
  let spBase : BitVec 32 := 0x611f_f04c#32
  let e : AvEnv :=
    { spBase := spBase, stkBytes := 992, ra := 0x6000_b66a#32, rf0 := rfOuter
    , argBase := fun t => if t == 0 then 0x611f_f5c4#32 else if t == 1 then 0x611f_f754#32
        else if t == 2 then 0x611f_f714#32 else 0#32
    , argSize := vaPhCfg.argSize, argWritable := vaPhCfg.argWritable
    , argAlign4 := vaPhCfg.argAlign4 }
  have hE : AvEnvValid e := by
    refine ⟨by change (0x611f_f04c#32 : BitVec 32).toNat % 4 = 0; decide,
      by change 992 % 4 = 0; decide, by change 992 ≤ 16384; decide,
      ⟨by change SRAM_BASE.toNat ≤ 0x611f_f04c; decide,
       by change 0x611f_f04c + 992 ≤ SRAM_TOP.toNat; decide⟩,
      by change (0x6000_b66a#32 : BitVec 32).toNat % 2 = 0; decide, fun tag hTag hPos => ?_⟩
    match tag, hTag with
    | 0, _ | 1, _ | 2, _ =>
      dsimp only [e, vaPhCfg]; exact ⟨fun _ => by decide, Or.inl ⟨by decide, by decide⟩⟩
    | 3, _ => simp [e, vaPhCfg] at hPos
  have hM0 : AvStateMatches e vaPhC9aInit st := by
    have hG : ∀ r : Reg, vaPhC9aInit.regs.get r = match r with
      | .x0 => .lit 0#32 | .x2 => .spOff 672
      | .x8 => .argPtr 0 0 | .x9 => .argPtr 1 0
      | .x18 => .symCal .s2 | .x19 => .symCal .s3 | .x20 => .symCal .s4 | .x21 => .symCal .s5
      | .x22 => .symCal .s6 | .x23 => .symCal .s7 | .x24 => .symCal .s8 | .x25 => .symCal .s9
      | .x26 => .symCal .s10 | .x27 => .symCal .s11 | _ => .unk := by intro r; cases r <;> rfl
    refine ⟨hPc, fun r => ?_, fun idx hIdx hNe => ?_⟩
    · rw [hG r]; cases r with
      | x0 => exact regFile_get_x0 _
      | x2 => exact ⟨by change 672 ≤ 992; decide, hSp⟩
      | x8 => exact ⟨by decide, Nat.zero_le _, by simp [e, hS0]⟩
      | x9 => exact ⟨by decide, Nat.zero_le _, by simp [e, hS1]⟩
      | x18 => exact hCalIn .s2 (by simp) | x19 => exact hCalIn .s3 (by simp)
      | x20 => exact hCalIn .s4 (by simp) | x21 => exact hCalIn .s5 (by simp)
      | x22 => exact hCalIn .s6 (by simp) | x23 => exact hCalIn .s7 (by simp)
      | x24 => exact hCalIn .s8 (by simp) | x25 => exact hCalIn .s9 (by simp)
      | x26 => exact hCalIn .s10 (by simp) | x27 => exact hCalIn .s11 (by simp)
      | _ => trivial
    · dsimp only [e] at hIdx
      by_cases hIn : 245 ≤ idx ∧ idx ≤ 247
      · have hDec : idx = 247 ∨ idx = 246 ∨ idx = 245 := oa_enum3 hIn.1 hIn.2
        rcases hDec with rfl | rfl | rfl
        · have hS : vaPhC9aInit.stk.get 6 247 = .symRa := by decide
          rw [hS]; exact ⟨0x6000_b66a#32, hOuterRa, rfl⟩
        · have hS : vaPhC9aInit.stk.get 6 246 = .symCal .s0 := by decide
          rw [hS]; exact ⟨rfOuter.get .s0, hOuterS0, rfl⟩
        · have hS : vaPhC9aInit.stk.get 6 245 = .symCal .s1 := by decide
          rw [hS]; exact ⟨rfOuter.get .s1, hOuterS1, rfl⟩
      · exact absurd (va_phC9aStk_out (oa_idx_lt_4096 hIdx (by decide)) (oa_out_not_in hIn)) hNe
  have hAccDec : ((avRunUntil vaPhCfg [] isCryptoPcB 0x6000_6cb8#32 300 vaPhC9aInit).bind
      (avStep vaPhCfg [] isCryptoPcB)).map (fun sa =>
        !sa.done && (sa.pc == 0x6001_3df4#32) && (sa.regs.get .sp == .spOff 672) &&
        (sa.regs.get .ra == .lit 0x6000_6cbc#32) && (sa.regs.get .a0 == .spOff 808) &&
        (sa.regs.get .a1 == .argPtr 1 0) && (sa.regs.get .a2 == .lit 168#32) &&
        (sa.regs.get .s0 == .argPtr 0 0) && (sa.stk.get 6 247 == .symRa) &&
        (sa.stk.get 6 246 == .symCal .s0) && (sa.stk.get 6 245 == .symCal .s1) &&
        ([Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11].all
          fun r => sa.regs.get r == .symCal r)) = some true := by decide +kernel
  cases hAcc : avRunUntil vaPhCfg [] isCryptoPcB 0x6000_6cb8#32 300 vaPhC9aInit with
  | none => rw [hAcc] at hAccDec; cases hAccDec
  | some sa0 =>
    rw [hAcc] at hAccDec; dsimp only [Option.bind] at hAccDec
    cases hStep : avStep vaPhCfg [] isCryptoPcB sa0 with
    | none => rw [hStep] at hAccDec; cases hAccDec
    | some sa =>
      rw [hStep] at hAccDec; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
        Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at hAccDec
      rcases hAccDec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hAD, hAPc⟩, hASp⟩, hARa⟩, hAA0⟩, hAA1⟩, hAA2⟩, hAS0⟩,
        hARaStk⟩, hAS0Stk⟩, hAS1Stk⟩, hACal⟩
      obtain ⟨nA0, stA0, hBA0, hLA0, hInvA0, hNsA0, hPresA0, hMA0, _⟩ :=
        avRunUntil_sound env1 hE (fun _ h => by cases h) 300 hInv hM0 hAcc
      obtain ⟨nA1, stA, hBA1, hLA1, hInvA, hNsA, hPresA, hMA⟩ :=
        avRun_sound env1 hE (summs := []) (fun _ h => by cases h) 1 hInvA0 hMA0
          (by change avRun vaPhCfg [] isCryptoPcB 1 sa0 = some sa; unfold avRun; rw [hStep]; rfl)
      have hMemA : ∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
          stA.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hOut => by
        have hOut' : a.toNat < spBase.toNat ∨ spBase.toNat + 992 ≤ a.toNat :=
          oa_out_sub hOut (by decide) (by decide)
        exact (hPresA a hOut' (fun _ _ hw => by cases hw)).trans
          (hPresA0 a hOut' (fun _ _ hw => by cases hw))
      have hOuterRaA : Mem.loadInt stA.mach.data.dmem 0x611f_f428#32 4 =
          some ((0x6000_b66a#32 : BitVec 32).toNat : Int) := by
        have h := hMA.2.2 247 (by change 4 * 247 + 4 ≤ 992; decide) (by rw [hARaStk]; decide)
        rw [hARaStk] at h; rcases h with ⟨v, hL, hV⟩; subst hV; exact hL
      have hOuterS0A : Mem.loadInt stA.mach.data.dmem 0x611f_f424#32 4 =
          some ((rfOuter.get .s0).toNat : Int) := by
        have h := hMA.2.2 246 (by change 4 * 246 + 4 ≤ 992; decide) (by rw [hAS0Stk]; decide)
        rw [hAS0Stk] at h; rcases h with ⟨v, hL, hV⟩; rw [hV] at hL; exact hL
      have hOuterS1A : Mem.loadInt stA.mach.data.dmem 0x611f_f420#32 4 =
          some ((rfOuter.get .s1).toNat : Int) := by
        have h := hMA.2.2 245 (by change 4 * 245 + 4 ≤ 992; decide) (by rw [hAS1Stk]; decide)
        rw [hAS1Stk] at h; rcases h with ⟨v, hL, hV⟩; rw [hV] at hL; exact hL
      have hHdrA : ∀ p ∈ vaSha512Hdr924,
          Mem.loadInt stA.mach.data.dmem (0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
            some (p.2.toNat : Int) := fun p hp => by
        rw [← hHdr p hp]; apply va_loadWord_of_bytes; intro j hj
        have hP : p.1 < 7 := by
          simp only [vaSha512Hdr924, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have hB0 : (0x611f_f754#32 : BitVec 32).toNat = 0x611f_f754 := by decide
        have hP4 : 4 * p.1 + j < 28 :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
            (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_sub_one_of_lt hP)) 4)
        have hTo : (0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j).toNat =
            0x611f_f754 + 4 * p.1 + j :=
          oa_bv32_add2 hB0 (by
            rw [Nat.add_assoc]
            exact Nat.lt_trans (Nat.add_lt_add_left hP4 _) (by decide))
        exact hMemA _ (Or.inr (hTo ▸ Nat.le_trans (by decide)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
      have hPosA : stA.mach.data.dmem.get? (0x611f_f754#32 + 160#32) = some 28 := by
        rw [hMemA _ (Or.inr (by decide)), hPos]
      obtain ⟨nMc, stMc, hBMc, hLMc, hInvMc, hNsMc, hPcMc, hSpMc, hCalMc, hCpMc, hOutMc⟩ :=
        vc_memcpy_aligned_exact env1 168 (Or.inl rfl) stA 0x611f_f2dc#32 0x611f_f374#32
          0x611f_f754#32 0x6000_6cbc#32 hInvA
          (by have h := hMA.1; rw [hAD, hAPc] at h; exact h)
          (by have h := hMA.2.1 .sp; rw [hASp] at h; exact h.2)
          (by decide) ⟨by decide, by decide⟩
          (by have h := hMA.2.1 .a0; rw [hAA0] at h; exact h.2)
          (by have h := hMA.2.1 .a1; rw [hAA1] at h; simpa [e] using h.2.2)
          (by have h := hMA.2.1 .a2; rw [hAA2] at h; exact h)
          (by have h := hMA.2.1 .ra; rw [hARa] at h; exact h) (by decide)
          (by decide) ⟨by decide, by decide⟩ (Or.inr (by decide))
          (Or.inl (by decide)) (Or.inr (by decide))
          (by decide) (Or.inl ⟨by decide, by decide⟩)
      have hMemMc : ∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f41c ≤ a.toNat) →
          stMc.mach.data.dmem.get? a = stA.mach.data.dmem.get? a := fun a hOut =>
        hOutMc a (oa_out_sub hOut (by decide) (by decide))
          (oa_out_sub hOut (by decide) (by decide))
      have hS0Mc : stMc.mach.data.regs.get .s0 = 0x611f_f5c4#32 := by
        rw [hCalMc .s0 (by simp [rvCalleeSaved])]
        have h := hMA.2.1 .s0; rw [hAS0] at h; simpa [e] using h.2.2
      have hHdrMc : ∀ p ∈ vaSha512Hdr924,
          Mem.loadInt stMc.mach.data.dmem (0x611f_f374#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
            some (p.2.toNat : Int) := fun p hp => by
        have hP : p.1 < 7 := by
          simp only [vaSha512Hdr924, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [← hHdrA p hp]; apply va_loadWord_of_bytes; intro j hj
        have h1 : 0x611f_f374#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j =
            0x611f_f374#32 + BitVec.ofNat 32 (4 * p.1 + j) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have h2 : 0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j =
            0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1 + j) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [h1, h2]
        exact hCpMc (4 * p.1 + j) (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
          (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_sub_one_of_lt hP)) 4)) (by decide))
      have hPosMc : stMc.mach.data.dmem.get? (0x611f_f374#32 + 160#32) = some 28 := by
        rw [show (160#32 : BitVec 32) = BitVec.ofNat 32 160 from rfl, hCpMc 160 (by decide), hPosA]
      let mkPhRo (pc : BitVec 32) : AvState :=
        ⟨pc, false, (((avRegsInit 0 .unk .unk .unk).set .ra .unk).set .sp (.lit 0x611f_f2ec#32))
          |>.set .s0 (.lit 0x611f_f5c4#32), .leaf .unk⟩
      have hMkPhM : ∀ (pc : BitVec 32) (s : MmioState 32),
          s.mach.data.regs.get .sp = 0x611f_f2ec#32 → s.mach.data.regs.get .s0 = 0x611f_f5c4#32 →
          ∀ r : Reg, ((mkPhRo pc).regs.get r).Matches
            { spBase := 0x611f_c000#32, stkBytes := 0, ra := 0#32, rf0 := s.mach.data.regs
            , argBase := fun _ => 0#32, argSize := fun _ => 0, argWritable := fun _ => false
            , argAlign4 := fun _ => false } (s.mach.data.regs.get r) := fun pc s hSpS hS0S => by
        have hG : ∀ r : Reg, (mkPhRo pc).regs.get r = match r with
          | .x0 => .lit 0#32 | .x2 => .lit 0x611f_f2ec#32 | .x8 => .lit 0x611f_f5c4#32
          | .x9 => .symCal .s1 | .x18 => .symCal .s2 | .x19 => .symCal .s3 | .x20 => .symCal .s4
          | .x21 => .symCal .s5 | .x22 => .symCal .s6 | .x23 => .symCal .s7 | .x24 => .symCal .s8
          | .x25 => .symCal .s9 | .x26 => .symCal .s10 | .x27 => .symCal .s11 | _ => .unk := by
          intro r; cases r <;> rfl
        intro r; rw [hG r]; cases r with
        | x0 => exact regFile_get_x0 _ | x2 => exact hSpS | x8 => exact hS0S
        | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
        | _ => trivial
      have hF1Dec : (avRun vaVrRoCfg [] isCryptoPcB 4 (mkPhRo 0x6000_6cbc#32)).map (fun s =>
        !s.done && (s.pc == 0x6000_6d02#32) && (s.regs.get .sp == .lit 0x611f_f2ec#32) &&
        (s.regs.get .ra == .lit 0x6000_6cc8#32) && (s.regs.get .a0 == .lit 0x611f_f334#32) &&
        (s.regs.get .a1 == .lit 0x611f_f374#32) && (s.regs.get .s0 == .lit 0x611f_f5c4#32) &&
        ([Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11].all
          fun r => s.regs.get r == .symCal r)) = some true := by decide +kernel
      cases hF1 : avRun vaVrRoCfg [] isCryptoPcB 4 (mkPhRo 0x6000_6cbc#32) with
      | none => rw [hF1] at hF1Dec; cases hF1Dec
      | some sF1 =>
        rw [hF1] at hF1Dec; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
          Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at hF1Dec
        rcases hF1Dec with ⟨⟨⟨⟨⟨⟨⟨hF1D, hF1Pc⟩, hF1Sp⟩, hF1Ra⟩, hF1A0⟩, hF1A1⟩, hF1S0⟩, hF1Cal⟩
        obtain ⟨nF1, stF1, hBF1, hLF1, hInvF1, hNsF1, hDF1, hPcF1, hMF1⟩ :=
          va_run_ro_steps env1 4 _ sF1 stMc hInvMc hPcMc rfl hF1D (fun i => vc_tree4_get_leaf _ 6 i)
            (hMkPhM _ stMc hSpMc hS0Mc) hF1
        have hBPre := vc_b_tr (vc_b_tr (vc_b_tr hBA0 hBA1) hBMc) hBF1
        have hTickF1 : stF1.tick = st.tick + _ := boot0Steps_tick_eq hBPre.1
        have hDigF1 : EnvDigestFrom stF1.tick env1 payload :=
          fun t ht j hj => hDig1 t (Nat.le_trans (Nat.le_add_right _ _) (hTickF1 ▸ ht)) j hj
        obtain ⟨nFin, stFin, pfxPre, hBFin, hNbFin, hInvFin, hNsFin, hPcFin, hSpFin, hCalFin,
            hMemFin, hLogFin, hOptPre, hDigPre, hMatchPre, hSaw56Pre⟩ :=
          sha512_finalize_avoid env1 payload stF1 hCh1 hDigF1 hInvF1 (hF1Pc ▸ hPcF1)
            (by have h := hMF1 .sp; rw [hF1Sp] at h; exact h)
            (by have h := hMF1 .ra; rw [hF1Ra] at h; exact h)
            (by have h := hMF1 .a0; rw [hF1A0] at h; exact h)
            (by have h := hMF1 .a1; rw [hF1A1] at h; exact h)
            (fun p hp => (va_loadWord_of_bytes (fun j _ => hDF1 _)).trans (hHdrMc p hp))
            (by rw [hDF1]; exact hPosMc)
        have hS0Fin : stFin.mach.data.regs.get .s0 = 0x611f_f5c4#32 := by
          rw [hCalFin .s0 (by simp [rvCalleeSaved])]; have h := hMF1 .s0; rw [hF1S0] at h; exact h
        have hF2Dec : (avRun vaVrRoCfg [] isCryptoPcB 8 (mkPhRo 0x6000_6cc8#32)).map (fun s =>
          !s.done && (s.pc == 0x6001_2cfe#32) && (s.regs.get .sp == .lit 0x611f_f2ec#32) &&
          (s.regs.get .ra == .lit 0x6000_6cde#32) && (s.regs.get .a0 == .lit 0x611f_f374#32) &&
          (s.regs.get .a1 == .lit 0x611f_f5c4#32) && (s.regs.get .a2 == .lit 0x611f_f2f4#32) &&
          (s.regs.get .a3 == .lit 1#32) && (s.regs.get .a4 == .lit 0x611f_f334#32) &&
          (s.regs.get .a5 == .lit 64#32) &&
          ([Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11].all
            fun r => s.regs.get r == .symCal r)) = some true := by decide +kernel
        cases hF2 : avRun vaVrRoCfg [] isCryptoPcB 8 (mkPhRo 0x6000_6cc8#32) with
        | none => rw [hF2] at hF2Dec; cases hF2Dec
        | some sF2 =>
          rw [hF2] at hF2Dec; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
            Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at hF2Dec
          rcases hF2Dec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hF2D, hF2Pc⟩, hF2Sp⟩, hF2Ra⟩, hF2A0⟩, hF2A1⟩, hF2A2⟩,
            hF2A3⟩, hF2A4⟩, hF2A5⟩, hF2Cal⟩
          obtain ⟨nF2, stF2, hBF2, hLF2, hInvF2, hNsF2, hDF2, hPcF2, hMF2⟩ :=
            va_run_ro_steps env1 8 _ sF2 stFin hInvFin hPcFin rfl hF2D
              (fun i => vc_tree4_get_leaf _ 6 i)
              (hMkPhM _ stFin hSpFin hS0Fin) hF2
          let env2 := withDigestFrom stF2.tick env1 hMsg
          have hNd21 : EnvNonDigestEq env2 env1 := withDigestFrom_nonDigestEq stF2.tick env1 hMsg
          have hNd20 : EnvNonDigestEq env2 env0 := envNonDigestEq_trans hNd21 hNd1
          have hCh2 : VaChReady env2 := vaChReady_of_nonDigestEq hNd20 hCh
          have hDig2 : EnvDigestFrom stF2.tick env2 hMsg :=
            withDigestFrom_envDigestFrom stF2.tick env1 hMsg
          have hBPreF2_1 := vc_b_tr (vc_b_tr hBPre hBFin) hBF2
          have hTickF2 : stF2.tick = st.tick + _ := boot0Steps_tick_eq hBPreF2_1.1
          have hBPreF2_2 : Boot0StepsAvoids env2 (fun p => isCryptoPcB p = true) _ st stF2 :=
            withDigestFrom_avoids_lt hBPreF2_1 (Nat.le_refl _)
          obtain ⟨nVr, stVr, pfxChal, hBVr, hNbVr, hInvVr, hNsVr, hPcVr, hSpVr, hCalVr, hMemVr,
              hLogVr, hOptChal, hDigChal, hMatchChal, hSaw0Chal, hSaw56Chal⟩ :=
            verify_raw_avoid env2 true hMsg stF2 hCh2 hDig2 hInvF2 (hF2Pc ▸ hPcF2)
              (by have h := hMF2 .sp; rw [hF2Sp] at h; exact h)
              (by have h := hMF2 .ra; rw [hF2Ra] at h; exact h)
              (by have h := hMF2 .a0; rw [hF2A0] at h; exact h)
              (by have h := hMF2 .a1; rw [hF2A1] at h; exact h)
              (by have h := hMF2 .a2; rw [hF2A2] at h; exact h)
              (by have h := hMF2 .a3; rw [hF2A3] at h; exact h)
              (by have h := hMF2 .a4; rw [hF2A4] at h; exact h)
              (by have h := hMF2 .a5; rw [hF2A5] at h; exact h)
          have hMemToVr : ∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f41c ≤ a.toNat) →
              stVr.mach.data.dmem.get? a = stA.mach.data.dmem.get? a := fun a hOut =>
            (hMemVr a hOut).trans ((hDF2 a).trans ((hMemFin a hOut).trans
              ((hDF1 a).trans (hMemMc a hOut))))
          have hLoadToVr : ∀ addr : BitVec 32, 0x611f_f41c ≤ addr.toNat → addr.toNat + 4 < 2 ^ 32 →
              Mem.loadInt stVr.mach.data.dmem addr 4 = Mem.loadInt stA.mach.data.dmem addr 4 := by
            intro addr hLo hNw; apply va_loadWord_of_bytes; intro j hj
            have hTo : (addr + BitVec.ofNat 32 j).toNat = addr.toNat + j :=
              vc_bv32_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left hj _) hNw)
            exact hMemToVr _ (Or.inr (hTo ▸ Nat.le_trans hLo (Nat.le_add_right _ _)))
          obtain ⟨nE, stE, hBE, hLE, hInvE, hNsE, hPcE, hSpE, hCalE, hMemE⟩ :=
            va_post_vr_memcmp_ret env2 true stVr rfOuter hInvVr hPcVr hSpVr
              ((hLoadToVr _ (by decide) (by decide)).trans hOuterRaA)
              ((hLoadToVr _ (by decide) (by decide)).trans hOuterS0A)
              ((hLoadToVr _ (by decide) (by decide)).trans hOuterS1A)
              (fun h => by cases h)
              (fun r hr => by
                have hIn : r ∈ rvCalleeSaved := va_mem_s2s11 hr
                have h2 := hMF2 r; rw [hF2Cal r hr] at h2
                have h1 := hMF1 r; rw [hF1Cal r hr] at h1
                have hA := hMA.2.1 r; rw [hACal r hr] at hA
                exact (hCalVr r hIn).trans (h2.trans ((hCalFin r hIn).trans
                  (h1.trans ((hCalMc r hIn).trans hA)))))
          have hNbPre : Boot0NoBioMmio st stF1 :=
            boot0NoBioMmio_of_log_eq (by rw [hLF1, hLMc, hLA1, hLA0])
          have hNb1 := boot0NoBioMmio_trans_steps hBPre.1 hBFin.1 hNbPre hNbFin
          have hNb2 := boot0NoBioMmio_trans_steps (vc_b_tr hBPre hBFin).1 hBF2.1 hNb1
            (boot0NoBioMmio_of_log_eq hLF2)
          have hNb3 := boot0NoBioMmio_trans_steps hBPreF2_2.1 hBVr.1 hNb2 hNbVr
          have hNbAll := boot0NoBioMmio_trans_steps (vc_b_tr hBPreF2_2 hBVr).1 hBE.1 hNb3
            (boot0NoBioMmio_of_log_eq hLE)
          have hNsAll : NonSramEq st.mach.data.dmem stE.mach.data.dmem :=
            nonSramEq_trans hNsA0
              (nonSramEq_trans hNsA (nonSramEq_trans hNsMc (nonSramEq_trans hNsF1
              (nonSramEq_trans hNsFin (nonSramEq_trans hNsF2 (nonSramEq_trans hNsVr hNsE))))))
          have hLogAll : stE.mmioLog = pfxChal ++ pfxPre ++ st.mmioLog := by
            rw [hLE, hLogVr, hLF2, hLogFin, hLF1, hLMc, hLA1, hLA0, List.append_assoc]
          exact ⟨env2, _, stE,
            fun t ht addr w =>
              (withDigestFrom_agrees_lt stF2.tick env1 hMsg t
                (hTickF2 ▸ Nat.lt_of_lt_of_le ht (Nat.le_add_right _ _)) addr w).trans
              (withDigestFrom_agrees_lt st.tick env0 payload t ht addr w),
            hNd20, vc_b_tr (vc_b_tr hBPreF2_2 hBVr) hBE, hNbAll, hInvE, hNsAll, hPcE, hSpE, hCalE,
            fun a hOut => (hMemE a hOut).trans
              ((hMemToVr a (oa_out_sub hOut (Nat.le_refl _) (by decide))).trans (hMemA a hOut)),
            ⟨pfxPre, pfxChal, hLogAll, hSaw56Pre, hMatchPre, hSaw0Chal, hSaw56Chal, hMatchChal⟩,
            pfxChal ++ pfxPre, by rw [hLogAll, List.append_assoc],
            by rw [countOpt2Ifstart_append, hOptChal, hOptPre],
            by rw [countDigestReads_append, hDigChal, hDigPre]⟩

public theorem fiveCore_verify_ph_avoid (env0 : MmioEnv 32) {x : BitVec 32}
    (payload hMsg : List UInt8) (st : MmioState 32)
    (hCh : VaChReady env0) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6000_6c72#32)
    (hSp : st.mach.data.regs.get .sp = 0x611f_f42c#32)
    (hRa : st.mach.data.regs.get .ra = 0x6000_b66a#32)
    (hA0 : st.mach.data.regs.get .a0 = 0x611f_f5c4#32)
    (hA1 : st.mach.data.regs.get .a1 = 0x611f_f754#32)
    (hA2 : st.mach.data.regs.get .a2 = 0x611f_f714#32)
    (hHdr : ∀ p ∈ vaSha512Hdr924,
      Mem.loadInt st.mach.data.dmem (0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
        some (p.2.toNat : Int))
    (hPos : st.mach.data.dmem.get? (0x611f_f754#32 + 160#32) = some 28) :
    ∃ env' n st',
      (∀ t < st.tick, ∀ addr w, env'.mmioRead t addr w = env0.mmioRead t addr w) ∧
      EnvNonDigestEq env' env0 ∧
      Boot0StepsAvoids env' (fun p => isCryptoPcB p = true) n st st' ∧
      Boot0NoBioMmio st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 0x6000_b66a#32 ∧ st'.mach.data.regs.get .sp = 0x611f_f42c#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
      ((st'.mmioLog = st.mmioLog ∧
          ∃ n1 st1, Boot0Steps env' n1 st st1 ∧ st1.mach.pc = pc64 0x6000_6c94#32 ∧
            st1.mach.data.regs.get .a0 ≠ 0#32) ∨
        (PrehashedMmioConsistent st st' payload hMsg ∧
          ∃ pfx, st'.mmioLog = pfx ++ st.mmioLog ∧
            countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 32)) := by
  let spBase : BitVec 32 := 0x611f_f04c#32
  let e : AvEnv :=
    { spBase := spBase, stkBytes := 992, ra := 0x6000_b66a#32, rf0 := st.mach.data.regs
    , argBase := fun t => if t == 0 then 0x611f_f5c4#32 else if t == 1 then 0x611f_f754#32
        else if t == 2 then 0x611f_f714#32 else 0#32
    , argSize := vaPhCfg.argSize, argWritable := vaPhCfg.argWritable
    , argAlign4 := vaPhCfg.argAlign4 }
  have hE : AvEnvValid e := by
    refine ⟨by change (0x611f_f04c#32 : BitVec 32).toNat % 4 = 0; decide,
      by change 992 % 4 = 0; decide, by change 992 ≤ 16384; decide,
      ⟨by change SRAM_BASE.toNat ≤ 0x611f_f04c; decide,
       by change 0x611f_f04c + 992 ≤ SRAM_TOP.toNat; decide⟩,
      by change (0x6000_b66a#32 : BitVec 32).toNat % 2 = 0; decide, fun tag hTag hPos => ?_⟩
    match tag, hTag with
    | 0, _ | 1, _ | 2, _ =>
      dsimp only [e, vaPhCfg]; exact ⟨fun _ => by decide, Or.inl ⟨by decide, by decide⟩⟩
    | 3, _ => simp [e, vaPhCfg] at hPos
  have hSumms : ∀ sm ∈ vaPhSumms, AvSummarySound env0 x (fun p => isCryptoPcB p = true) sm := by
    intro sm hsm; simp only [vaPhSumms, List.mem_cons] at hsm
    rcases hsm with rfl | hB; exact av_try_from_sound env0; exact avBaseSumms_sound env0 sm hB
  have hM0 : AvStateMatches e vaPhInit st := by
    have hG : ∀ r : Reg, vaPhInit.regs.get r = match r with
      | .x0 => .lit 0#32 | .x1 => .symRa | .x2 => .spOff 992
      | .x8 => .symCal .s0 | .x9 => .symCal .s1 | .x18 => .symCal .s2 | .x19 => .symCal .s3
      | .x20 => .symCal .s4 | .x21 => .symCal .s5 | .x22 => .symCal .s6 | .x23 => .symCal .s7
      | .x24 => .symCal .s8 | .x25 => .symCal .s9 | .x26 => .symCal .s10 | .x27 => .symCal .s11
      | .x10 => .argPtr 0 0 | .x11 => .argPtr 1 0 | .x12 => .argPtr 2 0 | _ => .unk := by
      intro r; cases r <;> rfl
    refine ⟨hPc, fun r => ?_, fun _ _ h => absurd rfl h⟩
    rw [hG r]; cases r with
    | x0 => exact regFile_get_x0 _ | x1 => exact hRa | x2 =>
        exact ⟨by change 992 ≤ 992; decide, hSp⟩
    | x10 => exact ⟨by decide, Nat.zero_le _, by simp [e, hA0]⟩
    | x11 => exact ⟨by decide, Nat.zero_le _, by simp [e, hA1]⟩
    | x12 => exact ⟨by decide, Nat.zero_le _, by simp [e, hA2]⟩
    | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | _ => trivial
  have hP1Dec : (avRunUntil vaPhCfg vaPhSumms isCryptoPcB 0x6000_6c94#32 20 vaPhInit).map
      (fun s => !s.done && (s.pc == 0x6000_6c94#32) &&
        (s.regs.get .sp == .spOff 672) && (s.regs.get .s0 == .argPtr 0 0) &&
        (s.regs.get .s1 == .argPtr 1 0) && (s.stk.get 6 247 == .symRa) &&
        (s.stk.get 6 246 == .symCal .s0) && (s.stk.get 6 245 == .symCal .s1) &&
        ([Reg.s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11].all
          fun r => s.regs.get r == .symCal r) &&
        ((avRun vaPhCfg [] isCryptoPcB 7 ⟨0x6000_6c96#32, false, s.regs, s.stk⟩).map
          (fun sr => sr.done && (sr.regs.get .sp == .spOff 992) &&
            (rvCalleeSaved.all fun r => sr.regs.get r == .symCal r)) == some true)) =
      some true := by decide +kernel
  cases hP1 : avRunUntil vaPhCfg vaPhSumms isCryptoPcB 0x6000_6c94#32 20 vaPhInit with
  | none => rw [hP1] at hP1Dec; cases hP1Dec
  | some s1 =>
    rw [hP1] at hP1Dec
    simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq, List.all_eq_true] at hP1Dec
    rcases hP1Dec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1D, h1Pc⟩, h1Sp⟩, h1S0⟩, h1S1⟩, h1RaS⟩, h1S0S⟩, h1S1S⟩, h1Cal⟩,
      hRejDec⟩
    obtain ⟨n1, st1, hB1, hL1, hInv1, hNs1, hPres1, hM1, _⟩ :=
      avRunUntil_sound env0 hE hSumms 20 hInv hM0 hP1
    have hdBr : boot0FetchDecode 0x6000_6c94#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 6)⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    let c := (st1.mach.data.regs.get .a0 == st1.mach.data.regs.get .x0)
    have hPc1 : st1.mach.pc = pc64 0x6000_6c94#32 := by
      have h := hM1.1; rw [h1D, h1Pc] at h; exact h
    obtain ⟨stBr, hStBr, hLBr, hPcBr, hDBr, hRBr⟩ := vc_step_br env0 hPc1
      hdBr (cond := c) (by cases c <;> decide) (Or.inl ⟨.a0, .x0, rfl, rfl⟩)
    have hMemBr : ∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
        stBr.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hOut => by
      rw [hDBr]
      exact hPres1 a (oa_out_sub hOut
        (by dsimp only [e, spBase]; decide) (by dsimp only [e, spBase]; decide))
        (fun _ _ hw => by cases hw)
    cases hc : c with
    | false =>
      cases hRej : avRun vaPhCfg [] isCryptoPcB 7 ⟨0x6000_6c96#32, false, s1.regs, s1.stk⟩ with
      | none => rw [hRej] at hRejDec; cases hRejDec
      | some sr =>
        rw [hRej] at hRejDec; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
          beq_iff_eq, List.all_eq_true] at hRejDec
        have hMBr : AvStateMatches e ⟨0x6000_6c96#32, false, s1.regs, s1.stk⟩ stBr :=
          ⟨by rw [hc] at hPcBr; exact hPcBr, by rw [hRBr]; exact hM1.2.1,
            by rw [hDBr]; exact hM1.2.2⟩
        obtain ⟨nR, stR, hBR, hLR, hInvR, hNsR, hPresR, hMR⟩ :=
          avRun_sound env0 hE (fun _ h => by cases h) 7 (hDBr.symm ▸ hInv1) hMBr hRej
        have hA0Ne : st1.mach.data.regs.get .a0 ≠ 0#32 := by
          intro hZ; have hC : c = true := by dsimp only [c]; rw [hZ, regFile_get_x0]; rfl
          rw [hc] at hC; cases hC
        refine ⟨env0, _, stR, fun _ _ _ _ => rfl, envNonDigestEq_refl env0,
          vc_b_tr (vc_b_tr hB1 (vc_boot0_step_avoids hPc1 (by decide) hStBr)) hBR,
          boot0NoBioMmio_of_log_eq (hLR.trans (hLBr.trans hL1)), hInvR,
          nonSramEq_trans hNs1 (hDBr ▸ hNsR),
          by have h := hMR.1; rw [hRejDec.1.1] at h; exact h,
          by have h := hMR.2.1 .sp; rw [hRejDec.1.2] at h; exact h.2,
          fun r hr => by have h := hMR.2.1 r; rw [hRejDec.2 r hr] at h; exact h,
          fun a hOut => ?_,
          Or.inl ⟨hLR.trans (hLBr.trans hL1), n1, st1, hB1.1, hPc1, hA0Ne⟩⟩
        exact (hPresR a (oa_out_sub hOut
          (by dsimp only [e, spBase]; decide) (by dsimp only [e, spBase]; decide))
          (fun _ _ hw => by cases hw)).trans (hMemBr a hOut)
    | true =>
      have hBPre0 := vc_b_tr hB1 (vc_boot0_step_avoids hPc1 (by decide) hStBr)
      have hTickBr : stBr.tick = st.tick + (n1 + 1) := boot0Steps_tick_eq hBPre0.1
      have hOuterRaB : Mem.loadInt stBr.mach.data.dmem 0x611f_f428#32 4 =
          some ((0x6000_b66a#32 : BitVec 32).toNat : Int) := by
        rw [hDBr]; have h :=
          hM1.2.2 247 (by change 4 * 247 + 4 ≤ 992; decide) (by rw [h1RaS]; decide)
        rw [h1RaS] at h; rcases h with ⟨v, hL, hV⟩; subst hV; exact hL
      have hOuterS0B : Mem.loadInt stBr.mach.data.dmem 0x611f_f424#32 4 =
          some ((st.mach.data.regs.get .s0).toNat : Int) := by
        rw [hDBr]; have h :=
          hM1.2.2 246 (by change 4 * 246 + 4 ≤ 992; decide) (by rw [h1S0S]; decide)
        rw [h1S0S] at h; rcases h with ⟨v, hL, hV⟩; rw [hV] at hL; exact hL
      have hOuterS1B : Mem.loadInt stBr.mach.data.dmem 0x611f_f420#32 4 =
          some ((st.mach.data.regs.get .s1).toNat : Int) := by
        rw [hDBr]; have h :=
          hM1.2.2 245 (by change 4 * 245 + 4 ≤ 992; decide) (by rw [h1S1S]; decide)
        rw [h1S1S] at h; rcases h with ⟨v, hL, hV⟩; rw [hV] at hL; exact hL
      have hHdrB : ∀ p ∈ vaSha512Hdr924,
          Mem.loadInt stBr.mach.data.dmem (0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
            some (p.2.toNat : Int) := fun p hp => by
        rw [← hHdr p hp]; apply va_loadWord_of_bytes; intro j hj
        have hP : p.1 < 7 := by
          simp only [vaSha512Hdr924, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have hB0 : (0x611f_f754#32 : BitVec 32).toNat = 0x611f_f754 := by decide
        have hP4 : 4 * p.1 + j < 28 :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
            (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_sub_one_of_lt hP)) 4)
        have hTo : (0x611f_f754#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j).toNat =
            0x611f_f754 + 4 * p.1 + j :=
          oa_bv32_add2 hB0 (by
            rw [Nat.add_assoc]
            exact Nat.lt_trans (Nat.add_lt_add_left hP4 _) (by decide))
        exact hMemBr _ (Or.inr (hTo ▸ Nat.le_trans (by decide)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
      have hPosB : stBr.mach.data.dmem.get? (0x611f_f754#32 + 160#32) = some 28 := by
        rw [hMemBr _ (Or.inr (by decide)), hPos]
      obtain ⟨env', nC, stE, hAgLt, hNdE, hBC, hNbC, hInvE, hNsC, hPcE, hSpE, hCalE, hMemC,
          hPhCon, pfx, hLogC, hOptC, hDigC⟩ :=
        fiveCore_verify_ph_from_c9a_avoid env0 payload hMsg stBr st.mach.data.regs hCh
          (hDBr.symm ▸ hInv1) (by rw [hc] at hPcBr; exact hPcBr)
          (by rw [hRBr]; have h := hM1.2.1 .sp; rw [h1Sp] at h; exact h.2)
          (by rw [hRBr]; have h := hM1.2.1 .s0; rw [h1S0] at h; simpa [e] using h.2.2)
          (by rw [hRBr]; have h := hM1.2.1 .s1; rw [h1S1] at h; simpa [e] using h.2.2)
          hOuterRaB hOuterS0B hOuterS1B
          (fun r hr => by rw [hRBr]; have h := hM1.2.1 r; rw [h1Cal r hr] at h; exact h)
          hHdrB hPosB
      have hBPre' : Boot0StepsAvoids env' (fun p => isCryptoPcB p = true) (n1 + 1) st stBr := by
        refine ⟨boot0Steps_env_agree_lt hBPre0.1
            (fun t _ ht => funext fun addr => funext fun w => hAgLt t (hTickBr ▸ ht) addr w)
            (fun t _ _ => congrFun hNdE.1 t),
          fun j hj sj hSj => hBPre0.2 j hj sj (boot0Steps_env_agree_lt hSj
            (fun t _ ht => funext fun addr => funext fun w =>
              (hAgLt t (hTickBr ▸ Nat.lt_trans ht (Nat.add_lt_add_left hj _)) addr w).symm)
            (fun t _ _ => (congrFun hNdE.1 t).symm))⟩
      have hLPre : stBr.mmioLog = st.mmioLog := hLBr.trans hL1
      exact ⟨env', _, stE,
        fun t ht addr w => hAgLt t (hTickBr ▸ Nat.lt_of_lt_of_le ht (Nat.le_add_right _ _)) addr w,
        hNdE,
        vc_b_tr hBPre' hBC,
        boot0NoBioMmio_trans_steps hBPre'.1 hBC.1 (boot0NoBioMmio_of_log_eq hLPre) hNbC,
        hInvE, nonSramEq_trans hNs1 (hDBr ▸ hNsC), hPcE, hSpE, hCalE,
        fun a hO => (hMemC a hO).trans (hMemBr a hO),
        Or.inr ⟨by simpa [PrehashedMmioConsistent, hLPre] using hPhCon,
          pfx, by rw [hLogC, hLPre], hOptC, hDigC⟩⟩

private def vaStCfg : AvCfg :=
  { stkBytes := 2864
  , argSize := fun t => if t == 0 then 192 else if t == 1 then 69 else if t == 2 then 64 else 0
  , argWritable := fun _ => false, argAlign4 := fun t => t == 0 || t == 2 }

private def vaStInit : AvState :=
  ⟨0x6001_3816#32, false,
   (avRegsInit 2864 (.argPtr 0 0) (.argPtr 1 0) (.lit 69#32)).set .a3 (.argPtr 2 0), .leaf .unk⟩

private def vaStSumms : List AvSummary :=
  avTryFromSummary :: avDecompSummary :: avSmallOrderSummary :: avBaseSumms

private def vaStCheckRej (s : AvState) : Bool :=
  (avRun vaStCfg [] isCryptoPcB 7 ⟨0x6001_388c#32, false, s.regs, s.stk⟩).map
    (fun sr => sr.done && (sr.regs.get .sp == .spOff 2864) &&
      (rvCalleeSaved.all fun r => sr.regs.get r == .symCal r)) == some true

public theorem fiveCore_verify_st_avoid (env0 : MmioEnv 32) {x : BitVec 32}
    (hMsg : List UInt8) (st : MmioState 32)
    (hCh : VaChReady env0) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6001_3816#32)
    (hSp : st.mach.data.regs.get .sp = 0x611f_f42c#32)
    (hRa : st.mach.data.regs.get .ra = 0x6000_b5c4#32)
    (hA0 : st.mach.data.regs.get .a0 = 0x611f_f5c4#32)
    (hA1 : st.mach.data.regs.get .a1 = 0x6100_6028#32)
    (hA2 : st.mach.data.regs.get .a2 = 69#32)
    (hA3 : st.mach.data.regs.get .a3 = 0x611f_f714#32) :
    let env' := withDigestFrom st.tick env0 hMsg
    ∃ n st', Boot0StepsAvoids env' (fun p => isCryptoPcB p = true) n st st' ∧
      Boot0NoBioMmio st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 0x6000_b5c4#32 ∧ st'.mach.data.regs.get .sp = 0x611f_f42c#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
      StrictMmioConsistent st st' hMsg := by
  intro env
  have hCh1 : VaChReady env :=
    vaChReady_of_nonDigestEq (withDigestFrom_nonDigestEq st.tick env0 hMsg) hCh
  have hDig1 : EnvDigestFrom st.tick env hMsg := withDigestFrom_envDigestFrom st.tick env0 hMsg
  let spBase : BitVec 32 := 0x611f_e8fc#32
  let e : AvEnv :=
    { spBase := spBase, stkBytes := 2864, ra := 0x6000_b5c4#32, rf0 := st.mach.data.regs
    , argBase := fun t => if t == 0 then 0x611f_f5c4#32 else if t == 1 then 0x6100_6028#32
        else if t == 2 then 0x611f_f714#32 else 0#32
    , argSize := vaStCfg.argSize, argWritable := vaStCfg.argWritable
    , argAlign4 := vaStCfg.argAlign4 }
  have hE : AvEnvValid e := by
    refine ⟨by change (0x611f_e8fc#32 : BitVec 32).toNat % 4 = 0; decide,
      by change 2864 % 4 = 0; decide, by change 2864 ≤ 16384; decide,
      ⟨by change SRAM_BASE.toNat ≤ 0x611f_e8fc; decide,
       by change 0x611f_e8fc + 2864 ≤ SRAM_TOP.toNat; decide⟩,
      by change (0x6000_b5c4#32 : BitVec 32).toNat % 2 = 0; decide, fun tag hTag hPos => ?_⟩
    match tag, hTag with
    | 0, _ | 2, _ =>
      dsimp only [e, vaStCfg]
      exact ⟨fun _ => by decide, Or.inl ⟨by decide, by decide⟩⟩
    | 1, _ =>
      dsimp only [e, vaStCfg]
      exact ⟨fun h => by simp at h, Or.inl ⟨by decide, by decide⟩⟩
    | 3, _ => simp [e, vaStCfg] at hPos
  have hSumms : ∀ sm ∈ vaStSumms, AvSummarySound env x (fun p => isCryptoPcB p = true) sm := by
    intro sm hsm; simp only [vaStSumms, List.mem_cons] at hsm
    rcases hsm with rfl | rfl | rfl | hB
    · exact av_try_from_sound env
    · exact av_decomp_sound env
    · exact av_small_order_sound env
    · exact avBaseSumms_sound env sm hB
  have hM0 : AvStateMatches e vaStInit st := by
    have hG : ∀ r : Reg, vaStInit.regs.get r = match r with
      | .x0 => .lit 0#32 | .x1 => .symRa | .x2 => .spOff 2864
      | .x8 => .symCal .s0 | .x9 => .symCal .s1 | .x18 => .symCal .s2 | .x19 => .symCal .s3
      | .x20 => .symCal .s4 | .x21 => .symCal .s5 | .x22 => .symCal .s6 | .x23 => .symCal .s7
      | .x24 => .symCal .s8 | .x25 => .symCal .s9 | .x26 => .symCal .s10 | .x27 => .symCal .s11
      | .x10 => .argPtr 0 0 | .x11 => .argPtr 1 0 | .x12 => .lit 69#32
      | .x13 => .argPtr 2 0 | _ => .unk := by intro r; cases r <;> rfl
    refine ⟨hPc, fun r => ?_, fun _ _ h => absurd rfl h⟩
    rw [hG r]; cases r with
    | x0 => exact regFile_get_x0 _ | x1 => exact hRa | x2 =>
        exact ⟨by change 2864 ≤ 2864; decide, hSp⟩
    | x10 => exact ⟨by decide, Nat.zero_le _, by simp [e, hA0]⟩
    | x11 => exact ⟨by decide, Nat.zero_le _, by simp [e, hA1]⟩
    | x12 => exact hA2
    | x13 => exact ⟨by decide, Nat.zero_le _, by simp [e, hA3]⟩
    | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | _ => trivial
  have hOutOf : ∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
      a.toNat < spBase.toNat ∨ spBase.toNat + 2864 ≤ a.toNat := fun a h =>
    oa_out_sub h (by decide) (by decide)
  have hRejRun : ∀ (sA : AvState) (st0 : MmioState 32),
      FiveCoreRealMemInv x st0.mach.data.dmem →
      AvStateMatches e ⟨0x6001_388c#32, false, sA.regs, sA.stk⟩ st0 →
      vaStCheckRej sA = true →
      ∃ nR stR, Boot0StepsAvoids env (fun p => isCryptoPcB p = true) nR st0 stR ∧
        stR.mmioLog = st0.mmioLog ∧ FiveCoreRealMemInv x stR.mach.data.dmem ∧
        NonSramEq st0.mach.data.dmem stR.mach.data.dmem ∧
        stR.mach.pc = pc64 0x6000_b5c4#32 ∧ stR.mach.data.regs.get .sp = 0x611f_f42c#32 ∧
        (∀ r ∈ rvCalleeSaved, stR.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        (∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
          stR.mach.data.dmem.get? a = st0.mach.data.dmem.get? a) := by
    intro sA st0 hI hM hChk; unfold vaStCheckRej at hChk
    cases hR : avRun vaStCfg [] isCryptoPcB 7 ⟨0x6001_388c#32, false, sA.regs, sA.stk⟩ with
    | none => rw [hR] at hChk; cases hChk
    | some sr =>
      rw [hR] at hChk; simp only [Option.map_some, Option.some.injEq, beq_iff_eq,
        Bool.and_eq_true, List.all_eq_true] at hChk
      obtain ⟨nR, stR, hBR, hLR, hIR, hNsR, hPresR, hMR⟩ :=
        avRun_sound env hE (fun _ h => by cases h) 7 hI hM hR
      exact ⟨nR, stR, hBR, hLR, hIR, hNsR,
        by have h := hMR.1; rw [hChk.1.1] at h; exact h,
        by have h := hMR.2.1 .sp; rw [hChk.1.2] at h; exact h.2,
        fun r hr => by have h := hMR.2.1 r; rw [hChk.2 r hr] at h; exact h,
        fun a hOut => hPresR a (hOutOf a hOut) (fun _ _ hw => by cases hw)⟩
  have hChainDec : (avRunUntil vaStCfg vaStSumms isCryptoPcB 0x6001_383e#32 25 vaStInit).bind
    (fun s1 =>
    if !s1.done && (s1.pc == 0x6001_383e#32) && vaStCheckRej s1 then
      (avRunUntil vaStCfg vaStSumms isCryptoPcB 0x6001_3860#32 300 ⟨0x6001_3840#32, false, s1.regs,
        s1.stk⟩).bind (fun s2 =>
        if !s2.done && (s2.pc == 0x6001_3860#32) && vaStCheckRej s2 then
          (avRunUntil vaStCfg vaStSumms isCryptoPcB 0x6001_387c#32 20 ⟨0x6001_3862#32, false,
            s2.regs, s2.stk⟩).bind (fun s3 =>
            if !s3.done && (s3.pc == 0x6001_387c#32) && vaStCheckRej s3 then
              (avRunUntil vaStCfg vaStSumms isCryptoPcB 0x6001_388a#32 20 ⟨0x6001_387e#32, false,
                s3.regs, s3.stk⟩).bind (fun s4 =>
                if !s4.done && (s4.pc == 0x6001_388a#32) && vaStCheckRej s4 then
                  (avRunUntil vaStCfg [] isCryptoPcB 0x6001_2cfe#32 15 ⟨0x6001_38a2#32, false,
                    s4.regs, s4.stk⟩).map (fun s5 =>
                    !s5.done && (s5.pc == 0x6001_2cfe#32) && (s5.regs.get .sp == .spOff 2448) &&
                    (s5.regs.get .ra == .lit 0x6001_38b6#32) && (s5.regs.get .a0 == .spOff 2684) &&
                    (s5.regs.get .a1 == .argPtr 0 0) && (s5.regs.get .a2 == .spOff 2460) &&
                    (s5.regs.get .a3 == .lit 0#32) && (s5.regs.get .a4 == .argPtr 1 0) &&
                    (s5.regs.get .a5 == .lit 69#32) && (s5.stk.get 6 715 == .symRa) &&
                    (s5.stk.get 6 714 == .symCal .s0) && (s5.stk.get 6 713 == .symCal .s1) &&
                    (s5.stk.get 6 712 == .symCal .s2) &&
                    ([Reg.s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11].all
                      fun r => s5.regs.get r == .symCal r))
                else none)
            else none)
        else none)
    else none) = some true := by decide +kernel
  cases h1 : avRunUntil vaStCfg vaStSumms isCryptoPcB 0x6001_383e#32 25 vaStInit with
  | none => rw [h1] at hChainDec; cases hChainDec
  | some s1 =>
    rw [h1] at hChainDec; dsimp only [Option.bind] at hChainDec
    split at hChainDec
    · rename_i hC1
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hC1
      rcases hC1 with ⟨⟨h1D, h1Pc⟩, h1Rej⟩
      obtain ⟨n1, st1, hB1, hL1, hInv1, hNs1, hP1, hM1, _⟩ :=
        avRunUntil_sound env hE hSumms 25 hInv hM0 h1
      have hPc1 : st1.mach.pc = pc64 0x6001_383e#32 := by
        have h := hM1.1; rw [h1D, h1Pc] at h; exact h
      have hdB1 : boot0FetchDecode 0x6001_383e#32 = some (2, ⟨.BNE .a0 .x0 (.int64 78)⟩) :=
        boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
      let c1 := (st1.mach.data.regs.get .a0 != st1.mach.data.regs.get .x0)
      obtain ⟨stB1, hStB1, hLB1, hPcB1, hDB1, hRB1⟩ := vc_step_br env hPc1 hdB1 (cond := c1)
        (by cases c1 <;> decide) (Or.inr (Or.inl ⟨.a0, .x0, rfl, rfl⟩))
      have hMem1 : ∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
          stB1.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hOut => by
        rw [hDB1]; exact hP1 a (hOutOf a hOut) (fun _ _ hw => by cases hw)
      cases hc1 : c1 with
      | true =>
        obtain ⟨nR, stR, hBR, hLR, hIR, hNsR, hPcR, hSpR, hCalR, hMemR⟩ :=
          hRejRun s1 stB1 (hDB1.symm ▸ hInv1)
          ⟨by rw [hc1] at hPcB1; exact hPcB1, by rw [hRB1]; exact hM1.2.1,
            by rw [hDB1]; exact hM1.2.2⟩ h1Rej
        exact ⟨_, stR, vc_b_tr (vc_b_tr hB1 (vc_boot0_step_avoids hPc1 (by decide) hStB1)) hBR,
          boot0NoBioMmio_of_log_eq (hLR.trans (hLB1.trans hL1)), hIR,
            nonSramEq_trans hNs1 (hDB1 ▸ hNsR),
          hPcR, hSpR, hCalR, fun a hO => (hMemR a hO).trans (hMem1 a hO),
          ⟨[], hLR.trans (hLB1.trans hL1), fun _ _ _ h => by cases h⟩⟩
      | false =>
        cases h2 : avRunUntil vaStCfg vaStSumms isCryptoPcB 0x6001_3860#32 300 ⟨0x6001_3840#32,
          false, s1.regs, s1.stk⟩ with
        | none => rw [h2] at hChainDec; cases hChainDec
        | some s2 =>
          rw [h2] at hChainDec; dsimp only [Option.bind] at hChainDec
          split at hChainDec
          · rename_i hC2
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hC2
            rcases hC2 with ⟨⟨h2D, h2Pc⟩, h2Rej⟩
            obtain ⟨n2, st2, hB2, hL2, hInv2, hNs2, hP2, hM2, _⟩ :=
              avRunUntil_sound env hE hSumms 300 (hDB1.symm ▸ hInv1)
                ⟨by rw [hc1] at hPcB1; exact hPcB1, by rw [hRB1]; exact hM1.2.1,
                  by rw [hDB1]; exact hM1.2.2⟩ h2
            have hPc2 : st2.mach.pc = pc64 0x6001_3860#32 := by
              have h := hM2.1; rw [h2D, h2Pc] at h; exact h
            have hdB2 : boot0FetchDecode 0x6001_3860#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 44)⟩) :=
              boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
            let c2 := (st2.mach.data.regs.get .a0 == st2.mach.data.regs.get .x0)
            obtain ⟨stB2, hStB2, hLB2, hPcB2, hDB2, hRB2⟩ := vc_step_br env hPc2 hdB2 (cond := c2)
              (by cases c2 <;> decide) (Or.inl ⟨.a0, .x0, rfl, rfl⟩)
            have hB12 := vc_b_tr (vc_b_tr hB1 (vc_boot0_step_avoids hPc1 (by decide) hStB1)) hB2
            have hL12 : stB2.mmioLog = st.mmioLog := by rw [hLB2, hL2, hLB1, hL1]
            have hNs12 : NonSramEq st.mach.data.dmem stB2.mach.data.dmem :=
              nonSramEq_trans hNs1 (by rw [hDB1] at hNs2; rw [hDB2]; exact hNs2)
            have hMem2 : ∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
                stB2.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hOut => by
              rw [hDB2]
              exact (hP2 a (hOutOf a hOut) (fun _ _ hw => by cases hw)).trans (hMem1 a hOut)
            cases hc2 : c2 with
            | true =>
              obtain ⟨nR, stR, hBR, hLR, hIR, hNsR, hPcR, hSpR, hCalR, hMemR⟩ :=
                hRejRun s2 stB2 (hDB2.symm ▸ hInv2)
                ⟨by rw [hc2] at hPcB2; exact hPcB2, by rw [hRB2]; exact hM2.2.1,
                  by rw [hDB2]; exact hM2.2.2⟩ h2Rej
              exact ⟨_, stR,
                vc_b_tr (vc_b_tr hB12 (vc_boot0_step_avoids hPc2 (by decide) hStB2)) hBR,
                boot0NoBioMmio_of_log_eq (hLR.trans hL12), hIR, nonSramEq_trans hNs12 hNsR,
                hPcR, hSpR, hCalR, fun a hO => (hMemR a hO).trans (hMem2 a hO),
                ⟨[], hLR.trans hL12, fun _ _ _ h => by cases h⟩⟩
            | false =>
              cases h3 : avRunUntil vaStCfg vaStSumms isCryptoPcB 0x6001_387c#32 20 ⟨0x6001_3862#32,
                false, s2.regs, s2.stk⟩ with
              | none => rw [h3] at hChainDec; cases hChainDec
              | some s3 =>
                rw [h3] at hChainDec; dsimp only [Option.bind] at hChainDec
                split at hChainDec
                · rename_i hC3
                  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hC3
                  rcases hC3 with ⟨⟨h3D, h3Pc⟩, h3Rej⟩
                  obtain ⟨n3, st3, hB3, hL3, hInv3, hNs3, hP3, hM3, _⟩ :=
                    avRunUntil_sound env hE hSumms 20 (hDB2.symm ▸ hInv2)
                      ⟨by rw [hc2] at hPcB2; exact hPcB2, by rw [hRB2]; exact hM2.2.1,
                        by rw [hDB2]; exact hM2.2.2⟩ h3
                  have hPc3 : st3.mach.pc = pc64 0x6001_387c#32 := by
                    have h := hM3.1; rw [h3D, h3Pc] at h; exact h
                  have hdB3 : boot0FetchDecode 0x6001_387c#32 = some (2,
                    ⟨.BNE .a0 .x0 (.int64 16)⟩) :=
                    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
                  let c3 := (st3.mach.data.regs.get .a0 != st3.mach.data.regs.get .x0)
                  obtain ⟨stB3, hStB3, hLB3, hPcB3, hDB3, hRB3⟩ :=
                    vc_step_br env hPc3 hdB3 (cond := c3)
                    (by cases c3 <;> decide) (Or.inr (Or.inl ⟨.a0, .x0, rfl, rfl⟩))
                  have hB13 :=
                    vc_b_tr (vc_b_tr hB12 (vc_boot0_step_avoids hPc2 (by decide) hStB2)) hB3
                  have hL13 : stB3.mmioLog = st.mmioLog := by rw [hLB3, hL3, hL12]
                  have hNs13 : NonSramEq st.mach.data.dmem stB3.mach.data.dmem :=
                    nonSramEq_trans hNs12 (by rw [hDB3]; exact hNs3)
                  have hMem3 : ∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
                      stB3.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hOut => by
                    rw [hDB3]
                    exact (hP3 a (hOutOf a hOut) (fun _ _ hw => by cases hw)).trans (hMem2 a hOut)
                  cases hc3 : c3 with
                  | true =>
                    obtain ⟨nR, stR, hBR, hLR, hIR, hNsR, hPcR, hSpR, hCalR, hMemR⟩ :=
                      hRejRun s3 stB3 (hDB3.symm ▸ hInv3)
                      ⟨by rw [hc3] at hPcB3; exact hPcB3, by rw [hRB3]; exact hM3.2.1,
                        by rw [hDB3]; exact hM3.2.2⟩ h3Rej
                    exact ⟨_, stR,
                      vc_b_tr (vc_b_tr hB13 (vc_boot0_step_avoids hPc3 (by decide) hStB3)) hBR,
                      boot0NoBioMmio_of_log_eq (hLR.trans hL13), hIR, nonSramEq_trans hNs13 hNsR,
                      hPcR, hSpR, hCalR, fun a hO => (hMemR a hO).trans (hMem3 a hO),
                      ⟨[], hLR.trans hL13, fun _ _ _ h => by cases h⟩⟩
                  | false =>
                    cases h4 : avRunUntil vaStCfg vaStSumms isCryptoPcB 0x6001_388a#32 20
                      ⟨0x6001_387e#32, false, s3.regs, s3.stk⟩ with
                    | none => rw [h4] at hChainDec; cases hChainDec
                    | some s4 =>
                      rw [h4] at hChainDec; dsimp only [Option.bind] at hChainDec
                      split at hChainDec
                      · rename_i hC4
                        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hC4
                        rcases hC4 with ⟨⟨h4D, h4Pc⟩, h4Rej⟩
                        obtain ⟨n4, st4, hB4, hL4, hInv4, hNs4, hP4, hM4, _⟩ :=
                          avRunUntil_sound env hE hSumms 20 (hDB3.symm ▸ hInv3)
                            ⟨by rw [hc3] at hPcB3; exact hPcB3, by rw [hRB3]; exact hM3.2.1,
                              by rw [hDB3]; exact hM3.2.2⟩ h4
                        have hPc4 : st4.mach.pc = pc64 0x6001_388a#32 := by
                          have h := hM4.1; rw [h4D, h4Pc] at h; exact h
                        have hdB4 : boot0FetchDecode 0x6001_388a#32 = some (2,
                          ⟨.BEQ .a0 .x0 (.int64 24)⟩) :=
                          boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
                        let c4 := (st4.mach.data.regs.get .a0 == st4.mach.data.regs.get .x0)
                        obtain ⟨stB4, hStB4, hLB4, hPcB4, hDB4, hRB4⟩ :=
                          vc_step_br env hPc4 hdB4 (cond := c4)
                          (by cases c4 <;> decide) (Or.inl ⟨.a0, .x0, rfl, rfl⟩)
                        have hB14 :=
                          vc_b_tr (vc_b_tr hB13 (vc_boot0_step_avoids hPc3 (by decide) hStB3)) hB4
                        have hL14 : stB4.mmioLog = st.mmioLog := by rw [hLB4, hL4, hL13]
                        have hNs14 : NonSramEq st.mach.data.dmem stB4.mach.data.dmem :=
                          nonSramEq_trans hNs13 (by rw [hDB4]; exact hNs4)
                        have hMem4 : ∀ a : BitVec 32,
                          (a.toNat < 0x611f_c000 ∨ 0x611f_f42c ≤ a.toNat) →
                            stB4.mach.data.dmem.get? a = st.mach.data.dmem.get? a :=
                              fun a hOut => by
                          rw [hDB4]
                          exact (hP4 a (hOutOf a hOut) (fun _ _ hw => by cases hw)).trans
                            (hMem3 a hOut)
                        cases hc4 : c4 with
                        | false =>
                          obtain ⟨nR, stR, hBR, hLR, hIR, hNsR, hPcR, hSpR, hCalR, hMemR⟩ :=
                            hRejRun s4 stB4 (hDB4.symm ▸ hInv4)
                            ⟨by rw [hc4] at hPcB4; exact hPcB4, by rw [hRB4]; exact hM4.2.1,
                              by rw [hDB4]; exact hM4.2.2⟩ h4Rej
                          exact ⟨_, stR,
                            vc_b_tr
                            (vc_b_tr hB14 (vc_boot0_step_avoids hPc4 (by decide) hStB4)) hBR,
                            boot0NoBioMmio_of_log_eq (hLR.trans hL14), hIR,
                              nonSramEq_trans hNs14 hNsR,
                            hPcR, hSpR, hCalR, fun a hO => (hMemR a hO).trans (hMem4 a hO),
                            ⟨[], hLR.trans hL14, fun _ _ _ h => by cases h⟩⟩
                        | true =>
                          cases h5 : avRunUntil vaStCfg [] isCryptoPcB 0x6001_2cfe#32 15
                            ⟨0x6001_38a2#32, false, s4.regs, s4.stk⟩ with
                          | none => rw [h5] at hChainDec; cases hChainDec
                          | some s5 =>
                            rw [h5] at hChainDec; simp only [Option.map_some, Option.some.injEq,
                              Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
                                List.all_eq_true] at hChainDec
                            rcases hChainDec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h5D, h5Pc⟩, h5Sp⟩, h5Ra⟩, h5A0⟩,
                              h5A1⟩,
                              h5A2⟩, h5A3⟩, h5A4⟩, h5A5⟩, h5RaStk⟩, h5S0Stk⟩, h5S1Stk⟩, h5S2Stk⟩,
                                h5Cal⟩
                            obtain ⟨n5, st5, hB5, hL5, hInv5, hNs5, hP5, hM5, _⟩ :=
                              avRunUntil_sound env hE (fun _ h => by cases h) 15 (hDB4.symm ▸ hInv4)
                                ⟨by rw [hc4] at hPcB4; exact hPcB4, by rw [hRB4]; exact hM4.2.1,
                                  by rw [hDB4]; exact hM4.2.2⟩ h5
                            have hBPre :=
                              vc_b_tr
                              (vc_b_tr hB14 (vc_boot0_step_avoids hPc4 (by decide) hStB4)) hB5
                            have hTick5 : st5.tick = st.tick + _ := boot0Steps_tick_eq hBPre.1
                            have hDig5 : EnvDigestFrom st5.tick env hMsg :=
                              fun t ht j hj =>
                                hDig1 t (Nat.le_trans (Nat.le_add_right _ _) (hTick5 ▸ ht)) j hj
                            have hOuterRa5 : Mem.loadInt st5.mach.data.dmem 0x611f_f428#32 4 =
                                some ((0x6000_b5c4#32 : BitVec 32).toNat : Int) := by
                              have h :=
                                hM5.2.2 715 (by
                                change 4 * 715 +
                                4 ≤ 2864; decide) (by rw [h5RaStk]; decide)
                              rw [h5RaStk] at h; rcases h with ⟨v, hL, hV⟩; subst hV; exact hL
                            have hOuterS05 : Mem.loadInt st5.mach.data.dmem 0x611f_f424#32 4 =
                                some ((st.mach.data.regs.get .s0).toNat : Int) := by
                              have h :=
                                hM5.2.2 714 (by
                                change 4 * 714 +
                                4 ≤ 2864; decide) (by rw [h5S0Stk]; decide)
                              rw [h5S0Stk] at h; rcases h with ⟨v, hL, hV⟩; rw [hV] at hL; exact hL
                            have hOuterS15 : Mem.loadInt st5.mach.data.dmem 0x611f_f420#32 4 =
                                some ((st.mach.data.regs.get .s1).toNat : Int) := by
                              have h :=
                                hM5.2.2 713 (by
                                change 4 * 713 +
                                4 ≤ 2864; decide) (by rw [h5S1Stk]; decide)
                              rw [h5S1Stk] at h; rcases h with ⟨v, hL, hV⟩; rw [hV] at hL; exact hL
                            have hOuterS25 : Mem.loadInt st5.mach.data.dmem 0x611f_f41c#32 4 =
                                some ((st.mach.data.regs.get .s2).toNat : Int) := by
                              have h :=
                                hM5.2.2 712 (by
                                change 4 * 712 +
                                4 ≤ 2864; decide) (by rw [h5S2Stk]; decide)
                              rw [h5S2Stk] at h; rcases h with ⟨v, hL, hV⟩; rw [hV] at hL; exact hL
                            obtain ⟨nVr, stVr, pfxChal, hBVr, hNbVr, hInvVr, hNsVr, hPcVr, hSpVr,
                                hCalVr, hMemVr, hLogVr, _, _, hMatchChal, _, _⟩ :=
                              verify_raw_avoid env false hMsg st5 hCh1 hDig5 hInv5
                                (by have h := hM5.1; rw [h5D, h5Pc] at h; exact h)
                                (by have h := hM5.2.1 .sp; rw [h5Sp] at h; exact h.2)
                                (by have h := hM5.2.1 .ra; rw [h5Ra] at h; exact h)
                                (by have h := hM5.2.1 .a0; rw [h5A0] at h; exact h.2)
                                (by have h := hM5.2.1 .a1; rw [h5A1] at h; simpa [e] using h.2.2)
                                (by have h := hM5.2.1 .a2; rw [h5A2] at h; exact h.2)
                                (by have h := hM5.2.1 .a3; rw [h5A3] at h; exact h)
                                (by
                                  have h := hM5.2.1 .a4; rw [h5A4] at h; simpa [e,
                                  vaVrMsg] using h.2.2)
                                (by have h := hM5.2.1 .a5; rw [h5A5] at h; exact h)
                            have hLoadVr : ∀ addr : BitVec 32,
                              0x611f_f41c ≤ addr.toNat → addr.toNat + 4 < 2 ^ 32 →
                                Mem.loadInt stVr.mach.data.dmem addr 4 =
                                  Mem.loadInt st5.mach.data.dmem addr 4 := by
                              intro addr hLo hNw; apply va_loadWord_of_bytes; intro j hj
                              have hTo : (addr + BitVec.ofNat 32 j).toNat = addr.toNat + j :=
                                vc_bv32_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left hj _) hNw)
                              exact hMemVr _
                                (Or.inr (hTo ▸ Nat.le_trans hLo (Nat.le_add_right _ _)))
                            obtain ⟨nE, stE, hBE, hLE, hInvE, hNsE, hPcE, hSpE, hCalE, hMemE⟩ :=
                              va_post_vr_memcmp_ret env false stVr st.mach.data.regs hInvVr hPcVr
                                hSpVr
                                ((hLoadVr _ (by decide) (by decide)).trans hOuterRa5)
                                ((hLoadVr _ (by decide) (by decide)).trans hOuterS05)
                                ((hLoadVr _ (by decide) (by decide)).trans hOuterS15)
                                (fun _ => (hLoadVr _ (by decide) (by decide)).trans hOuterS25)
                                (fun r hr => by
                                  have hIn : r ∈ rvCalleeSaved := va_mem_s3s11 hr
                                  have h5r := hM5.2.1 r; rw [h5Cal r hr] at h5r
                                  exact (hCalVr r hIn).trans h5r)
                            have hNb1 := boot0NoBioMmio_trans_steps hBPre.1 hBVr.1
                              (boot0NoBioMmio_of_log_eq (hL5.trans hL14)) hNbVr
                            have hNbAll :=
                              boot0NoBioMmio_trans_steps (vc_b_tr hBPre hBVr).1 hBE.1 hNb1
                              (boot0NoBioMmio_of_log_eq hLE)
                            exact ⟨_, stE, vc_b_tr (vc_b_tr hBPre hBVr) hBE, hNbAll, hInvE,
                              nonSramEq_trans hNs14
                                (nonSramEq_trans hNs5 (nonSramEq_trans hNsVr hNsE)),
                              hPcE, hSpE, hCalE,
                              fun a hO => (hMemE a hO).trans
                                ((hMemVr a (oa_out_sub hO (Nat.le_refl _) (by decide))).trans
                                  ((hP5 a (hOutOf a hO) (fun _ _ hw => by cases hw)).trans
                                    (hMem4 a hO))),
                              ⟨pfxChal, by rw [hLE, hLogVr, hL5, hL14], hMatchChal⟩⟩
                      · cases hChainDec
                · cases hChainDec
          · cases hChainDec
    · cases hChainDec

/-! ## 2. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_verify_ph_from_c9a_avoid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_verify_ph_from_c9a_avoid

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_verify_ph_avoid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_verify_ph_avoid

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_verify_st_avoid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_verify_st_avoid

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
