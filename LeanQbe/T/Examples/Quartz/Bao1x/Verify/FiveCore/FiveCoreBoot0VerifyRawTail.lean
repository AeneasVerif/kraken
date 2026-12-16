/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0NafAvoid
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Certified Avoidance for `VerifyingKey::verify_raw` Tail (`0x6001_311a → ret`)
(`FiveCoreBoot0VerifyRawTail`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) proving `verify_raw_tail_avoid` over
`isCryptoPcB` with zero MMIO (`st'.mmioLog = st.mmioLog`), covering:
1. Segment B + C (`0x6001_311a → 0x6001_3430`, 1322 steps + `2× av_naf_valid_bytes`),
2. Leading-zero scan (`0x6001_3440 → 0x6001_345e`),
3. Table build + identity init (`0x6001_345e → 0x6001_34ea`),
4. Full 256-step Straus loop (`0x6001_34ea → 0x6001_3688`, discharging all 4 table-bounds checks
   across all 31 valid NAF bytes via `by decide`!),
5. Point compress + epilogue (`0x6001_3688 → ret`, 308 steps, restoring `ra, sp, s0, s1`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

/-! ## 0. Arithmetic, SRAM-Span, Alignment & Interval Helpers -/

private theorem vr_bv32_toNat {base : BitVec 32} {tot off : Nat}
    (hS : InSramSpan base tot) (hle : off ≤ tot) :
    (base + BitVec.ofNat 32 off).toNat = base.toNat + off :=
  vc_bv32_add_ofNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hle _)
    (Nat.lt_of_le_of_lt hS.2 vc_sram_top_lt))

private theorem vr_bv32_add2_toNat {base : BitVec 32} {tot o1 o2 : Nat}
    (hS : InSramSpan base tot) (hle : o1 + o2 ≤ tot) :
    (base + BitVec.ofNat 32 o1 + BitVec.ofNat 32 o2).toNat = base.toNat + o1 + o2 := by
  have hNw := Nat.lt_of_le_of_lt hS.2 vc_sram_top_lt
  have h1 := vr_bv32_toNat hS (Nat.le_trans (Nat.le_add_right _ _) hle)
  have hlt : (base + BitVec.ofNat 32 o1).toNat + o2 < 2 ^ 32 := by
    rw [h1, Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hle _) hNw
  rw [vc_bv32_add_ofNat hlt, h1]

private theorem vr_bv32_add3_toNat {base : BitVec 32} {tot o1 o2 o3 : Nat}
    (hS : InSramSpan base tot) (hle : o1 + o2 + o3 ≤ tot) :
    (base + BitVec.ofNat 32 o1 + BitVec.ofNat 32 o2 + BitVec.ofNat 32 o3).toNat =
      base.toNat + o1 + o2 + o3 := by
  have hNw := Nat.lt_of_le_of_lt hS.2 vc_sram_top_lt
  have h2 := vr_bv32_add2_toNat hS (Nat.le_trans (Nat.le_add_right _ _) hle)
  have hlt : (base + BitVec.ofNat 32 o1 + BitVec.ofNat 32 o2).toNat + o3 < 2 ^ 32 := by
    rw [h2, Nat.add_assoc, Nat.add_assoc]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by rw [← Nat.add_assoc]; exact hle) _) hNw
  rw [vc_bv32_add_ofNat hlt, h2]

private theorem vr_sub_span {base : BitVec 32} {tot off len : Nat}
    (hS : InSramSpan base tot) (hle : off + len ≤ tot) :
    InSramSpan (base + BitVec.ofNat 32 off) len := by
  rw [InSramSpan, vr_bv32_toNat hS (Nat.le_trans (Nat.le_add_right _ _) hle)]
  exact ⟨Nat.le_trans hS.1 (Nat.le_add_right _ _),
    Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hle _) hS.2⟩

private theorem vr_sub_span2 {base : BitVec 32} {tot o1 o2 len : Nat}
    (hS : InSramSpan base tot) (hle : o1 + o2 + len ≤ tot) :
    InSramSpan (base + BitVec.ofNat 32 o1 + BitVec.ofNat 32 o2) len := by
  rw [InSramSpan, vr_bv32_add2_toNat hS (Nat.le_trans (Nat.le_add_right _ _) hle)]
  refine ⟨Nat.le_trans hS.1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)), ?_⟩
  rw [Nat.add_assoc, Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left (by rw [← Nat.add_assoc]; exact hle) _) hS.2

private theorem vr_sub_span0 {base : BitVec 32} {tot len : Nat}
    (hS : InSramSpan base tot) (hle : len ≤ tot) : InSramSpan base len :=
  ⟨hS.1, Nat.le_trans (Nat.add_le_add_left hle _) hS.2⟩

private theorem vr_align4_add {base : BitVec 32} {tot off : Nat}
    (hAl : base.toNat % 4 = 0) (hS : InSramSpan base tot) (hle : off ≤ tot)
    (hOffAl : off % 4 = 0) : (base + BitVec.ofNat 32 off).toNat % 4 = 0 := by
  rw [vr_bv32_toNat hS hle, Nat.add_mod, hAl, hOffAl]

private theorem vr_align4_add2 {base : BitVec 32} {tot o1 o2 : Nat}
    (hAl : base.toNat % 4 = 0) (hS : InSramSpan base tot) (hle : o1 + o2 ≤ tot)
    (h1 : o1 % 4 = 0) (h2 : o2 % 4 = 0) :
    (base + BitVec.ofNat 32 o1 + BitVec.ofNat 32 o2).toNat % 4 = 0 := by
  rw [vr_bv32_add2_toNat hS hle, Nat.add_mod, Nat.add_mod base.toNat, hAl, h1, h2]

private theorem vr_disj_r {base : BitVec 32} {tot o1 l1 o2 o3 : Nat}
    (hS : InSramSpan base tot) (h1 : o1 ≤ tot) (h2 : o2 + o3 ≤ tot)
    (hle : o1 + l1 ≤ o2 + o3) :
    (base + BitVec.ofNat 32 o1).toNat + l1 ≤
      (base + BitVec.ofNat 32 o2 + BitVec.ofNat 32 o3).toNat := by
  rw [vr_bv32_toNat hS h1, vr_bv32_add2_toNat hS h2, Nat.add_assoc, Nat.add_assoc]
  exact Nat.add_le_add_left hle _

private theorem vr_disj_r0 {base : BitVec 32} {tot l1 o2 o3 : Nat}
    (hS : InSramSpan base tot) (h2 : o2 + o3 ≤ tot) (hle : l1 ≤ o2 + o3) :
    base.toNat + l1 ≤ (base + BitVec.ofNat 32 o2 + BitVec.ofNat 32 o3).toNat := by
  rw [vr_bv32_add2_toNat hS h2, Nat.add_assoc]
  exact Nat.add_le_add_left hle _

private theorem vr_out_lo {a b mid1 mid2 hi off len : Nat}
    (h : a < b ∨ (b + mid1 ≤ a ∧ a < b + mid2) ∨ b + hi ≤ a)
    (h1 : off + len ≤ mid1) (h2 : off + len ≤ hi) : a < b + off ∨ b + off + len ≤ a := by
  rcases h with h | ⟨hlo, _⟩ | hhi
  · exact Or.inl (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
  · exact Or.inr (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left h1 b) hlo)
  · exact Or.inr (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left h2 b) hhi)

private theorem vr_out_hi {a b mid1 mid2 hi off len : Nat}
    (h : a < b ∨ (b + mid1 ≤ a ∧ a < b + mid2) ∨ b + hi ≤ a)
    (h1 : mid2 ≤ off) (h2 : off + len ≤ hi) : a < b + off ∨ b + off + len ≤ a := by
  rcases h with h | ⟨_, hhi1⟩ | hhi
  · exact Or.inl (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
  · exact Or.inl (Nat.lt_of_lt_of_le hhi1 (Nat.add_le_add_left h1 b))
  · exact Or.inr (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left h2 b) hhi)

private theorem vr_out_hi2 {a b mid1 mid2 hi o1 o2 len : Nat}
    (h : a < b ∨ (b + mid1 ≤ a ∧ a < b + mid1 + mid2) ∨ b + o1 + hi ≤ a)
    (h1 : mid1 + mid2 ≤ o1 + o2) (h2 : o2 + len ≤ hi) :
    a < b + o1 + o2 ∨ b + o1 + o2 + len ≤ a := by
  rcases h with h | ⟨_, hhi1⟩ | hhi
  · exact Or.inl (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  · rw [Nat.add_assoc] at hhi1 ⊢
    exact Or.inl (Nat.lt_of_lt_of_le hhi1 (Nat.add_le_add_left h1 b))
  · rw [Nat.add_assoc (b + o1)]
    exact Or.inr (Nat.le_trans (Nat.add_le_add_left h2 _) hhi)

private theorem vr_out_lo2 {a b mid1 mid2 hi off len : Nat}
    (h : a < b ∨ (b + mid1 ≤ a ∧ a < b + mid1 + mid2) ∨ b + mid1 + hi ≤ a)
    (h1 : off + len ≤ mid1) : a < b + off ∨ b + off + len ≤ a := by
  rcases h with h | ⟨hlo, _⟩ | hhi
  · exact Or.inl (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
  · exact Or.inr (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left h1 b) hlo)
  · exact Or.inr (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left h1 b)
      (Nat.le_trans (Nat.le_add_right _ _) hhi))

private theorem vr_out_lo0 {a b mid1 mid2 hi len : Nat}
    (h : a < b ∨ (b + mid1 ≤ a ∧ a < b + mid1 + mid2) ∨ b + mid1 + hi ≤ a)
    (h1 : len ≤ mid1) : a < b ∨ b + len ≤ a := by
  rcases h with h | ⟨hlo, _⟩ | hhi
  · exact Or.inl h
  · exact Or.inr (Nat.le_trans (Nat.add_le_add_left h1 b) hlo)
  · exact Or.inr (Nat.le_trans (Nat.add_le_add_left h1 b) (Nat.le_trans (Nat.le_add_right _ _) hhi))

private theorem vr_out_sub2 {a b hi off len : Nat}
    (h : a < b ∨ b + hi ≤ a) (hle : off + len ≤ hi) : a < b + off ∨ b + off + len ≤ a := by
  rcases h with h | h
  · exact Or.inl (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
  · exact Or.inr (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hle b) h)

private theorem vr_out_sub3 {a b hi o1 o2 len : Nat}
    (h : a < b ∨ b + hi ≤ a) (hle : o1 + o2 + len ≤ hi) :
    a < b + o1 + o2 ∨ b + o1 + o2 + len ≤ a := by
  rcases h with h | h
  · exact Or.inl (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  · refine Or.inr ?_
    rw [Nat.add_assoc b o1 o2, Nat.add_assoc b]
    exact Nat.le_trans (Nat.add_le_add_left hle b) h

private theorem vr_ro_out (a b : BitVec 32) : a.toNat < b.toNat ∨ b.toNat + 0 ≤ a.toNat :=
  Nat.lt_or_ge a.toNat b.toNat

private theorem vr_tag_lt4_absurd {tag : Nat} (h : tag + 4 < 4) : False :=
  Nat.not_lt.mpr (Nat.le_add_left 4 tag) h

private theorem vr_succ_bv32_ne_zero {m : Nat} (h : m + 1 < 256) :
    BitVec.ofNat 32 (m + 1) ≠ 0#32 := by
  intro hEq
  have hN := congrArg BitVec.toNat hEq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))] at hN
  exact Nat.succ_ne_zero m hN

/-! ## 1. Straus Loop Half-Step Checkers (All 31 Valid NAF Bytes) -/

private def vrRoCfg : AvCfg :=
  { stkBytes := 0, argSize := fun t => if t == 0 then 4192 else 0
  , argWritable := fun _ => false, argAlign4 := fun t => t == 0 }

private def vrRoEnv (spF : BitVec 32) (rf : RegFile 32) : AvEnv :=
  { spBase := spF, stkBytes := 0, ra := 0#32, rf0 := rf
  , argBase := fun t => if t == 0 then spF else 0#32
  , argSize := vrRoCfg.argSize, argWritable := vrRoCfg.argWritable
  , argAlign4 := vrRoCfg.argAlign4 }

private theorem vrRoEnv_valid {spBase : BitVec 32} (hSpAl : spBase.toNat % 4 = 0)
    (hSpSram : InSramSpan spBase 7584) (rf : RegFile 32) :
    AvEnvValid (vrRoEnv (spBase + 3392#32) rf) := by
  have hAlF : (spBase + 3392#32).toNat % 4 = 0 :=
    vr_align4_add hSpAl hSpSram (by decide) (by decide)
  have hSpFSram : InSramSpan (spBase + 3392#32) 4192 := vr_sub_span hSpSram (by decide)
  refine ⟨hAlF, by change 0 % 4 = 0; decide, by change 0 ≤ 16384; decide,
    vr_sub_span hSpSram (by change 3392 + 0 ≤ 7584; decide),
    by change (0#32 : BitVec 32).toNat % 2 = 0; decide, fun tag hTag hP => ?_⟩
  rcases tag with _ | _ | _ | _ | tag
  · dsimp only [vrRoEnv, vrRoCfg]; simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
    exact ⟨fun _ => hAlF, Or.inl hSpFSram⟩
  · simp [vrRoEnv, vrRoCfg] at hP
  · simp [vrRoEnv, vrRoCfg] at hP
  · simp [vrRoEnv, vrRoCfg] at hP
  · exact False.elim (vr_tag_lt4_absurd hTag)

private def vrValidNafBytes : List UInt8 :=
  ([0] ++ (List.range 15).map (· + 1) ++ (List.range 15).map (· + 241)).map UInt8.ofNat

set_option maxRecDepth 2048 in
private theorem mem_vrValidNafBytes {b : UInt8} (h : NafValidByte b) : b ∈ vrValidNafBytes := by
  have hDec : ∀ n : Fin 256, (n.val ≤ 15 ∨ 241 ≤ n.val) → UInt8.ofNat n.val ∈ vrValidNafBytes := by
    decide
  have hEq : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
  rw [← hEq]; exact hDec ⟨b.toNat, b.toNat_lt⟩ h

private def vrHalfInit (entryPc : BitVec 32) (b : UInt8) : AvState :=
  ⟨entryPc, false,
   ((((((((avRegsInit 0 .unk .unk .unk).set .ra .unk).set .sp (.argPtr 0 0))
     |>.set .s1 (.lit (b.toBitVec.signExtend 32))) |>.set .s6 (.argPtr 0 1136))
     |>.set .s7 (.argPtr 0 2416)) |>.set .s9 (.lit 1#32)) |>.set .s10 (.lit 16#32)),
   .leaf .unk⟩

private def vrHalfPres (s : AvState) : Bool :=
  !s.done && (s.regs.get .sp == .argPtr 0 0) &&
  (s.regs.get .s0 == .symCal .s0) && (s.regs.get .s2 == .symCal .s2) &&
  (s.regs.get .s3 == .symCal .s3) && (s.regs.get .s4 == .symCal .s4) &&
  (s.regs.get .s5 == .symCal .s5) && (s.regs.get .s6 == .argPtr 0 1136) &&
  (s.regs.get .s7 == .argPtr 0 2416) && (s.regs.get .s8 == .symCal .s8) &&
  (s.regs.get .s9 == .lit 1#32) && (s.regs.get .s10 == .lit 16#32)

private def vrCheckHalf (isA : Bool) (b : UInt8) : Bool :=
  let entryPc := if isA then 0x6001_350a#32 else 0x6001_35be#32
  let exitPc  := if isA then 0x6001_35b6#32 else 0x6001_366a#32
  let s0 := vrHalfInit entryPc b
  if b == 0 then
    match avRunUntil vrRoCfg [] isCryptoPcB exitPc 12 s0 with
    | some sf => sf.pc == exitPc && vrHalfPres sf
    | none => false
  else
    let pos := b.toNat ≤ 15
    let ret1 := if isA then (if pos then 0x6001_353a#32 else 0x6001_3580#32)
                       else (if pos then 0x6001_35ee#32 else 0x6001_3634#32)
    let tgt2 := if pos then 0x6001_0c24#32 else 0x6001_16ee#32
    let ret2 := if isA then (if pos then 0x6001_3566#32 else 0x6001_35b6#32)
                       else (if pos then 0x6001_361a#32 else 0x6001_366a#32)
    let tblLo := if isA then 1136 else 2416
    match avRunUntil vrRoCfg [] isCryptoPcB 0x6001_0f6a#32 20 s0 with
    | some s1 =>
      s1.pc == 0x6001_0f6a#32 && vrHalfPres s1 &&
      (s1.regs.get .ra == .lit ret1) &&
      (s1.regs.get .a0 == .argPtr 0 3976) && (s1.regs.get .a1 == .argPtr 0 3816) &&
      let s1' : AvState := ⟨ret1, false, avRegsForgetCallerSaved s1.regs, .leaf .unk⟩
      match avRunUntil vrRoCfg [] isCryptoPcB tgt2 25 s1' with
      | some s2 =>
        s2.pc == tgt2 && vrHalfPres s2 &&
        (s2.regs.get .ra == .lit ret2) &&
        (s2.regs.get .a0 == .argPtr 0 3816) && (s2.regs.get .a1 == .argPtr 0 3976) &&
        (match s2.regs.get .a2 with
         | .argPtr 0 off => tblLo ≤ off && off + 160 ≤ tblLo + 1280 && off % 4 == 0
         | _ => false)
      | none => false
    | none => false

private def vrCheckBothHalves : Bool :=
  vrValidNafBytes.all (fun b => vrCheckHalf true b && vrCheckHalf false b)

set_option maxRecDepth 4096 in
private theorem vrCheckBothHalves_true : vrCheckBothHalves = true := by decide

private theorem vr_straus_half_avoid (env : MmioEnv 32) {x : BitVec 32} (isA : Bool)
    (spBase : BitVec 32) (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 7584)
    (b : UInt8) (hb : NafValidByte b) (st : MmioState 32)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 (if isA then 0x6001_350a#32 else 0x6001_35be#32))
    (hSp : st.mach.data.regs.get .sp = spBase + 3392#32)
    (hS1 : st.mach.data.regs.get .s1 = b.toBitVec.signExtend 32)
    (hS6 : st.mach.data.regs.get .s6 = spBase + 3392#32 + 1136#32)
    (hS7 : st.mach.data.regs.get .s7 = spBase + 3392#32 + 2416#32)
    (hS9 : st.mach.data.regs.get .s9 = 1#32) (hS10 : st.mach.data.regs.get .s10 = 16#32) :
    ∃ n st', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
      st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 (if isA then 0x6001_35b6#32 else 0x6001_366a#32) ∧
      st'.mach.data.regs.get .sp = spBase + 3392#32 ∧
      (∀ r ∈ [Reg.s0, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (∀ a : BitVec 32,
        (a.toNat < spBase.toNat ∨
         (spBase.toNat + 3392 ≤ a.toNat ∧ a.toNat < spBase.toNat + 3392 + 3816) ∨
         spBase.toNat + 3392 + 4136 ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  let spF := spBase + 3392#32
  let e : AvEnv := vrRoEnv spF st.mach.data.regs
  have hE : AvEnvValid e := vrRoEnv_valid hSpAl hSpSram st.mach.data.regs
  have hM0 : AvStateMatches e (vrHalfInit (if isA then 0x6001_350a#32 else 0x6001_35be#32) b) st :=
    by
    have hG : ∀ r : Reg,
      (vrHalfInit (if isA then 0x6001_350a#32 else 0x6001_35be#32) b).regs.get r =
        match r with
        | .x0 => .lit 0#32 | .x2 => .argPtr 0 0 | .x8 => .symCal .s0
        | .x9 => .lit (b.toBitVec.signExtend 32) | .x18 => .symCal .s2 | .x19 => .symCal .s3
        | .x20 => .symCal .s4 | .x21 => .symCal .s5 | .x22 => .argPtr 0 1136
        | .x23 => .argPtr 0 2416 | .x24 => .symCal .s8 | .x25 => .lit 1#32
        | .x26 => .lit 16#32 | .x27 => .symCal .s11 | _ => .unk := by intro r; cases r <;> rfl
    refine ⟨hPc, fun r => ?_, fun _ _ h => absurd rfl h⟩
    rw [hG r]; cases r with
    | x0 => exact regFile_get_x0 _
    | x2 =>
      refine ⟨by decide, Nat.zero_le _, ?_⟩
      dsimp only [e, vrRoEnv]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hSp, BitVec.add_zero]
    | x9 => exact hS1
    | x22 =>
      refine ⟨by decide, by change 1136 ≤ 4192; decide, ?_⟩
      dsimp only [e, vrRoEnv]; simp only [beq_self_eq_true, ↓reduceIte]; exact hS6
    | x23 =>
      refine ⟨by decide, by change 2416 ≤ 4192; decide, ?_⟩
      dsimp only [e, vrRoEnv]; simp only [beq_self_eq_true, ↓reduceIte]; exact hS7
    | x25 => exact hS9 | x26 => exact hS10
    | x8 | x18 | x19 | x20 | x21 | x24 | x27 => rfl
    | _ => trivial
  have hChkBoth := List.all_eq_true.mp vrCheckBothHalves_true b (mem_vrValidNafBytes hb)
  simp only [Bool.and_eq_true] at hChkBoth
  have hChk : vrCheckHalf isA b = true := by cases isA; exact hChkBoth.2; exact hChkBoth.1
  have hPresRegs : ∀ (sA : AvState) (stA : MmioState 32),
      AvStateMatches e sA stA → vrHalfPres sA = true →
      stA.mach.data.regs.get .sp = spF ∧
      (∀ r ∈ [Reg.s0, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10],
        stA.mach.data.regs.get r = st.mach.data.regs.get r) := fun sA stA hMA hP => by
    unfold vrHalfPres at hP; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hP
    rcases hP with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hSpP⟩, hS0P⟩, hS2P⟩, hS3P⟩, hS4P⟩, hS5P⟩, hS6P⟩, hS7P⟩, hS8P⟩,
      hS9P⟩, hS10P⟩
    refine ⟨by have h := hMA.2.1 .sp; rw [hSpP] at h; simpa [e, vrRoEnv] using h.2.2,
      fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := hMA.2.1 .s0; rw [hS0P] at h; exact h
    · have h := hMA.2.1 .s2; rw [hS2P] at h; exact h
    · have h := hMA.2.1 .s3; rw [hS3P] at h; exact h
    · have h := hMA.2.1 .s4; rw [hS4P] at h; exact h
    · have h := hMA.2.1 .s5; rw [hS5P] at h; exact h
    · have h := hMA.2.1 .s6; rw [hS6P] at h; simpa [e, vrRoEnv, hS6] using h.2.2
    · have h := hMA.2.1 .s7; rw [hS7P] at h; simpa [e, vrRoEnv, hS7] using h.2.2
    · have h := hMA.2.1 .s8; rw [hS8P] at h; exact h
    · have h := hMA.2.1 .s9; rw [hS9P] at h; exact h.trans hS9.symm
    · have h := hMA.2.1 .s10; rw [hS10P] at h; exact h.trans hS10.symm
  unfold vrCheckHalf at hChk; dsimp only at hChk
  by_cases hb0 : b = 0
  · have hEq0 : (b == 0) = true := beq_iff_eq.mpr hb0
    rw [hEq0] at hChk; simp only [↓reduceIte] at hChk
    cases hR : avRunUntil vrRoCfg [] isCryptoPcB (if isA then 0x6001_35b6#32 else 0x6001_366a#32) 12
        (vrHalfInit (if isA then 0x6001_350a#32 else 0x6001_35be#32) b) with
    | none => rw [hR] at hChk; cases hChk
    | some sf =>
      rw [hR] at hChk; simp only [Bool.and_eq_true, beq_iff_eq] at hChk
      obtain ⟨n1, st1, hB1, hL1, hInv1, hNs1, hPres1, hM1, _⟩ :=
        avRunUntil_sound env hE (fun _ h => by cases h) 12 hInv hM0 hR
      obtain ⟨hSp1, hCal1⟩ := hPresRegs sf st1 hM1 hChk.2
      have hNotD : sf.done = false := by
        unfold vrHalfPres at hChk; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hChk
        exact hChk.2.1.1.1.1.1.1.1.1.1.1.1
      exact ⟨n1, st1, hB1, hL1, hInv1, hNs1, by have h := hM1.1; rw [hNotD, hChk.1] at h; exact h,
        hSp1, hCal1, fun a _ => hPres1 a (vr_ro_out a spF) (fun _ _ hw => by cases hw)⟩
  · have hNe0 : (b == 0) = false := beq_false_of_ne hb0
    rw [hNe0] at hChk; simp only [Bool.false_eq_true, ↓reduceIte] at hChk
    let pos : Prop := b.toNat ≤ 15
    let ret1 := if isA then (if pos then 0x6001_353a#32 else 0x6001_3580#32)
                       else (if pos then 0x6001_35ee#32 else 0x6001_3634#32)
    let tgt2 := if pos then 0x6001_0c24#32 else 0x6001_16ee#32
    let ret2 := if isA then (if pos then 0x6001_3566#32 else 0x6001_35b6#32)
                       else (if pos then 0x6001_361a#32 else 0x6001_366a#32)
    let tblLo := if isA then 1136 else 2416
    cases hR1 : avRunUntil vrRoCfg [] isCryptoPcB 0x6001_0f6a#32 20
        (vrHalfInit (if isA then 0x6001_350a#32 else 0x6001_35be#32) b) with
    | none => rw [hR1] at hChk; cases hChk
    | some s1 =>
      rw [hR1] at hChk; simp only [Bool.and_eq_true, beq_iff_eq] at hChk
      rcases hChk with ⟨⟨⟨⟨⟨h1Pc, h1Pres⟩, h1Ra⟩, h1A0⟩, h1A1⟩, hChk2⟩
      obtain ⟨n1, st1, hB1, hL1, hInv1, hNs1, hPres1, hM1, _⟩ :=
        avRunUntil_sound env hE (fun _ h => by cases h) 20 hInv hM0 hR1
      have hD1 : ∀ a, st1.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a =>
        hPres1 a (vr_ro_out a spF) (fun _ _ hw => by cases hw)
      obtain ⟨hSp1, _⟩ := hPresRegs s1 st1 hM1 h1Pres
      have h1NotD : s1.done = false := by
        unfold vrHalfPres at h1Pres; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1Pres
        exact h1Pres.1.1.1.1.1.1.1.1.1.1.1
      -- Call `av_comp_as_ext_sound` (`0x6001_0f6a`, stk 960, a0 = spF+3976 [160], a1 = spF+3816
      -- [160])
      let spC1 := spBase + 2432#32
      have hSpC1To : spC1.toNat = spBase.toNat + 2432 := vr_bv32_toNat hSpSram (by decide)
      have hSpC1Add : spC1 + 960#32 = spF := by dsimp only [spC1, spF]; rw [BitVec.add_assoc]; rfl
      have h3976To : (spF + 3976#32).toNat = spBase.toNat + 3392 + 3976 :=
        vr_bv32_add2_toNat hSpSram (by decide)
      have h3816To : (spF + 3816#32).toNat = spBase.toNat + 3392 + 3816 :=
        vr_bv32_add2_toNat hSpSram (by decide)
      obtain ⟨nC1, stC1, hBC1, hLC1, hInvC1, hNsC1, hPcC1, hSpC1, hCalC1, hOutC1⟩ :=
        av_comp_as_ext_sound env st1 spC1 ret1 (some (spF + 3976#32, 160)) hInv1
          (by have h := hM1.1; rw [h1NotD, h1Pc] at h; exact h)
          (by rw [hSp1, ← hSpC1Add]; rfl) (vr_align4_add hSpAl hSpSram (by decide) (by decide))
          (by decide) (vr_sub_span hSpSram (by decide))
          (by have h := hM1.2.1 .ra; rw [h1Ra] at h; exact h)
          (by
            dsimp only [ret1,
            pos]; by_cases hP : b.toNat ≤ 15 <;> simp [hP] <;> cases isA <;> decide)
          (by
            simp only [avCompAsExtSummary, Bool.false_eq_true, beq_self_eq_true, Bool.true_or,
              ↓reduceIte]
            have hA0' : st1.mach.data.regs.get .a0 = spF + 3976#32 := by
              have h := hM1.2.1 .a0; rw [h1A0] at h; simpa [e, vrRoEnv] using h.2.2
            have hA1' : st1.mach.data.regs.get .a1 = spF + 3816#32 := by
              have h := hM1.2.1 .a1; rw [h1A1] at h; simpa [e, vrRoEnv] using h.2.2
            rw [hA0', hA1']
            exact ⟨⟨vr_align4_add2 hSpAl hSpSram (by decide) (by decide) (by decide),
              vr_sub_span2 hSpSram (by decide),
              Or.inr (vr_disj_r hSpSram (by decide) (by decide) (by decide))⟩,
              ⟨vr_align4_add2 hSpAl hSpSram (by decide) (by decide) (by decide),
                Or.inl (vr_sub_span2 hSpSram (by decide))⟩, trivial, rfl⟩)
      change stC1.mach.data.regs.get .sp = spC1 + 960#32 at hSpC1
      -- Run `s1' → s2` (`ret1 → tgt2`, store-free)
      let s1' : AvState := ⟨ret1, false, avRegsForgetCallerSaved s1.regs, .leaf .unk⟩
      have hM1' : AvStateMatches e s1' stC1 := by
        refine ⟨hPcC1, fun r => ?_, fun _ _ h => absurd rfl h⟩
        have hMem : ∀ r',
          r' ∈ rvCalleeSaved → (s1.regs.get r').Matches e (stC1.mach.data.regs.get r') :=
          fun r' hr' => by rw [hCalC1 r' hr']; exact hM1.2.1 r'
        cases r with
        | x0 => exact regFile_get_x0 _
        | x2 =>
          have hS : (avRegsForgetCallerSaved s1.regs).get .sp = s1.regs.get .sp := rfl
          dsimp only [s1']; rw [hS, hSpC1, hSpC1Add, ← hSp1]; exact hM1.2.1 .sp
        | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 =>
          exact hMem _ (by simp [rvCalleeSaved])
        | _ => trivial
      cases hR2 : avRunUntil vrRoCfg [] isCryptoPcB tgt2 25 s1' with
      | none => rw [hR2] at hChk2; cases hChk2
      | some s2 =>
        rw [hR2] at hChk2; simp only [Bool.and_eq_true, beq_iff_eq] at hChk2
        rcases hChk2 with ⟨⟨⟨⟨⟨h2Pc, h2Pres⟩, h2Ra⟩, h2A0⟩, h2A1⟩, h2A2⟩
        obtain ⟨n2, st2, hB2, hL2, hInv2, hNs2, hPres2, hM2, _⟩ :=
          avRunUntil_sound env hE (fun _ h => by cases h) 25 hInvC1 hM1' hR2
        have hD2 : ∀ a, st2.mach.data.dmem.get? a = stC1.mach.data.dmem.get? a := fun a =>
          hPres2 a (vr_ro_out a spF) (fun _ _ hw => by cases hw)
        obtain ⟨hSp2, hCal2⟩ := hPresRegs s2 st2 hM2 h2Pres
        have h2NotD : s2.done = false := by
          unfold vrHalfPres at h2Pres; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2Pres
          exact h2Pres.1.1.1.1.1.1.1.1.1.1.1
        cases hA2Val : s2.regs.get .a2 with
        | argPtr t off =>
          rw [hA2Val] at h2A2
          cases ht : t with
          | succ _ => rw [ht] at h2A2; cases h2A2
          | zero =>
            rw [ht] at h2A2 hA2Val
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2A2
            rcases h2A2 with ⟨⟨hOffLo, hOffHi⟩, hOffAl⟩
            have hA2Eq : st2.mach.data.regs.get .a2 = spF + BitVec.ofNat 32 off := by
              have h := hM2.2.1 .a2; rw [hA2Val] at h; simpa [e, vrRoEnv] using h.2.2
            have hTbl : (if isA then 1136 else 2416) ≤ 2416 := by cases isA <;> decide
            have hOff3696 : off + 160 ≤ 3696 :=
              Nat.le_trans hOffHi (Nat.add_le_add_right hTbl 1280)
            have hOff7584 : 3392 + off + 160 ≤ 7584 := by
              rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hOff3696 3392) (by decide)
            have hOffLe : 3392 + off ≤ 7584 := Nat.le_trans (Nat.le_add_right _ _) hOff7584
            -- Call `av_niels_add_sound` (`pos`) or `av_niels_sub_sound` (`¬pos`)!
            let spC2 := spBase + 1968#32
            have hSpC2To : spC2.toNat = spBase.toNat + 1968 := vr_bv32_toNat hSpSram (by decide)
            have hSpC2Add : spC2 + 1424#32 = spF := by
              dsimp only [spC2, spF]; rw [BitVec.add_assoc]; rfl
            have hA0' : st2.mach.data.regs.get .a0 = spF + 3816#32 := by
              have h := hM2.2.1 .a0; rw [h2A0] at h; simpa [e, vrRoEnv] using h.2.2
            have hA1' : st2.mach.data.regs.get .a1 = spF + 3976#32 := by
              have h := hM2.2.1 .a1; rw [h2A1] at h; simpa [e, vrRoEnv] using h.2.2
            have hSpC2Al : spC2.toNat % 4 = 0 :=
              vr_align4_add hSpAl hSpSram (by decide) (by decide)
            have hSpC2Sram : InSramSpan spC2 1424 := vr_sub_span hSpSram (by decide)
            have hA0Al := vr_align4_add2 hSpAl hSpSram (o1 := 3392) (o2 := 3816)
              (by decide) (by decide) (by decide)
            have hA0Sp := vr_sub_span2 hSpSram (o1 := 3392) (o2 := 3816) (len := 160) (by decide)
            have hA0Dj : SpansDisj (spF + 3816#32) 160 spC2 1424 :=
              Or.inr (vr_disj_r hSpSram (by decide) (by decide) (by decide))
            have hA1Al := vr_align4_add2 hSpAl hSpSram (o1 := 3392) (o2 := 3976)
              (by decide) (by decide) (by decide)
            have hA1Sp := vr_sub_span2 hSpSram (o1 := 3392) (o2 := 3976) (len := 160) (by decide)
            have hA2Al := vr_align4_add2 hSpAl hSpSram hOffLe (by decide) hOffAl
            have hA2Sp := vr_sub_span2 hSpSram hOff7584
            have hC2 : ∃ nC2 stC2,
              Boot0StepsAvoids env (fun p => isCryptoPcB p = true) nC2 st2 stC2 ∧
                stC2.mmioLog = st2.mmioLog ∧ FiveCoreRealMemInv x stC2.mach.data.dmem ∧
                NonSramEq st2.mach.data.dmem stC2.mach.data.dmem ∧
                stC2.mach.pc = pc64 ret2 ∧ stC2.mach.data.regs.get .sp = spF ∧
                (∀ r ∈ rvCalleeSaved, stC2.mach.data.regs.get r = st2.mach.data.regs.get r) ∧
                (∀ a : BitVec 32, (a.toNat < spC2.toNat ∨ spC2.toNat + 1424 ≤ a.toNat) →
                  (a.toNat < (spF + 3816#32).toNat ∨ (spF + 3816#32).toNat + 160 ≤ a.toNat) →
                  stC2.mach.data.dmem.get? a = st2.mach.data.dmem.get? a) := by
              by_cases hPos : pos
              · obtain ⟨nC2, stC2, hBC2, hLC2, hInvC2, hNsC2, hPcC2, hSpC2, hCalC2, hOutC2⟩ :=
                  av_niels_add_sound env st2 spC2 ret2 (some (spF + 3816#32, 160)) hInv2
                    (by
                      have h := hM2.1; rw [h2NotD, h2Pc] at h; simpa [pos, hPos,
                      avNielsAddSummary] using h)
                    (by rw [hSp2, ← hSpC2Add]; rfl) hSpC2Al (by decide) hSpC2Sram
                    (by have h := hM2.2.1 .ra; rw [h2Ra] at h; exact h)
                    (by dsimp only [ret2]; simp [hPos]; cases isA <;> decide)
                    (by
                      simp only [avNielsAddSummary, Bool.false_eq_true, beq_self_eq_true,
                        Bool.true_or, ↓reduceIte]
                      rw [hA0', hA1', hA2Eq]
                      exact ⟨⟨hA0Al, hA0Sp, hA0Dj⟩, ⟨hA1Al, Or.inl hA1Sp⟩,
                        ⟨hA2Al, Or.inl hA2Sp⟩, rfl⟩)
                change stC2.mach.data.regs.get .sp = spC2 + 1424#32 at hSpC2
                exact ⟨nC2, stC2, hBC2, hLC2, hInvC2, hNsC2, hPcC2, by rw [hSpC2, hSpC2Add], hCalC2,
                  hOutC2⟩
              · obtain ⟨nC2, stC2, hBC2, hLC2, hInvC2, hNsC2, hPcC2, hSpC2, hCalC2, hOutC2⟩ :=
                  av_niels_sub_sound env st2 spC2 ret2 (some (spF + 3816#32, 160)) hInv2
                    (by
                      have h := hM2.1; rw [h2NotD, h2Pc] at h; simpa [pos, hPos,
                      avNielsSubSummary] using h)
                    (by rw [hSp2, ← hSpC2Add]; rfl) hSpC2Al (by decide) hSpC2Sram
                    (by have h := hM2.2.1 .ra; rw [h2Ra] at h; exact h)
                    (by dsimp only [ret2]; simp [hPos]; cases isA <;> decide)
                    (by
                      simp only [avNielsSubSummary, Bool.false_eq_true, beq_self_eq_true,
                        Bool.true_or, ↓reduceIte]
                      rw [hA0', hA1', hA2Eq]
                      exact ⟨⟨hA0Al, hA0Sp, hA0Dj⟩, ⟨hA1Al, Or.inl hA1Sp⟩,
                        ⟨hA2Al, Or.inl hA2Sp⟩, rfl⟩)
                change stC2.mach.data.regs.get .sp = spC2 + 1424#32 at hSpC2
                exact ⟨nC2, stC2, hBC2, hLC2, hInvC2, hNsC2, hPcC2, by rw [hSpC2, hSpC2Add], hCalC2,
                  hOutC2⟩
            obtain ⟨nC2, stC2, hBC2, hLC2, hInvC2, hNsC2, hPcC2, hSpC2, hCalC2, hOutC2⟩ := hC2
            have hMemC2 : ∀ a : BitVec 32,
                (a.toNat < spBase.toNat ∨
                 (spBase.toNat + 3392 ≤ a.toNat ∧ a.toNat < spBase.toNat + 3392 + 3816) ∨
                 spBase.toNat + 3392 + 4136 ≤ a.toNat) →
                stC2.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hA => by
              have h1 := hOutC2 a
                (by rw [hSpC2To]; exact vr_out_lo2 hA (by decide))
                (by rw [h3816To]; exact vr_out_hi2 hA (by decide) (by decide))
              have h2 := hD2 a
              have h3 := hOutC1 a
                (by change a.toNat < spC1.toNat ∨ spC1.toNat + 960 ≤ a.toNat
                    rw [hSpC1To]; exact vr_out_lo2 hA (by decide))
                (by change a.toNat < (spF + 3976#32).toNat ∨ (spF + 3976#32).toNat + 160 ≤ a.toNat
                    rw [h3976To]; exact vr_out_hi2 hA (by decide) (by decide))
              exact h1.trans (h2.trans (h3.trans (hD1 a)))
            have hCalAll : ∀ r ∈ [Reg.s0, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10],
                stC2.mach.data.regs.get r = st.mach.data.regs.get r := fun r hr => by
              have hIn : r ∈ rvCalleeSaved := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rvCalleeSaved]
              exact (hCalC2 r hIn).trans (hCal2 r hr)
            have hBAll := vc_b_tr (vc_b_tr hB1 hBC1) (vc_b_tr hB2 hBC2)
            by_cases hPos : pos
            · -- 1 final `JAL x0, +80` (`0x6001_3566 → 0x6001_35b6` or `0x6001_361a → 0x6001_366a`)!
              have hRetEq : ret2 = (if isA then 0x6001_3566#32 else 0x6001_361a#32) := by
                dsimp only [ret2]; simp [hPos]
              have hdJ : boot0FetchDecode (if isA then 0x6001_3566#32 else 0x6001_361a#32) =
                  some (2, ⟨.JAL .x0 (.int64 80)⟩) := by
                cases isA <;> exact boot0FetchDecode_of_fast (by decide) (by decide) (by decide)
                  (by decide)
              have hStJ := boot0Step_jal (env := env) (st := stC2) (hRetEq ▸ hPcC2) hdJ
                (tgt := if isA then 0x6001_35b6#32 else 0x6001_366a#32)
                (by cases isA <;> decide) (by cases isA <;> decide)
              exact ⟨_, _,
                vc_b_tr hBAll
                (vc_boot0_step_avoids (hRetEq ▸ hPcC2) (by cases isA <;> decide) hStJ),
                hLC2.trans (hL2.trans (hLC1.trans hL1)), hInvC2,
                nonSramEq_trans hNs1 (nonSramEq_trans hNsC1 (nonSramEq_trans hNs2 hNsC2)),
                rfl, by rw [regFile_set_x0]; exact hSpC2,
                fun r hr => by rw [regFile_set_x0]; exact hCalAll r hr, hMemC2⟩
            · have hRetEq : ret2 = (if isA then 0x6001_35b6#32 else 0x6001_366a#32) := by
                dsimp only [ret2]; simp [hPos]
              exact ⟨_, stC2, hBAll, hLC2.trans (hL2.trans (hLC1.trans hL1)), hInvC2,
                nonSramEq_trans hNs1 (nonSramEq_trans hNsC1 (nonSramEq_trans hNs2 hNsC2)),
                hRetEq ▸ hPcC2, hSpC2, hCalAll, hMemC2⟩
        | _ => rw [hA2Val] at h2A2; cases h2A2

/-! ## 2. Full Straus Loop (`0x6001_34ea → 0x6001_3688`), Leading-Zero Scan & Init -/

set_option maxRecDepth 4096 in
private theorem vr_straus_iter (env : MmioEnv 32) {x : BitVec 32}
    (spBase : BitVec 32) (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 7584)
    (i : Nat) (st : MmioState 32) (hLt : i < 256)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hBufA : NafValidBuf st.mach.data.dmem (spBase + 3392#32 + 624#32))
    (hBufB : NafValidBuf st.mach.data.dmem (spBase + 3392#32 + 880#32))
    (hPc : st.mach.pc = pc64 0x6001_34ea#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 3392#32)
    (hS0 : st.mach.data.regs.get .s0 = BitVec.ofNat 32 i)
    (hS5 : st.mach.data.regs.get .s5 = spBase + 3392#32 + 624#32)
    (hS6 : st.mach.data.regs.get .s6 = spBase + 3392#32 + 1136#32)
    (hS7 : st.mach.data.regs.get .s7 = spBase + 3392#32 + 2416#32)
    (hS8 : st.mach.data.regs.get .s8 = spBase + 3392#32 + 880#32)
    (hS9 : st.mach.data.regs.get .s9 = 1#32)
    (hS10 : st.mach.data.regs.get .s10 = 16#32) :
    ∃ n stPa, Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st stPa ∧
      stPa.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x stPa.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem stPa.mach.data.dmem ∧
      stPa.mach.pc = pc64 0x6001_3682#32 ∧ stPa.mach.data.regs.get .sp = spBase + 3392#32 ∧
      (∀ r ∈ [Reg.s0, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10],
        stPa.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (∀ a : BitVec 32,
        (a.toNat < spBase.toNat ∨
         (spBase.toNat + 3392 ≤ a.toNat ∧ a.toNat < spBase.toNat + 3392 + 3696) ∨
         spBase.toNat + 3392 + 4136 ≤ a.toNat) →
        stPa.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  let spF := spBase + 3392#32
  have hdAddA : boot0FetchDecode 0x6001_3502#32 = some (4, ⟨.ADD .a0 .s5 .s0⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hdLbA : boot0FetchDecode 0x6001_3506#32 = some (4, ⟨.LB .s1 ⟨.a0, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hdAddB : boot0FetchDecode 0x6001_35b6#32 = some (4, ⟨.ADD .a0 .s8 .s0⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hdLbB : boot0FetchDecode 0x6001_35ba#32 = some (4, ⟨.LB .s1 ⟨.a0, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  let sL1Init : AvState :=
    ⟨0x6001_34ea#32, false,
      ((avRegsInit 0 .unk .unk .unk).set .ra .unk).set .sp (.argPtr 0 0), .leaf .unk⟩
  let sL2Init : AvState :=
    ⟨0x6001_366a#32, false,
      ((avRegsInit 0 .unk .unk .unk).set .ra .unk).set .sp (.argPtr 0 0), .leaf .unk⟩
  have hL1Dec : (avRun vrRoCfg [] isCryptoPcB 6 sL1Init).map (fun s =>
    !s.done && (s.pc == 0x6001_0e04#32) && (s.regs.get .sp == .argPtr 0 0) &&
    (s.regs.get .ra == .lit 0x6001_3502#32) && (s.regs.get .a0 == .argPtr 0 3816) &&
    (s.regs.get .a1 == .argPtr 0 3696) &&
    (s.regs.get .s0 == .symCal .s0) && (s.regs.get .s2 == .symCal .s2) &&
    (s.regs.get .s3 == .symCal .s3) && (s.regs.get .s4 == .symCal .s4) &&
    (s.regs.get .s5 == .symCal .s5) && (s.regs.get .s6 == .symCal .s6) &&
    (s.regs.get .s7 == .symCal .s7) && (s.regs.get .s8 == .symCal .s8) &&
    (s.regs.get .s9 == .symCal .s9) && (s.regs.get .s10 == .symCal .s10)) = some true := by decide
  have hL2Dec : (avRun vrRoCfg [] isCryptoPcB 6 sL2Init).map (fun s =>
    !s.done && (s.pc == 0x6001_0db8#32) && (s.regs.get .sp == .argPtr 0 0) &&
    (s.regs.get .ra == .lit 0x6001_3682#32) && (s.regs.get .a0 == .argPtr 0 3696) &&
    (s.regs.get .a1 == .argPtr 0 3816) &&
    (s.regs.get .s0 == .symCal .s0) && (s.regs.get .s2 == .symCal .s2) &&
    (s.regs.get .s3 == .symCal .s3) && (s.regs.get .s4 == .symCal .s4) &&
    (s.regs.get .s5 == .symCal .s5) && (s.regs.get .s6 == .symCal .s6) &&
    (s.regs.get .s7 == .symCal .s7) && (s.regs.get .s8 == .symCal .s8) &&
    (s.regs.get .s9 == .symCal .s9) && (s.regs.get .s10 == .symCal .s10)) = some true := by decide
  have hLoadByte : ∀ (dmem : Mem 32) (a : BitVec 32) (b : UInt8),
      dmem.get? a = some b → Mem.loadInt dmem a 1 = some (b.toNat : Int) := fun dmem a b hg => by
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, hg,
      List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.map_some]
    congr 1; unfold Int.ofBytes; simp
  have hOfInt8 : ∀ b : UInt8, BitVec.ofInt 8 (b.toNat : Int) = b.toBitVec := fun b => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt b.toNat_lt]; rfl
  let eR (rf : RegFile 32) : AvEnv := vrRoEnv spF rf
  have hER : ∀ rf, AvEnvValid (eR rf) := vrRoEnv_valid hSpAl hSpSram
  -- 1. `0x6001_34ea → 0x6001_0e04` (6 store-free steps) + `av_proj_double_sound`
  have hML1 : AvStateMatches (eR st.mach.data.regs) sL1Init st := by
    have hG : ∀ r : Reg, sL1Init.regs.get r = match r with
      | .x0 => .lit 0#32 | .x2 => .argPtr 0 0 | .x8 => .symCal .s0 | .x9 => .symCal .s1
      | .x18 => .symCal .s2 | .x19 => .symCal .s3 | .x20 => .symCal .s4 | .x21 => .symCal .s5
      | .x22 => .symCal .s6 | .x23 => .symCal .s7 | .x24 => .symCal .s8 | .x25 => .symCal .s9
      | .x26 => .symCal .s10 | .x27 => .symCal .s11 | _ => .unk := by intro r; cases r <;> rfl
    refine ⟨hPc, fun r => ?_, fun _ _ h => absurd rfl h⟩
    rw [hG r]; cases r with
    | x0 => exact regFile_get_x0 _
    | x2 =>
      refine ⟨by decide, Nat.zero_le _, ?_⟩
      dsimp only [eR, vrRoEnv]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hSp, BitVec.add_zero]
    | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | _ => trivial
  cases hL1 : avRun vrRoCfg [] isCryptoPcB 6 sL1Init with
  | none => rw [hL1] at hL1Dec; cases hL1Dec
  | some sL1 =>
    rw [hL1] at hL1Dec; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq] at hL1Dec
    obtain ⟨n1, st1, hB1, hL1Log, hInv1, hNs1, hPres1, hM1⟩ :=
      avRun_sound env (hER _) (fun _ h => by cases h) 6 hInv hML1 hL1
    have hD1 : ∀ a, st1.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a =>
      hPres1 a (vr_ro_out a spF) (fun _ _ hw => by cases hw)
    rcases hL1Dec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1D, h1Pc⟩, h1Sp⟩, h1Ra⟩, h1A0⟩, h1A1⟩, h1S0⟩, h1S2⟩,
      h1S3⟩, h1S4⟩, h1S5⟩, h1S6⟩, h1S7⟩, h1S8⟩, h1S9⟩, h1S10⟩
    let spPd := spBase + 2592#32
    have hSpPdTo : spPd.toNat = spBase.toNat + 2592 := vr_bv32_toNat hSpSram (by decide)
    have hSpPdAdd : spPd + 800#32 = spF := by dsimp only [spPd, spF]; rw [BitVec.add_assoc]; rfl
    have h3816To : (spF + 3816#32).toNat = spBase.toNat + 3392 + 3816 :=
      vr_bv32_add2_toNat hSpSram (by decide)
    have h3696To : (spF + 3696#32).toNat = spBase.toNat + 3392 + 3696 :=
      vr_bv32_add2_toNat hSpSram (by decide)
    obtain ⟨nPd, stPd, hBPd, hLPd, hInvPd, hNsPd, hPcPd, hSpPd, hCalPd, hOutPd⟩ :=
      av_proj_double_sound env st1 spPd 0x6001_3502#32 (some (spF + 3816#32, 160)) hInv1
        (by have h := hM1.1; rw [h1D, h1Pc] at h; exact h)
        (by
          have h := hM1.2.1 .sp; rw [h1Sp] at h
          have hs : st1.mach.data.regs.get .sp = spF := by simpa [eR, vrRoEnv] using h.2.2
          rw [hs, ← hSpPdAdd]; rfl)
        (vr_align4_add hSpAl hSpSram (by decide) (by decide)) (by decide)
        (vr_sub_span hSpSram (by decide))
        (by have h := hM1.2.1 .ra; rw [h1Ra] at h; exact h) (by decide)
        (by
          simp only [avProjDoubleSummary, Bool.false_eq_true, beq_self_eq_true, Bool.true_or,
            ↓reduceIte]
          have hA0' : st1.mach.data.regs.get .a0 = spF + 3816#32 := by
            have h := hM1.2.1 .a0; rw [h1A0] at h; simpa [eR, vrRoEnv] using h.2.2
          have hA1' : st1.mach.data.regs.get .a1 = spF + 3696#32 := by
            have h := hM1.2.1 .a1; rw [h1A1] at h; simpa [eR, vrRoEnv] using h.2.2
          rw [hA0', hA1']
          exact ⟨⟨vr_align4_add2 hSpAl hSpSram (by decide) (by decide) (by decide),
            vr_sub_span2 hSpSram (by decide),
            Or.inr (vr_disj_r hSpSram (by decide) (by decide) (by decide))⟩,
            ⟨vr_align4_add2 hSpAl hSpSram (by decide) (by decide) (by decide),
              Or.inl (vr_sub_span2 hSpSram (by decide))⟩, trivial, rfl⟩)
    change stPd.mach.data.regs.get .sp = spPd + 800#32 at hSpPd
    have hPdReg : ∀ r ∈ [Reg.s0, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10],
        stPd.mach.data.regs.get r = st.mach.data.regs.get r := fun r hr => by
      have hIn : r ∈ rvCalleeSaved := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rvCalleeSaved]
      rw [hCalPd r hIn]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · have h := hM1.2.1 .s0; rw [h1S0] at h; exact h
      · have h := hM1.2.1 .s2; rw [h1S2] at h; exact h
      · have h := hM1.2.1 .s3; rw [h1S3] at h; exact h
      · have h := hM1.2.1 .s4; rw [h1S4] at h; exact h
      · have h := hM1.2.1 .s5; rw [h1S5] at h; exact h
      · have h := hM1.2.1 .s6; rw [h1S6] at h; exact h
      · have h := hM1.2.1 .s7; rw [h1S7] at h; exact h
      · have h := hM1.2.1 .s8; rw [h1S8] at h; exact h
      · have h := hM1.2.1 .s9; rw [h1S9] at h; exact h
      · have h := hM1.2.1 .s10; rw [h1S10] at h; exact h
    have hPdMem : ∀ a : BitVec 32,
        (a.toNat < spBase.toNat ∨
         (spBase.toNat + 3392 ≤ a.toNat ∧ a.toNat < spBase.toNat + 3392 + 3816) ∨
         spBase.toNat + 3392 + 4136 ≤ a.toNat) →
        stPd.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hA =>
      (hOutPd a (by change a.toNat < spPd.toNat ∨ spPd.toNat + 800 ≤ a.toNat
                    rw [hSpPdTo]; exact vr_out_lo2 hA (by decide))
        (by change a.toNat < (spF + 3816#32).toNat ∨ (spF + 3816#32).toNat + 160 ≤ a.toNat
            rw [h3816To]; exact vr_out_hi2 hA (by decide) (by decide))).trans (hD1 a)
    -- 2. Load `aNaf[i]` (`0x6001_3502..0x6001_350a`) + `vr_straus_half_avoid true`
    have hNafInA : ∀ j, j < 256 →
        spBase.toNat + 3392 ≤ (spF + 624#32 + BitVec.ofNat 32 j).toNat ∧
        (spF + 624#32 + BitVec.ofNat 32 j).toNat < spBase.toNat + 3392 + 3816 := fun j hj => by
      rw [vr_bv32_add3_toNat hSpSram
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hj) _) (by decide))]
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), by
        rw [Nat.add_assoc (spBase.toNat + 3392)]
        exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 624) (by decide)) _⟩
    have hNafInB : ∀ j, j < 256 →
        spBase.toNat + 3392 ≤ (spF + 880#32 + BitVec.ofNat 32 j).toNat ∧
        (spF + 880#32 + BitVec.ofNat 32 j).toNat < spBase.toNat + 3392 + 3816 := fun j hj => by
      rw [vr_bv32_add3_toNat hSpSram
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hj) _) (by decide))]
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), by
        rw [Nat.add_assoc (spBase.toNat + 3392)]
        exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 880) (by decide)) _⟩
    have hBufAPd : NafValidBuf stPd.mach.data.dmem (spF + 624#32) := fun j hj => by
      rw [hPdMem _ (Or.inr (Or.inl (hNafInA j hj)))]; exact hBufA j hj
    have hBufBPd : NafValidBuf stPd.mach.data.dmem (spF + 880#32) := fun j hj => by
      rw [hPdMem _ (Or.inr (Or.inl (hNafInB j hj)))]; exact hBufB j hj
    obtain ⟨ba, hBaGet, hBaOk⟩ := hBufAPd _ hLt
    obtain ⟨sa1, hSta1, hLa1, hPca1, hDa1, hRa1⟩ :=
      vc_step_alu env hPcPd hdAddA (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.s5, .s0, rfl,
        rfl⟩)))))
    have hA0_a1 : sa1.mach.data.regs.get .a0 = spF + 624#32 + st.mach.data.regs.get .s0 := by
      rw [hRa1, regFile_get_set_same _ (by decide), hPdReg .s5 (by simp), hPdReg .s0 (by simp),
        hS5]
    obtain ⟨sa2, hSta2, hLa2, hPca2, hDa2, hRa2⟩ := vc_step_lb env hPca1 hdLbA
      (by
        rw [hDa1, hA0_a1, hS0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
          BitVec.add_zero]
        exact hLoadByte _ _ ba hBaGet)
    obtain ⟨nHA, stHA, hBHA, hLHA, hInvHA, hNsHA, hPcHA, hSpHA, hCalHA, hMemHA⟩ :=
      vr_straus_half_avoid env true spBase hSpAl hSpSram ba hBaOk sa2
        (hDa2.symm ▸ hDa1.symm ▸ hInvPd) hPca2
        (by
          rw [hRa2, regFile_get_set_of_ne _ (by decide), hRa1,
          regFile_get_set_of_ne _ (by decide), hSpPd, hSpPdAdd])
        (by rw [hRa2, regFile_get_set_same _ (by decide), hOfInt8])
        (by
          rw [hRa2, regFile_get_set_of_ne _ (by decide), hRa1,
          regFile_get_set_of_ne _ (by decide), hPdReg .s6 (by simp), hS6])
        (by
          rw [hRa2, regFile_get_set_of_ne _ (by decide), hRa1,
          regFile_get_set_of_ne _ (by decide), hPdReg .s7 (by simp), hS7])
        (by
          rw [hRa2, regFile_get_set_of_ne _ (by decide), hRa1,
          regFile_get_set_of_ne _ (by decide), hPdReg .s9 (by simp), hS9])
        (by
          rw [hRa2, regFile_get_set_of_ne _ (by decide), hRa1,
          regFile_get_set_of_ne _ (by decide), hPdReg .s10 (by simp), hS10])
    have hHAReg : ∀ r ∈ [Reg.s0, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10],
        stHA.mach.data.regs.get r = st.mach.data.regs.get r := fun r hr => by
      rw [hCalHA r hr, hRa2, regFile_get_set_of_ne _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
        hRa1, regFile_get_set_of_ne _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide), hPdReg r hr]
    -- 3. Load `bNaf[i]` (`0x6001_35b6..0x6001_35be`) + `vr_straus_half_avoid false`
    have hBufBHA : NafValidBuf stHA.mach.data.dmem (spF + 880#32) := fun j hj => by
      rw [hMemHA _ (Or.inr (Or.inl (hNafInB j hj))), hDa2, hDa1]
      exact hBufBPd j hj
    obtain ⟨bb, hBbGet, hBbOk⟩ := hBufBHA _ hLt
    obtain ⟨sb1, hStb1, hLb1, hPcb1, hDb1, hRb1⟩ :=
      vc_step_alu env hPcHA hdAddB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.s8, .s0, rfl,
        rfl⟩)))))
    have hA0_b1 : sb1.mach.data.regs.get .a0 = spF + 880#32 + st.mach.data.regs.get .s0 := by
      rw [hRb1, regFile_get_set_same _ (by decide), hHAReg .s8 (by simp), hHAReg .s0 (by simp),
        hS8]
    obtain ⟨sb2, hStb2, hLb2, hPcb2, hDb2, hRb2⟩ := vc_step_lb env hPcb1 hdLbB
      (by
        rw [hDb1, hA0_b1, hS0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
          BitVec.add_zero]
        exact hLoadByte _ _ bb hBbGet)
    obtain ⟨nHB, stHB, hBHB, hLHB, hInvHB, hNsHB, hPcHB, hSpHB, hCalHB, hMemHB⟩ :=
      vr_straus_half_avoid env false spBase hSpAl hSpSram bb hBbOk sb2
        (hDb2.symm ▸ hDb1.symm ▸ hInvHA) hPcb2
        (by
          rw [hRb2, regFile_get_set_of_ne _ (by decide), hRb1,
          regFile_get_set_of_ne _ (by decide), hSpHA])
        (by rw [hRb2, regFile_get_set_same _ (by decide), hOfInt8])
        (by
          rw [hRb2, regFile_get_set_of_ne _ (by decide), hRb1,
          regFile_get_set_of_ne _ (by decide), hHAReg .s6 (by simp), hS6])
        (by
          rw [hRb2, regFile_get_set_of_ne _ (by decide), hRb1,
          regFile_get_set_of_ne _ (by decide), hHAReg .s7 (by simp), hS7])
        (by
          rw [hRb2, regFile_get_set_of_ne _ (by decide), hRb1,
          regFile_get_set_of_ne _ (by decide), hHAReg .s9 (by simp), hS9])
        (by
          rw [hRb2, regFile_get_set_of_ne _ (by decide), hRb1,
          regFile_get_set_of_ne _ (by decide), hHAReg .s10 (by simp), hS10])
    have hHBReg : ∀ r ∈ [Reg.s0, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10],
        stHB.mach.data.regs.get r = st.mach.data.regs.get r := fun r hr => by
      rw [hCalHB r hr, hRb2, regFile_get_set_of_ne _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
        hRb1, regFile_get_set_of_ne _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide), hHAReg r hr]
    -- 4. `0x6001_366a → 0x6001_0db8` (6 store-free steps) + `av_proj_as_ext_sound`
    have hML2 : AvStateMatches (eR stHB.mach.data.regs) sL2Init stHB := by
      have hG : ∀ r : Reg, sL2Init.regs.get r = match r with
        | .x0 => .lit 0#32 | .x2 => .argPtr 0 0 | .x8 => .symCal .s0 | .x9 => .symCal .s1
        | .x18 => .symCal .s2 | .x19 => .symCal .s3 | .x20 => .symCal .s4 | .x21 => .symCal .s5
        | .x22 => .symCal .s6 | .x23 => .symCal .s7 | .x24 => .symCal .s8 | .x25 => .symCal .s9
        | .x26 => .symCal .s10 | .x27 => .symCal .s11 | _ => .unk := by intro r; cases r <;> rfl
      refine ⟨hPcHB, fun r => ?_, fun _ _ h => absurd rfl h⟩
      rw [hG r]; cases r with
      | x0 => exact regFile_get_x0 _
      | x2 =>
        refine ⟨by decide, Nat.zero_le _, ?_⟩
        dsimp only [eR, vrRoEnv]; simp only [beq_self_eq_true, ↓reduceIte]
        rw [hSpHB, BitVec.add_zero]
      | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
      | _ => trivial
    cases hL2 : avRun vrRoCfg [] isCryptoPcB 6 sL2Init with
    | none => rw [hL2] at hL2Dec; cases hL2Dec
    | some sL2 =>
      rw [hL2] at hL2Dec; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
        Bool.not_eq_true', beq_iff_eq] at hL2Dec
      obtain ⟨n2, st2, hB2, hL2Log, hInv2, hNs2, hPres2, hM2⟩ :=
        avRun_sound env (hER _) (fun _ h => by cases h) 6 hInvHB hML2 hL2
      have hD2 : ∀ a, st2.mach.data.dmem.get? a = stHB.mach.data.dmem.get? a := fun a =>
        hPres2 a (vr_ro_out a spF) (fun _ _ hw => by cases hw)
      rcases hL2Dec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2D, h2Pc⟩, h2Sp⟩, h2Ra⟩, h2A0⟩, h2A1⟩, h2S0⟩, h2S2⟩,
        h2S3⟩, h2S4⟩, h2S5⟩, h2S6⟩, h2S7⟩, h2S8⟩, h2S9⟩, h2S10⟩
      let spPa := spBase + 2480#32
      have hSpPaTo : spPa.toNat = spBase.toNat + 2480 := vr_bv32_toNat hSpSram (by decide)
      have hSpPaAdd : spPa + 912#32 = spF := by dsimp only [spPa, spF]; rw [BitVec.add_assoc]; rfl
      obtain ⟨nPa, stPa, hBPa, hLPa, hInvPa, hNsPa, hPcPa, hSpPa, hCalPa, hOutPa⟩ :=
        av_proj_as_ext_sound env st2 spPa 0x6001_3682#32 (some (spF + 3696#32, 120)) hInv2
          (by have h := hM2.1; rw [h2D, h2Pc] at h; exact h)
          (by
            have h := hM2.2.1 .sp; rw [h2Sp] at h
            have hs : st2.mach.data.regs.get .sp = spF := by simpa [eR, vrRoEnv] using h.2.2
            rw [hs, ← hSpPaAdd]; rfl)
          (vr_align4_add hSpAl hSpSram (by decide) (by decide)) (by decide)
          (vr_sub_span hSpSram (by decide))
          (by have h := hM2.2.1 .ra; rw [h2Ra] at h; exact h) (by decide)
          (by
            simp only [avProjAsExtSummary, Bool.false_eq_true, beq_self_eq_true, Bool.true_or,
              ↓reduceIte]
            have hA0' : st2.mach.data.regs.get .a0 = spF + 3696#32 := by
              have h := hM2.2.1 .a0; rw [h2A0] at h; simpa [eR, vrRoEnv] using h.2.2
            have hA1' : st2.mach.data.regs.get .a1 = spF + 3816#32 := by
              have h := hM2.2.1 .a1; rw [h2A1] at h; simpa [eR, vrRoEnv] using h.2.2
            rw [hA0', hA1']
            exact ⟨⟨vr_align4_add2 hSpAl hSpSram (by decide) (by decide) (by decide),
              vr_sub_span2 hSpSram (by decide),
              Or.inr (vr_disj_r hSpSram (by decide) (by decide) (by decide))⟩,
              ⟨vr_align4_add2 hSpAl hSpSram (by decide) (by decide) (by decide),
                Or.inl (vr_sub_span2 hSpSram (by decide))⟩, trivial, rfl⟩)
      change stPa.mach.data.regs.get .sp = spPa + 912#32 at hSpPa
      have hPaReg : ∀ r ∈ [Reg.s0, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10],
          stPa.mach.data.regs.get r = st.mach.data.regs.get r := fun r hr => by
        have hIn : r ∈ rvCalleeSaved := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rvCalleeSaved]
        rw [hCalPa r hIn]
        have h2r : st2.mach.data.regs.get r = stHB.mach.data.regs.get r := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · have h := hM2.2.1 .s0; rw [h2S0] at h; exact h
          · have h := hM2.2.1 .s2; rw [h2S2] at h; exact h
          · have h := hM2.2.1 .s3; rw [h2S3] at h; exact h
          · have h := hM2.2.1 .s4; rw [h2S4] at h; exact h
          · have h := hM2.2.1 .s5; rw [h2S5] at h; exact h
          · have h := hM2.2.1 .s6; rw [h2S6] at h; exact h
          · have h := hM2.2.1 .s7; rw [h2S7] at h; exact h
          · have h := hM2.2.1 .s8; rw [h2S8] at h; exact h
          · have h := hM2.2.1 .s9; rw [h2S9] at h; exact h
          · have h := hM2.2.1 .s10; rw [h2S10] at h; exact h
        exact h2r.trans (hHBReg r hr)
      have hPaMem : ∀ a : BitVec 32,
          (a.toNat < spBase.toNat ∨
           (spBase.toNat + 3392 ≤ a.toNat ∧ a.toNat < spBase.toNat + 3392 + 3696) ∨
           spBase.toNat + 3392 + 4136 ≤ a.toNat) →
          stPa.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hA => by
        have hA' : a.toNat < spBase.toNat ∨
            (spBase.toNat + 3392 ≤ a.toNat ∧ a.toNat < spBase.toNat + 3392 + 3816) ∨
            spBase.toNat + 3392 + 4136 ≤ a.toNat :=
          hA.imp id (Or.imp (fun ⟨h1, h2⟩ =>
            ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left (by decide) _)⟩) id)
        have h1 := hOutPa a
          (by change a.toNat < spPa.toNat ∨ spPa.toNat + 912 ≤ a.toNat
              rw [hSpPaTo]; exact vr_out_lo2 hA (by decide))
          (by change a.toNat < (spF + 3696#32).toNat ∨ (spF + 3696#32).toNat + 120 ≤ a.toNat
              rw [h3696To]; exact vr_out_hi2 hA (by decide) (by decide))
        have h2 := hD2 a
        have h3 := hMemHB a hA'
        have h4 := hMemHA a hA'
        rw [hDb2, hDb1] at h3; rw [hDa2, hDa1] at h4
        exact h1.trans (h2.trans (h3.trans (h4.trans (hPdMem a hA'))))
      have hBIter :=
        vc_b_tr
        (vc_b_tr (vc_b_tr hB1 hBPd) (vc_b_tr (vc_boot0_step_avoids hPcPd (by decide) hSta1)
        (vc_b_tr (vc_boot0_step_avoids hPca1 (by decide) hSta2) hBHA)))
        (vc_b_tr (vc_boot0_step_avoids hPcHA (by decide) hStb1)
          (vc_b_tr (vc_boot0_step_avoids hPcb1 (by decide) hStb2)
            (vc_b_tr hBHB (vc_b_tr hB2 hBPa))))
      have hLIter : stPa.mmioLog = st.mmioLog := by
        rw [hLPa, hL2Log, hLHB, hLb2, hLb1, hLHA, hLa2, hLa1, hLPd, hL1Log]
      have hNsIter : NonSramEq st.mach.data.dmem stPa.mach.data.dmem :=
        nonSramEq_trans hNs1 (nonSramEq_trans hNsPd (nonSramEq_trans (by
          rw [hDa2,
          hDa1] at hNsHA; exact hNsHA)
          (nonSramEq_trans (by
            rw [hDb2,
            hDb1] at hNsHB; exact hNsHB) (nonSramEq_trans hNs2 hNsPa))))
      exact ⟨_, stPa, hBIter, hLIter, hInvPa, hNsIter, hPcPa, by rw [hSpPa, hSpPaAdd], hPaReg,
        hPaMem⟩

private theorem vr_straus_loop_avoid (env : MmioEnv 32) {x : BitVec 32}
    (spBase : BitVec 32) (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 7584) :
    ∀ (i : Nat) (st : MmioState 32), i < 256 →
      FiveCoreRealMemInv x st.mach.data.dmem →
      NafValidBuf st.mach.data.dmem (spBase + 3392#32 + 624#32) →
      NafValidBuf st.mach.data.dmem (spBase + 3392#32 + 880#32) →
      st.mach.pc = pc64 0x6001_34ea#32 →
      st.mach.data.regs.get .sp = spBase + 3392#32 →
      st.mach.data.regs.get .s0 = BitVec.ofNat 32 i →
      st.mach.data.regs.get .s5 = spBase + 3392#32 + 624#32 →
      st.mach.data.regs.get .s6 = spBase + 3392#32 + 1136#32 →
      st.mach.data.regs.get .s7 = spBase + 3392#32 + 2416#32 →
      st.mach.data.regs.get .s8 = spBase + 3392#32 + 880#32 →
      st.mach.data.regs.get .s9 = 1#32 → st.mach.data.regs.get .s10 = 16#32 →
      ∃ n st', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
        st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        st'.mach.pc = pc64 0x6001_3688#32 ∧ st'.mach.data.regs.get .sp = spBase + 3392#32 ∧
        (∀ r ∈ [Reg.s2, .s3, .s4], st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        (∀ a : BitVec 32, (a.toNat < spBase.toNat ∨ spBase.toNat + 3392 + 4136 ≤ a.toNat) →
          st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  let spF := spBase + 3392#32
  have hdBeq : boot0FetchDecode 0x6001_3682#32 = some (2, ⟨.BEQ .s0 .x0 (.int64 6)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hdDec : boot0FetchDecode 0x6001_3684#32 = some (2, ⟨.ADDI .s0 .s0 (.int64 (-1))⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hdJal : boot0FetchDecode 0x6001_3686#32 = some (2, ⟨.JAL .x0 (.int64 (-412))⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hNeg1 : (-1 : Int64).toBitVec.setWidth 32 = 0xFFFF_FFFF#32 := by decide
  intro i; induction i with
  | zero =>
    intro st hLt hInv hBufA hBufB hPc hSp hS0 hS5 hS6 hS7 hS8 hS9 hS10
    obtain ⟨nI, stPa, hBIter, hLIter, hInvPa, hNsIter, hPcPa, hSpPa, hPaReg, hPaMem⟩ :=
      vr_straus_iter env spBase hSpAl hSpSram 0 st hLt hInv hBufA hBufB hPc hSp hS0
        hS5 hS6 hS7 hS8 hS9 hS10
    obtain ⟨sF, hStF, hLF, hPcF, hDF, hRF⟩ := vc_step_br env hPcPa hdBeq (cond := true) (by decide)
      (Or.inl ⟨.s0, .x0, rfl, by rw [hPaReg .s0 (by simp), hS0, regFile_get_x0]; rfl⟩)
    exact ⟨_, sF, vc_b_tr hBIter (vc_boot0_step_avoids hPcPa (by decide) hStF),
      hLF.trans hLIter, hDF.symm ▸ hInvPa, hDF.symm ▸ hNsIter, hPcF,
      by rw [hRF, hSpPa],
      fun r hr => by
        rw [hRF]; apply hPaReg r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl|rfl|rfl <;> simp,
      fun a hA => by
        rw [hDF]
        exact hPaMem a (by rcases hA with h | h; exact Or.inl h; exact Or.inr (Or.inr h))⟩
  | succ m ih =>
    intro st hLt hInv hBufA hBufB hPc hSp hS0 hS5 hS6 hS7 hS8 hS9 hS10
    obtain ⟨nI, stPa, hBIter, hLIter, hInvPa, hNsIter, hPcPa, hSpPa, hPaReg, hPaMem⟩ :=
      vr_straus_iter env spBase hSpAl hSpSram (m + 1) st hLt hInv hBufA hBufB hPc hSp hS0
        hS5 hS6 hS7 hS8 hS9 hS10
    have hNeZ : (stPa.mach.data.regs.get .s0 == stPa.mach.data.regs.get .x0) = false := by
      rw [hPaReg .s0 (by simp), hS0, regFile_get_x0, beq_eq_false_iff_ne]
      exact vr_succ_bv32_ne_zero hLt
    obtain ⟨sBr, hStBr, hLBr, hPcBr, hDBr, hRBr⟩ := vc_step_br env hPcPa hdBeq (cond := false)
      (by decide) (Or.inl ⟨.s0, .x0, rfl, hNeZ⟩)
    obtain ⟨sDec, hStDec, hLDec, hPcDec, hDDec, hRDec⟩ := vc_step_alu env hPcBr hdDec
      (Or.inl ⟨.s0, -1, rfl, rfl⟩)
    obtain ⟨sJ, hStJ, hLJ, hPcJ, hDJ, hRJ⟩ : ∃ sJ, Boot0Step env sDec sJ ∧
        sJ.mmioLog = sDec.mmioLog ∧ sJ.mach.pc = pc64 0x6001_34ea#32 ∧
        sJ.mach.data.dmem = sDec.mach.data.dmem ∧ sJ.mach.data.regs = sDec.mach.data.regs :=
      ⟨_, boot0Step_jal (env := env) (st := sDec) hPcDec hdJal (tgt := 0x6001_34ea#32)
        (by decide) (by decide), rfl, rfl, rfl, by dsimp only; rw [regFile_set_x0]⟩
    have hS0Next : sDec.mach.data.regs.get .s0 = BitVec.ofNat 32 m := by
      rw [hRDec, regFile_get_set_same _ (by decide), hRBr, hPaReg .s0 (by simp), hS0, hNeg1,
          BitVec.ofNat_add, BitVec.add_assoc,
          show BitVec.ofNat 32 1 + 0xFFFF_FFFF#32 = 0#32 by decide, BitVec.add_zero]
    have hBufANext : NafValidBuf sJ.mach.data.dmem (spF + 624#32) := fun j hj => by
      have hA : (spF + 624#32 + BitVec.ofNat 32 j).toNat = spBase.toNat + 3392 + 624 + j :=
        vr_bv32_add3_toNat hSpSram
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hj) _) (by decide))
      rw [hDJ, hDDec, hDBr, hPaMem _ (Or.inr (Or.inl ⟨by
        rw [hA]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), by
        rw [hA, Nat.add_assoc (spBase.toNat + 3392)]
        exact Nat.add_lt_add_left
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 624) (by decide)) _⟩))]
      exact hBufA j hj
    have hBufBNext : NafValidBuf sJ.mach.data.dmem (spF + 880#32) := fun j hj => by
      have hA : (spF + 880#32 + BitVec.ofNat 32 j).toNat = spBase.toNat + 3392 + 880 + j :=
        vr_bv32_add3_toNat hSpSram
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hj) _) (by decide))
      rw [hDJ, hDDec, hDBr, hPaMem _ (Or.inr (Or.inl ⟨by
        rw [hA]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), by
        rw [hA, Nat.add_assoc (spBase.toNat + 3392)]
        exact Nat.add_lt_add_left
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 880) (by decide)) _⟩))]
      exact hBufB j hj
    obtain ⟨nR, sE, hBR, lR, hInvE, hNsE, pcE, hSpE, hCalE, hMemE⟩ :=
      ih sJ (Nat.lt_of_succ_lt hLt) (by rw [hDJ, hDDec, hDBr]; exact hInvPa)
        hBufANext hBufBNext hPcJ
        (by rw [hRJ, hRDec, regFile_get_set_of_ne _ (by decide), hRBr, hSpPa])
        (by rw [hRJ]; exact hS0Next)
        (by rw [hRJ, hRDec, regFile_get_set_of_ne _ (by decide), hRBr, hPaReg .s5 (by simp), hS5])
        (by rw [hRJ, hRDec, regFile_get_set_of_ne _ (by decide), hRBr, hPaReg .s6 (by simp), hS6])
        (by rw [hRJ, hRDec, regFile_get_set_of_ne _ (by decide), hRBr, hPaReg .s7 (by simp), hS7])
        (by rw [hRJ, hRDec, regFile_get_set_of_ne _ (by decide), hRBr, hPaReg .s8 (by simp), hS8])
        (by rw [hRJ, hRDec, regFile_get_set_of_ne _ (by decide), hRBr, hPaReg .s9 (by simp), hS9])
        (by rw [hRJ, hRDec, regFile_get_set_of_ne _ (by decide), hRBr, hPaReg .s10 (by simp), hS10])
    have hBStep := vc_b_tr hBIter (vc_b_tr (vc_boot0_step_avoids hPcPa (by decide) hStBr)
      (vc_b_tr (vc_boot0_step_avoids hPcBr (by decide) hStDec)
        (vc_boot0_step_avoids hPcDec (by decide) hStJ)))
    exact ⟨_, sE, vc_b_tr hBStep hBR, lR.trans (hLJ.trans (hLDec.trans (hLBr.trans hLIter))), hInvE,
      nonSramEq_trans hNsIter (by rw [hDJ, hDDec, hDBr] at hNsE; exact hNsE), pcE, hSpE,
      fun r hr => by
        rw [hCalE r hr, hRJ, hRDec, regFile_get_set_of_ne _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl <;> decide), hRBr]
        apply hPaReg r; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl|rfl|rfl <;> simp,
      fun a hA =>
        (hMemE a hA).trans (by
        rw [hDJ, hDDec,
        hDBr]; exact hPaMem a (by rcases hA with h | h; exact Or.inl h; exact Or.inr (Or.inr h)))⟩

/-! ## 3. Leading-Zero Scan (`0x6001_3440 → 0x6001_345e`) & Init (`0x6001_345e → 0x6001_34ea`) -/

private theorem vr_leading_zero_scan (env : MmioEnv 32) {x : BitVec 32}
    (spF : BitVec 32) (hSpFSram : InSramSpan spF 4192) (st : MmioState 32)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6001_3440#32)
    (hS1 : st.mach.data.regs.get .s1 = spF + 624#32)
    (hS3 : st.mach.data.regs.get .s3 = spF + 880#32) :
    ∃ (n i0 : Nat) (st' : MmioState 32), i0 < 256 ∧
      Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
      st'.mmioLog = st.mmioLog ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.pc = pc64 0x6001_345e#32 ∧ st'.mach.data.regs.get .s0 = BitVec.ofNat 32 i0 ∧
      (∀ r, r ≠ .s0 → r ≠ .a0 → r ≠ .a1 → st'.mach.data.regs.get r = st.mach.data.regs.get r) := by
  have hd0 : boot0FetchDecode 0x6001_3440#32 = some (4, ⟨.ADDI .a0 .x0 (.int64 255)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd1 : boot0FetchDecode 0x6001_3444#32 = some (2, ⟨.ADD .s0 .x0 .a0⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd2 : boot0FetchDecode 0x6001_3446#32 = some (2, ⟨.ADD .a0 .a0 .s1⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd3 : boot0FetchDecode 0x6001_3448#32 = some (4, ⟨.LBU .a0 ⟨.a0, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd4 : boot0FetchDecode 0x6001_344c#32 = some (2, ⟨.BNE .a0 .x0 (.int64 18)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd5 : boot0FetchDecode 0x6001_344e#32 = some (2, ⟨.BEQ .s0 .x0 (.int64 16)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd6 : boot0FetchDecode 0x6001_3450#32 = some (4, ⟨.ADD .a0 .s3 .s0⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd7 : boot0FetchDecode 0x6001_3454#32 = some (4, ⟨.LBU .a1 ⟨.a0, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd8 : boot0FetchDecode 0x6001_3458#32 = some (4, ⟨.ADDI .a0 .s0 (.int64 (-1))⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hd9 : boot0FetchDecode 0x6001_345c#32 = some (2, ⟨.BEQ .a1 .x0 (.int64 (-24))⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hNeg1 : (-1 : Int64).toBitVec.setWidth 32 = 0xFFFF_FFFF#32 := by decide
  have hScan : ∀ (k : Nat) (s : MmioState 32), k < 256 →
      s.mach.data.dmem = st.mach.data.dmem → s.mach.pc = pc64 0x6001_3444#32 →
      s.mach.data.regs.get .a0 = BitVec.ofNat 32 k →
      s.mach.data.regs.get .s1 = spF + 624#32 → s.mach.data.regs.get .s3 = spF + 880#32 →
      ∃ n i0 s', i0 < 256 ∧ Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n s s' ∧
        s'.mmioLog = s.mmioLog ∧ s'.mach.data.dmem = st.mach.data.dmem ∧
        s'.mach.pc = pc64 0x6001_345e#32 ∧ s'.mach.data.regs.get .s0 = BitVec.ofNat 32 i0 ∧
        (∀ r, r ≠ .s0 → r ≠ .a0 → r ≠ .a1 → s'.mach.data.regs.get r = s.mach.data.regs.get r) := by
    intro k; induction k with
    | zero | succ m ih =>
      intro s hk hDm hP hA0S hS1S hS3S
      obtain ⟨s1, st1, l1, pc1, d1, r1⟩ :=
        vc_step_alu env hP hd1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x0, .a0, rfl, rfl⟩)))))
      obtain ⟨s2, st2, l2, pc2, d2, r2⟩ :=
        vc_step_alu env pc1 hd2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.a0, .s1, rfl, rfl⟩)))))
      have hS0_1 : s1.mach.data.regs.get .s0 = s.mach.data.regs.get .a0 := by
        rw [r1, regFile_get_set_same _ (by decide), regFile_get_x0, BitVec.zero_add]
      have hA0_2 : s2.mach.data.regs.get .a0 = spF + 624#32 + s.mach.data.regs.get .a0 := by
        rw [r2, regFile_get_set_same _ (by decide), r1, regFile_get_set_of_ne _ (by decide),
            regFile_get_set_of_ne _ (by decide), hS1S, BitVec.add_comm]
      have hSpanA : InSramSpan (spF + 624#32 + s.mach.data.regs.get .a0) 1 := by
        rw [hA0S]
        exact vr_sub_span2 hSpFSram
          (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_of_lt hk) 624) 1)
            (by decide))
      obtain ⟨rawA, hRawA⟩ := vc_loadInt_sram (d2.symm ▸ d1.symm ▸ hDm.symm ▸ hInv.2.1) hSpanA
      obtain ⟨s3, st3, l3, pc3, d3, r3⟩ := vc_step_lbu env pc2 hd3
        (by
          rw [hA0_2, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
          BitVec.add_zero]; exact hRawA)
      let c1 := (s3.mach.data.regs.get .a0 != s3.mach.data.regs.get .x0)
      obtain ⟨s4, st4, l4, pc4, d4, r4⟩ := vc_step_br env pc3 hd4 (cond := c1)
        (by cases c1 <;> decide) (Or.inr (Or.inl ⟨.a0, .x0, rfl, rfl⟩))
      have hB4 := vc_b_tr (vc_boot0_step_avoids hP (by decide) st1)
        (vc_b_tr (vc_boot0_step_avoids pc1 (by decide) st2)
          (vc_b_tr (vc_boot0_step_avoids pc2 (by decide) st3)
            (vc_boot0_step_avoids pc3 (by decide) st4)))
      have hReg4 : ∀ r,
        r ≠ .s0 → r ≠ .a0 → r ≠ .a1 → s4.mach.data.regs.get r = s.mach.data.regs.get r :=
        fun r h1 h2 _ => by
          rw [r4, r3, regFile_get_set_of_ne _ h2.symm, r2, regFile_get_set_of_ne _ h2.symm,
              r1, regFile_get_set_of_ne _ h1.symm]
      have hS0_4 : s4.mach.data.regs.get .s0 = s.mach.data.regs.get .a0 := by
        rw [r4, r3, regFile_get_set_of_ne _ (by decide), r2, regFile_get_set_of_ne _ (by decide),
          hS0_1]
      cases hc1 : c1 with
      | true =>
        exact ⟨_, _, s4, hk, hB4, by rw [l4, l3, l2, l1], by rw [d4, d3, d2, d1, hDm],
          by rw [hc1] at pc4; exact pc4, hS0_4.trans hA0S, hReg4⟩
      | false =>
        have hPc4' : s4.mach.pc = pc64 0x6001_344e#32 := by rw [hc1] at pc4; exact pc4
        first
        | (obtain ⟨s5, st5, l5, pc5, d5, r5⟩ := vc_step_br env hPc4' hd5 (cond := true) (by decide)
             (Or.inl ⟨.s0, .x0, rfl, by rw [hS0_4, hA0S, regFile_get_x0]; rfl⟩)
           exact ⟨_, 0, s5, by decide, vc_b_tr hB4 (vc_boot0_step_avoids hPc4' (by decide) st5),
             by rw [l5, l4, l3, l2, l1], by rw [d5, d4, d3, d2, d1, hDm], pc5,
             by rw [r5]; exact hS0_4.trans hA0S, fun r h1 h2 h3 =>
               by rw [r5]; exact hReg4 r h1 h2 h3⟩)
        | (have hNe0 : (s4.mach.data.regs.get .s0 == s4.mach.data.regs.get .x0) = false := by
             rw [hS0_4, hA0S, regFile_get_x0, beq_eq_false_iff_ne]
             exact vr_succ_bv32_ne_zero hk
           obtain ⟨s5, st5, l5, pc5, d5, r5⟩ := vc_step_br env hPc4' hd5 (cond := false) (by decide)
             (Or.inl ⟨.s0, .x0, rfl, hNe0⟩)
           obtain ⟨s6, st6, l6, pc6, d6, r6⟩ := vc_step_alu env pc5 hd6
             (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.s3, .s0, rfl, rfl⟩)))))
           have hA0_6 : s6.mach.data.regs.get .a0 = spF + 880#32 + BitVec.ofNat 32 (m + 1) := by
             rw [r6, regFile_get_set_same _ (by decide), r5,
               hReg4 .s3 (by decide) (by decide) (by decide),
                 hS3S, hS0_4, hA0S]
           have hSpanB : InSramSpan (spF + 880#32 + BitVec.ofNat 32 (m + 1)) 1 :=
             vr_sub_span2 hSpFSram
               (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_of_lt hk) 880) 1)
                 (by decide))
           obtain ⟨rawB, hRawB⟩ :=
             vc_loadInt_sram
             (d6.symm ▸ d5.symm ▸ d4.symm ▸ d3.symm ▸ d2.symm ▸ d1.symm ▸ hDm.symm ▸ hInv.2.1)
             hSpanB
           obtain ⟨s7, st7, l7, pc7, d7, r7⟩ := vc_step_lbu env pc6 hd7
             (by
               rw [hA0_6, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
               BitVec.add_zero]; exact hRawB)
           obtain ⟨s8, st8, l8, pc8, d8, r8⟩ := vc_step_alu env pc7 hd8 (Or.inl ⟨.s0, -1, rfl, rfl⟩)
           let c2 := (s8.mach.data.regs.get .a1 == s8.mach.data.regs.get .x0)
           obtain ⟨s9, st9, l9, pc9, d9, r9⟩ := vc_step_br env pc8 hd9 (cond := c2)
             (by cases c2 <;> decide) (Or.inl ⟨.a1, .x0, rfl, rfl⟩)
           have hB9 := vc_b_tr hB4 (vc_b_tr (vc_boot0_step_avoids hPc4' (by decide) st5)
             (vc_b_tr (vc_boot0_step_avoids pc5 (by decide) st6)
               (vc_b_tr (vc_boot0_step_avoids pc6 (by decide) st7)
                 (vc_b_tr (vc_boot0_step_avoids pc7 (by decide) st8)
                   (vc_boot0_step_avoids pc8 (by decide) st9)))))
           have hReg9 : ∀ r,
             r ≠ .s0 → r ≠ .a0 → r ≠ .a1 → s9.mach.data.regs.get r = s.mach.data.regs.get r :=
             fun r h1 h2 h3 => by
               rw [r9, r8, regFile_get_set_of_ne _ h2.symm, r7, regFile_get_set_of_ne _ h3.symm,
                   r6, regFile_get_set_of_ne _ h2.symm, r5, hReg4 r h1 h2 h3]
           have hD9 : s9.mach.data.dmem = st.mach.data.dmem := by
             rw [d9, d8, d7, d6, d5, d4, d3, d2, d1, hDm]
           have hL9 : s9.mmioLog = s.mmioLog := by rw [l9, l8, l7, l6, l5, l4, l3, l2, l1]
           cases hc2 : c2 with
           | false =>
             exact ⟨_, m + 1, s9, hk, hB9, hL9, hD9, by rw [hc2] at pc9; exact pc9,
               by rw [r9, r8, regFile_get_set_of_ne _ (by decide), r7,
                 regFile_get_set_of_ne _ (by decide),
                      r6, regFile_get_set_of_ne _ (by decide), r5, hS0_4, hA0S], hReg9⟩
           | true =>
             have hA0_9 : s9.mach.data.regs.get .a0 = BitVec.ofNat 32 m := by
               rw [r9, r8, regFile_get_set_same _ (by decide), r7,
                 regFile_get_set_of_ne _ (by decide),
                   r6, regFile_get_set_of_ne _ (by decide), r5, hS0_4, hA0S, hNeg1,
                     BitVec.ofNat_add,
                   BitVec.add_assoc, show BitVec.ofNat 32 1 + 0xFFFF_FFFF#32 = 0#32 by decide,
                     BitVec.add_zero]
             obtain ⟨nR, i0, sE, hi0, hBR, lR, dR, pcE, hS0E, hRegR⟩ :=
               ih s9 (Nat.lt_of_succ_lt hk) hD9 (by rw [hc2] at pc9; exact pc9) hA0_9
                 (by rw [hReg9 .s1 (by decide) (by decide) (by decide), hS1S])
                 (by rw [hReg9 .s3 (by decide) (by decide) (by decide), hS3S])
             exact ⟨_, i0, sE, hi0, vc_b_tr hB9 hBR, lR.trans hL9, dR, pcE, hS0E,
               fun r h1 h2 h3 => (hRegR r h1 h2 h3).trans (hReg9 r h1 h2 h3)⟩)
  obtain ⟨s0, st0, l0, pc0, d0, r0⟩ := vc_step_alu env hPc hd0 (Or.inl ⟨.x0, 255, rfl, rfl⟩)
  obtain ⟨nR, i0, sE, hi0, hBR, lR, dR, pcE, hS0E, hRegR⟩ :=
    hScan 255 s0 (by decide) d0 pc0
      (by rw [r0, regFile_get_set_same _ (by decide), regFile_get_x0, BitVec.zero_add]; rfl)
      (by rw [r0, regFile_get_set_of_ne _ (by decide), hS1])
      (by rw [r0, regFile_get_set_of_ne _ (by decide), hS3])
  exact ⟨_, i0, sE, hi0, vc_b_tr (vc_boot0_step_avoids hPc (by decide) st0) hBR, lR.trans l0, dR,
    pcE, hS0E, fun r h1 h2 h3 =>
      (hRegR r h1 h2 h3).trans (by rw [r0, regFile_get_set_of_ne _ h2.symm])⟩

set_option maxRecDepth 2048 in
private theorem vr_init_avoid (env : MmioEnv 32) {x : BitVec 32}
    (spBase : BitVec 32) (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 7584)
    (st : MmioState 32) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6001_345e#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 3392#32) :
    ∃ n st', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
      st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 0x6001_34ea#32 ∧ st'.mach.data.regs.get .sp = spBase + 3392#32 ∧
      st'.mach.data.regs.get .s0 = st.mach.data.regs.get .s0 ∧
      st'.mach.data.regs.get .s2 = st.mach.data.regs.get .s2 ∧
      st'.mach.data.regs.get .s3 = spBase + 3392#32 + 3736#32 ∧
      st'.mach.data.regs.get .s4 = spBase + 3392#32 + 3776#32 ∧
      st'.mach.data.regs.get .s5 = spBase + 3392#32 + 624#32 ∧
      st'.mach.data.regs.get .s6 = spBase + 3392#32 + 1136#32 ∧
      st'.mach.data.regs.get .s7 = spBase + 3392#32 + 2416#32 ∧
      st'.mach.data.regs.get .s8 = spBase + 3392#32 + 880#32 ∧
      st'.mach.data.regs.get .s9 = 1#32 ∧ st'.mach.data.regs.get .s10 = 16#32 ∧
      (∀ a : BitVec 32,
        (a.toNat < spBase.toNat ∨
         (spBase.toNat + 3392 ≤ a.toNat ∧ a.toNat < spBase.toNat + 3392 + 1136) ∨
         spBase.toNat + 3392 + 4136 ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  let spF := spBase + 3392#32
  let eR (rf : RegFile 32) : AvEnv := vrRoEnv spF rf
  have hER : ∀ rf, AvEnvValid (eR rf) := vrRoEnv_valid hSpAl hSpSram
  let mkS (pc : BitVec 32) : AvState :=
    ⟨pc, false, ((avRegsInit 0 .unk .unk .unk).set .ra .unk).set .sp (.argPtr 0 0), .leaf .unk⟩
  have hMkM : ∀ (pc : BitVec 32) (s : MmioState 32), s.mach.pc = pc64 pc →
      s.mach.data.regs.get .sp = spF → AvStateMatches (eR s.mach.data.regs) (mkS pc) s := by
    intro pc s hP hSpS
    have hG : ∀ r : Reg, (mkS pc).regs.get r = match r with
      | .x0 => .lit 0#32 | .x2 => .argPtr 0 0 | .x8 => .symCal .s0 | .x9 => .symCal .s1
      | .x18 => .symCal .s2 | .x19 => .symCal .s3 | .x20 => .symCal .s4 | .x21 => .symCal .s5
      | .x22 => .symCal .s6 | .x23 => .symCal .s7 | .x24 => .symCal .s8 | .x25 => .symCal .s9
      | .x26 => .symCal .s10 | .x27 => .symCal .s11 | _ => .unk := by intro r; cases r <;> rfl
    refine ⟨hP, fun r => ?_, fun _ _ h => absurd rfl h⟩
    rw [hG r]; cases r with
    | x0 => exact regFile_get_x0 _
    | x2 =>
      refine ⟨by decide, Nat.zero_le _, ?_⟩
      dsimp only [eR, vrRoEnv]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hSpS, BitVec.add_zero]
    | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | _ => trivial
  -- 1. `0x6001_345e → tbl_build` (5 steps) + `av_tbl_build_sound` (`spF+1136`, 1280B)
  have hD1 : (avRun vrRoCfg [] isCryptoPcB 5 (mkS 0x6001_345e#32)).map (fun s =>
    !s.done && (s.pc == 0x6001_19ba#32) && (s.regs.get .sp == .argPtr 0 0) &&
    (s.regs.get .ra == .lit 0x6001_3470#32) && (s.regs.get .a0 == .argPtr 0 1136) &&
    (s.regs.get .a1 == .argPtr 0 464) && (s.regs.get .s6 == .argPtr 0 1136) &&
    (s.regs.get .s0 == .symCal .s0) && (s.regs.get .s2 == .symCal .s2)) = some true := by decide
  cases hR1 : avRun vrRoCfg [] isCryptoPcB 5 (mkS 0x6001_345e#32) with
  | none => rw [hR1] at hD1; cases hD1
  | some s1 =>
    rw [hR1] at hD1; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq] at hD1
    rcases hD1 with ⟨⟨⟨⟨⟨⟨⟨⟨h1D, h1Pc⟩, h1Sp⟩, h1Ra⟩, h1A0⟩, h1A1⟩, h1S6⟩, h1S0⟩, h1S2⟩
    obtain ⟨n1, st1, hB1, hL1, hInv1, hNs1, hP1, hM1⟩ :=
      avRun_sound env (hER _) (fun _ h => by cases h) 5 hInv (hMkM _ st hPc hSp) hR1
    obtain ⟨nT1, stT1, hBT1, hLT1, hInvT1, hNsT1, hPcT1, hSpT1, hCalT1, hOutT1⟩ :=
      av_tbl_build_sound env st1 spBase 0x6001_3470#32 (some (spF + 1136#32, 1280)) hInv1
        (by have h := hM1.1; rw [h1D, h1Pc] at h; exact h)
        (by
          have h := hM1.2.1 .sp; rw [h1Sp] at h
          change st1.mach.data.regs.get .sp = spBase + 3392#32
          simpa [eR, vrRoEnv, spF] using h.2.2)
        hSpAl (by decide) (vr_sub_span0 hSpSram (by decide))
        (by have h := hM1.2.1 .ra; rw [h1Ra] at h; exact h) (by decide)
        (by
          simp only [avTblBuildSummary, Bool.false_eq_true, beq_self_eq_true, Bool.true_or,
            ↓reduceIte]
          have hA0' : st1.mach.data.regs.get .a0 = spF + 1136#32 := by
            have h := hM1.2.1 .a0; rw [h1A0] at h; simpa [eR, vrRoEnv] using h.2.2
          have hA1' : st1.mach.data.regs.get .a1 = spF + 464#32 := by
            have h := hM1.2.1 .a1; rw [h1A1] at h; simpa [eR, vrRoEnv] using h.2.2
          rw [hA0', hA1']
          exact ⟨⟨vr_align4_add2 hSpAl hSpSram (by decide) (by decide) (by decide),
            vr_sub_span2 hSpSram (by decide),
            Or.inr (vr_disj_r0 hSpSram (by decide) (by decide))⟩,
            ⟨vr_align4_add2 hSpAl hSpSram (by decide) (by decide) (by decide),
              Or.inl (vr_sub_span2 hSpSram (by decide))⟩, trivial, rfl⟩)
    change stT1.mach.data.regs.get .sp = spF at hSpT1
    -- 2. `0x6001_3470 → tbl_build` (8 steps) + `av_tbl_build_sound` (`spF+2416`, 1280B,
    -- src=0x60016880 ROM)
    have hD2 : (avRun vrRoCfg [] isCryptoPcB 8 (mkS 0x6001_3470#32)).map (fun s =>
      !s.done && (s.pc == 0x6001_19ba#32) && (s.regs.get .sp == .argPtr 0 0) &&
      (s.regs.get .ra == .lit 0x6001_3490#32) && (s.regs.get .a0 == .argPtr 0 2416) &&
      (s.regs.get .a1 == .lit 0x6001_6880#32) && (s.regs.get .s7 == .argPtr 0 2416) &&
      (s.regs.get .s0 == .symCal .s0) && (s.regs.get .s2 == .symCal .s2) &&
      (s.regs.get .s6 == .symCal .s6)) = some true := by decide
    cases hR2 : avRun vrRoCfg [] isCryptoPcB 8 (mkS 0x6001_3470#32) with
    | none => rw [hR2] at hD2; cases hD2
    | some s2 =>
      rw [hR2] at hD2; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
        Bool.not_eq_true', beq_iff_eq] at hD2
      rcases hD2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h2D, h2Pc⟩, h2Sp⟩, h2Ra⟩, h2A0⟩, h2A1⟩, h2S7⟩, h2S0⟩, h2S2⟩, h2S6⟩
      obtain ⟨n2, st2, hB2, hL2, hInv2, hNs2, hP2, hM2⟩ :=
        avRun_sound env (hER _) (fun _ h => by cases h) 8 hInvT1 (hMkM _ stT1 hPcT1 hSpT1) hR2
      obtain ⟨nT2, stT2, hBT2, hLT2, hInvT2, hNsT2, hPcT2, hSpT2, hCalT2, hOutT2⟩ :=
        av_tbl_build_sound env st2 spBase 0x6001_3490#32 (some (spF + 2416#32, 1280)) hInv2
          (by have h := hM2.1; rw [h2D, h2Pc] at h; exact h)
          (by
            have h := hM2.2.1 .sp; rw [h2Sp] at h
            change st2.mach.data.regs.get .sp = spBase + 3392#32
            simpa [eR, vrRoEnv, spF] using h.2.2)
          hSpAl (by decide) (vr_sub_span0 hSpSram (by decide))
          (by have h := hM2.2.1 .ra; rw [h2Ra] at h; exact h) (by decide)
          (by
            simp only [avTblBuildSummary, Bool.false_eq_true, beq_self_eq_true, Bool.true_or,
              ↓reduceIte]
            have hA0' : st2.mach.data.regs.get .a0 = spF + 2416#32 := by
              have h := hM2.2.1 .a0; rw [h2A0] at h; simpa [eR, vrRoEnv] using h.2.2
            have hA1' : st2.mach.data.regs.get .a1 = 0x6001_6880#32 := by
              have h := hM2.2.1 .a1; rw [h2A1] at h; exact h
            rw [hA0', hA1']
            exact ⟨⟨vr_align4_add2 hSpAl hSpSram (by decide) (by decide) (by decide),
              vr_sub_span2 hSpSram (by decide),
              Or.inr (vr_disj_r0 hSpSram (by decide) (by decide))⟩,
              ⟨by decide, Or.inr ⟨by decide, by decide⟩⟩, trivial, rfl⟩)
      change stT2.mach.data.regs.get .sp = spF at hSpT2
      -- 3. `0x6001_3490 → memset` (6 steps) + `av_memset_aligned_sound` (`spF+3696`, 40B)
      have hD3 : (avRun vrRoCfg [] isCryptoPcB 6 (mkS 0x6001_3490#32)).map (fun s =>
        !s.done && (s.pc == 0x6001_3dfc#32) && (s.regs.get .sp == .argPtr 0 0) &&
        (s.regs.get .ra == .lit 0x6001_34a6#32) && (s.regs.get .a0 == .argPtr 0 3696) &&
        (s.regs.get .a2 == .lit 40#32) &&
        (s.regs.get .s0 == .symCal .s0) && (s.regs.get .s2 == .symCal .s2) &&
        (s.regs.get .s6 == .symCal .s6) && (s.regs.get .s7 == .symCal .s7)) = some true := by decide
      cases hR3 : avRun vrRoCfg [] isCryptoPcB 6 (mkS 0x6001_3490#32) with
      | none => rw [hR3] at hD3; cases hD3
      | some s3 =>
        rw [hR3] at hD3; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
          Bool.not_eq_true', beq_iff_eq] at hD3
        rcases hD3 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h3D, h3Pc⟩, h3Sp⟩, h3Ra⟩, h3A0⟩, h3A2⟩, h3S0⟩, h3S2⟩, h3S6⟩, h3S7⟩
        obtain ⟨n3, st3, hB3, hL3, hInv3, hNs3, hP3, hM3⟩ :=
          avRun_sound env (hER _) (fun _ h => by cases h) 6 hInvT2 (hMkM _ stT2 hPcT2 hSpT2) hR3
        obtain ⟨nMs, stMs, hBMs, hLMs, hInvMs, hNsMs, hPcMs, hSpMs, hCalMs, hOutMs⟩ :=
          av_memset_aligned_sound env st3 spF 0x6001_34a6#32 (some (spF + 3696#32, 40)) hInv3
            (by have h := hM3.1; rw [h3D, h3Pc] at h; exact h)
            (by
              have h := hM3.2.1 .sp; rw [h3Sp] at h
              change st3.mach.data.regs.get .sp = spF + 0#32
              simpa [eR, vrRoEnv] using h.2.2)
            (vr_align4_add hSpAl hSpSram (by decide) (by decide)) (by decide)
            (vr_sub_span hSpSram (by decide))
            (by have h := hM3.2.1 .ra; rw [h3Ra] at h; exact h) (by decide)
            (by
              simp only [avMemsetAlSummary, Bool.false_eq_true, ↓reduceIte]
              have hA0' : st3.mach.data.regs.get .a0 = spF + 3696#32 := by
                have h := hM3.2.1 .a0; rw [h3A0] at h; simpa [eR, vrRoEnv] using h.2.2
              have hA2' : st3.mach.data.regs.get .a2 = 40#32 := by
                have h := hM3.2.1 .a2; rw [h3A2] at h; exact h
              rw [hA0']
              exact ⟨40, by decide, by decide, hA2', rfl,
                vr_align4_add2 hSpAl hSpSram (by decide) (by decide) (by decide),
                vr_sub_span2 hSpSram (by decide),
                Or.inr (vr_disj_r hSpSram (by decide) (by decide) (by decide))⟩)
        change stMs.mach.data.regs.get .sp = spF + 0#32 at hSpMs; rw [BitVec.add_zero] at hSpMs
        -- 4. `0x6001_34a6 → memcpy(40)` (9 steps) + `av_memcpy_aligned_sound` (`spF+3736`, 40B)
        have hD4 : (avRun vrRoCfg [] isCryptoPcB 9 (mkS 0x6001_34a6#32)).map (fun s =>
          !s.done && (s.pc == 0x6001_3df4#32) && (s.regs.get .sp == .argPtr 0 0) &&
          (s.regs.get .ra == .lit 0x6001_34c6#32) && (s.regs.get .a0 == .argPtr 0 3736) &&
          (s.regs.get .a1 == .lit 0x6001_6830#32) && (s.regs.get .a2 == .lit 40#32) &&
          (s.regs.get .s3 == .argPtr 0 3736) && (s.regs.get .s5 == .lit 0x6001_6830#32) &&
          (s.regs.get .s0 == .symCal .s0) && (s.regs.get .s2 == .symCal .s2) &&
          (s.regs.get .s6 == .symCal .s6) && (s.regs.get .s7 == .symCal .s7)) = some true := by
            decide
        cases hR4 : avRun vrRoCfg [] isCryptoPcB 9 (mkS 0x6001_34a6#32) with
        | none => rw [hR4] at hD4; cases hD4
        | some s4 =>
          rw [hR4] at hD4; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
            Bool.not_eq_true', beq_iff_eq] at hD4
          rcases hD4 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h4D, h4Pc⟩, h4Sp⟩, h4Ra⟩, h4A0⟩, h4A1⟩, h4A2⟩, h4S3⟩, h4S5⟩,
            h4S0⟩, h4S2⟩, h4S6⟩, h4S7⟩
          obtain ⟨n4, st4, hB4, hL4, hInv4, hNs4, hP4, hM4⟩ :=
            avRun_sound env (hER _) (fun _ h => by cases h) 9 hInvMs (hMkM _ stMs hPcMs hSpMs) hR4
          let spMc := spBase + 3376#32
          have hSpMcTo : spMc.toNat = spBase.toNat + 3376 := vr_bv32_toNat hSpSram (by decide)
          have hSpMcAdd : spMc + 16#32 = spF := by
            dsimp only [spMc, spF]; rw [BitVec.add_assoc]; rfl
          have hSpMcAl : spMc.toNat % 4 = 0 :=
            vr_align4_add hSpAl hSpSram (by decide) (by decide)
          have hSpMcSram : InSramSpan spMc 16 := vr_sub_span hSpSram (by decide)
          obtain ⟨nM1, stM1, hBM1, hLM1, hInvM1, hNsM1, hPcM1, hSpM1, hCalM1, hOutM1⟩ :=
            av_memcpy_aligned_sound env st4 spMc 0x6001_34c6#32 (some (spF + 3736#32, 40)) hInv4
              (by have h := hM4.1; rw [h4D, h4Pc] at h; exact h)
              (by
                have h := hM4.2.1 .sp; rw [h4Sp] at h
                have hs : st4.mach.data.regs.get .sp = spF := by simpa [eR, vrRoEnv] using h.2.2
                rw [hs, ← hSpMcAdd]; rfl)
              hSpMcAl (by decide) hSpMcSram
              (by have h := hM4.2.1 .ra; rw [h4Ra] at h; exact h) (by decide)
              (by
                simp only [avMemcpyAlSummary, ↓reduceIte]
                have hA0' : st4.mach.data.regs.get .a0 = spF + 3736#32 := by
                  have h := hM4.2.1 .a0; rw [h4A0] at h; simpa [eR, vrRoEnv] using h.2.2
                have hA1' : st4.mach.data.regs.get .a1 = 0x6001_6830#32 := by
                  have h := hM4.2.1 .a1; rw [h4A1] at h; exact h
                have hA2' : st4.mach.data.regs.get .a2 = 40#32 := by
                  have h := hM4.2.1 .a2; rw [h4A2] at h; exact h
                rw [hA0', hA1']
                exact ⟨40, by decide, by decide, hA2', rfl,
                  vr_align4_add2 hSpAl hSpSram (by decide) (by decide) (by decide),
                  vr_sub_span2 hSpSram (by decide),
                  Or.inr (vr_disj_r hSpSram (by decide) (by decide) (by decide)),
                  by decide, Or.inr ⟨by decide, by decide⟩⟩)
          change stM1.mach.data.regs.get .sp = spMc + 16#32 at hSpM1; rw [hSpMcAdd] at hSpM1
          -- 5. `0x6001_34c6 → memcpy(40)` (7 steps) + `av_memcpy_aligned_sound` (`spF+3776`, 40B)
          let sI5Init : AvState := ⟨0x6001_34c6#32, false,
            (mkS 0x6001_34c6#32).regs.set .s5 (.lit 0x6001_6830#32), .leaf .unk⟩
          have hM5Init : AvStateMatches (eR stM1.mach.data.regs) sI5Init stM1 := by
            refine ⟨hPcM1, fun r => ?_, fun _ _ h => absurd rfl h⟩
            by_cases hs5 : r = .s5
            · subst hs5; dsimp only [sI5Init]; rw [vc_avRegs_get_set_same _ (by decide)]
              rw [hCalM1 .s5 (by simp [rvCalleeSaved])]; have h :=
                hM4.2.1 .s5; rw [h4S5] at h; exact h
            · dsimp only [sI5Init]; rw [vc_avRegs_get_set_ne _ (Ne.symm hs5)]
              exact (hMkM _ stM1 hPcM1 hSpM1).2.1 r
          have hD5 : (avRun vrRoCfg [] isCryptoPcB 7 sI5Init).map (fun s =>
            !s.done && (s.pc == 0x6001_3df4#32) && (s.regs.get .sp == .argPtr 0 0) &&
            (s.regs.get .ra == .lit 0x6001_34de#32) && (s.regs.get .a0 == .argPtr 0 3776) &&
            (s.regs.get .a1 == .lit 0x6001_6830#32) && (s.regs.get .a2 == .lit 40#32) &&
            (s.regs.get .s4 == .argPtr 0 3776) &&
            (s.regs.get .s0 == .symCal .s0) && (s.regs.get .s2 == .symCal .s2) &&
            (s.regs.get .s3 == .symCal .s3) && (s.regs.get .s6 == .symCal .s6) &&
            (s.regs.get .s7 == .symCal .s7)) = some true := by decide
          cases hR5 : avRun vrRoCfg [] isCryptoPcB 7 sI5Init with
          | none => rw [hR5] at hD5; cases hD5
          | some s5 =>
            rw [hR5] at hD5; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
              Bool.not_eq_true', beq_iff_eq] at hD5
            rcases hD5 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h5D, h5Pc⟩, h5Sp⟩, h5Ra⟩, h5A0⟩, h5A1⟩, h5A2⟩, h5S4⟩,
              h5S0⟩, h5S2⟩, h5S3⟩, h5S6⟩, h5S7⟩
            obtain ⟨n5, st5, hB5, hL5, hInv5, hNs5, hP5, hM5⟩ :=
              avRun_sound env (hER _) (fun _ h => by cases h) 7 hInvM1 hM5Init hR5
            obtain ⟨nM2, stM2, hBM2, hLM2, hInvM2, hNsM2, hPcM2, hSpM2, hCalM2, hOutM2⟩ :=
              av_memcpy_aligned_sound env st5 spMc 0x6001_34de#32 (some (spF + 3776#32, 40)) hInv5
                (by have h := hM5.1; rw [h5D, h5Pc] at h; exact h)
                (by
                  have h := hM5.2.1 .sp; rw [h5Sp] at h
                  have hs : st5.mach.data.regs.get .sp = spF := by simpa [eR, vrRoEnv] using h.2.2
                  rw [hs, ← hSpMcAdd]; rfl)
                hSpMcAl (by decide) hSpMcSram
                (by have h := hM5.2.1 .ra; rw [h5Ra] at h; exact h) (by decide)
                (by
                  simp only [avMemcpyAlSummary, ↓reduceIte]
                  have hA0' : st5.mach.data.regs.get .a0 = spF + 3776#32 := by
                    have h := hM5.2.1 .a0; rw [h5A0] at h; simpa [eR, vrRoEnv] using h.2.2
                  have hA1' : st5.mach.data.regs.get .a1 = 0x6001_6830#32 := by
                    have h := hM5.2.1 .a1; rw [h5A1] at h; exact h
                  have hA2' : st5.mach.data.regs.get .a2 = 40#32 := by
                    have h := hM5.2.1 .a2; rw [h5A2] at h; exact h
                  rw [hA0', hA1']
                  exact ⟨40, by decide, by decide, hA2', rfl,
                    vr_align4_add2 hSpAl hSpSram (by decide) (by decide) (by decide),
                    vr_sub_span2 hSpSram (by decide),
                    Or.inr (vr_disj_r hSpSram (by decide) (by decide) (by decide)),
                    by decide, Or.inr ⟨by decide, by decide⟩⟩)
            change stM2.mach.data.regs.get .sp = spMc + 16#32 at hSpM2; rw [hSpMcAdd] at hSpM2
            -- 6. `0x6001_34de → 0x6001_34ea` (4 store-free steps)
            have hD6 : (avRun vrRoCfg [] isCryptoPcB 4 (mkS 0x6001_34de#32)).map (fun s =>
              !s.done && (s.pc == 0x6001_34ea#32) && (s.regs.get .sp == .argPtr 0 0) &&
              (s.regs.get .s5 == .argPtr 0 624) && (s.regs.get .s8 == .argPtr 0 880) &&
              (s.regs.get .s9 == .lit 1#32) && (s.regs.get .s10 == .lit 16#32) &&
              (s.regs.get .s0 == .symCal .s0) && (s.regs.get .s2 == .symCal .s2) &&
              (s.regs.get .s3 == .symCal .s3) && (s.regs.get .s4 == .symCal .s4) &&
              (s.regs.get .s6 == .symCal .s6) && (s.regs.get .s7 == .symCal .s7)) = some true := by
                decide
            cases hR6 : avRun vrRoCfg [] isCryptoPcB 4 (mkS 0x6001_34de#32) with
            | none => rw [hR6] at hD6; cases hD6
            | some s6 =>
              rw [hR6] at hD6; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
                Bool.not_eq_true', beq_iff_eq] at hD6
              rcases hD6 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h6D, h6Pc⟩, h6Sp⟩, h6S5⟩, h6S8⟩, h6S9⟩, h6S10⟩,
                h6S0⟩, h6S2⟩, h6S3⟩, h6S4⟩, h6S6⟩, h6S7⟩
              obtain ⟨n6, st6, hB6, hL6, hInv6, hNs6, hP6, hM6⟩ :=
                avRun_sound env (hER _) (fun _ h => by cases h) 4 hInvM2
                  (hMkM _ stM2 hPcM2 hSpM2) hR6
              have hBAll :=
                vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr hB1 hBT1) (vc_b_tr hB2 hBT2))
                (vc_b_tr hB3 hBMs)) (vc_b_tr hB4 hBM1)) (vc_b_tr (vc_b_tr hB5 hBM2) hB6)
              refine ⟨_, st6, hBAll,
                hL6.trans (hLM2.trans (hL5.trans (hLM1.trans (hL4.trans (hLMs.trans (hL3.trans
                  (hLT2.trans (hL2.trans (hLT1.trans hL1))))))))),
                hInv6,
                nonSramEq_trans hNs1
                  (nonSramEq_trans hNsT1 (nonSramEq_trans hNs2 (nonSramEq_trans hNsT2
                  (nonSramEq_trans hNs3 (nonSramEq_trans hNsMs (nonSramEq_trans hNs4
                    (nonSramEq_trans hNsM1
                      (nonSramEq_trans hNs5 (nonSramEq_trans hNsM2 hNs6))))))))),
                by have h := hM6.1; rw [h6D, h6Pc] at h; exact h,
                by have h := hM6.2.1 .sp; rw [h6Sp] at h; simpa [eR, vrRoEnv] using h.2.2,
                ?_, ?_, ?_, ?_,
                by have h := hM6.2.1 .s5; rw [h6S5] at h; simpa [eR, vrRoEnv] using h.2.2, ?_, ?_,
                by have h := hM6.2.1 .s8; rw [h6S8] at h; simpa [eR, vrRoEnv] using h.2.2,
                by have h := hM6.2.1 .s9; rw [h6S9] at h; exact h,
                by have h := hM6.2.1 .s10; rw [h6S10] at h; exact h, ?_⟩
              · have h :=
                  hM6.2.1 .s0; rw [h6S0] at h; dsimp only [eR, vrRoEnv] at h; rw [h,
                  hCalM2 .s0 (by simp [rvCalleeSaved])]
                have h5 :=
                  hM5.2.1 .s0; rw [h5S0] at h5; dsimp only [eR, vrRoEnv] at h5; rw [h5,
                  hCalM1 .s0 (by simp [rvCalleeSaved])]
                have h4 :=
                  hM4.2.1 .s0; rw [h4S0] at h4; dsimp only [eR, vrRoEnv] at h4; rw [h4,
                  hCalMs .s0 (by simp [rvCalleeSaved])]
                have h3 :=
                  hM3.2.1 .s0; rw [h3S0] at h3; dsimp only [eR, vrRoEnv] at h3; rw [h3,
                  hCalT2 .s0 (by simp [rvCalleeSaved])]
                have h2 :=
                  hM2.2.1 .s0; rw [h2S0] at h2; dsimp only [eR, vrRoEnv] at h2; rw [h2,
                  hCalT1 .s0 (by simp [rvCalleeSaved])]
                have h1 := hM1.2.1 .s0; rw [h1S0] at h1; exact h1
              · have h :=
                  hM6.2.1 .s2; rw [h6S2] at h; dsimp only [eR, vrRoEnv] at h; rw [h,
                  hCalM2 .s2 (by simp [rvCalleeSaved])]
                have h5 :=
                  hM5.2.1 .s2; rw [h5S2] at h5; dsimp only [eR, vrRoEnv] at h5; rw [h5,
                  hCalM1 .s2 (by simp [rvCalleeSaved])]
                have h4 :=
                  hM4.2.1 .s2; rw [h4S2] at h4; dsimp only [eR, vrRoEnv] at h4; rw [h4,
                  hCalMs .s2 (by simp [rvCalleeSaved])]
                have h3 :=
                  hM3.2.1 .s2; rw [h3S2] at h3; dsimp only [eR, vrRoEnv] at h3; rw [h3,
                  hCalT2 .s2 (by simp [rvCalleeSaved])]
                have h2 :=
                  hM2.2.1 .s2; rw [h2S2] at h2; dsimp only [eR, vrRoEnv] at h2; rw [h2,
                  hCalT1 .s2 (by simp [rvCalleeSaved])]
                have h1 := hM1.2.1 .s2; rw [h1S2] at h1; exact h1
              · have h :=
                  hM6.2.1 .s3; rw [h6S3] at h; dsimp only [eR, vrRoEnv] at h; rw [h,
                  hCalM2 .s3 (by simp [rvCalleeSaved])]
                have h5 :=
                  hM5.2.1 .s3; rw [h5S3] at h5; dsimp only [eR, vrRoEnv] at h5; rw [h5,
                  hCalM1 .s3 (by simp [rvCalleeSaved])]
                have h4 := hM4.2.1 .s3; rw [h4S3] at h4; simpa [eR, vrRoEnv] using h4.2.2
              · have h :=
                  hM6.2.1 .s4; rw [h6S4] at h; dsimp only [eR, vrRoEnv] at h; rw [h,
                  hCalM2 .s4 (by simp [rvCalleeSaved])]
                have h5 := hM5.2.1 .s4; rw [h5S4] at h5; simpa [eR, vrRoEnv] using h5.2.2
              · have h :=
                  hM6.2.1 .s6; rw [h6S6] at h; dsimp only [eR, vrRoEnv] at h; rw [h,
                  hCalM2 .s6 (by simp [rvCalleeSaved])]
                have h5 :=
                  hM5.2.1 .s6; rw [h5S6] at h5; dsimp only [eR, vrRoEnv] at h5; rw [h5,
                  hCalM1 .s6 (by simp [rvCalleeSaved])]
                have h4 :=
                  hM4.2.1 .s6; rw [h4S6] at h4; dsimp only [eR, vrRoEnv] at h4; rw [h4,
                  hCalMs .s6 (by simp [rvCalleeSaved])]
                have h3 :=
                  hM3.2.1 .s6; rw [h3S6] at h3; dsimp only [eR, vrRoEnv] at h3; rw [h3,
                  hCalT2 .s6 (by simp [rvCalleeSaved])]
                have h2 :=
                  hM2.2.1 .s6; rw [h2S6] at h2; dsimp only [eR, vrRoEnv] at h2; rw [h2,
                  hCalT1 .s6 (by simp [rvCalleeSaved])]
                have h1 := hM1.2.1 .s6; rw [h1S6] at h1; simpa [eR, vrRoEnv] using h1.2.2
              · have h :=
                  hM6.2.1 .s7; rw [h6S7] at h; dsimp only [eR, vrRoEnv] at h; rw [h,
                  hCalM2 .s7 (by simp [rvCalleeSaved])]
                have h5 :=
                  hM5.2.1 .s7; rw [h5S7] at h5; dsimp only [eR, vrRoEnv] at h5; rw [h5,
                  hCalM1 .s7 (by simp [rvCalleeSaved])]
                have h4 :=
                  hM4.2.1 .s7; rw [h4S7] at h4; dsimp only [eR, vrRoEnv] at h4; rw [h4,
                  hCalMs .s7 (by simp [rvCalleeSaved])]
                have h3 :=
                  hM3.2.1 .s7; rw [h3S7] at h3; dsimp only [eR, vrRoEnv] at h3; rw [h3,
                  hCalT2 .s7 (by simp [rvCalleeSaved])]
                have h2 := hM2.2.1 .s7; rw [h2S7] at h2; simpa [eR, vrRoEnv] using h2.2.2
              · intro a hA
                have hp6 := hP6 a (vr_ro_out a spF) (fun _ _ hw => by cases hw)
                have hm2 := hOutM2 a
                  (by change a.toNat < spMc.toNat ∨ spMc.toNat + 16 ≤ a.toNat
                      rw [hSpMcTo]; exact vr_out_lo2 hA (by decide))
                  (by change a.toNat < (spF + 3776#32).toNat ∨ (spF + 3776#32).toNat + 40 ≤ a.toNat
                      rw [vr_bv32_add2_toNat hSpSram (by decide)]
                      exact vr_out_hi2 hA (by decide) (by decide))
                have hp5 := hP5 a (vr_ro_out a spF) (fun _ _ hw => by cases hw)
                have hm1 := hOutM1 a
                  (by change a.toNat < spMc.toNat ∨ spMc.toNat + 16 ≤ a.toNat
                      rw [hSpMcTo]; exact vr_out_lo2 hA (by decide))
                  (by change a.toNat < (spF + 3736#32).toNat ∨ (spF + 3736#32).toNat + 40 ≤ a.toNat
                      rw [vr_bv32_add2_toNat hSpSram (by decide)]
                      exact vr_out_hi2 hA (by decide) (by decide))
                have hp4 := hP4 a (vr_ro_out a spF) (fun _ _ hw => by cases hw)
                have hms := hOutMs a (vr_ro_out a spF)
                  (by change a.toNat < (spF + 3696#32).toNat ∨ (spF + 3696#32).toNat + 40 ≤ a.toNat
                      rw [vr_bv32_add2_toNat hSpSram (by decide)]
                      exact vr_out_hi2 hA (by decide) (by decide))
                have hp3 := hP3 a (vr_ro_out a spF) (fun _ _ hw => by cases hw)
                have ht2 := hOutT2 a (vr_out_lo0 hA (by decide))
                  (by change a.toNat < (spF + 2416#32).toNat ∨
                        (spF + 2416#32).toNat + 1280 ≤ a.toNat
                      rw [vr_bv32_add2_toNat hSpSram (by decide)]
                      exact vr_out_hi2 hA (by decide) (by decide))
                have hp2 := hP2 a (vr_ro_out a spF) (fun _ _ hw => by cases hw)
                have ht1 := hOutT1 a (vr_out_lo0 hA (by decide))
                  (by change a.toNat < (spF + 1136#32).toNat ∨
                        (spF + 1136#32).toNat + 1280 ≤ a.toNat
                      rw [vr_bv32_add2_toNat hSpSram (by decide)]
                      exact vr_out_hi2 hA (by decide) (by decide))
                have hp1 := hP1 a (vr_ro_out a spF) (fun _ _ hw => by cases hw)
                exact hp6.trans (hm2.trans (hp5.trans (hm1.trans (hp4.trans (hms.trans
                  (hp3.trans (ht2.trans (hp2.trans (ht1.trans hp1)))))))))

/-! ## 4. Full `verify_raw` Tail (`0x6001_311a → ret`) Avoidance Theorem -/

private def vrSegBCCfg : AvCfg :=
  { stkBytes := 7532, argSize := fun t => if t == 0 then 32 else 0
  , argWritable := fun t => t == 0, argAlign4 := fun t => t == 0 }

private def vrSegBCInit : AvState :=
  ⟨0x6001_311a#32, false,
   ((((avRegsInit 3392 .unk .unk .unk).set .ra .unk).set .s1 (.spOff 7368))
     |>.set .s7 (.spOff 5808)).set .s2 (.argPtr 0 0), .leaf .unk⟩

private def vrSegBCSumms : List AvSummary :=
  avScalarWideSummary :: avScalarSubLSummary :: avScalarToBytesSummary :: avBaseSumms

private def vrNaf2Init : AvState :=
  ⟨0x6001_3434#32, false,
   (((avRegsInit 0 .unk .unk .unk).set .ra .unk).set .sp (.argPtr 0 0)).set .s0 (.argPtr 0 400),
   .leaf .unk⟩

private def vrEpiCfg : AvCfg :=
  { stkBytes := 7584, argSize := fun t => if t == 0 then 32 else 0
  , argWritable := fun t => t == 0, argAlign4 := fun t => t == 0 }

@[expose] public def vrSavedCalSlots : List (Nat × Reg) :=
  [(1894, .s0), (1893, .s1), (1892, .s2), (1891, .s3), (1890, .s4), (1889, .s5),
   (1888, .s6), (1887, .s7), (1886, .s8), (1885, .s9), (1884, .s10), (1883, .s11)]

private def vrEpiInit : AvState :=
  let stk0 : AvStk :=
    vrSavedCalSlots.foldl (fun t (idx, r) => t.set 6 idx (.symCal r))
      ((Tree4.leaf AvVal.unk).set 6 1895 .symRa)
  ⟨0x6001_3688#32, false,
   (((((((((((((avRegsInit 3392 .unk .unk .unk).set .ra .unk).set .s0 .unk).set .s1 .unk)
     |>.set .s2 (.argPtr 0 0)) |>.set .s3 (.spOff 7128)) |>.set .s4 (.spOff 7168))
     |>.set .s5 .unk) |>.set .s6 .unk) |>.set .s7 .unk) |>.set .s8 .unk)
     |>.set .s9 .unk) |>.set .s10 .unk) |>.set .s11 .unk, stk0⟩

private def vrBcCk1_pc : BitVec 32 := 0x60013138#32
private def vrBcCk1_regs : List (Reg × AvVal) :=
  [(.sp, .spOff 3392), (.s0, .spOff 7408), (.s1, .spOff 7408), (.a0, .lit 0x0000000a#32),
   (.a1, .lit 0x00000020#32), (.a3, .lit 0x00000020#32), (.a4, .spOff 4564),
   (.a6, .lit 0x00000010#32), (.s2, .argPtr 0 0), (.s3, .spOff 4528), (.s4, .symCal .s4),
   (.s5, .symCal .s5), (.s6, .symCal .s6), (.s7, .spOff 5808), (.s8, .symCal .s8),
   (.s9, .symCal .s9), (.s10, .symCal .s10), (.s11, .symCal .s11)]
private def vrBcCk1_stk : List (Nat × AvVal) := []
private def vrBcCk1_st : AvState :=
  ⟨vrBcCk1_pc, false, avMkRegs vrBcCk1_regs, avMkStk vrBcCk1_stk⟩

private def vrBcCk2_pc : BitVec 32 := 0x6001335a#32
private def vrBcCk2_regs : List (Reg × AvVal) :=
  [(.sp, .spOff 3392), (.s0, .spOff 4272), (.s1, .spOff 7208), (.a0, .spOff 4308),
   (.a1, .lit 0x00000000#32), (.s2, .argPtr 0 0), (.s3, .lit 0x1fffffff#32), (.s4, .spOff 3856),
   (.s7, .spOff 5808), (.s10, .symCal .s10), (.s11, .symCal .s11)]
private def vrBcCk2_stk : List (Nat × AvVal) := []
private def vrBcCk2_st : AvState :=
  ⟨vrBcCk2_pc, false, avMkRegs vrBcCk2_regs, avMkStk vrBcCk2_stk⟩

private def vrBcCk3_pc : BitVec 32 := 0x6000f542#32
private def vrBcCk3_regs : List (Reg × AvVal) :=
  [(.ra, .lit 0x60011060#32), (.sp, .spOff 3232), (.a0, .spOff 3344), (.a1, .spOff 3264),
   (.s10, .symCal .s10), (.s11, .symCal .s11), (.t5, .lit 0x00000013#32)]
private def vrBcCk3_stk : List (Nat × AvVal) :=
  [(808, .spOff 5808), (811, .spOff 3892), (812, .spOff 4272), (813, .argPtr 0 0),
   (814, .spOff 7244), (815, .spOff 4528), (817, .lit 0x00000000#32), (821, .lit 0x00000000#32),
   (823, .lit 0x00000000#32), (825, .lit 0x00000000#32), (829, .lit 0x00000000#32),
   (831, .lit 0x00000000#32), (833, .lit 0x00000000#32), (835, .lit 0x00000000#32),
   (846, .spOff 4308), (847, .lit 0x600133b6#32)]
private def vrBcCk3_st : AvState :=
  ⟨vrBcCk3_pc, false, avMkRegs vrBcCk3_regs, avMkStk vrBcCk3_stk⟩

private def vrBcCheckFin (s : AvState) : Bool :=
  !s.done && (s.pc == 0x6001_1882#32) && (s.regs.get .sp == .spOff 3392) &&
  (s.regs.get .ra == .lit 0x6001_3434#32) && (s.regs.get .a0 == .spOff 4016) &&
  (s.regs.get .a1 == .spOff 3824) && (s.regs.get .s0 == .spOff 3792) &&
  (s.regs.get .s1 == .spOff 4016) && (s.regs.get .s2 == .argPtr 0 0) &&
  (s.regs.get .s3 == .spOff 4272)

set_option maxRecDepth 4096 in
private theorem vrBc_ck1 :
    (avRun vrSegBCCfg vrSegBCSumms isCryptoPcB 340 vrSegBCInit).map
      (fun s => avStateCovers s vrBcCk1_pc false vrBcCk1_regs vrBcCk1_stk) =
      some true := by decide

set_option maxRecDepth 4096 in
private theorem vrBc_ck2 :
    (avRun vrSegBCCfg vrSegBCSumms isCryptoPcB 340 vrBcCk1_st).map
      (fun s => avStateCovers s vrBcCk2_pc false vrBcCk2_regs vrBcCk2_stk) =
      some true := by decide

set_option maxRecDepth 4096 in
private theorem vrBc_ck3 :
    (avRun vrSegBCCfg vrSegBCSumms isCryptoPcB 340 vrBcCk2_st).map
      (fun s => avStateCovers s vrBcCk3_pc false vrBcCk3_regs vrBcCk3_stk) =
      some true := by decide

set_option maxRecDepth 4096 in
private theorem vrBc_ck4 :
    (avRun vrSegBCCfg vrSegBCSumms isCryptoPcB 303 vrBcCk3_st).map vrBcCheckFin =
      some true := by decide

set_option maxRecDepth 4096 in
private theorem vrEpi_ok :
    (avRun vrEpiCfg avBaseSumms isCryptoPcB 308 vrEpiInit).map (fun s =>
      s.done && (s.regs.get .sp == .spOff 7584) &&
      (vrSavedCalSlots.all fun p => s.regs.get p.2 == .symCal p.2)) = some true := by decide

private theorem vrEpiInit_stk_out (idx : Nat) (hLt : idx < 4096) (hOut : idx < 1883 ∨ 1895 < idx) :
    vrEpiInit.stk.get 6 idx = .unk := by
  have hStep : ∀ (l : List (Nat × Reg)) (t : AvStk),
      (∀ p ∈ l, 1883 ≤ p.1 ∧ p.1 ≤ 1894) → t.get 6 idx = .unk →
      (l.foldl (fun t (p : Nat × Reg) => t.set 6 p.1 (.symCal p.2)) t).get 6 idx = .unk := by
    intro l; induction l with
    | nil => intro _ _ h; exact h
    | cons hd tl ih =>
      intro t hB hT
      have hHd := hB hd (by simp)
      apply ih _ (fun p hp => hB p (by simp [hp]))
      have hNe : hd.1 ≠ idx := by
        rcases hOut with h | h
        · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h hHd.1)
        · exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hHd.2 (by decide)) h)
      rw [Tree4.get_set_ne 6 t hd.1 idx (.symCal hd.2)
        (Nat.lt_of_le_of_lt hHd.2 (by decide)) hLt hNe]; exact hT
  apply hStep vrSavedCalSlots _ (by decide)
  have hNe95 : 1895 ≠ idx := by
    rcases hOut with h | h
    · exact Nat.ne_of_gt (Nat.lt_trans h (by decide))
    · exact Nat.ne_of_lt h
  rw [Tree4.get_set_ne 6 (Tree4.leaf AvVal.unk) 1895 idx .symRa (by decide) hLt hNe95]
  exact vc_tree4_get_leaf AvVal.unk 6 idx

private theorem vr_idx_1883_1895 {idx : Nat} (hIn : 1883 ≤ idx ∧ idx ≤ 1895) :
    idx = 1895 ∨ idx = 1894 ∨ idx = 1893 ∨ idx = 1892 ∨ idx = 1891 ∨ idx = 1890 ∨
    idx = 1889 ∨ idx = 1888 ∨ idx = 1887 ∨ idx = 1886 ∨ idx = 1885 ∨ idx = 1884 ∨
    idx = 1883 := by
  have hFin : ∀ k : Fin 13,
      k.val = 12 ∨ k.val = 11 ∨ k.val = 10 ∨ k.val = 9 ∨ k.val = 8 ∨ k.val = 7 ∨
      k.val = 6 ∨ k.val = 5 ∨ k.val = 4 ∨ k.val = 3 ∨ k.val = 2 ∨ k.val = 1 ∨
      k.val = 0 := by decide
  have hk := hFin ⟨idx - 1883, Nat.lt_succ_of_le (Nat.sub_le_sub_right hIn.2 1883)⟩
  dsimp only at hk
  have hEq := (Nat.add_sub_of_le hIn.1).symm
  rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h <;> (rw [h] at hEq; simp only [hEq, true_or, or_true])

public theorem verify_raw_tail_avoid (env : MmioEnv 32) {x : BitVec 32}
    (st : MmioState 32) (spBase pOut ra : BitVec 32) (rfSaved : RegFile 32)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6001_311a#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 3392#32)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 7584)
    (hRaAl : ra.toNat % 2 = 0)
    (hS1 : st.mach.data.regs.get .s1 = spBase + 3392#32 + 3976#32)
    (hS2 : st.mach.data.regs.get .s2 = pOut)
    (hS7 : st.mach.data.regs.get .s7 = spBase + 3392#32 + 2416#32)
    (hOutAl : pOut.toNat % 4 = 0) (hOutSram : InSramSpan pOut 32)
    (hOutDisj : SpansDisj pOut 32 spBase 7584)
    (hSavedRa : Mem.loadInt st.mach.data.dmem (spBase + 7580#32) 4 = some (ra.toNat : Int))
    (hSavedCal : ∀ p ∈ vrSavedCalSlots,
      Mem.loadInt st.mach.data.dmem (spBase + BitVec.ofNat 32 (4 * p.1)) 4 =
        some ((rfSaved.get p.2).toNat : Int)) :
    ∃ n st', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
      st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 7584#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = rfSaved.get r) ∧
      (∀ a : BitVec 32, (a.toNat < spBase.toNat ∨ spBase.toNat + 7584 ≤ a.toNat) →
        (a.toNat < pOut.toNat ∨ pOut.toNat + 32 ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  let spF := spBase + 3392#32
  have hSpFSram : InSramSpan spF 4192 := vr_sub_span hSpSram (by decide)
  have hSumms : ∀ sm ∈ vrSegBCSumms, AvSummarySound env x (fun p => isCryptoPcB p = true) sm := by
    intro sm hsm; simp only [vrSegBCSumms, List.mem_cons] at hsm
    rcases hsm with rfl | rfl | rfl | hB
    · exact av_scalar_wide_sound env
    · exact av_scalar_sub_l_sound env
    · exact av_scalar_to_bytes_sound env
    · exact avBaseSumms_sound env sm hB
  -- 1. Seg B + C (`0x6001_311a → 0x6001_1882`, 1323 steps, `stkBytes = 7532` protects `7532..7583`)
  let eBC : AvEnv :=
    { spBase := spBase, stkBytes := 7532, ra := ra, rf0 := st.mach.data.regs
    , argBase := fun t => if t == 0 then pOut else 0#32
    , argSize := vrSegBCCfg.argSize, argWritable := vrSegBCCfg.argWritable
    , argAlign4 := vrSegBCCfg.argAlign4 }
  have hEBC : AvEnvValid eBC := by
    refine ⟨hSpAl, (by change 7532 % 4 = 0; decide), (by change 7532 ≤ 16384; decide),
      vr_sub_span0 hSpSram (by change 7532 ≤ 7584; decide), hRaAl, fun tag hTag hP => ?_⟩
    rcases tag with _ | _ | _ | _ | tag
    · dsimp only [eBC, vrSegBCCfg]; simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨fun _ => hOutAl, hOutSram,
        hOutDisj.imp id (Nat.le_trans (Nat.add_le_add_left (by decide) _))⟩
    · simp [eBC, vrSegBCCfg] at hP
    · simp [eBC, vrSegBCCfg] at hP
    · simp [eBC, vrSegBCCfg] at hP
    · exact False.elim (vr_tag_lt4_absurd hTag)
  have hMBC : AvStateMatches eBC vrSegBCInit st := by
    have hG : ∀ r : Reg, vrSegBCInit.regs.get r = match r with
      | .x0 => .lit 0#32 | .x2 => .spOff 3392 | .x8 => .symCal .s0 | .x9 => .spOff 7368
      | .x18 => .argPtr 0 0 | .x19 => .symCal .s3 | .x20 => .symCal .s4 | .x21 => .symCal .s5
      | .x22 => .symCal .s6 | .x23 => .spOff 5808 | .x24 => .symCal .s8 | .x25 => .symCal .s9
      | .x26 => .symCal .s10 | .x27 => .symCal .s11 | _ => .unk := by intro r; cases r <;> rfl
    refine ⟨hPc, fun r => ?_, fun _ _ h => absurd rfl h⟩
    rw [hG r]; cases r with
    | x0 => exact regFile_get_x0 _
    | x2 => exact ⟨by change 3392 ≤ 7532; decide, hSp⟩
    | x9 => exact ⟨by change 7368 ≤ 7532; decide, by rw [hS1, BitVec.add_assoc]; rfl⟩
    | x18 =>
      refine ⟨by decide, Nat.zero_le _, ?_⟩
      dsimp only [eBC]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hS2, BitVec.add_zero]
    | x23 => exact ⟨by change 5808 ≤ 7532; decide, by rw [hS7, BitVec.add_assoc]; rfl⟩
    | x8 | x19 | x20 | x21 | x22 | x24 | x25 | x26 | x27 => rfl
    | _ => trivial
  obtain ⟨_, _, hBc1, hLc1, hIc1, hNc1, hPc1', hMc1⟩ :=
    avRun_checkpoint_step env hEBC hSumms hInv hMBC vrBc_ck1
  obtain ⟨_, _, hBc2, hLc2, hIc2, hNc2, hPc2', hMc2⟩ :=
    avRun_checkpoint_trans env hEBC hSumms hBc1 hLc1 hIc1 hNc1 hPc1' hMc1 vrBc_ck2
  obtain ⟨_, _, hBc3, hLc3, hIc3, hNc3, hPc3', hMc3⟩ :=
    avRun_checkpoint_trans env hEBC hSumms hBc2 hLc2 hIc2 hNc2 hPc2' hMc2 vrBc_ck3
  obtain ⟨n1, st1, sBC, hB1, hL1, hInv1, hNs1, hP1, hM1, hBCDec⟩ :=
    avRun_finish_trans env hEBC hSumms hBc3 hLc3 hIc3 hNc3 hPc3' hMc3 vrBc_ck4
  unfold vrBcCheckFin at hBCDec
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hBCDec
  rcases hBCDec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hBCD, hBCPc⟩, hBCSp⟩, hBCRa⟩, hBCA0⟩, hBCA1⟩, hBCS0⟩, hBCS1⟩,
    hBCS2⟩, hBCS3⟩
  have hD1 : ∀ a : BitVec 32, (a.toNat < spBase.toNat ∨ spBase.toNat + 7532 ≤ a.toNat) →
      (a.toNat < pOut.toNat ∨ pOut.toNat + 32 ≤ a.toNat) →
      st1.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hSpO hOutO =>
    hP1 a hSpO (fun tag hTag hWr _ => by
      rcases tag with _ | _ | _ | _ | tag
      · dsimp only [eBC, vrSegBCCfg]; simp only [beq_self_eq_true, ↓reduceIte]; exact hOutO
      · simp [eBC, vrSegBCCfg] at hWr
      · simp [eBC, vrSegBCCfg] at hWr
      · simp [eBC, vrSegBCCfg] at hWr
      · exact False.elim (vr_tag_lt4_absurd hTag))
  -- 2. First `non_adjacent_form` (`aNaf` at `spF + 624`, `spNaf = spBase + 3040`)
  let spNaf := spBase + 3040#32
  have hSpNafTo : spNaf.toNat = spBase.toNat + 3040 := vr_bv32_toNat hSpSram (by decide)
  have hSpNafAdd : spNaf + 352#32 = spF := by dsimp only [spNaf, spF]; rw [BitVec.add_assoc]; rfl
  have hSpNafAl : spNaf.toNat % 4 = 0 := vr_align4_add hSpAl hSpSram (by decide) (by decide)
  have hSpNafSram : InSramSpan spNaf 352 := vr_sub_span hSpSram (by decide)
  have h4016 : spBase + 4016#32 = spF + 624#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have h3824 : spBase + 3824#32 = spF + 432#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have h3792 : spBase + 3792#32 = spF + 400#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have h4272 : spBase + 4272#32 = spF + 880#32 := by dsimp only [spF]; rw [BitVec.add_assoc]; rfl
  have hANafTo : (spF + 624#32).toNat = spBase.toNat + 3392 + 624 :=
    vr_bv32_add2_toNat hSpSram (by decide)
  have hBNafTo : (spF + 880#32).toNat = spBase.toNat + 3392 + 880 :=
    vr_bv32_add2_toNat hSpSram (by decide)
  obtain ⟨nN1, stN1, hBN1, hLN1, hInvN1, hNsN1, hPcN1, hSpN1, hCalN1, hBufA1, hOutN1⟩ :=
    av_naf_valid_bytes env st1 spNaf (spF + 624#32) (spF + 432#32) 0x6001_3434#32 hInv1
      (by have h := hM1.1; rw [hBCD, hBCPc] at h; exact h)
      (by have h := hM1.2.1 .sp; rw [hBCSp] at h; exact h.2.trans hSpNafAdd.symm)
      hSpNafAl hSpNafSram
      (by have h := hM1.2.1 .a0; rw [hBCA0] at h; rw [h.2, h4016])
      (by have h := hM1.2.1 .a1; rw [hBCA1] at h; rw [h.2, h3824])
      (by have h := hM1.2.1 .ra; rw [hBCRa] at h; exact h) (by decide)
      (vr_align4_add2 hSpAl hSpSram (by decide) (by decide) (by decide))
      (vr_sub_span2 hSpSram (by decide))
      (Or.inr (vr_disj_r hSpSram (by decide) (by decide) (by decide)))
      (vr_align4_add2 hSpAl hSpSram (by decide) (by decide) (by decide))
      (Or.inl (vr_sub_span2 hSpSram (by decide)))
  rw [hSpNafAdd] at hSpN1
  -- 3. 4 store-free steps `0x6001_3434 → 0x6001_1882` + second `non_adjacent_form` (`bNaf` at `spF
  -- + 880`)
  let eR2 : AvEnv := vrRoEnv spF stN1.mach.data.regs
  have hER2 : AvEnvValid eR2 := vrRoEnv_valid hSpAl hSpSram stN1.mach.data.regs
  have hMN2 : AvStateMatches eR2 vrNaf2Init stN1 := by
    have hG : ∀ r : Reg, vrNaf2Init.regs.get r = match r with
      | .x0 => .lit 0#32 | .x2 => .argPtr 0 0 | .x8 => .argPtr 0 400 | .x9 => .symCal .s1
      | .x18 => .symCal .s2 | .x19 => .symCal .s3 | .x20 => .symCal .s4 | .x21 => .symCal .s5
      | .x22 => .symCal .s6 | .x23 => .symCal .s7 | .x24 => .symCal .s8 | .x25 => .symCal .s9
      | .x26 => .symCal .s10 | .x27 => .symCal .s11 | _ => .unk := by intro r; cases r <;> rfl
    refine ⟨hPcN1, fun r => ?_, fun _ _ h => absurd rfl h⟩
    rw [hG r]; cases r with
    | x0 => exact regFile_get_x0 _
    | x2 =>
      refine ⟨by decide, Nat.zero_le _, ?_⟩
      dsimp only [eR2, vrRoEnv]; simp only [beq_self_eq_true, ↓reduceIte]
      rw [hSpN1, BitVec.add_zero]
    | x8 =>
      refine ⟨by decide, by change 400 ≤ 4192; decide, ?_⟩
      dsimp only [eR2, vrRoEnv]; simp only [beq_self_eq_true, ↓reduceIte]
      rw [hCalN1 .s0 (by simp [rvCalleeSaved])]
      have h := hM1.2.1 .s0; rw [hBCS0] at h; rw [h.2, h3792]
    | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | _ => trivial
  have hN2Dec : (avRun vrRoCfg [] isCryptoPcB 4 vrNaf2Init).map (fun s =>
    !s.done && (s.pc == 0x6001_1882#32) && (s.regs.get .sp == .argPtr 0 0) &&
    (s.regs.get .ra == .lit 0x6001_3440#32) && (s.regs.get .a0 == .argPtr 0 880) &&
    (s.regs.get .a1 == .argPtr 0 400) && (s.regs.get .s1 == .symCal .s1) &&
    (s.regs.get .s2 == .symCal .s2) && (s.regs.get .s3 == .symCal .s3)) = some true := by decide
  cases hRN2 : avRun vrRoCfg [] isCryptoPcB 4 vrNaf2Init with
  | none => rw [hRN2] at hN2Dec; cases hN2Dec
  | some sN2 =>
    rw [hRN2] at hN2Dec; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq] at hN2Dec
    rcases hN2Dec with ⟨⟨⟨⟨⟨⟨⟨⟨hN2D, hN2Pc⟩, hN2Sp⟩, hN2Ra⟩, hN2A0⟩, hN2A1⟩, hN2S1⟩, hN2S2⟩, hN2S3⟩
    obtain ⟨n2, st2, hB2, hL2, hInv2, hNs2, hP2, hM2⟩ :=
      avRun_sound env hER2 (fun _ h => by cases h) 4 hInvN1 hMN2 hRN2
    have hD2 : ∀ a, st2.mach.data.dmem.get? a = stN1.mach.data.dmem.get? a := fun a =>
      hP2 a (vr_ro_out a spF) (fun _ _ hw => by cases hw)
    obtain ⟨nN2, stN2, hBN2, hLN2, hInvN2, hNsN2, hPcN2, hSpN2, hCalN2, hBufB2, hOutN2⟩ :=
      av_naf_valid_bytes env st2 spNaf (spF + 880#32) (spF + 400#32) 0x6001_3440#32 hInv2
        (by have h := hM2.1; rw [hN2D, hN2Pc] at h; exact h)
        (by
          have h := hM2.2.1 .sp; rw [hN2Sp] at h
          have hs : st2.mach.data.regs.get .sp = spF := by simpa [eR2, vrRoEnv] using h.2.2
          rw [hs, ← hSpNafAdd])
        hSpNafAl hSpNafSram
        (by have h := hM2.2.1 .a0; rw [hN2A0] at h; simpa [eR2, vrRoEnv] using h.2.2)
        (by have h := hM2.2.1 .a1; rw [hN2A1] at h; simpa [eR2, vrRoEnv] using h.2.2)
        (by have h := hM2.2.1 .ra; rw [hN2Ra] at h; exact h) (by decide)
        (vr_align4_add2 hSpAl hSpSram (by decide) (by decide) (by decide))
        (vr_sub_span2 hSpSram (by decide))
        (Or.inr (vr_disj_r hSpSram (by decide) (by decide) (by decide)))
        (vr_align4_add2 hSpAl hSpSram (by decide) (by decide) (by decide))
        (Or.inl (vr_sub_span2 hSpSram (by decide)))
    rw [hSpNafAdd] at hSpN2
    have hS1N2 : stN2.mach.data.regs.get .s1 = spF + 624#32 := by
      rw [hCalN2 .s1 (by simp [rvCalleeSaved])]
      have h := hM2.2.1 .s1; rw [hN2S1] at h; dsimp only [eR2, vrRoEnv] at h
      rw [h, hCalN1 .s1 (by simp [rvCalleeSaved])]
      have h1 := hM1.2.1 .s1; rw [hBCS1] at h1; rw [h1.2, h4016]
    have hS2N2 : stN2.mach.data.regs.get .s2 = pOut := by
      rw [hCalN2 .s2 (by simp [rvCalleeSaved])]
      have h := hM2.2.1 .s2; rw [hN2S2] at h; dsimp only [eR2, vrRoEnv] at h
      rw [h, hCalN1 .s2 (by simp [rvCalleeSaved])]
      have h1 := hM1.2.1 .s2; rw [hBCS2] at h1; simpa [eBC] using h1.2.2
    have hS3N2 : stN2.mach.data.regs.get .s3 = spF + 880#32 := by
      rw [hCalN2 .s3 (by simp [rvCalleeSaved])]
      have h := hM2.2.1 .s3; rw [hN2S3] at h; dsimp only [eR2, vrRoEnv] at h
      rw [h, hCalN1 .s3 (by simp [rvCalleeSaved])]
      have h1 := hM1.2.1 .s3; rw [hBCS3] at h1; rw [h1.2, h4272]
    have hBufA2 : NafValidBuf stN2.mach.data.dmem (spF + 624#32) := fun j hj => by
      have hA : (spF + 624#32 + BitVec.ofNat 32 j).toNat = spBase.toNat + 3392 + 624 + j :=
        vr_bv32_add3_toNat hSpSram
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hj) _) (by decide))
      rw [hOutN2 _ (Or.inr (by
        rw [hSpNafTo, hA, Nat.add_assoc spBase.toNat, Nat.add_assoc (spBase.toNat + 3392)]
        exact Nat.le_add_right _ _))
        (Or.inl (by
          rw [hA, hBNafTo, Nat.add_assoc (spBase.toNat + 3392)]
          exact Nat.add_lt_add_left (Nat.add_lt_add_left hj 624) _)), hD2]
      exact hBufA1 j hj
    -- 4. Leading-zero scan (`0x6001_3440 → 0x6001_345e`)
    obtain ⟨nSc, i0, stSc, hi0, hBSc, hLSc, hDSc, hPcSc, hS0Sc, hRegSc⟩ :=
      vr_leading_zero_scan env spF hSpFSram stN2 hInvN2 hPcN2 hS1N2 hS3N2
    -- 5. Init (`0x6001_345e → 0x6001_34ea`)
    obtain ⟨nIn, stIn, hBIn, hLIn, hInvIn, hNsIn, hPcIn, hSpIn, hS0In, hS2In, hS3In, hS4In,
        hS5In, hS6In, hS7In, hS8In, hS9In, hS10In, hMemIn⟩ :=
      vr_init_avoid env spBase hSpAl hSpSram stSc (hDSc.symm ▸ hInvN2) hPcSc
        (by rw [hRegSc .sp (by decide) (by decide) (by decide), hSpN2])
    have hBufAIn : NafValidBuf stIn.mach.data.dmem (spF + 624#32) := fun j hj => by
      have hA := vr_bv32_add3_toNat hSpSram (o1 := 3392) (o2 := 624) (o3 := j)
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hj) _) (by decide))
      rw [hMemIn _ (Or.inr (Or.inl ⟨by
        rw [hA]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), by
        rw [hA, Nat.add_assoc (spBase.toNat + 3392)]
        exact Nat.add_lt_add_left
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 624) (by decide)) _⟩)),
        hDSc]
      exact hBufA2 j hj
    have hBufBIn : NafValidBuf stIn.mach.data.dmem (spF + 880#32) := fun j hj => by
      have hA := vr_bv32_add3_toNat hSpSram (o1 := 3392) (o2 := 880) (o3 := j)
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hj) _) (by decide))
      rw [hMemIn _ (Or.inr (Or.inl ⟨by
        rw [hA]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), by
        rw [hA, Nat.add_assoc (spBase.toNat + 3392)]
        exact Nat.add_lt_add_left
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 880) (by decide)) _⟩)),
        hDSc]
      exact hBufB2 j hj
    -- 6. Full 256-step Straus loop (`0x6001_34ea → 0x6001_3688`)
    obtain ⟨nLp, stLp, hBLp, hLLp, hInvLp, hNsLp, hPcLp, hSpLp, hCalLp, hMemLp⟩ :=
      vr_straus_loop_avoid env spBase hSpAl hSpSram i0 stIn hi0 hInvIn hBufAIn hBufBIn hPcIn hSpIn
        (hS0In.trans hS0Sc) hS5In hS6In hS7In hS8In hS9In hS10In
    -- 7. Point compress + epilogue (`0x6001_3688 → ret`, 308 steps)
    have hMemOut : ∀ a : BitVec 32, (a.toNat < spBase.toNat ∨ spBase.toNat + 7532 ≤ a.toNat) →
        (a.toNat < pOut.toNat ∨ pOut.toNat + 32 ≤ a.toNat) →
        stLp.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hOut hOutO => by
      have hOut4136 : a.toNat < spBase.toNat ∨ spBase.toNat + 3392 + 4136 ≤ a.toNat :=
        hOut.imp id (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _))
      have h1 := hMemLp a hOut4136
      have h2 := hMemIn a (hOut4136.imp id Or.inr)
      have h3 := hOutN2 a
        (by rw [hSpNafTo]; exact vr_out_sub2 hOut (by decide))
        (by rw [hBNafTo]; exact vr_out_sub3 hOut (by decide))
      have h4 := hOutN1 a
        (by rw [hSpNafTo]; exact vr_out_sub2 hOut (by decide))
        (by rw [hANafTo]; exact vr_out_sub3 hOut (by decide))
      rw [hDSc] at h2; rw [hD2] at h3
      exact h1.trans (h2.trans (h3.trans (h4.trans (hD1 a hOut hOutO))))
    have hLoadTopLp : ∀ (idx : Nat), 1883 ≤ idx → idx ≤ 1895 →
        Mem.loadInt stLp.mach.data.dmem (spBase + BitVec.ofNat 32 (4 * idx)) 4 =
          Mem.loadInt st.mach.data.dmem (spBase + BitVec.ofNat 32 (4 * idx)) 4 := by
      intro idx hLo hHi
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def,
          LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]
      apply congrArg (Option.map Int.ofBytes); apply congrArg (List.mapM id)
      apply List.map_congr_left
      intro j hj; rw [List.mem_range] at hj
      have h4j : 4 * idx + j < 7584 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
          (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hHi) 4) (by decide))
      have hA : (spBase + BitVec.ofNat 32 (4 * idx) + BitVec.ofNat 32 j).toNat =
          spBase.toNat + 4 * idx + j := vr_bv32_add2_toNat hSpSram (Nat.le_of_lt h4j)
      exact hMemOut _ (Or.inr (by
        rw [hA, Nat.add_assoc]
        exact Nat.add_le_add_left
          (Nat.le_trans (by decide)
            (Nat.le_trans (Nat.mul_le_mul_left 4 hLo) (Nat.le_add_right _ _))) _))
        (by
          rcases hOutDisj with h | h
          · refine Or.inr ?_
            rw [hA]
            exact Nat.le_trans h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
          · refine Or.inl ?_
            rw [hA, Nat.add_assoc]
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h4j _) h)
    let eEpi : AvEnv :=
      { spBase := spBase, stkBytes := 7584, ra := ra, rf0 := rfSaved
      , argBase := fun t => if t == 0 then pOut else 0#32
      , argSize := vrEpiCfg.argSize, argWritable := vrEpiCfg.argWritable
      , argAlign4 := vrEpiCfg.argAlign4 }
    have hEEpi : AvEnvValid eEpi := by
      refine ⟨hSpAl, (by change 7584 % 4 = 0; decide), (by change 7584 ≤ 16384; decide),
        hSpSram, hRaAl, fun tag hTag hP => ?_⟩
      rcases tag with _ | _ | _ | _ | tag
      · dsimp only [eEpi, vrEpiCfg]; simp only [beq_self_eq_true, ↓reduceIte]
        exact ⟨fun _ => hOutAl, hOutSram, hOutDisj⟩
      · simp [eEpi, vrEpiCfg] at hP
      · simp [eEpi, vrEpiCfg] at hP
      · simp [eEpi, vrEpiCfg] at hP
      · exact False.elim (vr_tag_lt4_absurd hTag)
    have hMEpi : AvStateMatches eEpi vrEpiInit stLp := by
      have hG : ∀ r : Reg, vrEpiInit.regs.get r = match r with
        | .x0 => .lit 0#32 | .x2 => .spOff 3392 | .x18 => .argPtr 0 0
        | .x19 => .spOff 7128 | .x20 => .spOff 7168 | _ => .unk := by intro r; cases r <;> rfl
      refine ⟨hPcLp, fun r => ?_, fun idx hIdx hNe => ?_⟩
      · rw [hG r]; cases r with
        | x0 => exact regFile_get_x0 _
        | x2 => exact ⟨by change 3392 ≤ 7584; decide, hSpLp⟩
        | x18 =>
          refine ⟨by decide, Nat.zero_le _, ?_⟩
          dsimp only [eEpi]; simp only [beq_self_eq_true, ↓reduceIte]
          rw [hCalLp .s2 (by simp), hS2In, hRegSc .s2 (by decide) (by decide) (by decide), hS2N2,
            BitVec.add_zero]
        | x19 =>
          exact ⟨by change 7128 ≤ 7584; decide,
            by rw [hCalLp .s3 (by simp), hS3In, BitVec.add_assoc]; rfl⟩
        | x20 =>
          exact ⟨by change 7168 ≤ 7584; decide,
            by rw [hCalLp .s4 (by simp), hS4In, BitVec.add_assoc]; rfl⟩
        | _ => trivial
      · dsimp only [eEpi] at hIdx
        by_cases hIn : 1883 ≤ idx ∧ idx ≤ 1895
        · rcases vr_idx_1883_1895 hIn with
            rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · have hGt : vrEpiInit.stk.get 6 1895 = .symRa := by decide
            rw [hGt]; exact ⟨ra, (hLoadTopLp 1895 (by decide) (by decide)).trans hSavedRa, rfl⟩
          · have hGt : vrEpiInit.stk.get 6 1894 = .symCal .s0 := by decide
            rw [hGt]; exact ⟨rfSaved.get .s0,
              (hLoadTopLp 1894 (by decide) (by decide)).trans
              (hSavedCal (1894, .s0) (by simp [vrSavedCalSlots])), rfl⟩
          · have hGt : vrEpiInit.stk.get 6 1893 = .symCal .s1 := by decide
            rw [hGt]; exact ⟨rfSaved.get .s1,
              (hLoadTopLp 1893 (by decide) (by decide)).trans
              (hSavedCal (1893, .s1) (by simp [vrSavedCalSlots])), rfl⟩
          · have hGt : vrEpiInit.stk.get 6 1892 = .symCal .s2 := by decide
            rw [hGt]; exact ⟨rfSaved.get .s2,
              (hLoadTopLp 1892 (by decide) (by decide)).trans
              (hSavedCal (1892, .s2) (by simp [vrSavedCalSlots])), rfl⟩
          · have hGt : vrEpiInit.stk.get 6 1891 = .symCal .s3 := by decide
            rw [hGt]; exact ⟨rfSaved.get .s3,
              (hLoadTopLp 1891 (by decide) (by decide)).trans
              (hSavedCal (1891, .s3) (by simp [vrSavedCalSlots])), rfl⟩
          · have hGt : vrEpiInit.stk.get 6 1890 = .symCal .s4 := by decide
            rw [hGt]; exact ⟨rfSaved.get .s4,
              (hLoadTopLp 1890 (by decide) (by decide)).trans
              (hSavedCal (1890, .s4) (by simp [vrSavedCalSlots])), rfl⟩
          · have hGt : vrEpiInit.stk.get 6 1889 = .symCal .s5 := by decide
            rw [hGt]; exact ⟨rfSaved.get .s5,
              (hLoadTopLp 1889 (by decide) (by decide)).trans
              (hSavedCal (1889, .s5) (by simp [vrSavedCalSlots])), rfl⟩
          · have hGt : vrEpiInit.stk.get 6 1888 = .symCal .s6 := by decide
            rw [hGt]; exact ⟨rfSaved.get .s6,
              (hLoadTopLp 1888 (by decide) (by decide)).trans
              (hSavedCal (1888, .s6) (by simp [vrSavedCalSlots])), rfl⟩
          · have hGt : vrEpiInit.stk.get 6 1887 = .symCal .s7 := by decide
            rw [hGt]; exact ⟨rfSaved.get .s7,
              (hLoadTopLp 1887 (by decide) (by decide)).trans
              (hSavedCal (1887, .s7) (by simp [vrSavedCalSlots])), rfl⟩
          · have hGt : vrEpiInit.stk.get 6 1886 = .symCal .s8 := by decide
            rw [hGt]; exact ⟨rfSaved.get .s8,
              (hLoadTopLp 1886 (by decide) (by decide)).trans
              (hSavedCal (1886, .s8) (by simp [vrSavedCalSlots])), rfl⟩
          · have hGt : vrEpiInit.stk.get 6 1885 = .symCal .s9 := by decide
            rw [hGt]; exact ⟨rfSaved.get .s9,
              (hLoadTopLp 1885 (by decide) (by decide)).trans
              (hSavedCal (1885, .s9) (by simp [vrSavedCalSlots])), rfl⟩
          · have hGt : vrEpiInit.stk.get 6 1884 = .symCal .s10 := by decide
            rw [hGt]; exact ⟨rfSaved.get .s10,
              (hLoadTopLp 1884 (by decide) (by decide)).trans
              (hSavedCal (1884, .s10) (by simp [vrSavedCalSlots])), rfl⟩
          · have hGt : vrEpiInit.stk.get 6 1883 = .symCal .s11 := by decide
            rw [hGt]; exact ⟨rfSaved.get .s11,
              (hLoadTopLp 1883 (by decide) (by decide)).trans
              (hSavedCal (1883, .s11) (by simp [vrSavedCalSlots])), rfl⟩
        · have hOutIdx : idx < 1883 ∨ 1895 < idx :=
            match Nat.lt_or_ge idx 1883 with
            | .inl h => Or.inl h
            | .inr h => Or.inr (Nat.lt_of_not_ge fun hle => hIn ⟨h, hle⟩)
          have hIdxLt : idx < 4096 := by
            have h1 : 4 * idx / 4 ≤ 7584 / 4 :=
              Nat.div_le_div_right (Nat.le_trans (Nat.le_add_right _ 4) hIdx)
            rw [Nat.mul_div_cancel_left idx (by decide)] at h1
            exact Nat.lt_of_le_of_lt h1 (by decide)
          exact absurd (vrEpiInit_stk_out idx hIdxLt hOutIdx) hNe
    have hEpiDec := vrEpi_ok
    cases hEpi : avRun vrEpiCfg avBaseSumms isCryptoPcB 308 vrEpiInit with
    | none => rw [hEpi] at hEpiDec; cases hEpiDec
    | some sEpi =>
      rw [hEpi] at hEpiDec; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
        beq_iff_eq, List.all_eq_true] at hEpiDec
      obtain ⟨nEp, stEp, hBEp, hLEp, hInvEp, hNsEp, hPEp, hMEp⟩ :=
        avRun_sound env hEEpi (avBaseSumms_sound env) 308 hInvLp hMEpi hEpi
      have hBAll :=
        vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr hB1 hBN1) hB2) hBN2) hBSc) hBIn)
        (vc_b_tr hBLp hBEp)
      refine ⟨_, stEp, hBAll,
        hLEp.trans (hLLp.trans (hLIn.trans (hLSc.trans (hLN2.trans (hL2.trans (hLN1.trans hL1)))))),
        hInvEp,
        nonSramEq_trans hNs1 (nonSramEq_trans hNsN1 (nonSramEq_trans hNs2 (nonSramEq_trans hNsN2
          (nonSramEq_trans (hDSc.symm ▸ hNsIn) (nonSramEq_trans hNsLp hNsEp))))),
        by have h := hMEp.1; rw [hEpiDec.1.1] at h; exact h,
        by have h := hMEp.2.1 .sp; rw [hEpiDec.1.2] at h; exact h.2, ?_, ?_⟩
      · intro r hr
        have hIn : ∃ idx, (idx, r) ∈ vrSavedCalSlots := by
          simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact ⟨1894, by simp [vrSavedCalSlots]⟩
          · exact ⟨1893, by simp [vrSavedCalSlots]⟩
          · exact ⟨1892, by simp [vrSavedCalSlots]⟩
          · exact ⟨1891, by simp [vrSavedCalSlots]⟩
          · exact ⟨1890, by simp [vrSavedCalSlots]⟩
          · exact ⟨1889, by simp [vrSavedCalSlots]⟩
          · exact ⟨1888, by simp [vrSavedCalSlots]⟩
          · exact ⟨1887, by simp [vrSavedCalSlots]⟩
          · exact ⟨1886, by simp [vrSavedCalSlots]⟩
          · exact ⟨1885, by simp [vrSavedCalSlots]⟩
          · exact ⟨1884, by simp [vrSavedCalSlots]⟩
          · exact ⟨1883, by simp [vrSavedCalSlots]⟩
        rcases hIn with ⟨idx, hMem⟩
        have hS := hEpiDec.2 (idx, r) hMem
        have hM := hMEp.2.1 r; rw [hS] at hM; exact hM
      · intro a hOutSp hOutP
        have hEpA := hPEp a hOutSp (fun tag hTag hWr _ => by
          rcases tag with _ | _ | _ | _ | tag
          · dsimp only [eEpi, vrEpiCfg]; simp only [beq_self_eq_true, ↓reduceIte]; exact hOutP
          · simp [eEpi, vrEpiCfg] at hWr
          · simp [eEpi, vrEpiCfg] at hWr
          · simp [eEpi, vrEpiCfg] at hWr
          · exact False.elim (vr_tag_lt4_absurd hTag))
        exact hEpA.trans (hMemOut a
          (hOutSp.imp id (Nat.le_trans (Nat.add_le_add_left (by decide) _))) hOutP)

/-! ## 5. Tier-0 Axiom Hygiene Guard (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.verify_raw_tail_avoid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_raw_tail_avoid

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
