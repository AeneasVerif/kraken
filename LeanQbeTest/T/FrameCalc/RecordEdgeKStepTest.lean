module

import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.KStep
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbeTest.T.FrameCalc.RecordBytesTest
import Kraken.Eval
import Kraken.Tactics
import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
import Kraken.AArch64.Semantics
meta import Kraken.AArch64.Semantics
import Kraken.AArch64.Sep

/-!
# `c0_record_bytes!` Edge-Case & `KStep` Arm64 Evaluation Suite

Exercises:
1. Nasty padding & structural 3-level nested structs (`L3 → L2 → L1`, whole-substruct carving +
   direct leaf-scalar C0 load/store, `OddPads`, 1-field `SingleU16` without `dsimp`)
2. `KStep` Arm64 assembly (`LDR`/`STR`, `STP`/`LDP`, 32-bit `STR`) on `bytes sp (ArmRec.toBytes r)`
3. Sub-field byte store (`u8` at `p + 9` inside a `u32` field) & multi-record `bytesMerge`
4. Negative error-message checks (`#guard_msgs`), mixed-TU filtering, keyword fields, and user
   `_pad0` collision avoidance
5. Cross-module `public section` import (`PubPair` from `RecordBytesTest`)
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap Kraken.AArch64.Parser
open Kraken (WellFormedLayout)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

namespace FCRecordEdgeKStepTest

/-! ## 1. Nasty padding & structural 3-level nested structs (`L3 → L2 → L1`) -/

c0_decl_and_record_bytes! nasty_pad_mod "
typedef struct { u8 p; u64 q; u8 r; } L1;
typedef struct { u8 y; L1 b; u16 z; } L2;
typedef struct { L2 a; u8 x; } L3;
typedef struct { u8 a; u16 b; u32 c; u8 d; } OddPads;
typedef struct { u16 only; } SingleU16;

u64 l3_load_all(u64 p_addr) {
  L3 *p = (L3 *)p_addr;
  return (u64)p->a.y + (u64)p->a.b.p + p->a.b.q + (u64)p->a.b.r + (u64)p->a.z + (u64)p->x;
}

void l3_store_all(u64 p_addr, u8 y, u8 bp, u64 bq, u8 br, u16 z, u8 x) {
  L3 *p = (L3 *)p_addr;
  p->a.y = y;
  p->a.b.p = bp;
  p->a.b.q = bq;
  p->a.b.r = br;
  p->a.z = z;
  p->x = x;
}

u64 odd_load_all(u64 p_addr) {
  OddPads *p = (OddPads *)p_addr;
  return (u64)p->a + (u64)p->b + (u64)p->c + (u64)p->d;
}

void odd_store_all(u64 p_addr, u8 a, u16 b, u32 c, u8 d) {
  OddPads *p = (OddPads *)p_addr;
  p->a = a;
  p->b = b;
  p->c = c;
  p->d = d;
}

u16 single_u16_load(u64 p_addr) {
  SingleU16 *p = (SingleU16 *)p_addr;
  return p->only;
}

void single_u16_store(u64 p_addr, u16 v) {
  SingleU16 *p = (SingleU16 *)p_addr;
  p->only = v;
}
"

example : L1.sizeof = 24 := rfl
example : L2.sizeof = 40 := rfl
example : L3.sizeof = 48 := rfl
example : OddPads.sizeof = 12 := rfl
example : SingleU16.sizeof = 2 := rfl
example (s : L3) : L2 := s.a
example (s : L3) : L1 := s.a.b
example (s : L3) : BitVec 64 := s.a.b.q

theorem l1_roundtrip (s : L1) : L1.fromBytes (L1.toBytes s) = s := L1.fromBytes_toBytes s
theorem l1_bytes_rt (bs : List UInt8) (h : bs.length = 24) : L1.toBytes (L1.fromBytes bs) = bs :=
  L1.toBytes_fromBytes bs h
theorem l1_inj {s₁ s₂ : L1} (h : L1.toBytes s₁ = L1.toBytes s₂) : s₁ = s₂ := L1.toBytes_inj h

theorem l2_roundtrip (s : L2) : L2.fromBytes (L2.toBytes s) = s := L2.fromBytes_toBytes s
theorem l2_bytes_rt (bs : List UInt8) (h : bs.length = 40) : L2.toBytes (L2.fromBytes bs) = bs :=
  L2.toBytes_fromBytes bs h
theorem l2_inj {s₁ s₂ : L2} (h : L2.toBytes s₁ = L2.toBytes s₂) : s₁ = s₂ := L2.toBytes_inj h

theorem l3_roundtrip (s : L3) : L3.fromBytes (L3.toBytes s) = s := L3.fromBytes_toBytes s
theorem l3_bytes_rt (bs : List UInt8) (h : bs.length = 48) : L3.toBytes (L3.fromBytes bs) = bs :=
  L3.toBytes_fromBytes bs h
theorem l3_inj {s₁ s₂ : L3} (h : L3.toBytes s₁ = L3.toBytes s₂) : s₁ = s₂ := L3.toBytes_inj h

theorem odd_roundtrip (s : OddPads) : OddPads.fromBytes (OddPads.toBytes s) = s :=
  OddPads.fromBytes_toBytes s
theorem odd_bytes_rt (bs : List UInt8) (h : bs.length = 12) :
    OddPads.toBytes (OddPads.fromBytes bs) = bs :=
  OddPads.toBytes_fromBytes bs h
theorem odd_inj {s₁ s₂ : OddPads} (h : OddPads.toBytes s₁ = OddPads.toBytes s₂) : s₁ = s₂ :=
  OddPads.toBytes_inj h

theorem single_u16_roundtrip (s : SingleU16) : SingleU16.fromBytes (SingleU16.toBytes s) = s :=
  SingleU16.fromBytes_toBytes s
theorem single_u16_bytes_rt (bs : List UInt8) (h : bs.length = 2) :
    SingleU16.toBytes (SingleU16.fromBytes bs) = bs :=
  SingleU16.toBytes_fromBytes bs h
theorem single_u16_inj {s₁ s₂ : SingleU16} (h : SingleU16.toBytes s₁ = SingleU16.toBytes s₂) :
    s₁ = s₂ :=
  SingleU16.toBytes_inj h

fc_budget 300 in
/-- Whole-substruct carving of `L2` (`s.a`) at offset 0 from `L3`. -/
theorem l3_carve_l2 (p : BitVec 64) (s : L3) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (L3.toBytes s) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (bytes p (L2.toBytes s.a) ⋆ F) m := by
  framecalc

fc_budget 350 in
/-- Whole-substruct carving of `L1` (`s.a.b`) at offset 8 from `L3`. -/
theorem l3_carve_l1 (p : BitVec 64) (s : L3) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (L3.toBytes s) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (bytes (p + 8) (L1.toBytes s.a.b) ⋆ F) m := by
  framecalc

fc_budget 1250 in
theorem l3_load_all_safe (Γ : Env) (X : XPost) (p : BitVec 64) (s : L3)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes p (L3.toBytes s) ⋆ R) m) :
    Func.wp Γ l3_load_all_body (p, ()) m
      (fun r m' =>
        r.1 = s.a.y.zeroExtend 64 + s.a.b.p.zeroExtend 64 + s.a.b.q +
          s.a.b.r.zeroExtend 64 + s.a.z.zeroExtend 64 + s.x.zeroExtend 64 ∧
        (bytes p (L3.toBytes s) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 1650 in
theorem l3_store_all_safe (Γ : Env) (X : XPost) (p : BitVec 64)
    (y bp : BitVec 8) (bq : BitVec 64) (br : BitVec 8) (z : BitVec 16) (x : BitVec 8)
    (s : L3) (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes p (L3.toBytes s) ⋆ R) m) :
    Func.wp Γ l3_store_all_body (p, y, bp, bq, br, z, x, ()) m
      (fun _ m' =>
        (bytes p (L3.toBytes { s with
          a := { s.a with y := y, b := { s.a.b with p := bp, q := bq, r := br }, z := z },
          x := x }) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 1500 in
theorem l3_of_region_store_to_region (Γ : Env) (X : XPost) (p : BitVec 64)
    (y bp : BitVec 8) (bq : BitVec 64) (br : BitVec 8) (z : BitVec 16) (x : BitVec 8)
    (m : Mem 64) (hm : region p 48 m) :
    Func.wp Γ l3_store_all_body (p, y, bp, bq, br, z, x, ()) m
      (fun _ m' => region p 48 m') X := by
  obtain ⟨s, hs⟩ := L3.of_region hm
  clear hm
  sym =>
  fsteps
  framecalc

fc_budget 900 in
theorem odd_load_all_safe (Γ : Env) (X : XPost) (p : BitVec 64) (s : OddPads)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes p (OddPads.toBytes s) ⋆ R) m) :
    Func.wp Γ odd_load_all_body (p, ()) m
      (fun r m' =>
        r.1 = s.a.zeroExtend 64 + s.b.zeroExtend 64 + s.c.zeroExtend 64 + s.d.zeroExtend 64 ∧
        (bytes p (OddPads.toBytes s) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 1100 in
theorem odd_store_all_safe (Γ : Env) (X : XPost) (p : BitVec 64)
    (a : BitVec 8) (b : BitVec 16) (c : BitVec 32) (d : BitVec 8)
    (s : OddPads) (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes p (OddPads.toBytes s) ⋆ R) m) :
    Func.wp Γ odd_store_all_body (p, a, b, c, d, ()) m
      (fun _ m' =>
        (bytes p (OddPads.toBytes { s with a := a, b := b, c := c, d := d }) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 350 in
/-- 1-field `SingleU16` load with ZERO `dsimp` workaround. -/
theorem single_u16_load_safe (Γ : Env) (X : XPost) (p : BitVec 64) (s : SingleU16)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes p (SingleU16.toBytes s) ⋆ R) m) :
    Func.wp Γ single_u16_load_body (p, ()) m
      (fun r m' => r.1 = s.only ∧ (bytes p (SingleU16.toBytes s) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 450 in
theorem single_u16_store_safe (Γ : Env) (X : XPost) (p : BitVec 64) (v : BitVec 16)
    (s : SingleU16) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (SingleU16.toBytes s) ⋆ R) m) :
    Func.wp Γ single_u16_store_body (p, v, ()) m
      (fun _ m' => (bytes p (SingleU16.toBytes { only := v }) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

/-! ## 2. `KStep` Arm64 assembly (`LDR`/`STR`, `STP`/`LDP`, 32-bit `STR`) on `ArmRec.toBytes` -/

c0_record_bytes! "
typedef struct {
  u64 a;
  u64 b;
  u32 c;
  u32 d;
} ArmRec;
"

example : ArmRec.sizeof = 24 := rfl

def arm_ldr_str_prog : Program := ⸨prog|
  ldr x0, [sp, #8]
  str x0, [sp, #0]
⸩

fc_budget 7500 in
theorem arm_ldr_str_correct [layout : WellFormedLayout arm_ldr_str_prog] (s₀ : MachineData)
    (r : ArmRec) (R : DataMem → Prop)
    (hsp_align : s₀.regs.SP.toBitVec % 16#64 = 0#64)
    (h_mem : (bytes s₀.regs.SP.toBitVec (ArmRec.toBytes r) ⋆ R) s₀.dmem) :
    Eventually (step1 arm_ldr_str_prog.toExecutable)
      (fun s' =>
        s'.1.regs.X0 = UInt64.ofBitVec r.b ∧
        (bytes s₀.regs.SP.toBitVec (ArmRec.toBytes { r with a := r.b }) ⋆ R) s'.1.dmem)
      ⟨s₀, layout.start⟩ := by
  kprologue arm_ldr_str_prog with s₀
  simp only at h_mem hsp_align
  have h_ext64 (x : BitVec 64) : BitVec.extractLsb' 0 64 x = x := by
    ext i hi; simp
  have h_pos8 : (8 : Int64).toInt = 8 := rfl
  have h_pos0 : (0 : Int64).toInt = 0 := rfl
  sym =>
  kstep
  tactic =>
  simp only [h_ext64, hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos8]
  sym =>
  kstep
  kframe
  kstep
  tactic =>
  simp only [h_ext64, hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos0]
  sym =>
  kstep
  kframe
  kstep
  tactic =>
  apply Eventually.done
  have hb : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 r.b.toInt)) = r.b :=
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl r.b
  refine ⟨by simp [hb], ?_⟩
  simp only [hb]
  framecalc

def arm_ldr_only_prog : Program := ⸨prog|
  ldr x1, [sp, #8]
⸩

-- Regression test: `kframe` on a load that closes syntactically still returns a continuation
-- goal whose E-graph has the initial pure hypotheses (`hpq`), so `framecalc` in the same
-- `sym =>` block can alias `p` with `SP` without re-internalising `lctx`.
fc_budget 7000 in
theorem arm_ldr_kframe_preserves_egraph [layout : WellFormedLayout arm_ldr_only_prog]
    (s₀ : MachineData)
    (r : ArmRec) (p : BitVec 64) (R : DataMem → Prop)
    (hpq : p = s₀.regs.SP.toBitVec)
    (hsp_align : s₀.regs.SP.toBitVec % 16#64 = 0#64)
    (h_mem : (bytes s₀.regs.SP.toBitVec (ArmRec.toBytes r) ⋆ R) s₀.dmem) :
    Eventually (step1 arm_ldr_only_prog.toExecutable)
      (fun s' => (bytes p (ArmRec.toBytes r) ⋆ R) s'.1.dmem)
      ⟨s₀, layout.start⟩ := by
  kprologue arm_ldr_only_prog with s₀
  simp only at h_mem hsp_align hpq
  have h_ext64 (x : BitVec 64) : BitVec.extractLsb' 0 64 x = x := by
    ext i hi; simp
  have h_pos8 : (8 : Int64).toInt = 8 := rfl
  sym =>
  kstep
  tactic =>
  simp only [h_ext64, hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos8]
  sym =>
  kstep
  kframe
  kstep
  ftactic => apply Eventually.done
  framecalc

def arm_x0_ldr_str_prog : Program := ⸨prog|
  ldr x1, [x0, #8]
  str x1, [x0, #0]
⸩

-- Regression test: non-SP Arm64 `[x0, #imm]` leaves `BitVec.extractLsb' 0 64 X0.toBitVec` in
-- both target predicates and `Mem.storeInt`; `kframe` + `Addr.peelAddr` + `extractLsb'_zero_self`
-- handle it directly without any manual `simp [ext64_self]` steps.
fc_budget 7500 in
theorem arm_x0_ldr_str_correct [layout : WellFormedLayout arm_x0_ldr_str_prog]
    (s₀ : MachineData)
    (r : ArmRec) (R : DataMem → Prop)
    (h_mem : (Eq (r.At s₀.regs.X0.toBitVec) ⋆ R) s₀.dmem) :
    Eventually (step1 arm_x0_ldr_str_prog.toExecutable)
      (fun s' =>
        s'.1.regs.X1 = UInt64.ofBitVec r.b ∧
        (Eq ({ r with a := r.b }.At s₀.regs.X0.toBitVec) ⋆ R) s'.1.dmem)
      ⟨s₀, layout.start⟩ := by
  kprologue arm_x0_ldr_str_prog with s₀
  simp only at h_mem
  sym =>
  kstep
  kframe
  kstep
  kframe
  kstep
  tactic =>
  apply Eventually.done
  have hb : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 r.b.toInt)) = r.b :=
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl r.b
  refine ⟨by simp [hb], ?_⟩
  simp only [hb]
  framecalc

def arm_stp_ldp_prog : Program := ⸨prog|
  stp x1, x2, [sp, #0]
  ldp x3, x4, [sp, #0]
⸩

fc_budget 9000 in
theorem arm_stp_ldp_correct [layout : WellFormedLayout arm_stp_ldp_prog] (s₀ : MachineData)
    (r : ArmRec) (R : DataMem → Prop)
    (hsp_align : s₀.regs.SP.toBitVec % 16#64 = 0#64)
    (h_mem : (bytes s₀.regs.SP.toBitVec (ArmRec.toBytes r) ⋆ R) s₀.dmem) :
    Eventually (step1 arm_stp_ldp_prog.toExecutable)
      (fun s' =>
        s'.1.regs.X3 = s₀.regs.X1 ∧
        s'.1.regs.X4 = s₀.regs.X2 ∧
        (bytes s₀.regs.SP.toBitVec
          (ArmRec.toBytes { r with a := s₀.regs.X1.toBitVec, b := s₀.regs.X2.toBitVec }) ⋆ R)
          s'.1.dmem)
      ⟨s₀, layout.start⟩ := by
  kprologue arm_stp_ldp_prog with s₀
  simp only at h_mem hsp_align
  have h_ext64 (x : BitVec 64) : BitVec.extractLsb' 0 64 x = x := by
    ext i hi; simp
  have h_pos0 : (0 : Int64).toInt = 0 := rfl
  sym =>
  kstep
  tactic =>
  simp only [h_ext64, hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos0]
  sym =>
  kstep
  kframe
  kstep
  kframe
  kstep
  tactic =>
  simp only [h_ext64, hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos0]
  sym =>
  kstep
  kframe
  kstep
  kframe
  kstep
  tactic =>
  apply Eventually.done
  refine ⟨?_, ?_, ?_⟩
  · show UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 X1.toBitVec.toInt))) = X1
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  · show UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 X2.toBitVec.toInt))) = X2
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  · assumption

def arm_str_w_prog : Program := ⸨prog|
  str w1, [sp, #16]
⸩

fc_budget 7000 in
theorem arm_str_w_correct [layout : WellFormedLayout arm_str_w_prog] (s₀ : MachineData)
    (r : ArmRec) (R : DataMem → Prop)
    (hsp_align : s₀.regs.SP.toBitVec % 16#64 = 0#64)
    (h_mem : (bytes s₀.regs.SP.toBitVec (ArmRec.toBytes r) ⋆ R) s₀.dmem) :
    Eventually (step1 arm_str_w_prog.toExecutable)
      (fun s' =>
        (bytes s₀.regs.SP.toBitVec
          (ArmRec.toBytes { r with c := BitVec.extractLsb' 0 32 s₀.regs.X1.toBitVec }) ⋆ R)
          s'.1.dmem)
      ⟨s₀, layout.start⟩ := by
  kprologue arm_str_w_prog with s₀
  simp only at h_mem hsp_align
  have h_ext64 (x : BitVec 64) : BitVec.extractLsb' 0 64 x = x := by
    ext i hi; simp
  have h_pos16 : (16 : Int64).toInt = 16 := rfl
  sym =>
  kstep
  tactic =>
  simp only [h_ext64, hsp_align, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h_pos16]
  sym =>
  kstep
  kframe
  kstep
  tactic =>
  apply Eventually.done
  framecalc

/-! ## 3. Sub-field byte store & multi-record `bytesMerge` fallback -/

c0_decl_and_record_bytes! subfield_mod "
typedef struct {
  u64 head;
  u32 mid;
  u32 tail;
} SubRec;

typedef struct {
  u64 x;
  u64 y;
} Rec1;

typedef struct {
  u32 u;
  u32 v;
} Rec2;

void store_mid_byte1(u64 p_addr, u8 b) {
  u8 *q = (u8 *)(p_addr + 9ULL);
  *q = b;
}
"

fc_budget 450 in
theorem subfield_byte_store_safe (Γ : Env) (X : XPost) (p : BitVec 64) (b : BitVec 8)
    (s : SubRec) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (SubRec.toBytes s) ⋆ R) m) :
    Func.wp Γ store_mid_byte1_body (p, b, ()) m
      (fun _ m' => (region p 16 ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 550 in
theorem merge_two_records_to_region (p : BitVec 64) (r1 : Rec1) (r2 : Rec2)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (Rec1.toBytes r1) ⋆
      bytes (p + BitVec.ofNat 64 Rec1.sizeof) (Rec2.toBytes r2) ⋆ R) m) :
    (region p (Rec1.sizeof + Rec2.sizeof) ⋆ R) m := by
  dsimp only [Rec1.sizeof, Rec2.sizeof] at hm ⊢
  framecalc

/-! ## 4. Negative error-message checks, mixed-TU filtering, keyword & `_pad0` collision -/

/-- error: c0_record_bytes!: struct 'ZeroFlex': struct 'ZeroFlex' has size 0 -/
#guard_msgs in
c0_record_bytes! [ZeroFlex] "typedef struct { u64 xs[]; } ZeroFlex;"

/-- error: c0_record_bytes!: struct 'BadZeroArr': zero-length array field 'xs' is unsupported -/
#guard_msgs in
c0_record_bytes! [BadZeroArr] "typedef struct { u64 xs[0]; u32 k; } BadZeroArr;"

/-- error: c0_record_bytes!: struct 'MissingRec': struct 'MissingRec' not found -/
#guard_msgs in
c0_record_bytes! [MissingRec] "typedef struct { u64 a; } PresentRec;"

/-- error: c0_header_record_bytes!: unknown C0 header 'nonexistent.h' -/
#guard_msgs in
c0_header_record_bytes! "nonexistent.h"

-- Mixed TU without filter: emits `OkUnion`, `HasUnion`, `HasArr`, `Good`; skips 0-size `ZeroFlex`.
c0_record_bytes! "
typedef struct { u64 xs[]; } ZeroFlex;
typedef union { u64 a; u32 b; } OkUnion;
typedef struct { union { u64 a; u32 b; } u; } HasUnion;
typedef struct { u64 xs[4]; } HasArr;
typedef struct { u64 k; u32 v; } Good;
"

example : OkUnion.sizeof = 8 := rfl
example : HasUnion.sizeof = 8 := rfl
example : HasArr.sizeof = 32 := rfl
example : Good.sizeof = 16 := rfl

theorem ok_union_inj {u₁ u₂ : OkUnion} (h : OkUnion.toBytes u₁ = OkUnion.toBytes u₂) : u₁ = u₂ :=
  OkUnion.toBytes_inj h

theorem has_arr_inj {s₁ s₂ : HasArr} (h : HasArr.toBytes s₁ = HasArr.toBytes s₂) : s₁ = s₂ :=
  HasArr.toBytes_inj h

theorem good_inj {s₁ s₂ : Good} (h : Good.toBytes s₁ = Good.toBytes s₂) : s₁ = s₂ :=
  Good.toBytes_inj h

-- C fields named after Lean reserved keywords (`type`, `match`, `in`, `where`, `def`, `end`).
c0_record_bytes! "
typedef struct {
  u32 type;
  u32 match;
  u64 in;
  u16 where;
  u8 def;
  u8 end;
} KwRec;
"

example : KwRec.sizeof = 24 := rfl

theorem kwrec_inj {s₁ s₂ : KwRec} (h : KwRec.toBytes s₁ = KwRec.toBytes s₂) : s₁ = s₂ :=
  KwRec.toBytes_inj h

-- User-field `_pad0` collision avoidance: real C field `_pad0` + alignment gap gets `_pad1`.
c0_decl_and_record_bytes! pad_collision_mod "
typedef struct {
  u8 _pad0;
  u64 val;
} UserPad0Rec;

u64 user_pad0_read(u64 p_addr) {
  UserPad0Rec *p = (UserPad0Rec *)p_addr;
  return (u64)p->_pad0 + p->val;
}
"

example : UserPad0Rec.sizeof = 16 := rfl
example (s : UserPad0Rec) : BitVec 8 := s._pad0
example (s : UserPad0Rec) : BitVec 56 := s._pad1
example (s : UserPad0Rec) : BitVec 64 := s.val

fc_budget 550 in
theorem user_pad0_read_safe (Γ : Env) (X : XPost) (p : BitVec 64) (s : UserPad0Rec)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes p (UserPad0Rec.toBytes s) ⋆ R) m) :
    Func.wp Γ user_pad0_read_body (p, ()) m
      (fun r m' => r.1 = s._pad0.zeroExtend 64 + s.val ∧
        (bytes p (UserPad0Rec.toBytes s) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

/-! ## 5. Cross-module `public section` import (`PubPair` from `RecordBytesTest`) -/

open FCRecordBytesTest in
example : PubPair.sizeof = 16 := rfl

open FCRecordBytesTest in
example (p : PubPair) (v : BitVec 64) : PubPair.set_fst p v = { p with fst := v } := rfl

open FCRecordBytesTest in
fc_budget 650 in
theorem cross_module_pubpair_slice_and_region (addr : BitVec 64) (p : PubPair)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes addr (PubPair.toBytes p) ⋆ R) m) :
    (∃ F : Mem 64 → Prop, (cell (t := i64) addr p.fst ⋆ F) m) ∧
      (region addr 16 ⋆ R) m := by
  constructor
  · framecalc
  · framecalc

open FCRecordBytesTest in
fc_budget 200 in
theorem cross_module_pubpair_set_fst_eq (addr : BitVec 64) (p : PubPair) (v : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes addr (PubPair.toBytes (PubPair.set_fst p v)) ⋆ R) m) :
    (bytes addr (PubPair.toBytes { p with fst := v }) ⋆ R) m := by
  framecalc

open FCRecordBytesTest in
theorem cross_module_pubpair_unfold_toBytes (p : PubPair) :
    (PubPair.toBytes p).length = 16 := by
  unfold PubPair.toBytes
  simp [Int.toBytes_length]

open FCRecordBytesTest in
theorem cross_module_pubpair_unfold_fromBytes (bs : List UInt8) :
    (PubPair.fromBytes bs).fst = BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) := by
  unfold PubPair.fromBytes
  rfl

/-! ## 6. Code-review regression tests (forward/dup typedefs, nested 1-field, existing non-bytes) -/

c0_decl_and_record_bytes! fwd_and_one_mod "
typedef struct FwdNode FwdNode;
struct FwdNode { u64 k; u32 v; };

typedef struct FwdTag_s FwdTag;
struct FwdTag_s { u64 x; u32 y; };

struct DupS { u64 a; u64 b; };
typedef struct DupS DupA;
typedef struct DupS DupB;

typedef struct { u64 x; } OneField;
typedef struct { OneField a; } WrapOne;
typedef struct { OneField a; u64 b; } OuterOne;

u64 fwd_load(u64 p_addr) {
  FwdNode *p = (FwdNode *)p_addr;
  return p->k + (u64)p->v;
}

void fwd_store(u64 p_addr, u64 k, u32 v) {
  FwdNode *p = (FwdNode *)p_addr;
  p->k = k;
  p->v = v;
}

u64 wrap_one_load(u64 p_addr) {
  WrapOne *p = (WrapOne *)p_addr;
  return p->a.x;
}

void wrap_one_store(u64 p_addr, u64 v) {
  WrapOne *p = (WrapOne *)p_addr;
  p->a.x = v;
}

u64 outer_one_load(u64 p_addr) {
  OuterOne *p = (OuterOne *)p_addr;
  return p->a.x + p->b;
}

void outer_one_store(u64 p_addr, u64 x, u64 b) {
  OuterOne *p = (OuterOne *)p_addr;
  p->a.x = x;
  p->b = b;
}
"

example : FwdNode.sizeof = 16 := rfl
example (s : FwdNode) : BitVec 64 := s.k
example (s : FwdNode) : BitVec 32 := s.v
example : FwdTag.sizeof = 16 := rfl
example (s : FwdTag) : BitVec 64 := s.x
example (s : FwdTag) : BitVec 32 := s.y
example : DupA.sizeof = 16 := rfl
example (s : DupA) : BitVec 64 := s.a
example : WrapOne.sizeof = 8 := rfl
example : OuterOne.sizeof = 16 := rfl

-- Filter using typedef alias `[DupB2]` resolves to canonical `DupA2` without duplicates.
c0_record_bytes! [DupB2] "
struct DupS2 { u64 a; u64 b; };
typedef struct DupS2 DupA2;
typedef struct DupS2 DupB2;
"

example : DupA2.sizeof = 16 := rfl
example (s : DupA2) : BitVec 64 := s.b

-- Existing Lean struct without `toBytes` produces a clear error instead of a late failure.
structure NoBytesDep where
  x : BitVec 64

/-- error: c0_record_bytes!: existing 'NoBytesDep' has no 'toBytes' helper (cannot reuse) -/
#guard_msgs in
c0_record_bytes! [WrapNoBytes] "
typedef struct { u64 x; } NoBytesDep;
typedef struct { NoBytesDep d; u64 y; } WrapNoBytes;
"

fc_budget 550 in
theorem fwd_load_safe (Γ : Env) (X : XPost) (p : BitVec 64) (s : FwdNode)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes p (FwdNode.toBytes s) ⋆ R) m) :
    Func.wp Γ fwd_load_body (p, ()) m
      (fun r m' => r.1 = s.k + s.v.zeroExtend 64 ∧ (bytes p (FwdNode.toBytes s) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 650 in
theorem fwd_store_safe (Γ : Env) (X : XPost) (p : BitVec 64) (k : BitVec 64) (v : BitVec 32)
    (s : FwdNode) (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes p (FwdNode.toBytes s) ⋆ R) m) :
    Func.wp Γ fwd_store_body (p, k, v, ()) m
      (fun _ m' => (bytes p (FwdNode.toBytes { s with k := k, v := v }) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 400 in
/-- Nested 1-field wrapper `WrapOne` load with ZERO `dsimp`. -/
theorem wrap_one_load_safe (Γ : Env) (X : XPost) (p : BitVec 64) (s : WrapOne)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes p (WrapOne.toBytes s) ⋆ R) m) :
    Func.wp Γ wrap_one_load_body (p, ()) m
      (fun r m' => r.1 = s.a.x ∧ (bytes p (WrapOne.toBytes s) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 450 in
/-- Nested 1-field wrapper `WrapOne` store with ZERO `dsimp`. -/
theorem wrap_one_store_safe (Γ : Env) (X : XPost) (p : BitVec 64) (v : BitVec 64)
    (s : WrapOne) (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes p (WrapOne.toBytes s) ⋆ R) m) :
    Func.wp Γ wrap_one_store_body (p, v, ()) m
      (fun _ m' => (bytes p (WrapOne.toBytes { a := { x := v } }) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 550 in
theorem outer_one_load_safe (Γ : Env) (X : XPost) (p : BitVec 64) (s : OuterOne)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes p (OuterOne.toBytes s) ⋆ R) m) :
    Func.wp Γ outer_one_load_body (p, ()) m
      (fun r m' => r.1 = s.a.x + s.b ∧ (bytes p (OuterOne.toBytes s) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 650 in
theorem outer_one_store_safe (Γ : Env) (X : XPost) (p : BitVec 64) (x b : BitVec 64)
    (s : OuterOne) (R : Mem 64 → Prop) (m : Mem 64) (hm : (bytes p (OuterOne.toBytes s) ⋆ R) m) :
    Func.wp Γ outer_one_store_body (p, x, b, ()) m
      (fun _ m' => (bytes p (OuterOne.toBytes { a := { x := x }, b := b }) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 400 in
/-- Cross-module `public section` `Eq (p.At a)` spelling for `PubPair` imported from
`RecordBytesTest`. -/
theorem cross_module_pubpair_At_slice (a : BitVec 64) (p : FCRecordBytesTest.PubPair)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (p.At a) ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (cell (t := i32) (a + 8) p.snd ⋆ F) m := by
  framecalc

/-! ## 7. Axiom audit (standard axioms only, zero `sorryAx`) -/

#eval Lean.collectAxioms ``l1_roundtrip
#eval Lean.collectAxioms ``l1_bytes_rt
#eval Lean.collectAxioms ``l1_inj
#eval Lean.collectAxioms ``l2_roundtrip
#eval Lean.collectAxioms ``l2_bytes_rt
#eval Lean.collectAxioms ``l2_inj
#eval Lean.collectAxioms ``l3_roundtrip
#eval Lean.collectAxioms ``l3_bytes_rt
#eval Lean.collectAxioms ``l3_inj
#eval Lean.collectAxioms ``odd_roundtrip
#eval Lean.collectAxioms ``odd_bytes_rt
#eval Lean.collectAxioms ``odd_inj
#eval Lean.collectAxioms ``single_u16_roundtrip
#eval Lean.collectAxioms ``single_u16_bytes_rt
#eval Lean.collectAxioms ``single_u16_inj
#eval Lean.collectAxioms ``l3_carve_l2
#eval Lean.collectAxioms ``l3_carve_l1
#eval Lean.collectAxioms ``l3_load_all_safe
#eval Lean.collectAxioms ``l3_store_all_safe
#eval Lean.collectAxioms ``l3_of_region_store_to_region
#eval Lean.collectAxioms ``odd_load_all_safe
#eval Lean.collectAxioms ``odd_store_all_safe
#eval Lean.collectAxioms ``single_u16_load_safe
#eval Lean.collectAxioms ``single_u16_store_safe
#eval Lean.collectAxioms ``arm_ldr_str_correct
#eval Lean.collectAxioms ``arm_ldr_kframe_preserves_egraph
#eval Lean.collectAxioms ``arm_x0_ldr_str_correct
#eval Lean.collectAxioms ``arm_stp_ldp_correct
#eval Lean.collectAxioms ``arm_str_w_correct
#eval Lean.collectAxioms ``subfield_byte_store_safe
#eval Lean.collectAxioms ``merge_two_records_to_region
#eval Lean.collectAxioms ``good_inj
#eval Lean.collectAxioms ``kwrec_inj
#eval Lean.collectAxioms ``user_pad0_read_safe
#eval Lean.collectAxioms ``cross_module_pubpair_slice_and_region
#eval Lean.collectAxioms ``cross_module_pubpair_set_fst_eq
#eval Lean.collectAxioms ``cross_module_pubpair_unfold_toBytes
#eval Lean.collectAxioms ``cross_module_pubpair_unfold_fromBytes
#eval Lean.collectAxioms ``fwd_load_safe
#eval Lean.collectAxioms ``fwd_store_safe
#eval Lean.collectAxioms ``wrap_one_load_safe
#eval Lean.collectAxioms ``wrap_one_store_safe
#eval Lean.collectAxioms ``outer_one_load_safe
#eval Lean.collectAxioms ``outer_one_store_safe
#eval Lean.collectAxioms ``cross_module_pubpair_At_slice

end FCRecordEdgeKStepTest
