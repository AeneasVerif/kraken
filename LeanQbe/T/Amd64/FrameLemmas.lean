module

public import LeanQbe.T.Amd64.Frame
public import LeanQbe.T.AbiLemmas
import Kraken.X64.Parser

/-!
# SysV x64 Frame Verification

Proves `x64FrameSpec : FrameTarget x64Mach x64Frame x64CondReads`, `NoLab` invariants for all
frame/call/ABI snippets, and `ParserChecks` against `Kraken.X64.Parser`.
All frame and slot proofs hold unconditionally up to `frameSize ns + 8 ≤ 2 ^ 64` (using `movabs`
+ register/indexed addressing when offsets reach `2 ^ 31`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

open Std Std.ExtHashMap

/-! ## 1. Frame size arithmetic and address helpers -/

theorem x64FrameSize_ge (ns : Nat) : 8 * ns ≤ x64FrameSize ns := by
  dsimp only [x64FrameSize]; split <;> omega

theorem x64FrameSize_mod (ns : Nat) : x64FrameSize ns % 16 = 8 := by
  dsimp only [x64FrameSize]
  rcases Nat.mod_two_eq_zero_or_one ns with h | h <;> simp [h] <;> omega

@[t_step_simp]
theorem x64AtSpR10_interp [Labels] (regs : Reg64s) (p : Std.Rco Int64) :
    (@AddrExpr.interp _ ⟨.W64⟩ x64AtSpR10 regs p).zeroExtend 64 =
      regs.get64 .rsp + regs.get64 .r10 := by
  simp only [AddrExpr.interp, BitVec.toAddressSize, BitVec.take, Width.bytes, ConstExpr.interp,
    Int64.toInt_zero, Int.add_zero, BitVec.signed, BitVec.extractLsb'_eq_self,
    BitVec.zeroExtend, BitVec.setWidth_eq]
  rw [show (↑(1 : Nat) : Int) = 1 from rfl, Int.mul_one]
  exact ofInt_toInt_add (regs.get64 .rsp) (regs.get64 .r10)

@[t_step_simp]
theorem x64AtSp_interp [Labels] (regs : Reg64s) (off : Int64) (p : Std.Rco Int64) :
    (@AddrExpr.interp _ ⟨.W64⟩ (x64AtSp off) regs p).zeroExtend 64 =
      regs.get64 .rsp + off.toBitVec := by
  rw [AddrExpr.interp_base_disp]
  simp [BitVec.zeroExtend, BitVec.setWidth_eq]

/-! ## 2. `Program.wp` to `x64Mach.FallsTo` bridge & single-directive step lemmas -/

private theorem fallsTo_of_wp {h : Host} {k : Nat} {c : List Directive}
    {gClob : List Reg64} {fClob : FlagMask} {s : MachineData}
    {Q : MachineData → Prop} {post : MachineState → Prop}
    (hwp : @Program.wp h c (fun s' => Q s' ∧ x64Mach.Frame x64CondReads s s' gClob [] fClob)
      (fun _ _ => False) s) :
    x64Mach.FallsTo x64CondReads h k c gClob [] fClob s Q post := by
  letI := h
  intro hc hk
  exact Program.wp.eventually hwp hc
    (fun s' ⟨hq, hfr⟩ => hk s' hq hfr) (fun _ _ hf => False.elim hf)

private theorem frame_upd_regs {s s' : MachineData} {gClob : List Reg64} {fClob : FlagMask}
    (hkeep : ∀ r, r ∉ gClob → s'.regs.get64 r = s.regs.get64 r)
    (hvec : s'.zmms = s.zmms)
    (hflg : fClob = maskAll ∨ s'.status = s.status) :
    x64Mach.Frame x64CondReads s s' gClob [] fClob := by
  refine ⟨hkeep, fun vr _ => by simp [hvec], ?_⟩
  rcases hflg with rfl | hst
  · intro cc hdisj
    cases cc <;> (
      dsimp only [FlagMask.disjoint, x64CondReads, maskAll, maskOF, maskCF, maskZF, maskSF,
        maskPF] at hdisj
      exact absurd hdisj (by decide))
  · intro cc _; simp [hst]

private theorem x64SubSpD_fallsTo (c : Int64) (s : MachineData) :
    Directive.FallsTo (x64SubSpD c) s
      (fun s' => s'.regs = s.regs.set64 .rsp (s.regs.get64 .rsp - c.toBitVec) ∧
        s'.zmms = s.zmms ∧ s'.dmem = s.dmem) := by
  intro _ p next jmp P hk
  dsimp only [x64SubSpD]; simp only [t_step_simp]
  exact hk _ ⟨rfl, rfl, rfl⟩

private theorem x64AddSpD_fallsTo (c : Int64) (s : MachineData) :
    Directive.FallsTo (x64AddSpD c) s
      (fun s' => s'.regs = s.regs.set64 .rsp (s.regs.get64 .rsp + c.toBitVec) ∧
        s'.zmms = s.zmms ∧ s'.dmem = s.dmem) := by
  intro _ p next jmp P hk
  dsimp only [x64AddSpD]; simp only [t_step_simp, BitVec.add_comm]
  exact hk _ ⟨rfl, rfl, rfl⟩

private theorem x64MoviD_fallsTo (rd : Reg64) (c : BitVec 64) (s : MachineData) :
    Directive.FallsTo (x64MoviD rd c) s
      (fun s' => s' = { s with regs := s.regs.set64 rd c }) := by
  intro _ p next jmp P hk
  dsimp only [x64MoviD]; simp only [t_step_simp, Int64.toBitVec_ofBitVec, BitVec.truncate]
  rw [BitVec.setWidth_eq]
  exact hk _ rfl

private theorem x64SubSpR10_fallsTo (s : MachineData) :
    Directive.FallsTo (ins (.sub (.reg (q .rsp)) (.reg (q .r10)))) s
      (fun s' => s'.regs = s.regs.set64 .rsp (s.regs.get64 .rsp - s.regs.get64 .r10) ∧
        s'.zmms = s.zmms ∧ s'.dmem = s.dmem) := by
  intro _ p next jmp P hk
  simp only [t_step_simp]
  exact hk _ ⟨rfl, rfl, rfl⟩

private theorem x64AddSpR10_fallsTo (s : MachineData) :
    Directive.FallsTo (ins (.add (.reg (q .rsp)) (.reg (q .r10)))) s
      (fun s' => s'.regs = s.regs.set64 .rsp (s.regs.get64 .rsp + s.regs.get64 .r10) ∧
        s'.zmms = s.zmms ∧ s'.dmem = s.dmem) := by
  intro _ p next jmp P hk
  simp only [t_step_simp]
  exact hk _ ⟨by rw [BitVec.add_comm], rfl, rfl⟩

private theorem x64StAddr_fallsTo (r : Reg64) (addr : AddrExpr) (a : BitVec 64)
    {R : Mem 64 → Prop} (s : MachineData)
    (haddr : ∀ [Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hmem : (region a 8 ⋆ R) s.dmem) :
    Directive.FallsTo (ins (.mov (.mem addr) (.reg (q r)))) s
      (fun s' => s'.regs = s.regs ∧ s'.zmms = s.zmms ∧ s'.status = s.status ∧
        (cell64 a (s.regs.get64 r) ⋆ R) s'.dmem) := by
  obtain ⟨bs, hl, hbs⟩ := region_sep_elim hmem
  intro _ p next jmp P hk
  simp only [t_step_simp, haddr p]
  rw [store_All_of_sep _ _ .W64 _ _ _ bs R hbs hl]
  exact hk _ ⟨rfl, rfl, rfl, Mem.storeInt_sep _ 8 bs R s.dmem ⟨hbs, hl⟩ (s.regs.get64 r).toInt⟩

private theorem x64LdAddr_fallsTo (rd : Reg64) (addr : AddrExpr) (a v : BitVec 64)
    {R : Mem 64 → Prop} (s : MachineData)
    (haddr : ∀ [Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hmem : (cell64 a v ⋆ R) s.dmem) :
    Directive.FallsTo (ins (.mov (.reg (q rd)) (.mem addr))) s
      (fun s' => s' = { s with regs := s.regs.set64 rd v }) := by
  intro _ p next jmp P hk
  simp only [t_step_simp, haddr p]
  rw [load_All_of_sep _ _ .W64 _ _ (Int.toBytes 8 v.toInt) R hmem (Int.toBytes_length _ _)]
  have hv : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v.toInt)) = v :=
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl v
  simp only [hv]
  exact hk _ rfl

private theorem x64PushD_fallsTo (r : Reg64) {R : Mem 64 → Prop} (s : MachineData)
    (hmem : (region (s.regs.get64 .rsp - 8#64) 8 ⋆ R) s.dmem) :
    Directive.FallsTo (x64PushD r) s
      (fun s' => s'.regs = s.regs.set64 .rsp (s.regs.get64 .rsp - 8#64) ∧
        s'.zmms = s.zmms ∧ s'.status = s.status ∧
        (cell64 (s.regs.get64 .rsp - 8#64) (s.regs.get64 r) ⋆ R) s'.dmem) := by
  obtain ⟨bs, hl, hbs⟩ := region_sep_elim hmem
  intro _ p next jmp P hk
  dsimp only [x64PushD, x64PushI]
  simp only [t_step_simp, Width.bytesv, Width.bytes, Width.bits]
  rw [store_All_of_sep { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8#64) } _
    .W64 _ _ _ bs R hbs hl]
  exact hk _ ⟨rfl, rfl, rfl,
    Mem.storeInt_sep _ 8 bs R s.dmem ⟨hbs, hl⟩ (s.regs.get64 r).toInt⟩

private theorem x64PopD_fallsTo (r : Reg64) (v : BitVec 64) {R : Mem 64 → Prop} (s : MachineData)
    (hne : r ≠ .rsp)
    (hmem : (cell64 (s.regs.get64 .rsp) v ⋆ R) s.dmem) :
    Directive.FallsTo (x64PopD r) s
      (fun s' => s'.regs = (s.regs.set64 .rsp (s.regs.get64 .rsp + 8#64)).set64 r v ∧
        s'.zmms = s.zmms ∧ s'.status = s.status ∧ s'.dmem = s.dmem) := by
  have _ := hne
  intro _ p next jmp P hk
  dsimp only [x64PopD, x64PopI]
  simp only [t_step_simp, Width.bytesv, Width.bytes, Width.bits]
  rw [load_All_of_sep _ _ .W64 _ _ (Int.toBytes 8 v.toInt) R hmem (Int.toBytes_length _ _)]
  have hv : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v.toInt)) = v :=
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl v
  simp only [hv]
  exact hk _ ⟨rfl, rfl, rfl, rfl⟩

private theorem bv64_sub_add_left (x : BitVec 64) (a b : Nat) :
    x - BitVec.ofNat 64 (a + b) + BitVec.ofNat 64 a = x - BitVec.ofNat 64 b := by
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 a), ← BitVec.sub_sub,
    BitVec.sub_add_cancel]

private theorem bv64_sub_sub_ofNat (x : BitVec 64) (a b : Nat) :
    x - BitVec.ofNat 64 a - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add, BitVec.sub_sub]

private theorem bv64_add_add_ofNat (x : BitVec 64) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem x64SubSpRem_wp [Host] (rem : Nat) (s : MachineData) :
    Program.wp (emitClean (x64SubSpRemIns rem))
      (fun s' => s'.regs.get64 .rsp = s.regs.get64 .rsp - BitVec.ofNat 64 rem ∧
        (∀ r, r ≠ .rsp → r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        s'.zmms = s.zmms ∧ s'.dmem = s.dmem) (fun _ _ => False) s := by
  dsimp only [x64SubSpRemIns]
  by_cases h0 : (rem == 0) = true
  · have hrem0 : rem = 0 := by simpa using h0
    subst hrem0
    simp only [beq_self_eq_true, ↓reduceIte, emitClean, List.map_nil]
    exact _root_.Program.wp_nil ⟨by simp, fun _ _ _ => rfl, rfl, rfl⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, emitClean_ite]
    split
    · refine Program.wp.mono (Directive.FallsTo.wp (x64SubSpD_fallsTo (Int64.ofNat rem) s)) ?_
      rintro s' ⟨hregs, hzmms, hdmem⟩
      refine ⟨by rw [hregs, Reg64s.get64_set64_same]; rfl, fun r hr _ => ?_, hzmms, hdmem⟩
      rw [hregs, Reg64s.get64_set64_of_ne _ _ _ _ hr.symm]
    · refine Program.wp.cons
        (Directive.FallsTo.wp (x64MoviD_fallsTo .r10 (BitVec.ofNat 64 rem) s)) ?_
      rintro s₁ rfl
      refine Program.wp.mono
        (Directive.FallsTo.wp (x64SubSpR10_fallsTo { s with regs := s.regs.set64 .r10 _ })) ?_
      rintro s' ⟨hregs, hzmms, hdmem⟩
      have hrsp1 : (s.regs.set64 .r10 (BitVec.ofNat 64 rem)).get64 .rsp = s.regs.get64 .rsp :=
        Reg64s.get64_set64_of_ne _ _ _ _ (by decide)
      have hr10 : (s.regs.set64 .r10 (BitVec.ofNat 64 rem)).get64 .r10 = BitVec.ofNat 64 rem :=
        Reg64s.get64_set64_same _ _ _
      refine ⟨by rw [hregs, Reg64s.get64_set64_same, hrsp1, hr10], fun r hr1 hr2 => ?_,
        hzmms, hdmem⟩
      rw [hregs, Reg64s.get64_set64_of_ne _ _ _ _ hr1.symm,
        Reg64s.get64_set64_of_ne _ _ _ _ hr2.symm]

private theorem x64AddSpRem_wp [Host] (rem : Nat) (s : MachineData) :
    Program.wp (emitClean (x64AddSpRemIns rem))
      (fun s' => s'.regs.get64 .rsp = s.regs.get64 .rsp + BitVec.ofNat 64 rem ∧
        (∀ r, r ≠ .rsp → r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
        s'.zmms = s.zmms ∧ s'.dmem = s.dmem) (fun _ _ => False) s := by
  dsimp only [x64AddSpRemIns]
  by_cases h0 : (rem == 0) = true
  · have hrem0 : rem = 0 := by simpa using h0
    subst hrem0
    simp only [beq_self_eq_true, ↓reduceIte, emitClean, List.map_nil]
    exact _root_.Program.wp_nil ⟨by simp, fun _ _ _ => rfl, rfl, rfl⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, emitClean_ite]
    split
    · refine Program.wp.mono (Directive.FallsTo.wp (x64AddSpD_fallsTo (Int64.ofNat rem) s)) ?_
      rintro s' ⟨hregs, hzmms, hdmem⟩
      refine ⟨by rw [hregs, Reg64s.get64_set64_same]; rfl, fun r hr _ => ?_, hzmms, hdmem⟩
      rw [hregs, Reg64s.get64_set64_of_ne _ _ _ _ hr.symm]
    · refine Program.wp.cons
        (Directive.FallsTo.wp (x64MoviD_fallsTo .r10 (BitVec.ofNat 64 rem) s)) ?_
      rintro s₁ rfl
      refine Program.wp.mono
        (Directive.FallsTo.wp (x64AddSpR10_fallsTo { s with regs := s.regs.set64 .r10 _ })) ?_
      rintro s' ⟨hregs, hzmms, hdmem⟩
      have hrsp1 : (s.regs.set64 .r10 (BitVec.ofNat 64 rem)).get64 .rsp = s.regs.get64 .rsp :=
        Reg64s.get64_set64_of_ne _ _ _ _ (by decide)
      have hr10 : (s.regs.set64 .r10 (BitVec.ofNat 64 rem)).get64 .r10 = BitVec.ofNat 64 rem :=
        Reg64s.get64_set64_same _ _ _
      refine ⟨by rw [hregs, Reg64s.get64_set64_same, hrsp1, hr10], fun r hr1 hr2 => ?_,
        hzmms, hdmem⟩
      rw [hregs, Reg64s.get64_set64_of_ne _ _ _ _ hr1.symm,
        Reg64s.get64_set64_of_ne _ _ _ _ hr2.symm]

private theorem x64PushList_wp [Host] :
    ∀ (rs : List Reg64) (s : MachineData) (R : Mem 64 → Prop),
      (∀ r ∈ rs, r ≠ .rsp) →
      8 * rs.length ≤ 2 ^ 64 →
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (8 * rs.length)) (8 * rs.length) ⋆ R) s.dmem →
      Program.wp (emitClean (rs.map x64PushI))
        (fun s' => s'.regs.get64 .rsp = s.regs.get64 .rsp - BitVec.ofNat 64 (8 * rs.length) ∧
          (∀ r, r ≠ .rsp → s'.regs.get64 r = s.regs.get64 r) ∧
          s'.zmms = s.zmms ∧
          (array64 (s.regs.get64 .rsp - BitVec.ofNat 64 (8 * rs.length))
            (rs.reverse.map s.regs.get64) ⋆ R) s'.dmem)
        (fun _ _ => False) s
  | [], s, R, _, _, hmem => by
    simp only [List.map_nil, emitClean, List.length_nil, Nat.mul_zero,
      BitVec.sub_zero, region_zero, emp_sep, List.reverse_nil, array64_nil] at hmem ⊢
    exact _root_.Program.wp_nil ⟨rfl, fun _ _ => rfl, rfl, hmem⟩
  | r :: rs, s, R, hne, hlen, hmem => by
    have hrs_ne : ∀ x ∈ rs, x ≠ .rsp := fun x hx => hne x (List.mem_cons_of_mem _ hx)
    have hsum : 8 * (r :: rs).length = 8 * rs.length + 8 := by simp [Nat.mul_succ]
    have hsp : region (s.regs.get64 .rsp - BitVec.ofNat 64 (8 * (r :: rs).length))
        (8 * (r :: rs).length) =
        (region (s.regs.get64 .rsp - BitVec.ofNat 64 (8 * (r :: rs).length)) (8 * rs.length) ⋆
          region (s.regs.get64 .rsp - 8#64) 8) := by
      rw [hsum, region_split (by simp at hlen; omega)]
      congr 2
      exact bv64_sub_add_left (s.regs.get64 .rsp) (8 * rs.length) 8
    rw [hsp] at hmem
    have hmem1 : (region (s.regs.get64 .rsp - 8#64) 8 ⋆
        (region (s.regs.get64 .rsp - BitVec.ofNat 64 (8 * (r :: rs).length)) (8 * rs.length) ⋆ R))
        s.dmem := sep_cast hmem (by ac_rfl)
    simp only [List.map_cons, emitClean]
    refine Program.wp.cons (Directive.FallsTo.wp (x64PushD_fallsTo r s hmem1)) ?_
    rintro s1 ⟨hregs1, hzmms1, _, hm1⟩
    have hrsp1 : s1.regs.get64 .rsp = s.regs.get64 .rsp - 8#64 := by
      rw [hregs1, Reg64s.get64_set64_same]
    have haddr : s1.regs.get64 .rsp - BitVec.ofNat 64 (8 * rs.length) =
        s.regs.get64 .rsp - BitVec.ofNat 64 (8 * (r :: rs).length) := by
      rw [hrsp1, hsum, Nat.add_comm]
      exact bv64_sub_sub_ofNat (s.regs.get64 .rsp) 8 (8 * rs.length)
    have hm1' : (region (s1.regs.get64 .rsp - BitVec.ofNat 64 (8 * rs.length)) (8 * rs.length) ⋆
        (cell64 (s.regs.get64 .rsp - 8#64) (s.regs.get64 r) ⋆ R)) s1.dmem := by
      rw [haddr]; exact sep_cast hm1 (by ac_rfl)
    refine Program.wp.mono (x64PushList_wp rs s1 _ hrs_ne (by simp at hlen; omega) hm1') ?_
    rintro s2 ⟨hrsp2, hk2, hzmms2, hm2⟩
    have hmap : rs.reverse.map s1.regs.get64 = rs.reverse.map s.regs.get64 :=
      List.map_congr_left fun x hx => by
        rw [hregs1, Reg64s.get64_set64_of_ne _ _ _ _ (hrs_ne x (List.mem_reverse.mp hx)).symm]
    rw [haddr, hmap] at hm2
    have harr : array64 (s.regs.get64 .rsp - BitVec.ofNat 64 (8 * (r :: rs).length))
        ((r :: rs).reverse.map s.regs.get64) =
        (array64 (s.regs.get64 .rsp - BitVec.ofNat 64 (8 * (r :: rs).length))
          (rs.reverse.map s.regs.get64) ⋆
          cell64 (s.regs.get64 .rsp - 8#64) (s.regs.get64 r)) := by
      simp only [List.reverse_cons, List.map_append, List.map_singleton, array64_append,
        array64_cons, array64_nil, sep_emp, List.length_map, List.length_reverse]
      congr 2
      rw [hsum]
      exact bv64_sub_add_left (s.regs.get64 .rsp) (8 * rs.length) 8
    refine ⟨by rw [hrsp2, haddr], fun x hx => ?_, hzmms2.trans hzmms1, ?_⟩
    · rw [hk2 x hx, hregs1, Reg64s.get64_set64_of_ne _ _ _ _ hx.symm]
    · rw [harr]; exact sep_cast hm2 (by ac_rfl)

private theorem x64PopList_wp [Host] (s₀ : MachineData) :
    ∀ (rs : List Reg64) (s : MachineData) (R : Mem 64 → Prop),
      rs.Nodup → (∀ r ∈ rs, r ≠ .rsp) →
      (array64 (s.regs.get64 .rsp) (rs.map s₀.regs.get64) ⋆ R) s.dmem →
      Program.wp (emitClean (rs.map x64PopI))
        (fun s' => s'.regs.get64 .rsp = s.regs.get64 .rsp + BitVec.ofNat 64 (8 * rs.length) ∧
          (∀ r ∈ rs, s'.regs.get64 r = s₀.regs.get64 r) ∧
          (∀ r, r ≠ .rsp → r ∉ rs → s'.regs.get64 r = s.regs.get64 r) ∧
          s'.zmms = s.zmms ∧ s'.dmem = s.dmem)
        (fun _ _ => False) s
  | [], s, R, _, _, _ => by
    simp only [List.map_nil, emitClean, List.length_nil, Nat.mul_zero, BitVec.add_zero]
    exact _root_.Program.wp_nil ⟨rfl, (fun _ h => nomatch h), fun _ _ _ => rfl, rfl, rfl⟩
  | r :: rs, s, R, hnd, hne, hmem => by
    obtain ⟨hr_notin, hrs_nd⟩ := List.nodup_cons.mp hnd
    have hr_ne : r ≠ .rsp := hne r List.mem_cons_self
    have hrs_ne : ∀ x ∈ rs, x ≠ .rsp := fun x hx => hne x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, array64_cons] at hmem
    have hmem1 : (cell64 (s.regs.get64 .rsp) (s₀.regs.get64 r) ⋆
        (array64 (s.regs.get64 .rsp + 8#64) (rs.map s₀.regs.get64) ⋆ R)) s.dmem := by
      rw [sep_assoc] at hmem; exact hmem
    simp only [List.map_cons, emitClean]
    refine Program.wp.cons
      (Directive.FallsTo.wp (x64PopD_fallsTo r (s₀.regs.get64 r) s hr_ne hmem1)) ?_
    rintro s1 ⟨hregs1, hzmms1, _, hdmem1⟩
    have hrsp1 : s1.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 := by
      rw [hregs1, Reg64s.get64_set64_of_ne _ _ _ _ hr_ne, Reg64s.get64_set64_same]
    have hm1' : (array64 (s1.regs.get64 .rsp) (rs.map s₀.regs.get64) ⋆
        (cell64 (s.regs.get64 .rsp) (s₀.regs.get64 r) ⋆ R)) s1.dmem := by
      rw [hrsp1, hdmem1]; exact sep_cast hmem1 (by ac_rfl)
    refine Program.wp.mono (x64PopList_wp s₀ rs s1 _ hrs_nd hrs_ne hm1') ?_
    rintro s2 ⟨hrsp2, hrest2, hk2, hzmms2, hdmem2⟩
    refine ⟨?_, ?_, ?_, hzmms2.trans hzmms1, hdmem2.trans hdmem1⟩
    · rw [hrsp2, hrsp1]
      have hsum : 8 * (r :: rs).length = 8 + 8 * rs.length := by simp [Nat.mul_succ, Nat.add_comm]
      rw [hsum]
      exact bv64_add_add_ofNat (s.regs.get64 .rsp) 8 (8 * rs.length)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [hk2 x hr_ne hr_notin, hregs1, Reg64s.get64_set64_same]
      · exact hrest2 x hx'
    · intro x hx_sp hx_mem
      have hx_ne_r : x ≠ r := fun e => hx_mem (e ▸ List.mem_cons_self)
      have hx_notin : x ∉ rs := fun hm => hx_mem (List.mem_cons_of_mem _ hm)
      rw [hk2 x hx_sp hx_notin, hregs1,
        Reg64s.get64_set64_of_ne _ _ _ _ hx_ne_r.symm,
        Reg64s.get64_set64_of_ne _ _ _ _ hx_sp.symm]

/-! ## 3. `FrameTarget` snippet specifications -/

private theorem x64Prologue_spec {h : Host} {k ns : Nat} {s : MachineData} {ra : Int64}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hF : x64FrameSize ns + 8 ≤ 2 ^ 64)
    (hmem : s.dmem =⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec ⋆
      region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns)) (x64FrameSize ns) ⋆ G) :
    x64Mach.FallsTo x64CondReads h k (x64Prologue ns).1 [.rsp, .r10, .r11] []
      (x64Prologue ns).2 s
      (fun s' => s'.regs.get64 .rsp = s.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns) ∧
        (s'.dmem =⋆
          (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns) +
              BitVec.ofNat 64 (8 * ns)) (x64FrameSize ns - 8 * ns) ⋆
            cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns)) (8 * ns) ⋆ G)) post := by
  letI := h
  have hle : 8 * ns ≤ x64FrameSize ns := x64FrameSize_ge ns
  have hsplit : region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns)) (x64FrameSize ns) =
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns)) (8 * ns) ⋆
        region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns) +
          BitVec.ofNat 64 (8 * ns)) (x64FrameSize ns - 8 * ns)) :=
    region_frame_split hle (by omega)
  have hmem' : (s.dmem =⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns) +
          BitVec.ofNat 64 (8 * ns)) (x64FrameSize ns - 8 * ns) ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆
      region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns)) (8 * ns) ⋆ G) := by
    rw [hsplit] at hmem
    exact sep_cast hmem (by ac_rfl)
  apply fallsTo_of_wp
  dsimp only [x64Prologue, x64PrologueIns]
  simp only [emitClean_ite]
  split
  · refine Program.wp.mono (Directive.FallsTo.wp (x64SubSpD_fallsTo (Int64.ofNat (x64FrameSize ns)) s)) ?_
    rintro s' ⟨hregs, hzmms, hdmem⟩
    have hrsp : s'.regs.get64 .rsp = s.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns) := by
      rw [hregs, Reg64s.get64_set64_same]; rfl
    refine ⟨⟨hrsp, hdmem ▸ hmem'⟩, frame_upd_regs (fun r hr => ?_) hzmms (Or.inl rfl)⟩
    have hne : .rsp ≠ r := fun e => hr (e ▸ List.mem_cons_self)
    rw [hregs, Reg64s.get64_set64_of_ne _ _ _ _ hne]
  · refine Program.wp.cons
      (Directive.FallsTo.wp (x64MoviD_fallsTo .r10 (BitVec.ofNat 64 (x64FrameSize ns)) s)) ?_
    rintro s₁ rfl
    refine Program.wp.mono
      (Directive.FallsTo.wp (x64SubSpR10_fallsTo { s with regs := s.regs.set64 .r10 _ })) ?_
    rintro s' ⟨hregs, hzmms, hdmem⟩
    have hrsp1 : (s.regs.set64 .r10 (BitVec.ofNat 64 (x64FrameSize ns))).get64 .rsp =
        s.regs.get64 .rsp := Reg64s.get64_set64_of_ne _ _ _ _ (by decide)
    have hr10 : (s.regs.set64 .r10 (BitVec.ofNat 64 (x64FrameSize ns))).get64 .r10 =
        BitVec.ofNat 64 (x64FrameSize ns) := Reg64s.get64_set64_same _ _ _
    have hrsp : s'.regs.get64 .rsp = s.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns) := by
      rw [hregs, Reg64s.get64_set64_same, hrsp1, hr10]
    refine ⟨⟨hrsp, hdmem ▸ hmem'⟩, frame_upd_regs (fun r hr => ?_) hzmms (Or.inl rfl)⟩
    have hne1 : .rsp ≠ r := fun e => hr (by simp [e])
    have hne2 : .r10 ≠ r := fun e => hr (by simp [e])
    rw [hregs, Reg64s.get64_set64_of_ne _ _ _ _ hne1, Reg64s.get64_set64_of_ne _ _ _ _ hne2]

private theorem x64Epilogue_spec {h : Host} {k ns : Nat} {s : MachineData} {ra : Int64}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hmem : s.dmem =⋆
      (region (s.regs.get64 .rsp + BitVec.ofNat 64 (x64FrameSize ns) -
          BitVec.ofNat 64 (x64FrameSize ns) + BitVec.ofNat 64 (8 * ns)) (x64FrameSize ns - 8 * ns) ⋆
        cell64 (s.regs.get64 .rsp + BitVec.ofNat 64 (x64FrameSize ns)) ra.toBitVec) ⋆ G) :
    x64Mach.FallsTo x64CondReads h k (x64Epilogue ns).1 [.rsp, .r10, .r11] []
      (x64Epilogue ns).2 s
      (fun s' => s'.regs.get64 .rsp = s.regs.get64 .rsp + BitVec.ofNat 64 (x64FrameSize ns) ∧
        True ∧
        (s'.dmem =⋆ cell64 (s.regs.get64 .rsp + BitVec.ofNat 64 (x64FrameSize ns)) ra.toBitVec ⋆
          region (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * ns)) (x64FrameSize ns - 8 * ns) ⋆ G))
      post := by
  letI := h
  rw [BitVec.add_sub_cancel] at hmem
  have hmem' : (s.dmem =⋆ cell64 (s.regs.get64 .rsp + BitVec.ofNat 64 (x64FrameSize ns)) ra.toBitVec ⋆
      region (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * ns)) (x64FrameSize ns - 8 * ns) ⋆ G) :=
    sep_cast hmem (by ac_rfl)
  apply fallsTo_of_wp
  dsimp only [x64Epilogue, x64EpilogueIns]
  simp only [emitClean_ite]
  split
  · refine Program.wp.mono (Directive.FallsTo.wp (x64AddSpD_fallsTo (Int64.ofNat (x64FrameSize ns)) s)) ?_
    rintro s' ⟨hregs, hzmms, hdmem⟩
    have hrsp : s'.regs.get64 .rsp = s.regs.get64 .rsp + BitVec.ofNat 64 (x64FrameSize ns) := by
      rw [hregs, Reg64s.get64_set64_same]; rfl
    refine ⟨⟨hrsp, trivial, hdmem ▸ hmem'⟩, frame_upd_regs (fun r hr => ?_) hzmms (Or.inl rfl)⟩
    have hne : .rsp ≠ r := fun e => hr (e ▸ List.mem_cons_self)
    rw [hregs, Reg64s.get64_set64_of_ne _ _ _ _ hne]
  · refine Program.wp.cons
      (Directive.FallsTo.wp (x64MoviD_fallsTo .r10 (BitVec.ofNat 64 (x64FrameSize ns)) s)) ?_
    rintro s₁ rfl
    refine Program.wp.mono
      (Directive.FallsTo.wp (x64AddSpR10_fallsTo { s with regs := s.regs.set64 .r10 _ })) ?_
    rintro s' ⟨hregs, hzmms, hdmem⟩
    have hrsp1 : (s.regs.set64 .r10 (BitVec.ofNat 64 (x64FrameSize ns))).get64 .rsp =
        s.regs.get64 .rsp := Reg64s.get64_set64_of_ne _ _ _ _ (by decide)
    have hr10 : (s.regs.set64 .r10 (BitVec.ofNat 64 (x64FrameSize ns))).get64 .r10 =
        BitVec.ofNat 64 (x64FrameSize ns) := Reg64s.get64_set64_same _ _ _
    have hrsp : s'.regs.get64 .rsp = s.regs.get64 .rsp + BitVec.ofNat 64 (x64FrameSize ns) := by
      rw [hregs, Reg64s.get64_set64_same, hrsp1, hr10]
    refine ⟨⟨hrsp, trivial, hdmem ▸ hmem'⟩, frame_upd_regs (fun r hr => ?_) hzmms (Or.inl rfl)⟩
    have hne1 : .rsp ≠ r := fun e => hr (by simp [e])
    have hne2 : .r10 ≠ r := fun e => hr (by simp [e])
    rw [hregs, Reg64s.get64_set64_of_ne _ _ _ _ hne1, Reg64s.get64_set64_of_ne _ _ _ _ hne2]

private theorem x64SlotSt_spec {h : Host} {k i : Nat} {r : Reg64} {s : MachineData}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hr : r ∉ x64Scratch)
    (hmem : s.dmem =⋆ region (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i)) 8 ⋆ G) :
    x64Mach.FallsTo x64CondReads h k (x64SlotSt i r) x64Scratch [] maskNone s
      (fun s' => s'.dmem =⋆
        cell64 (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i)) (s.regs.get64 r) ⋆ G) post := by
  letI := h
  have ⟨hr10, _⟩ := ne_of_not_mem_x64Scratch hr
  apply fallsTo_of_wp
  dsimp only [x64SlotSt, x64SlotStIns]
  simp only [emitClean_ite]
  split
  · refine Program.wp.mono
      (Directive.FallsTo.wp (x64StAddr_fallsTo r (x64AtSp (Int64.ofNat (8 * i)))
        (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i)) s
        (fun p => by rw [x64AtSp_interp, Int64_toBitVec_ofNat]) hmem)) ?_
    rintro s' ⟨hregs, hzmms, hst, hdmem⟩
    exact ⟨hdmem, frame_upd_regs (fun x _ => by rw [hregs]) hzmms (Or.inr hst)⟩
  · refine Program.wp.cons
      (Directive.FallsTo.wp (x64MoviD_fallsTo .r10 (BitVec.ofNat 64 (8 * i)) s)) ?_
    rintro s₁ rfl
    have hrsp1 : (s.regs.set64 .r10 (BitVec.ofNat 64 (8 * i))).get64 .rsp = s.regs.get64 .rsp :=
      Reg64s.get64_set64_of_ne _ _ _ _ (by decide)
    have hr10_val : (s.regs.set64 .r10 (BitVec.ofNat 64 (8 * i))).get64 .r10 = BitVec.ofNat 64 (8 * i) :=
      Reg64s.get64_set64_same _ _ _
    have hr_val : (s.regs.set64 .r10 (BitVec.ofNat 64 (8 * i))).get64 r = s.regs.get64 r :=
      Reg64s.get64_set64_of_ne _ _ _ _ hr10.symm
    refine Program.wp.mono
      (Directive.FallsTo.wp (x64StAddr_fallsTo r x64AtSpR10
        (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i))
        { s with regs := s.regs.set64 .r10 (BitVec.ofNat 64 (8 * i)) }
        (fun p => by rw [x64AtSpR10_interp, hrsp1, hr10_val]) hmem)) ?_
    rintro s' ⟨hregs, hzmms, hst, hdmem⟩
    rw [hr_val] at hdmem
    refine ⟨hdmem, frame_upd_regs (fun x hx => ?_) hzmms (Or.inr hst)⟩
    have hne : .r10 ≠ x := fun e => hx (by simp [e, x64Scratch])
    rw [hregs, Reg64s.get64_set64_of_ne _ _ _ _ hne]

private theorem x64SlotLd_spec {h : Host} {k i : Nat} {rd : Reg64} {v : BitVec 64} {s : MachineData}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hrd : rd ∉ x64Scratch)
    (hmem : s.dmem =⋆ cell64 (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i)) v ⋆ G) :
    x64Mach.FallsTo x64CondReads h k (x64SlotLd rd i) (rd :: x64Scratch) [] maskNone s
      (fun s' => s'.regs.get64 rd = v ∧ s'.dmem = s.dmem) post := by
  letI := h
  have ⟨hrd10, _⟩ := ne_of_not_mem_x64Scratch hrd
  apply fallsTo_of_wp
  dsimp only [x64SlotLd, x64SlotLdIns]
  simp only [emitClean_ite]
  split
  · refine Program.wp.mono
      (Directive.FallsTo.wp (x64LdAddr_fallsTo rd (x64AtSp (Int64.ofNat (8 * i)))
        (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i)) v s
        (fun p => by rw [x64AtSp_interp, Int64_toBitVec_ofNat]) hmem)) ?_
    rintro s' rfl
    refine ⟨⟨Reg64s.get64_set64_same _ _ _, rfl⟩, frame_upd_regs (fun x hx => ?_) rfl (Or.inr rfl)⟩
    have hne : rd ≠ x := fun e => hx (e ▸ List.mem_cons_self)
    exact Reg64s.get64_set64_of_ne _ _ _ _ hne
  · refine Program.wp.cons
      (Directive.FallsTo.wp (x64MoviD_fallsTo .r10 (BitVec.ofNat 64 (8 * i)) s)) ?_
    rintro s₁ rfl
    have hrsp1 : (s.regs.set64 .r10 (BitVec.ofNat 64 (8 * i))).get64 .rsp = s.regs.get64 .rsp :=
      Reg64s.get64_set64_of_ne _ _ _ _ (by decide)
    have hr10_val : (s.regs.set64 .r10 (BitVec.ofNat 64 (8 * i))).get64 .r10 = BitVec.ofNat 64 (8 * i) :=
      Reg64s.get64_set64_same _ _ _
    refine Program.wp.mono
      (Directive.FallsTo.wp (x64LdAddr_fallsTo rd x64AtSpR10
        (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i)) v
        { s with regs := s.regs.set64 .r10 (BitVec.ofNat 64 (8 * i)) }
        (fun p => by rw [x64AtSpR10_interp, hrsp1, hr10_val]) hmem)) ?_
    rintro s' rfl
    refine ⟨⟨Reg64s.get64_set64_same _ _ _, rfl⟩, frame_upd_regs (fun x hx => ?_) rfl (Or.inr rfl)⟩
    have hne1 : rd ≠ x := fun e => hx (by simp [e])
    have hne2 : .r10 ≠ x := fun e => hx (by simp [e, x64Scratch])
    rw [Reg64s.get64_set64_of_ne _ _ _ _ hne1, Reg64s.get64_set64_of_ne _ _ _ _ hne2]

private theorem x64Canon8_fallsTo (r : Reg64) (s : MachineData) :
    Directive.FallsTo (ins32 (.movzx (.reg (d r)) (.reg (b8 r)))) s
      (fun s' => s' = { s with regs := s.regs.set64 r (((s.regs.get64 r).setWidth 8).setWidth 64) }) := by
  intro _ p next jmp P hk
  simp only [t_step_simp, BitVec.zeroExtend]
  have e : (((s.regs.get64 r).setWidth 8).setWidth 32).setWidth 64 =
      ((s.regs.get64 r).setWidth 8).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [show (i : Nat) < 64 from hi]
  rw [e]
  exact hk _ rfl

private theorem x64Canon16_fallsTo (r : Reg64) (s : MachineData) :
    Directive.FallsTo (ins32 (.movzx (.reg (d r)) (.reg (h16 r)))) s
      (fun s' => s' = { s with regs := s.regs.set64 r (((s.regs.get64 r).setWidth 16).setWidth 64) }) := by
  intro _ p next jmp P hk
  simp only [t_step_simp, BitVec.zeroExtend]
  have e : (((s.regs.get64 r).setWidth 16).setWidth 32).setWidth 64 =
      ((s.regs.get64 r).setWidth 16).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [show (i : Nat) < 64 from hi]
  rw [e]
  exact hk _ rfl

private theorem x64Canon32_fallsTo (r : Reg64) (s : MachineData) :
    Directive.FallsTo (ins32 (.mov (.reg (d r)) (.reg (d r)))) s
      (fun s' => s' = { s with regs := s.regs.set64 r (((s.regs.get64 r).setWidth 32).setWidth 64) }) := by
  intro _ p next jmp P hk
  simp only [t_step_simp, BitVec.zeroExtend]
  exact hk _ rfl

private theorem x64CanonAbi_spec {h : Host} {k : Nat} {t : Ty} {r : Reg64} {v : Val t}
    {s : MachineData} {post : MachineState → Prop}
    (ht : t = .bool ∨ ∃ n ∈ [8, 16, 32, 64], t = .bits n)
    (hh : GprHolds (s.regs.get64 r) t v) :
    x64Mach.FallsTo x64CondReads h k (x64CanonAbi t r).1 (r :: x64Scratch) []
      (x64CanonAbi t r).2 s
      (fun s' => AbiGprHolds (s'.regs.get64 r) t v ∧ s'.dmem = s.dmem) post := by
  letI := h
  have hsingle : ∀ (dir : Directive) (n : Nat)
      (hd : Directive.FallsTo dir s
        (fun s' => s' = { s with regs := s.regs.set64 r (((s.regs.get64 r).setWidth n).setWidth 64) }))
      (hAbi : AbiGprHolds (((s.regs.get64 r).setWidth n).setWidth 64) t v),
      x64Mach.FallsTo x64CondReads h k [dir] (r :: x64Scratch) [] maskNone s
        (fun s' => AbiGprHolds (s'.regs.get64 r) t v ∧ s'.dmem = s.dmem) post := by
    intro dir n hd hAbi
    refine fallsTo_of_wp (Program.wp.mono (Directive.FallsTo.wp hd) ?_)
    rintro s' rfl
    refine ⟨⟨by simpa [Reg64s.get64_set64_same] using hAbi, rfl⟩,
      frame_upd_regs (fun x hx => ?_) rfl (Or.inr rfl)⟩
    have hne : r ≠ x := fun e => hx (e ▸ List.mem_cons_self)
    exact Reg64s.get64_set64_of_ne _ _ _ _ hne
  rcases ht with rfl | ⟨n, hn, rfl⟩
  · exact hsingle _ 8 (x64Canon8_fallsTo r s) (abiGprHolds_bool_of_gprHolds hh)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact hsingle _ 8 (x64Canon8_fallsTo r s) (abiGprHolds_bits_of_gprHolds hh)
    · exact hsingle _ 16 (x64Canon16_fallsTo r s) (abiGprHolds_bits_of_gprHolds hh)
    · exact hsingle _ 32 (x64Canon32_fallsTo r s) (abiGprHolds_bits_of_gprHolds hh)
    · exact Machine.FallsTo.nil ⟨abiGprHolds_bits64_of_gprHolds hh, rfl⟩

private theorem x64Call_spec {h : Host} {k : Nat} {sym : Sym} {s : MachineData}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hc : [x64CallD sym].IsInfixAt Host.prog k)
    (hmem : s.dmem =⋆ region (s.regs.get64 .rsp - 8#64) 8 ⋆ G)
    (hk : ∀ s' : MachineData,
      s'.regs.get64 .rsp = s.regs.get64 .rsp - 8#64 →
      x64Mach.Frame x64CondReads s s' (.rsp :: [] ++ x64Scratch) [] maskAll →
      True →
      (s'.dmem =⋆ cell64 (s'.regs.get64 .rsp) (Host.addrOf (k + 1)).toBitVec ⋆ G) →
      Eventually (step1 Host.exe) post ⟨s', hostLabel h sym⟩) :
    x64Mach.Run h k s post := by
  letI := h
  obtain ⟨bs, hl, hbs⟩ := region_sep_elim hmem
  refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  dsimp only [x64CallD]; simp only [t_step_simp, Width.bytesv, Width.bytes, Width.bits]
  rw [store_All_of_sep { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8#64) } _
    .W64 _ _ _ bs G hbs hl]
  have hrsp : ({ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8#64) }).regs.get64 .rsp =
      s.regs.get64 .rsp - 8#64 := Reg64s.get64_set64_same s.regs .rsp _
  have hfr : x64Mach.Frame x64CondReads s
      { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8#64),
               dmem := Mem.storeInt s.dmem (s.regs.get64 .rsp - 8#64) 8
                 (Host.addrOf (k + 1)).toBitVec.toInt }
      (.rsp :: [] ++ x64Scratch) [] maskAll := by
    refine frame_upd_regs (fun r hr => ?_) rfl (Or.inl rfl)
    have hne : .rsp ≠ r := fun e => hr (e ▸ List.mem_cons_self)
    exact Reg64s.get64_set64_of_ne _ _ _ _ hne
  have hm' : ((Mem.storeInt s.dmem (s.regs.get64 .rsp - 8#64) 8
      (Host.addrOf (k + 1)).toBitVec.toInt) =⋆
      cell64 (s.regs.get64 .rsp - 8#64) (Host.addrOf (k + 1)).toBitVec ⋆ G) :=
    Mem.storeInt_sep _ 8 bs G s.dmem ⟨hbs, hl⟩ _
  dsimp only [Effects.All, Width.bytes]
  rw [Int64.ofBitVec_toBitVec, Int64.add_comm, Int64.sub_add_cancel]
  refine hk _ hrsp hfr trivial ?_
  rw [hrsp]
  exact hm'

private theorem x64ExitJmp_spec {h : Host} {k : Nat} {sym : Sym} {s : MachineData}
    {post : MachineState → Prop}
    (hc : [x64JmpD sym].IsInfixAt Host.prog k)
    (hk : ∀ s' : MachineData,
      x64Mach.Frame x64CondReads s s' x64Scratch [] maskNone → s'.dmem = s.dmem →
      Eventually (step1 Host.exe) post ⟨s', hostLabel h sym⟩) :
    x64Mach.Run h k s post := by
  letI := h
  refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  dsimp only [x64JmpD]; simp only [t_step_simp, RelRegOrMem.interp]
  rw [Int64.ofBitVec_toBitVec, Int64.add_comm, Int64.sub_add_cancel]
  exact hk s (Machine.Frame.refl (M := x64Mach) x64CondReads s x64Scratch [] maskNone) rfl

private theorem x64Ret_spec {h : Host} {k : Nat} {s : MachineData} {ra : Int64}
    {R : Mem 64 → Prop} {post : MachineState → Prop}
    (hc : [x64RetD].IsInfixAt Host.prog k)
    (hmem : s.dmem =⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec ⋆ R)
    (hk : ∀ s' : MachineData,
      x64Mach.KeepsGpr s s' (.rsp :: x64Scratch) →
      x64Mach.KeepsVec s s' [] →
      s'.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 →
      s'.dmem = s.dmem →
      Eventually (step1 Host.exe) post ⟨s', ra⟩) :
    x64Mach.Run h k s post := by
  letI := h
  refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  dsimp only [x64RetD]; simp only [t_step_simp]
  rw [load_All_of_sep _ _ .W64 _ _ (Int.toBytes 8 ra.toBitVec.toInt) R hmem
    (Int.toBytes_length _ _)]
  have hra : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ra.toBitVec.toInt)) = ra.toBitVec :=
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec
  simp only [hra, Int64.ofBitVec_toBitVec]
  refine hk _ (fun r hr => ?_) (fun _ _ => rfl) (by simp) rfl
  have hne : .rsp ≠ r := fun e => hr (e ▸ List.mem_cons_self)
  exact Reg64s.get64_set64_of_ne _ _ _ _ hne

theorem x64SymAddr_spec {h : Host} {k : Nat} {sym : Sym} {rd : Reg64} {s : MachineData}
    {post : MachineState → Prop} :
    x64Mach.FallsTo x64CondReads h k (x64SymAddr sym rd) (rd :: x64Scratch) [] maskNone s
      (fun s' => s'.regs.get64 rd = (hostLabel h sym).toBitVec ∧ s'.dmem = s.dmem) post := by
  letI := h
  refine fallsTo_of_wp (_root_.Program.wp_singleton fun k _ => ?_)
  dsimp only [x64SymAddr, emitClean, x64SymAddrI]
  simp only [t_step_simp]
  have ha :
      (@AddrExpr.interp _ ⟨.W64⟩
        { base := some .rip, idx := none,
          disp := .sub (.label sym) .after_current_instruction } s.regs
        ⟨Host.addrOf k, Host.addrOf (k + 1)⟩).zeroExtend 64 =
        (Labels.label sym).toBitVec := by
    simp only [AddrExpr.interp, ConstExpr.interp,
      BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, Int.add_zero]
    rw [BitVec.ofInt_add]
    have h1 : BitVec.ofInt 64 (Host.addrOf (k + 1)).toInt =
        (Host.addrOf (k + 1)).toBitVec := by
      rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
    have h2 : BitVec.ofInt 64 (Labels.label sym - Host.addrOf (k + 1)).toInt =
        (Labels.label sym - Host.addrOf (k + 1)).toBitVec := by
      rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
    rw [h1, h2, ← Int64.toBitVec_add, Int64.add_comm, Int64.sub_add_cancel]
  rw [ha]
  refine Or.inl ⟨trivial, ⟨⟨by dsimp only [hostLabel]; rw [Reg64s.get64_set64_same], trivial⟩, ?_⟩⟩
  refine frame_upd_regs (fun r hr => ?_) rfl (Or.inr rfl)
  have hne : rd ≠ r := fun e => hr (e ▸ List.mem_cons_self)
  exact Reg64s.get64_set64_of_ne _ _ _ _ hne

theorem x64CallReg_spec {h : Host} {k : Nat} {r : Reg64} {s : MachineData}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hc : (x64CallReg r).IsInfixAt Host.prog k)
    (hmem : s.dmem =⋆ region (s.regs.get64 .rsp - 8#64) 8 ⋆ G)
    (hk : ∀ s' : MachineData,
      s'.regs.get64 .rsp = s.regs.get64 .rsp - 8#64 →
      x64Mach.Frame x64CondReads s s' (.rsp :: [] ++ x64Scratch) [] maskAll →
      True →
      (s'.dmem =⋆ cell64 (s'.regs.get64 .rsp)
        (Host.addrOf (k + (x64CallReg r).length)).toBitVec ⋆ G) →
      Eventually (step1 Host.exe) post ⟨s', Int64.ofBitVec (s.regs.get64 r)⟩) :
    x64Mach.Run h k s post := by
  letI := h
  obtain ⟨bs, hl, hbs⟩ := region_sep_elim hmem
  refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  dsimp only [x64CallReg, emitClean, x64CallRegI]
  simp only [t_step_simp, Width.bytesv, Width.bytes, Width.bits]
  rw [store_All_of_sep { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8#64) } _
    .W64 _ _ _ bs G hbs hl]
  have hrsp : ({ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8#64) }).regs.get64 .rsp =
      s.regs.get64 .rsp - 8#64 := Reg64s.get64_set64_same s.regs .rsp _
  have hfr : x64Mach.Frame x64CondReads s
      { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8#64),
               dmem := Mem.storeInt s.dmem (s.regs.get64 .rsp - 8#64) 8
                 (Host.addrOf (k + 1)).toBitVec.toInt }
      (.rsp :: [] ++ x64Scratch) [] maskAll := by
    refine frame_upd_regs (fun x hx => ?_) rfl (Or.inl rfl)
    have hne : .rsp ≠ x := fun e => hx (e ▸ List.mem_cons_self)
    exact Reg64s.get64_set64_of_ne _ _ _ _ hne
  have hm' : ((Mem.storeInt s.dmem (s.regs.get64 .rsp - 8#64) 8
      (Host.addrOf (k + 1)).toBitVec.toInt) =⋆
      cell64 (s.regs.get64 .rsp - 8#64) (Host.addrOf (k + 1)).toBitVec ⋆ G) :=
    Mem.storeInt_sep _ 8 bs G s.dmem ⟨hbs, hl⟩ _
  dsimp only [Effects.All, Width.bytes]
  refine hk _ hrsp hfr trivial ?_
  rw [hrsp]
  exact hm'

theorem x64JmpReg_spec {h : Host} {k : Nat} {r : Reg64} {s : MachineData}
    {post : MachineState → Prop}
    (hc : (x64JmpReg r).IsInfixAt Host.prog k)
    (hk : ∀ s' : MachineData,
      x64Mach.Frame x64CondReads s s' x64Scratch [] maskNone → s'.dmem = s.dmem →
      Eventually (step1 Host.exe) post ⟨s', Int64.ofBitVec (s.regs.get64 r)⟩) :
    x64Mach.Run h k s post := by
  letI := h
  refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  dsimp only [x64JmpReg, emitClean, x64JmpRegI]
  simp only [t_step_simp]
  exact hk s (Machine.Frame.refl (M := x64Mach) x64CondReads s x64Scratch [] maskNone) rfl

private theorem x64PushPrologue_spec {h : Host} {k nslots : Nat} {saved : List Reg64}
    {s : MachineData} {ra : Int64} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hsub : ∀ r ∈ saved, r ∈ x64Frame.calleeSaved)
    (hF : x64FrameSize (nslots + saved.length) + 8 ≤ 2 ^ 64)
    (hmem : s.dmem =⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec ⋆
      region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize (nslots + saved.length)))
        (x64FrameSize (nslots + saved.length)) ⋆ G) :
    x64Mach.FallsTo x64CondReads h k (x64PushPrologue nslots saved).1 [.rsp, .r10, .r11] []
      (x64PushPrologue nslots saved).2 s
      (fun s' => s'.regs.get64 .rsp =
          s.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize (nslots + saved.length)) ∧
        (s'.dmem =⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec ⋆
          region (s'.regs.get64 .rsp) (8 * nslots) ⋆
          region (s'.regs.get64 .rsp + BitVec.ofNat 64 (8 * nslots))
            (x64FrameSize (nslots + saved.length) - 8 * (nslots + saved.length)) ⋆
          array64 (s.regs.get64 .rsp - BitVec.ofNat 64 (8 * saved.length))
            (saved.reverse.map s.regs.get64) ⋆ G)) post := by
  letI := h
  let tot := nslots + saved.length
  let sz := x64FrameSize tot
  let rem := sz - 8 * saved.length
  have hF' : sz + 8 ≤ 2 ^ 64 := hF
  have hge : 8 * tot ≤ sz := x64FrameSize_ge tot
  have h8k : 8 * saved.length ≤ sz := by dsimp only [tot] at hge; omega
  have hrem_eq : rem + 8 * saved.length = sz := Nat.sub_add_cancel h8k
  have hpad_eq : 8 * nslots + (sz - 8 * tot) = rem := by dsimp only [rem, tot] at *; omega
  have hsp1 : region (s.regs.get64 .rsp - BitVec.ofNat 64 sz) sz =
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 sz) rem ⋆
        region (s.regs.get64 .rsp - BitVec.ofNat 64 (8 * saved.length)) (8 * saved.length)) := by
    conv => lhs; rw [← hrem_eq]
    rw [region_split (by omega)]
    congr 2
    rw [← hrem_eq]
    exact bv64_sub_add_left (s.regs.get64 .rsp) rem (8 * saved.length)
  have hsp2 : region (s.regs.get64 .rsp - BitVec.ofNat 64 sz) rem =
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 sz) (8 * nslots) ⋆
        region (s.regs.get64 .rsp - BitVec.ofNat 64 sz + BitVec.ofNat 64 (8 * nslots))
          (sz - 8 * tot)) := by
    conv => lhs; rw [← hpad_eq]
    exact region_split (by omega)
  have hne : ∀ r ∈ saved, r ≠ .rsp := fun r hr e => by
    have := hsub r hr; subst e; simp at this
  have hmem' : (cell64 (s.regs.get64 .rsp) ra.toBitVec ⋆
      region (s.regs.get64 .rsp - BitVec.ofNat 64 sz) sz ⋆ G) s.dmem := hmem
  rw [hsp1, hsp2] at hmem'
  have hm0 : (region (s.regs.get64 .rsp - BitVec.ofNat 64 (8 * saved.length)) (8 * saved.length) ⋆
      (cell64 (s.regs.get64 .rsp) ra.toBitVec ⋆
        region (s.regs.get64 .rsp - BitVec.ofNat 64 sz) (8 * nslots) ⋆
        region (s.regs.get64 .rsp - BitVec.ofNat 64 sz + BitVec.ofNat 64 (8 * nslots))
          (sz - 8 * tot) ⋆ G)) s.dmem := sep_cast hmem' (by ac_rfl)
  apply fallsTo_of_wp
  dsimp only [x64PushPrologue, x64PushPrologueIns]
  rw [emitClean_append]
  refine Program.wp.append (x64PushList_wp saved s _ hne (by omega) hm0) ?_
  rintro s1 ⟨hrsp1, hk1, hzmms1, hm1⟩
  refine Program.wp.mono (x64SubSpRem_wp rem s1) ?_
  rintro s2 ⟨hrsp2, hk2, hzmms2, hdmem2⟩
  have hrsp2' : s2.regs.get64 .rsp = s.regs.get64 .rsp - BitVec.ofNat 64 sz := by
    rw [hrsp2, hrsp1, bv64_sub_sub_ofNat, Nat.add_comm, hrem_eq]
  refine ⟨⟨hrsp2', ?_⟩, frame_upd_regs (fun r hr => ?_) (hzmms2.trans hzmms1) (Or.inl rfl)⟩
  · rw [hrsp2', hdmem2]
    change (cell64 (s.regs.get64 .rsp) ra.toBitVec ⋆
      region (s.regs.get64 .rsp - BitVec.ofNat 64 sz) (8 * nslots) ⋆
      region (s.regs.get64 .rsp - BitVec.ofNat 64 sz + BitVec.ofNat 64 (8 * nslots))
        (sz - 8 * tot) ⋆
      array64 (s.regs.get64 .rsp - BitVec.ofNat 64 (8 * saved.length))
        (saved.reverse.map s.regs.get64) ⋆ G) s1.dmem
    exact sep_cast hm1 (by ac_rfl)
  · have h1 : r ≠ .rsp := fun e => hr (by simp [e])
    have h2 : r ≠ .r10 := fun e => hr (by simp [e])
    rw [hk2 r h1 h2, hk1 r h1]

private theorem x64PopEpilogue_spec {h : Host} {k nslots : Nat} {saved : List Reg64}
    {s₀ s : MachineData} {ra : Int64} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hnd : saved.Nodup)
    (hsub : ∀ r ∈ saved, r ∈ x64Frame.calleeSaved)
    (hF : x64FrameSize (nslots + saved.length) + 8 ≤ 2 ^ 64)
    (hmem : s.dmem =⋆
      cell64 (s.regs.get64 .rsp + BitVec.ofNat 64 (x64FrameSize (nslots + saved.length)))
        ra.toBitVec ⋆
      region (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * nslots))
        (x64FrameSize (nslots + saved.length) - 8 * (nslots + saved.length)) ⋆
      array64 (s.regs.get64 .rsp + BitVec.ofNat 64 (x64FrameSize (nslots + saved.length)) -
          BitVec.ofNat 64 (8 * saved.length))
        (saved.reverse.map s₀.regs.get64) ⋆ G) :
    x64Mach.FallsTo x64CondReads h k (x64PopEpilogue nslots saved).1
      (saved ++ [.rsp, .r10, .r11]) [] (x64PopEpilogue nslots saved).2 s
      (fun s' => s'.regs.get64 .rsp =
          s.regs.get64 .rsp + BitVec.ofNat 64 (x64FrameSize (nslots + saved.length)) ∧
        True ∧
        (∀ r ∈ saved, s'.regs.get64 r = s₀.regs.get64 r) ∧
        (s'.dmem =⋆
          cell64 (s.regs.get64 .rsp + BitVec.ofNat 64 (x64FrameSize (nslots + saved.length)))
            ra.toBitVec ⋆
          region (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * nslots))
            (x64FrameSize (nslots + saved.length) - 8 * nslots) ⋆ G)) post := by
  letI := h
  let tot := nslots + saved.length
  let sz := x64FrameSize tot
  let rem := sz - 8 * saved.length
  have hF' : sz + 8 ≤ 2 ^ 64 := hF
  have hge : 8 * tot ≤ sz := x64FrameSize_ge tot
  have h8k : 8 * saved.length ≤ sz := by dsimp only [tot] at hge; omega
  have hrem_eq : rem + 8 * saved.length = sz := Nat.sub_add_cancel h8k
  have hne : ∀ r ∈ saved.reverse, r ≠ .rsp := fun r hr e => by
    have := hsub r (List.mem_reverse.mp hr); subst e; simp at this
  have hmem' : (cell64 (s.regs.get64 .rsp + BitVec.ofNat 64 sz) ra.toBitVec ⋆
      region (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * nslots)) (sz - 8 * tot) ⋆
      array64 (s.regs.get64 .rsp + BitVec.ofNat 64 sz - BitVec.ofNat 64 (8 * saved.length))
        (saved.reverse.map s₀.regs.get64) ⋆ G) s.dmem := hmem
  have hrem_addr : s.regs.get64 .rsp + BitVec.ofNat 64 rem =
      s.regs.get64 .rsp + BitVec.ofNat 64 sz - BitVec.ofNat 64 (8 * saved.length) := by
    rw [← hrem_eq, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have hmem_post : s.dmem =⋆
      cell64 (s.regs.get64 .rsp + BitVec.ofNat 64 sz) ra.toBitVec ⋆
      region (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * nslots)) (sz - 8 * nslots) ⋆ G := by
    have h1 : s.dmem =⋆
        (region (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * nslots)) (sz - 8 * tot) ⋆
          array64 (s.regs.get64 .rsp + BitVec.ofNat 64 sz - BitVec.ofNat 64 (8 * saved.length))
            (saved.reverse.map s₀.regs.get64)) ⋆
        (cell64 (s.regs.get64 .rsp + BitVec.ofNat 64 sz) ra.toBitVec ⋆ G) :=
      sep_cast hmem' (by ac_rfl)
    have h2 := sep_mono (fun _ h => sep_mono_r (fun _ h => by
        have := array64_region (by simp; omega) h
        simpa using this) h) h1
    have hcomb : region (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * nslots)) (sz - 8 * nslots) =
        (region (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * nslots)) (sz - 8 * tot) ⋆
          region (s.regs.get64 .rsp + BitVec.ofNat 64 sz - BitVec.ofNat 64 (8 * saved.length))
            (8 * saved.length)) := by
      have hsum : sz - 8 * nslots = (sz - 8 * tot) + 8 * saved.length := by
        dsimp only [tot] at *; omega
      rw [hsum, region_split (by dsimp only [tot] at *; omega)]
      congr 2
      have hpad : 8 * nslots + (sz - 8 * tot) = rem := by dsimp only [rem, tot] at *; omega
      rw [bv64_add_add_ofNat, hpad, hrem_addr]
    rw [← hcomb] at h2
    exact sep_cast h2 (by ac_rfl)
  apply fallsTo_of_wp
  dsimp only [x64PopEpilogue, x64PopEpilogueIns]
  rw [emitClean_append]
  refine Program.wp.append (x64AddSpRem_wp rem s) ?_
  rintro s1 ⟨hrsp1, hk1, hzmms1, hdmem1⟩
  have haddr : s1.regs.get64 .rsp =
      s.regs.get64 .rsp + BitVec.ofNat 64 sz - BitVec.ofNat 64 (8 * saved.length) := by
    rw [hrsp1, hrem_addr]
  have hm1 : (array64 (s1.regs.get64 .rsp) (saved.reverse.map s₀.regs.get64) ⋆
      (cell64 (s.regs.get64 .rsp + BitVec.ofNat 64 sz) ra.toBitVec ⋆
        region (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * nslots)) (sz - 8 * tot) ⋆ G))
      s1.dmem := by
    rw [haddr, hdmem1]; exact sep_cast hmem' (by ac_rfl)
  have hnd_rev : saved.reverse.Nodup :=
    List.pairwise_reverse.mpr (hnd.imp fun h => h.symm)
  refine Program.wp.mono (x64PopList_wp s₀ saved.reverse s1 _ hnd_rev hne hm1) ?_
  rintro s2 ⟨hrsp2, hrest2, hk2, hzmms2, hdmem2⟩
  have hrsp2' : s2.regs.get64 .rsp = s.regs.get64 .rsp + BitVec.ofNat 64 sz := by
    rw [hrsp2, hrsp1, List.length_reverse, bv64_add_add_ofNat, hrem_eq]
  refine ⟨⟨hrsp2', trivial, fun r hr => hrest2 r (List.mem_reverse.mpr hr), ?_⟩,
    frame_upd_regs (fun r hr => ?_) (hzmms2.trans hzmms1) (Or.inl rfl)⟩
  · rw [hdmem2, hdmem1]; exact hmem_post
  · simp only [List.mem_append, List.mem_cons, not_or] at hr
    rw [hk2 r hr.2.1 (by simpa using hr.1), hk1 r hr.2.1 hr.2.2.1]

/-! ## 4. `x64FrameSpec : FrameTarget x64Mach x64Frame x64CondReads` -/

theorem x64FrameSpec_spec :
    FrameSpec x64Mach x64Frame x64CondReads x64FramePreds where
  sp_disj := by simp
  scratch_disj := by simp
  cs_disj := by simp
  ra_disj := by simp
  argRegs_nodup := by decide
  retRegs_nodup := by decide
  retAddr_region _ _ _ h := cell64_region h
  raReg_of_raRegs _ _ _ _ _ := trivial
  slots_le_frameSize := x64FrameSize_ge
  spOk_frame _ _ _ := trivial
  spEntry_call sp ns h := aligned16_add8_sub_call h (x64FrameSize_mod ns)
  labelAddr_eq {h} {_} {_} hk hfirst := letI := h; Host.label_eq_addrOf hk hfirst
  label_spec {h} {_} {_} {_} {_} hi hrun := letI := h; Host.eventually_label hi hrun
  prologue_spec {h} {_} {_} {_} {_} {_} {_} _ _ hF hmem :=
    letI := h; x64Prologue_spec hF hmem
  epilogue_spec {h} {_} {_} {_} {_} {_} {_} _ _ hmem :=
    letI := h; x64Epilogue_spec hmem
  pushPrologue_spec {fn h k nslots saved s ra G post} hfn _ _ _ hsub hF hmem := by
    cases hfn
    exact x64PushPrologue_spec hsub hF hmem
  popEpilogue_spec {fn h k nslots saved s₀ s ra G post} hfn hnd hsub _ hF hmem := by
    cases hfn
    exact x64PopEpilogue_spec hnd hsub hF hmem
  slotSt_spec {h} {_} {_} {_} {_} {_} {_} hr _ hmem :=
    letI := h; x64SlotSt_spec hr hmem
  slotLd_spec {h} {_} {_} {_} {_} {_} {_} {_} hrd _ hmem :=
    letI := h; x64SlotLd_spec hrd hmem
  canonAbi_spec {h} {_} {_} {_} {_} {_} {_} ht _ hh :=
    letI := h; x64CanonAbi_spec ht hh
  call_spec {h} {_} {_} {_} {_} {_} hc hmem hk :=
    letI := h; x64Call_spec hc hmem hk
  exitJmp_spec {h} {_} {_} {_} {_} hc hk :=
    letI := h; x64ExitJmp_spec hc hk
  ret_spec {h} {_} {_} {_} {_} {_} hc _ hmem hk :=
    letI := h; x64Ret_spec hc hmem hk

@[expose] def x64FrameSpec : FrameTarget x64Mach x64Frame x64CondReads where
  toFramePreds := x64FramePreds
  spec := x64FrameSpec_spec

/-! ## 5. `NoLab` lemmas -/

section NoLab

theorem x64Prologue_noLab (ns : Nat) (l : Sym) :
    Kraken.Directive.label l ∉ (x64Frame.prologue ns).1 :=
  emitClean_noLab _ l

theorem x64Epilogue_noLab (ns : Nat) (l : Sym) :
    Kraken.Directive.label l ∉ (x64Frame.epilogue ns).1 :=
  emitClean_noLab _ l

theorem x64PushPrologue_noLab (nslots : Nat) (saved : List Reg64) (l : Sym) :
    Kraken.Directive.label l ∉ (x64PushPrologue nslots saved).1 :=
  emitClean_noLab _ l

theorem x64PopEpilogue_noLab (nslots : Nat) (saved : List Reg64) (l : Sym) :
    Kraken.Directive.label l ∉ (x64PopEpilogue nslots saved).1 :=
  emitClean_noLab _ l

theorem x64SlotSt_noLab (i : Nat) (r : Reg64) (l : Sym) :
    Kraken.Directive.label l ∉ x64Frame.slotSt i r :=
  emitClean_noLab _ l

theorem x64SlotLd_noLab (rd : Reg64) (i : Nat) (l : Sym) :
    Kraken.Directive.label l ∉ x64Frame.slotLd rd i :=
  emitClean_noLab _ l

theorem x64CanonAbi_noLab (t : Ty) (r : Reg64) (l : Sym) :
    Kraken.Directive.label l ∉ (x64Frame.canonAbi t r).1 :=
  emitClean_noLab _ l

theorem x64Call_noLab (sym : Sym) (l : Sym) :
    Kraken.Directive.label l ∉ x64Frame.call sym :=
  emitClean_noLab _ l

theorem x64ExitJmp_noLab (sym : Sym) (l : Sym) :
    Kraken.Directive.label l ∉ x64Frame.exitJmp sym :=
  emitClean_noLab _ l

theorem x64Ret_noLab (l : Sym) :
    Kraken.Directive.label l ∉ x64Frame.ret :=
  emitClean_noLab _ l

theorem x64SymAddr_noLab (sym : Sym) (rd : Reg64) (l : Sym) :
    Kraken.Directive.label l ∉ x64SymAddr sym rd :=
  emitClean_noLab _ l

theorem x64CallReg_noLab (r : Reg64) (l : Sym) :
    Kraken.Directive.label l ∉ x64CallReg r :=
  emitClean_noLab _ l

theorem x64JmpReg_noLab (r : Reg64) (l : Sym) :
    Kraken.Directive.label l ∉ x64JmpReg r :=
  emitClean_noLab _ l

end NoLab

/-! ## 6. `ParserChecks` (`Kraken.X64.Parser`) -/

section ParserChecks
open Kraken.X64.Parser

example : ⸨prog| subq $8, %rsp ⸩ = (x64Frame.prologue 0).1 := rfl
example : ⸨prog| addq $8, %rsp ⸩ = (x64Frame.epilogue 0).1 := rfl
example : ⸨prog| movabs $4294967304, %r10; subq %r10, %rsp ⸩ =
    (x64Frame.prologue (2 ^ 29)).1 := rfl
example : ⸨prog| movabs $4294967304, %r10; addq %r10, %rsp ⸩ =
    (x64Frame.epilogue (2 ^ 29)).1 := rfl
example : ⸨prog| movq %rax, 8(%rsp) ⸩ = x64Frame.slotSt 1 .rax := rfl
example : ⸨prog| movq 8(%rsp), %rax ⸩ = x64Frame.slotLd .rax 1 := rfl
example : ⸨prog| movabs $4294967296, %r10; movq %rax, (%rsp, %r10, 1) ⸩ =
    x64Frame.slotSt (2 ^ 29) .rax := rfl
example : ⸨prog| movabs $4294967296, %r10; movq (%rsp, %r10, 1), %rax ⸩ =
    x64Frame.slotLd .rax (2 ^ 29) := rfl
example : ⸨prog| movzbl %dil, %edi ⸩ = (x64Frame.canonAbi .bool .rdi).1 := rfl
example : ⸨prog| movzbl %dil, %edi ⸩ = (x64Frame.canonAbi i8 .rdi).1 := rfl
example : ⸨prog| movzwl %di, %edi ⸩ = (x64Frame.canonAbi i16 .rdi).1 := rfl
example : ⸨prog| movl %edi, %edi ⸩ = (x64Frame.canonAbi i32 .rdi).1 := rfl
example : ⸨prog| call f ⸩ = x64Frame.call "f" := rfl
example : ⸨prog| jmp f ⸩ = x64Frame.exitJmp "f" := rfl
example : ⸨prog| ret ⸩ = x64Frame.ret := rfl
example : ⸨prog| leaq f(%rip), %rax ⸩ = x64SymAddr "f" .rax := rfl
example : ⸨prog| call *%rax ⸩ = x64CallReg .rax := rfl
example : ⸨prog| jmp *%rax ⸩ = x64JmpReg .rax := rfl

end ParserChecks

end LeanQbe.T.Amd64
