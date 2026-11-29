module

public import LeanQbe.T.Amd64.Frame
public import LeanQbe.T.AbiLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.KStep
import Kraken.X64.Parser

/-!
# SysV x64 Frame Verification

Proves `x64FrameSpec : FrameTarget x64Mach x64Frame x64CondReads`, `NoLab` invariants for all
frame/call/ABI snippets, and `ParserChecks` against `Kraken.X64.Parser`.
All frame and slot proofs hold unconditionally up to `frameSize ns + 8 ≤ 2 ^ 64` (using `movabs`
+ register/indexed addressing when offsets reach `2 ^ 31`).
-/

set_option autoImplicit false
set_option framecalc.check false

public section

namespace LeanQbe.T.Amd64

open Std Std.ExtHashMap
open scoped LeanQbe.T.FC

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

private theorem get64_set64_of_not_mem {regs : Reg64s} {r x : Reg64} {v : BitVec 64}
    {gClob : List Reg64} (hr : r ∈ gClob) (hx : x ∉ gClob) :
    (regs.set64 r v).get64 x = regs.get64 x :=
  Reg64s.get64_set64_of_ne _ _ _ _ fun e => hx (e ▸ hr)

private theorem x64MoviD_fallsTo (rd : Reg64) (c : BitVec 64) (s : MachineData) :
    Directive.FallsTo (x64MoviD rd c) s
      (fun s' => s' = { s with regs := s.regs.set64 rd c }) := by
  intro _ p next jmp P hk
  dsimp only [x64MoviD]; simp only [t_step_simp, Int64.toBitVec_ofBitVec, BitVec.truncate]
  rw [BitVec.setWidth_eq]
  exact hk _ rfl

private theorem x64StAddr_fallsTo (r : Reg64) (addr : AddrExpr) (a : BitVec 64)
    {R : Mem 64 → Prop} (s : MachineData)
    (haddr : ∀ [Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hmem : (region a 8 ⋆ R) s.dmem) :
    Directive.FallsTo (ins (.mov (.mem addr) (.reg (q r)))) s
      (fun s' => s'.regs = s.regs ∧ s'.zmms = s.zmms ∧ s'.status = s.status ∧
        (cell64 a (s.regs.get64 r) ⋆ R) s'.dmem) := by
  intro _ p next jmp P hk
  simp only [t_step_simp, haddr p]
  sym => kstep; kframe; kstep; tactic =>
  exact hk _ ⟨rfl, rfl, rfl, by framecalc⟩

private theorem x64LdAddr_fallsTo (rd : Reg64) (addr : AddrExpr) (a v : BitVec 64)
    {R : Mem 64 → Prop} (s : MachineData)
    (haddr : ∀ [Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = a)
    (hmem : (cell64 a v ⋆ R) s.dmem) :
    Directive.FallsTo (ins (.mov (.reg (q rd)) (.mem addr))) s
      (fun s' => s' = { s with regs := s.regs.set64 rd v }) := by
  intro _ p next jmp P hk
  simp only [t_step_simp, haddr p]
  sym => kstep; kframe; kstep; tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl v]
  exact hk _ rfl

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
  have hmem' : (s.dmem =⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns) +
          BitVec.ofNat 64 (8 * ns)) (x64FrameSize ns - 8 * ns) ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆
      region (s.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns)) (8 * ns) ⋆ G) := by
    generalize s.regs.get64 .rsp - BitVec.ofNat 64 (x64FrameSize ns) = a at hmem ⊢
    have := x64FrameSize_ge ns
    framecalc
  apply fallsTo_of_wp
  dsimp only [x64Prologue, x64PrologueIns]
  simp only [emitClean_ite]
  split
  · refine _root_.Program.wp_singleton fun _ _ => ?_
    simp only [t_step_simp]
    refine Or.inl ⟨trivial, ⟨⟨by simp [Reg64s.get64_set64_same], hmem'⟩,
      frame_upd_regs (fun _ hr => get64_set64_of_not_mem List.mem_cons_self hr) rfl (Or.inl rfl)⟩⟩
  · refine Program.wp.cons
      (Directive.FallsTo.wp (x64MoviD_fallsTo .r10 (BitVec.ofNat 64 (x64FrameSize ns)) s)) ?_
    rintro s₁ rfl
    refine _root_.Program.wp_singleton fun _ _ => ?_
    simp only [t_step_simp]
    refine Or.inl ⟨trivial, ⟨⟨by
        rw [Reg64s.get64_set64_same, Reg64s.get64_set64_of_ne _ _ _ _ (by decide),
          Reg64s.get64_set64_same],
        hmem'⟩,
      frame_upd_regs (fun _ hr => ?_) rfl (Or.inl rfl)⟩⟩
    rw [get64_set64_of_not_mem (by simp) hr, get64_set64_of_not_mem (by simp) hr]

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
  have hmem' : (s.dmem =⋆
      cell64 (s.regs.get64 .rsp + BitVec.ofNat 64 (x64FrameSize ns)) ra.toBitVec ⋆
      region (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * ns)) (x64FrameSize ns - 8 * ns) ⋆ G) := by
    framecalc
  apply fallsTo_of_wp
  dsimp only [x64Epilogue, x64EpilogueIns]
  simp only [emitClean_ite]
  split
  · refine _root_.Program.wp_singleton fun _ _ => ?_
    simp only [t_step_simp, BitVec.add_comm]
    refine Or.inl ⟨trivial, ⟨⟨by simp [Reg64s.get64_set64_same], trivial, hmem'⟩,
      frame_upd_regs (fun _ hr => get64_set64_of_not_mem List.mem_cons_self hr) rfl (Or.inl rfl)⟩⟩
  · refine Program.wp.cons
      (Directive.FallsTo.wp (x64MoviD_fallsTo .r10 (BitVec.ofNat 64 (x64FrameSize ns)) s)) ?_
    rintro s₁ rfl
    refine _root_.Program.wp_singleton fun _ _ => ?_
    simp only [t_step_simp]
    refine Or.inl ⟨trivial, ⟨⟨by
        rw [Reg64s.get64_set64_same, BitVec.add_comm,
          Reg64s.get64_set64_of_ne _ _ _ _ (by decide), Reg64s.get64_set64_same],
        trivial, hmem'⟩,
      frame_upd_regs (fun _ hr => ?_) rfl (Or.inl rfl)⟩⟩
    rw [get64_set64_of_not_mem (by simp) hr, get64_set64_of_not_mem (by simp) hr]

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
    refine Program.wp.mono
      (Directive.FallsTo.wp (x64StAddr_fallsTo r x64AtSpR10
        (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i))
        { s with regs := s.regs.set64 .r10 (BitVec.ofNat 64 (8 * i)) }
        (fun p => by rw [x64AtSpR10_interp, Reg64s.get64_set64_of_ne _ _ _ _ (by decide),
          Reg64s.get64_set64_same]) hmem)) ?_
    rintro s' ⟨hregs, hzmms, hst, hdmem⟩
    rw [Reg64s.get64_set64_of_ne _ _ _ _ hr10.symm] at hdmem
    refine ⟨hdmem, frame_upd_regs (fun _ hx => ?_) hzmms (Or.inr hst)⟩
    rw [hregs, get64_set64_of_not_mem (by simp [x64Scratch]) hx]

private theorem x64SlotLd_spec {h : Host} {k i : Nat} {rd : Reg64} {v : BitVec 64} {s : MachineData}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (_ : rd ∉ x64Scratch)
    (hmem : s.dmem =⋆ cell64 (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i)) v ⋆ G) :
    x64Mach.FallsTo x64CondReads h k (x64SlotLd rd i) (rd :: x64Scratch) [] maskNone s
      (fun s' => s'.regs.get64 rd = v ∧ s'.dmem = s.dmem) post := by
  letI := h
  apply fallsTo_of_wp
  dsimp only [x64SlotLd, x64SlotLdIns]
  simp only [emitClean_ite]
  split
  · refine Program.wp.mono
      (Directive.FallsTo.wp (x64LdAddr_fallsTo rd (x64AtSp (Int64.ofNat (8 * i)))
        (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i)) v s
        (fun p => by rw [x64AtSp_interp, Int64_toBitVec_ofNat]) hmem)) ?_
    rintro s' rfl
    exact ⟨⟨Reg64s.get64_set64_same _ _ _, rfl⟩, frame_upd_regs (fun _ hx =>
      get64_set64_of_not_mem List.mem_cons_self hx) rfl (Or.inr rfl)⟩
  · refine Program.wp.cons
      (Directive.FallsTo.wp (x64MoviD_fallsTo .r10 (BitVec.ofNat 64 (8 * i)) s)) ?_
    rintro s₁ rfl
    refine Program.wp.mono
      (Directive.FallsTo.wp (x64LdAddr_fallsTo rd x64AtSpR10
        (s.regs.get64 .rsp + BitVec.ofNat 64 (8 * i)) v
        { s with regs := s.regs.set64 .r10 (BitVec.ofNat 64 (8 * i)) }
        (fun p => by rw [x64AtSpR10_interp, Reg64s.get64_set64_of_ne _ _ _ _ (by decide),
          Reg64s.get64_set64_same]) hmem)) ?_
    rintro s' rfl
    refine ⟨⟨Reg64s.get64_set64_same _ _ _, rfl⟩, frame_upd_regs (fun _ hx => ?_) rfl (Or.inr rfl)⟩
    rw [get64_set64_of_not_mem (by simp) hx, get64_set64_of_not_mem (by simp [x64Scratch]) hx]

private theorem x64CanonAbi_spec {h : Host} {k : Nat} {t : Ty} {r : Reg64} {v : Val t}
    {s : MachineData} {post : MachineState → Prop}
    (ht : t = .bool ∨ ∃ n ∈ [8, 16, 32, 64], t = .bits n)
    (hh : GprHolds (s.regs.get64 r) t v) :
    x64Mach.FallsTo x64CondReads h k (x64CanonAbi t r).1 (r :: x64Scratch) []
      (x64CanonAbi t r).2 s
      (fun s' => AbiGprHolds (s'.regs.get64 r) t v ∧ s'.dmem = s.dmem) post := by
  letI := h
  have hsw : ∀ n ≤ 32, (((s.regs.get64 r).setWidth n).setWidth 32).setWidth 64 =
      ((s.regs.get64 r).setWidth n).setWidth 64 := fun n hn => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [show (i : Nat) < 64 from hi, BitVec.getLsbD_setWidth]
    omega
  have hsingle : ∀ (dir : Directive) (n : Nat),
      Directive.FallsTo dir s
        (fun s' => s' =
          { s with regs := s.regs.set64 r (((s.regs.get64 r).setWidth n).setWidth 64) }) →
      AbiGprHolds (((s.regs.get64 r).setWidth n).setWidth 64) t v →
      x64Mach.FallsTo x64CondReads h k [dir] (r :: x64Scratch) [] maskNone s
        (fun s' => AbiGprHolds (s'.regs.get64 r) t v ∧ s'.dmem = s.dmem) post := by
    intro dir n hd hAbi
    refine fallsTo_of_wp (Program.wp.mono (Directive.FallsTo.wp hd) ?_)
    rintro s' rfl
    exact ⟨⟨by simpa [Reg64s.get64_set64_same] using hAbi, rfl⟩,
      frame_upd_regs (fun _ hx => get64_set64_of_not_mem List.mem_cons_self hx) rfl (Or.inr rfl)⟩
  let mkCanon (n : Nat) : MachineData → Prop :=
    fun s' => s' = { s with regs := s.regs.set64 r (((s.regs.get64 r).setWidth n).setWidth 64) }
  have h8 : Directive.FallsTo (ins32 (.movzx (.reg (d r)) (.reg (b8 r)))) s (mkCanon 8) :=
    fun _ _ _ _ hk => by
      simp only [t_step_simp, BitVec.zeroExtend, hsw 8 (by decide)]; exact hk _ rfl
  have h16 : Directive.FallsTo (ins32 (.movzx (.reg (d r)) (.reg (h16 r)))) s (mkCanon 16) :=
    fun _ _ _ _ hk => by
      simp only [t_step_simp, BitVec.zeroExtend, hsw 16 (by decide)]; exact hk _ rfl
  have h32 : Directive.FallsTo (ins32 (.mov (.reg (d r)) (.reg (d r)))) s (mkCanon 32) :=
    fun _ _ _ _ hk => by simp only [t_step_simp, BitVec.zeroExtend]; exact hk _ rfl
  rcases ht with rfl | ⟨n, hn, rfl⟩
  · exact hsingle _ 8 h8 (abiGprHolds_bool_of_gprHolds hh)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact hsingle _ 8 h8 (abiGprHolds_bits_of_gprHolds hh)
    · exact hsingle _ 16 h16 (abiGprHolds_bits_of_gprHolds hh)
    · exact hsingle _ 32 h32 (abiGprHolds_bits_of_gprHolds hh)
    · exact Machine.FallsTo.nil ⟨abiGprHolds_bits64_of_gprHolds hh, rfl⟩

private theorem x64Call_cont {h : Host} {k : Nat} {s s' : MachineData} {tgt : Int64}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hrsp : s'.regs.get64 .rsp = s.regs.get64 .rsp - 8#64)
    (hfr : x64Mach.Frame x64CondReads s s' (.rsp :: [] ++ x64Scratch) [] maskAll)
    (hm : s'.dmem =⋆ cell64 (s.regs.get64 .rsp - 8#64) (Host.addrOf (k + 1)).toBitVec ⋆ G)
    (hk : ∀ s' : MachineData,
      s'.regs.get64 .rsp = s.regs.get64 .rsp - 8#64 →
      x64Mach.Frame x64CondReads s s' (.rsp :: [] ++ x64Scratch) [] maskAll →
      True →
      (s'.dmem =⋆ cell64 (s'.regs.get64 .rsp) (Host.addrOf (k + 1)).toBitVec ⋆ G) →
      Eventually (step1 Host.exe) post ⟨s', tgt⟩) :
    Eventually (step1 Host.exe) post ⟨s', tgt⟩ :=
  hk s' hrsp hfr trivial (hrsp ▸ hm)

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
  have hrsp0 : s.regs.get64 .rsp = s.regs.rsp.toBitVec := rfl
  refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  dsimp only [x64CallD]; simp only [t_step_simp, Width.bytesv, Width.bytes, Width.bits]
  sym => kstep; kframe; kstep; tactic =>
  rw [Int64.ofBitVec_toBitVec, Int64.add_comm, Int64.sub_add_cancel]
  exact x64Call_cont rfl (frame_upd_regs (fun _ hr =>
    get64_set64_of_not_mem List.mem_cons_self hr) rfl (Or.inl rfl)) (by framecalc) hk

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
  have hrsp0 : s.regs.get64 .rsp = s.regs.rsp.toBitVec := rfl
  refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  dsimp only [x64RetD]; simp only [t_step_simp]
  sym => kstep; kframe; kstep; tactic =>
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl ra.toBitVec, Int64.ofBitVec_toBitVec]
  refine hk _ (fun _ hr => get64_set64_of_not_mem List.mem_cons_self hr)
    (fun _ _ => rfl) (by simp [Reg64s.get64]) rfl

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
    simp only [← Int64.toInt_toBitVec, BitVec.ofInt_toInt, ← Int64.toBitVec_add]
    rw [Int64.add_comm, Int64.sub_add_cancel]
  rw [ha]
  refine Or.inl ⟨trivial, ⟨⟨by dsimp only [hostLabel]; rw [Reg64s.get64_set64_same], trivial⟩,
    frame_upd_regs (fun _ hr => get64_set64_of_not_mem List.mem_cons_self hr) rfl (Or.inr rfl)⟩⟩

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
  have hrsp0 : s.regs.get64 .rsp = s.regs.rsp.toBitVec := rfl
  refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  dsimp only [x64CallReg, emitClean, x64CallRegI]
  simp only [t_step_simp, Width.bytesv, Width.bytes, Width.bits]
  sym => kstep; kframe; kstep; tactic =>
  have hlen : (x64CallReg r).length = 1 := rfl
  rw [hlen] at hk
  exact x64Call_cont rfl (frame_upd_regs (fun _ hx =>
    get64_set64_of_not_mem List.mem_cons_self hx) rfl (Or.inl rfl)) (by framecalc) hk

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
