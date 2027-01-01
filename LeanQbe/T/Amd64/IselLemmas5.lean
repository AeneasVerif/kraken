module

public import LeanQbe.T.Amd64.IselZeroLemmas
public import LeanQbe.T.Amd64.IselLemmasTestScr

/-!
# x64 Scalar `GprTarget` Proofs — Part 5

Scratch-constant-aware `x64Gpr_opScr_spec`, `x64Gpr_opAddrScr_spec`,
label-cleanliness theorems, and assembled `x64GprSpec` / `x64GprSpecExt`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open LeanQbe.T Kraken.X64

private theorem mem_x64Scratch_r10 : (Reg64.r10 : Reg64) ∈ x64Scratch := List.mem_cons_self
private theorem mem_x64Scratch_r11 : (Reg64.r11 : Reg64) ∈ x64Scratch :=
  List.mem_cons_of_mem _ List.mem_cons_self
private theorem width_bits_cases (w : Width) :
    w.bits = 8 ∨ w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by
  cases w with
  | W8 => exact Or.inl rfl | W16 => exact Or.inr (Or.inl rfl)
  | W32 => exact Or.inr (Or.inr (Or.inl rfl)) | W64 => exact Or.inr (Or.inr (Or.inr rfl))
private theorem width_eq_W32_of_bits {w : Width} (h : w.bits = 32) : w = .W32 := by
  cases w with | W32 => rfl | W8 | W16 | W64 => cases h
private theorem frame_set64_one (s : MachineData) (rd : Reg64) (v : BitVec 64) :
    x64Mach.Frame x64CondReads s { s with regs := s.regs.set64 rd v } [rd] [] maskNone :=
  x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
    fun h => hr (List.mem_singleton.mpr h.symm)) rfl (updFlags_of_status_eq rfl _)
private theorem frame_set64_all (s : MachineData) (rd : Reg64) (v : BitVec 64) (st : StatusFlags) :
    x64Mach.Frame x64CondReads s { s with regs := s.regs.set64 rd v, status := st }
      [rd] [] maskAll :=
  x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
    fun h => hr (List.mem_singleton.mpr h.symm)) rfl (updFlags_maskAll _ _)
private theorem dif_neg_p {P : Prop} [inst : Decidable P] (hnp : ¬P) {α : Type}
    (t : P → α) (e : ¬P → α) : @dite α P inst t e = e hnp := by
  cases inst with | isFalse _ => rfl | isTrue hp => exact absurd hp hnp
private theorem x64ZeroUpper32Op_declassify (pa : PArg Reg64 RegMm CondCode (.bits 32))
    (rd : Reg64) :
    x64ZeroUpper32Op (.declassify (.bits 32)) (pa, ()) (.gpr rd, ()) =
      (match pa with | .imm _ => true | .gpr rs => rs != rd | _ => false) := by
  rw [x64ZeroUpper32Op_bits32]; rfl
private theorem tupDstGprs_one {t : Ty} (pd : PDst Reg64 RegMm CondCode t) :
    @tupDstGprs Reg64 RegMm CondCode [t] (pd, ()) = pd.gprs := List.append_nil _
private theorem ite_tf {b : Bool} (h : (if b = true then true else false) = true) : b = true := by
  cases b <;> cases h <;> rfl
private theorem opt_map_eq3 {α β γ δ : Type} {o : Option (α × β)}
    {f : α × β → γ × δ} {g : γ} {d : δ}
    (h : o.map f = some (g, d)) : ∃ a b, o = some (a, b) ∧ f (a, b) = (g, d) := by
  cases o with | none => cases h | some p => exact ⟨p.1, p.2, rfl, Option.some.inj h⟩
private theorem opt_map_addScr {α β ε : Type} {o : Option (α × β)} {s e : ε} {g : α} {d : β}
    (h : (o.map fun p => (p.1, p.2, s)) = some (g, d, e)) : o = some (g, d) ∧ s = e := by
  cases o with | none => cases h | some p => rcases p with ⟨a, b⟩; cases h; exact ⟨rfl, rfl⟩
private theorem mem_rd_pair_or {rd r : Reg64} (h : r ∈ [rd, .r11]) : r = rd ∨ r = .r11 :=
  (List.mem_cons.mp h).imp id List.mem_singleton.mp
private theorem frame_weaken_rd {s s' : MachineData} {rd : Reg64} {clob : FlagMask}
    (h : x64Mach.Frame x64CondReads s s' [rd] [] clob) :
    x64Mach.Frame x64CondReads s s' ([rd] ++ x64Scratch) [] clob :=
  h.weaken (fun _ hr => List.mem_append_left _ hr) (fun _ hf => hf) (BitVec.and_not_self _)
private theorem scrOk_of_frame_rd {scr : List (Reg64 × BitVec 64)} {s s' : MachineData}
    {rd : Reg64} {clob : FlagMask} (hscr : ScrOk x64Mach x64Scratch scr s)
    (hrd : rd ∉ x64Scratch) (hfr : x64Mach.Frame x64CondReads s s' [rd] [] clob) :
    ScrOk x64Mach x64Scratch scr s' :=
  scrOk_mono hscr fun r hr => hfr.1 r fun hm => hrd (List.mem_singleton.mp hm ▸ hr)
private theorem opSext_fin {m n : Nat} {z32 : Bool} {rd : Reg64} {va : BitVec m} {s : MachineData}
    (hle64 : n ≤ 64) (rv : BitVec 64) (hrv : rv.setWidth n = va.signExtend n)
    (hrvz : z32 = true → rv = (va.signExtend n).setWidth 64)
    {s' : MachineData} (hs' : s' = { s with regs := s.regs.set64 rd rv }) :
    GprHolds (s'.regs.get64 rd) (.bits n) (va.signExtend n) ∧
    (z32 = true → n = 32 → s'.regs.get64 rd = (va.signExtend n).setWidth 64) ∧
    s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] maskNone := by
  subst hs'
  exact ⟨⟨hle64, by rw [Reg64s.get64_set64_same, hrv]⟩,
    fun hz1 _ => by rw [Reg64s.get64_set64_same, hrvz hz1], rfl, frame_set64_one s rd rv⟩

private theorem opSext_pairs_elim {m n : Nat}
    (h : (x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (m + 1) n) = true) :
    (m = 8 ∧ n = 16) ∨ (m = 8 ∧ n = 32) ∨ (m = 8 ∧ n = 64) ∨
    (m = 16 ∧ n = 32) ∨ (m = 16 ∧ n = 64) ∨ (m = 32 ∧ n = 64) := by
  obtain ⟨⟨hm0, hn0⟩, hlt⟩ := Bool.and_eq_true_iff.mp h |>.imp Bool.and_eq_true_iff.mp id
  rcases mem_x64BitWidths hm0 with rfl | rfl | rfl | rfl <;>
    rcases mem_x64BitWidths hn0 with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd hlt (by decide)
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
private theorem opSext_fin32 {m : Nat} {z32 : Bool} {rd : Reg64} {va : BitVec m} {s : MachineData}
    {s' : MachineData}
    (hs' : s' = { s with regs := s.regs.set64 rd ((va.signExtend 32).setWidth 64) }) :
    GprHolds (s'.regs.get64 rd) (.bits 32) (va.signExtend 32) ∧
    (z32 = true → True → s'.regs.get64 rd = (va.signExtend 32).setWidth 64) ∧
    s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] maskNone := by
  subst hs'
  exact ⟨⟨by decide, by rw [Reg64s.get64_set64_same,
      BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]⟩,
    fun _ _ => Reg64s.get64_set64_same .., rfl, frame_set64_one s rd _⟩
private theorem opSext_fin64 {m : Nat} {z32 : Bool} {rd : Reg64} {va : BitVec m} {s : MachineData}
    (hz : z32 = true → 64 = 32 ∧ (m = 8 ∨ m = 16)) {s' : MachineData}
    (hs' : s' = { s with regs := s.regs.set64 rd (va.signExtend 64) }) :
    GprHolds (s'.regs.get64 rd) (.bits 64) (va.signExtend 64) ∧
    (z32 = true → 64 = 32 → s'.regs.get64 rd = (va.signExtend 64).setWidth 64) ∧
    s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] maskNone :=
  opSext_fin (by decide) (va.signExtend 64) (BitVec.setWidth_eq _)
    (fun hz1 => absurd (hz hz1).1 (by decide)) hs'

private theorem opSext_rd_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (m n : Nat)
    {pa : PArg Reg64 RegMm CondCode (.bits m)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec m} {s : MachineData}
    (hz : z32 = true → n = 32 ∧ (m = 8 ∨ m = 16)) (hc : opSextIns m n pa rd = some (c, clob))
    (hpa : x64Mach.PArgHolds s (.bits m) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits n) (va.signExtend n) ∧
      (z32 = true → n = 32 → s'.regs.get64 rd = (va.signExtend n).setWidth 64) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  cases hmnb : x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (m + 1) n with
  | false => delta opSextIns at hc; rw [hmnb] at hc; cases hc
  | true =>
    have hpairs := opSext_pairs_elim hmnb
    have hle64 : n ≤ 64 := by
      rcases hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;> decide
    delta opSextIns at hc; rw [hmnb, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc
    clear hmnb
    cases pa with
    | vec _ => cases hc
    | imm ca =>
      cases hc; rcases hpa with rfl; simp only [emitClean_cons, emitClean_nil]
      refine x64_wp_step_last (fallsTo_moviD s rd ((ca.signExtend n).setWidth 64)) fun _ hs' =>
        opSext_fin hle64 _ (by rw [BitVec.setWidth_setWidth_of_le _ hle64, BitVec.setWidth_eq])
          (fun _ => rfl) hs'
    | gpr rs =>
      rcases hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hc; simp only [emitClean_cons, emitClean_nil]
        refine x64_wp_step_last (fallsTo_movsx8 .W32 (.inl rfl) s rd rs) fun _ hs' => ?_
        rw [hpa.2] at hs'
        exact opSext_fin (by decide) ((va.signExtend 32).setWidth 64)
          (by rw [BitVec.setWidth_setWidth_of_le _ (by decide)]
              exact setWidth_signExtend_of_le (by decide) (by decide) va)
          (fun hz1 => absurd (hz hz1).1 (by decide)) hs'
      · cases hc; simp only [emitClean_cons, emitClean_nil]
        refine x64_wp_step_last (fallsTo_movsx8 .W32 (.inl rfl) s rd rs) fun _ hs' =>
          opSext_fin32 (hpa.2 ▸ hs')
      · cases hc; simp only [emitClean_cons, emitClean_nil]
        refine x64_wp_step_last (fallsTo_movsx8 .W64 (.inr rfl) s rd rs) fun _ hs' =>
          opSext_fin64 hz (hpa.2 ▸ hs')
      · cases hc; simp only [emitClean_cons, emitClean_nil]
        refine x64_wp_step_last (fallsTo_movsx16 .W32 (.inl rfl) s rd rs) fun _ hs' =>
          opSext_fin32 (hpa.2 ▸ hs')
      · cases hc; simp only [emitClean_cons, emitClean_nil]
        refine x64_wp_step_last (fallsTo_movsx16 .W64 (.inr rfl) s rd rs) fun _ hs' =>
          opSext_fin64 hz (hpa.2 ▸ hs')
      · cases hc; simp only [emitClean_cons, emitClean_nil]
        refine x64_wp_step_last (fallsTo_movsx32 s rd rs) fun _ hs' => opSext_fin64 hz (hpa.2 ▸ hs')
private def opTruncArm {m n : Nat} (w : Width) (pa : PArg Reg64 RegMm CondCode (.bits m))
    (rd : Reg64) : Option (List Instr × FlagMask) :=
  match pa with
  | .imm ca => some ([moviI rd ((ca.setWidth n).setWidth 64)], maskNone)
  | .gpr r => if r == rd then some ([], maskNone) else some ([movWI w rd r], maskNone)
  | .vec _ => none

private theorem opTrunc_step_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (m : Nat)
    (w : Width) {pa : PArg Reg64 RegMm CondCode (.bits m)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec m} {s : MachineData}
    (hle : w.bits ≤ m) (hz : z32 = true → w.bits = 32 ∧ m = 64 ∧ pa ≠ .gpr rd)
    (harm : opTruncArm (n := w.bits) w pa rd = some (c, clob))
    (hpa : x64Mach.PArgHolds s (.bits m) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits w.bits) (va.setWidth w.bits) ∧
      (z32 = true → w.bits = 32 → s'.regs.get64 rd = (va.setWidth w.bits).setWidth 64) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  cases pa with
  | vec _ => cases harm
  | imm ca =>
    cases harm; rcases hpa with rfl; simp only [emitClean_cons, emitClean_nil]
    refine x64_wp_step_last (fallsTo_moviD s rd ((ca.setWidth w.bits).setWidth 64)) fun _ h => ?_
    subst h
    exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth]),
      fun _ _ => Reg64s.get64_set64_same .., rfl, frame_set64_one s rd _⟩
  | gpr rs =>
    dsimp only [opTruncArm] at harm
    cases hrr : (rs == rd) with
    | true =>
      rw [ite_eq_left hrr] at harm; cases harm
      have heq := (beq_reg64_iff rs rd).1 hrr; subst rs
      exact _root_.Program.wp_nil ⟨(GprHolds.bits_iff w _ _).2 (by rw [← hpa.2,
          BitVec.setWidth_setWidth_of_le _ hle]),
        fun hz1 _ => absurd rfl (hz hz1).2.2, rfl, Machine.Frame.refl _ _ _ _ _⟩
    | false =>
      rw [hrr, ite_eq_right Bool.false_ne_true] at harm; cases harm
      simp only [emitClean_cons, emitClean_nil]
      refine x64_wp_step_last (fallsTo_movW w s rd rs) fun _ h => ?_; subst h
      exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_movWVal,
          ← hpa.2, BitVec.setWidth_setWidth_of_le _ hle]),
        fun _ hw32 => by
          have hw' := width_eq_W32_of_bits hw32; subst hw'
          rw [Reg64s.get64_set64_same]; dsimp only [movWVal]
          rw [← hpa.2, BitVec.setWidth_setWidth_of_le _ hle],
        rfl, frame_set64_one s rd _⟩

private theorem opTrunc_rd_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (m n : Nat)
    {pa : PArg Reg64 RegMm CondCode (.bits m)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec m} {s : MachineData}
    (hz : z32 = true → n = 32 ∧ m = 64 ∧ pa ≠ .gpr rd) (hc : opTruncIns m n pa rd = some (c, clob))
    (hpa : x64Mach.PArgHolds s (.bits m) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits n) (va.setWidth n) ∧
      (z32 = true → n = 32 → s'.regs.get64 rd = (va.setWidth n).setWidth 64) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  cases hcond : x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (n + 1) m with
  | false => delta opTruncIns at hc; rw [hcond] at hc; cases hc
  | true =>
    obtain ⟨⟨_, hn0⟩, hlt⟩ := Bool.and_eq_true_iff.mp hcond |>.imp Bool.and_eq_true_iff.mp id
    have hn := mem_x64BitWidths hn0
    have hle : n ≤ m := Nat.le_of_succ_le (Nat.ble_eq.mp hlt)
    delta opTruncIns at hc; rw [hcond, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc
    clear hcond hn0 hlt
    rcases hn with rfl | rfl | rfl | rfl
    · exact opTrunc_step_wp z32 m .W8 hle hz (by cases pa <;> exact hc) hpa
    · exact opTrunc_step_wp z32 m .W16 hle hz (by cases pa <;> exact hc) hpa
    · exact opTrunc_step_wp z32 m .W32 hle hz (by cases pa <;> exact hc) hpa
    · cases hc

private theorem opBswap_gpr_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (hw : w = .W16 ∨ w = .W32 ∨ w = .W64) (rs rd : Reg64) {c : List Instr}
    {clob : FlagMask} {va : BitVec w.bits} {s : MachineData}
    (hz : z32 = true → w.bits = 32) (hc : opBswapIns w.bits (.gpr rs) rd = some (c, clob))
    (hra : (s.regs.get64 rs).setWidth w.bits = va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits w.bits) (bswapBits va) ∧
      (z32 = true → w.bits = 32 → s'.regs.get64 rd = (bswapBits va).setWidth 64) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  rcases hw with rfl | rfl | rfl
  · cases hc; simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
    refine Program.wp.append (wp_optMovW .W16 s rd rs hra) fun s1 h1 => ?_
    refine x64_wp_step_last (fallsTo_rolw8 s1 rd) fun _ h2 => ?_
    rcases h2 with ⟨rv, st, hrv, hpf, hzf, hsf, rfl⟩
    exact ⟨⟨by decide, by rw [Reg64s.get64_set64_same, hrv, h1.1]⟩, (fun _ h => by cases h),
      h1.2.2.1, x64_frame_of_eq (fun r hr => by
        have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm, h1.2.1 r hne]) h1.2.2.2.1
      (updFlags_maskCF_OF (hpf.trans (congrArg StatusFlags.pf h1.2.2.2.2))
        (hzf.trans (congrArg StatusFlags.zf h1.2.2.2.2))
        (hsf.trans (congrArg StatusFlags.sf h1.2.2.2.2)))⟩
  · cases hc; simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
    refine Program.wp.append (wp_optMovW .W32 s rd rs hra) fun s1 h1 => ?_
    refine x64_wp_step_last (fallsTo_bswap32 s1 rd) fun _ h2 => ?_; subst h2
    exact ⟨(GprHolds.bits_iff .W32 _ _).2
        (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth .W32, h1.1]),
      fun _ _ => by rw [Reg64s.get64_set64_same, h1.1], h1.2.2.1,
      x64_frame_of_eq (fun r hr => by
        have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm, h1.2.1 r hne])
        h1.2.2.2.1 (updFlags_of_status_eq h1.2.2.2.2 _)⟩
  · cases hc; simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
    refine Program.wp.append (wp_optMovW .W64 s rd rs hra) fun s1 h1 => ?_
    refine x64_wp_step_last (fallsTo_bswap64 s1 rd) fun _ h2 => ?_; subst h2
    exact ⟨(GprHolds.bits_iff .W64 _ _).2
        (by rw [Reg64s.get64_set64_same, BitVec.setWidth_eq, ← h1.1, BitVec.setWidth_eq]),
      fun hz1 => absurd (hz hz1) (by decide), h1.2.2.1,
      x64_frame_of_eq (fun r hr => by
        have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm, h1.2.1 r hne])
        h1.2.2.2.1 (updFlags_of_status_eq h1.2.2.2.2 _)⟩

private theorem opBswap_rd_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (n : Nat)
    {pa : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec n} {s : MachineData}
    (hz : z32 = true → n = 32) (hc : opBswapIns n pa rd = some (c, clob))
    (hpa : x64Mach.PArgHolds s (.bits n) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits n) (bswapBits va) ∧
      (z32 = true → n = 32 → s'.regs.get64 rd = (bswapBits va).setWidth 64) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  have hwn : ∃ w : Width, (w = .W16 ∨ w = .W32 ∨ w = .W64) ∧ w.bits = n := by
    by_cases h16 : n = 16; · exact ⟨.W16, .inl rfl, h16.symm⟩
    by_cases h32 : n = 32; · exact ⟨.W32, .inr (.inl rfl), h32.symm⟩
    by_cases h64 : n = 64; · exact ⟨.W64, .inr (.inr rfl), h64.symm⟩
    delta opBswapIns opBswapIns.match_1 at hc
    rw [dif_neg_p h16, dif_neg_p h32, dif_neg_p h64] at hc
    cases pa <;> cases hc
  obtain ⟨w, hw, rfl⟩ := hwn
  cases pa with
  | vec _ => rcases hw with rfl | rfl | rfl <;> cases hc
  | gpr rs => exact opBswap_gpr_wp z32 w hw rs rd hz hc hpa.2
  | imm ca =>
    rcases hpa with rfl
    have hce : c = [moviI rd ((bswapBits ca).setWidth 64)] ∧ clob = maskNone := by
      rcases hw with rfl | rfl | rfl <;> (cases hc; exact ⟨rfl, rfl⟩)
    rcases hce with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
    refine x64_wp_step_last (fallsTo_moviD s rd ((bswapBits ca).setWidth 64)) fun _ h => ?_; subst h
    exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth]),
      fun _ _ => Reg64s.get64_set64_same .., rfl, frame_set64_one s rd _⟩

private theorem opCopyBool_rd_wp [Host] {E : Int64 → MachineData → Prop}
    {pa : PArg Reg64 RegMm CondCode .bool} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : Bool} {s : MachineData}
    (hc : opCopyBoolIns pa (.gpr rd) = some (c, clob)) (hpa : x64Mach.PArgHolds s .bool pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) .bool va ∧
      (x64Gpr.zeroExtOp (.copy .bool) (pa, ()) (.gpr rd, ()) = true →
        AbiGprHolds (s'.regs.get64 rd) .bool va) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  cases pa with
  | vec _ => cases hc
  | imm b0 =>
    exact Program.wp.mono (opCopyBool_zext_spec trivial hc hpa) fun _ h =>
      ⟨h.1.toGprHolds, fun _ => h.1, h.2.1, h.2.2⟩
  | flag cc =>
    cases hc
    have hcc : cc.interp s.status = va := hpa
    refine Program.wp.mono (wp_setccOnly s rd cc) fun _ h => ?_; subst h
    exact ⟨by dsimp only [GprHolds]
              rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide : 8 ≤ 64), hcc],
      (fun hz => by cases hz), rfl, frame_set64_one s rd _⟩
  | gpr rs =>
    by_cases hrr : (rs == rd) = true
    · have heq := (beq_reg64_iff rs rd).1 hrr; subst rs
      delta opCopyBoolIns at hc; dsimp only at hc; rw [ite_eq_left hrr] at hc; cases hc
      exact _root_.Program.wp_nil ⟨hpa,
        (fun hz => by
          have hf : x64Gpr.zeroExtOp (.copy .bool) (.gpr rd, ()) (.gpr rd, ()) = false := by
            cases rd <;> rfl
          rw [hf] at hz; cases hz),
        rfl, Machine.Frame.refl _ _ _ _ _⟩
    · have hne : rs ≠ rd := fun h => hrr ((beq_reg64_iff rs rd).2 h)
      exact Program.wp.mono (opCopyBool_zext_spec hne hc hpa) fun _ h =>
        ⟨h.1.toGprHolds, fun _ => h.1, h.2.1, h.2.2⟩

private theorem opBoolNot_rd_wp [Host] {E : Int64 → MachineData → Prop}
    {pa : PArg Reg64 RegMm CondCode .bool} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Instr} {clob : FlagMask} {va : Bool} {s : MachineData}
    (hc : opBoolNotIns pa pd = some (c, clob)) (hpa : x64Mach.PArgHolds s .bool pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      x64Mach.PDstHolds s' .bool pd (!va) ∧
      (∀ rd, pd = .gpr rd → x64Gpr.zeroExtOp (.not .bool) (pa, ()) (.gpr rd, ()) = true →
        AbiGprHolds (s'.regs.get64 rd) .bool (!va)) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' pd.gprs [] clob) E s := by
  cases pd with
  | vec _ => cases hc
  | flag ccDst =>
    cases pa with
    | flag ccSrc =>
      delta opBoolNotIns at hc; dsimp only at hc
      cases hcc : ccDst == x64NegCond ccSrc with
      | false => rw [hcc] at hc; cases hc
      | true =>
        rw [hcc] at hc; have hcc' := (beq_cond_iff ccDst _).1 hcc; cases hc
        refine _root_.Program.wp_nil
          ⟨?_, (fun _ h => by cases h), rfl, Machine.Frame.refl _ _ _ _ _⟩
        dsimp only [Machine.PDstHolds, Machine.PArgHolds, x64Mach] at hpa ⊢
        rw [hcc', x64NegCond_interp, hpa]
    | _ => cases hc
  | gpr rd =>
    cases pa with
    | vec _ => cases hc
    | imm b0 =>
      rcases hpa with rfl
      exact Program.wp.mono (opBoolNot_imm_zext_spec hc) fun _ h =>
        ⟨h.1.toGprHolds, fun _ h' _ => by cases h'; exact h.1, h.2.1, h.2.2⟩
    | flag c0 =>
      cases hc
      have hcc : (x64NegCond c0).interp s.status = !va := by
        rw [x64NegCond_interp]; exact congrArg (!·) hpa
      refine Program.wp.mono (wp_setccOnly s rd (x64NegCond c0)) fun _ h => ?_; subst h
      exact ⟨by dsimp only [Machine.PDstHolds, x64Mach, GprHolds]
                rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide : 8 ≤ 64), hcc],
        (fun _ h hz => by cases h; cases hz), rfl, frame_set64_one s rd _⟩
    | gpr rs =>
      delta opBoolNotIns at hc; dsimp only at hc
      by_cases hrs : (rs == rd) = true
      · have heq := (beq_reg64_iff rs rd).1 hrs; subst rs
        rw [ite_eq_left hrs] at hc; cases hc; simp only [emitClean_cons, emitClean_nil]
        refine x64_wp_step_last (fallsTo_xor8_one s rd) fun _ h => ?_
        rcases h with ⟨st', _, rfl⟩
        have hxa : ((s.regs.get64 rd).setWidth 8 ^^^ 1#8) = BitVec.ofNat 8 (!va).toNat := by
          rw [show (s.regs.get64 rd).setWidth 8 = BitVec.ofNat 8 va.toNat from hpa]
          cases va <;> rfl
        exact ⟨by dsimp only [Machine.PDstHolds, x64Mach, GprHolds]
                  rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide : 8 ≤ 64), hxa],
          (fun _ heq hz => by cases heq; cases hz), rfl, frame_set64_all s rd _ st'⟩
      · rw [ite_eq_right hrs] at hc; cases hc; simp only [emitClean_cons, emitClean_nil]
        refine x64_wp_step_dir (fallsTo_movzx8 s rd rs) fun _ hs1 => ?_; subst hs1
        refine x64_wp_step_last (fallsTo_xor8_one _ rd) fun _ h2 => ?_
        rcases h2 with ⟨st', _, rfl⟩
        have hxa : ((((s.regs.set64 rd (((s.regs.get64 rs).setWidth 8).setWidth 64)).get64
            rd).setWidth 8) ^^^ 1#8) = BitVec.ofNat 8 (!va).toNat := by
          have hrs8 : (s.regs.get64 rs).setWidth 8 = BitVec.ofNat 8 va.toNat := hpa
          rw [Reg64s.get64_set64_same, BitVec.setWidth_setWidth_of_le _ (by decide),
            BitVec.setWidth_eq, hrs8]; cases va <;> rfl
        exact ⟨by dsimp only [Machine.PDstHolds, x64Mach, GprHolds]
                  rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide : 8 ≤ 64), hxa],
          (fun _ heq hz => by cases heq; cases hz), rfl, x64_frame_of_eq (fun r hr => by
            have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
            rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm,
              Reg64s.get64_set64_of_ne _ rd r _ hne.symm]) rfl (updFlags_maskAll _ _)⟩

private theorem opBoolBin_step_rd [Host] {E : Int64 → MachineData → Prop}
    (op : Bool → Bool → Bool) (insFn : Dst .W8 → Operand .W8 → Operation .W8)
    (bvOp : BitVec 8 → BitVec 8 → BitVec 8)
    (fb : ∀ dst src s0, Directive.FallsTo (ins8 (insFn (.reg (b8 dst)) (.reg (b8 src)))) s0
      (fun s' => ∃ status, status.zf = decide (bvOp ((s0.regs.get64 dst).setWidth 8)
          ((s0.regs.get64 src).setWidth 8) = 0#8) ∧
        s' = { s0 with regs := s0.regs.set64 dst ((s0.regs.get64 dst).replaceLow
          (bvOp ((s0.regs.get64 dst).setWidth 8) ((s0.regs.get64 src).setWidth 8))), status }))
    (hrel : ∀ a b : Bool,
      bvOp (BitVec.ofNat 8 a.toNat) (BitVec.ofNat 8 b.toNat) = BitVec.ofNat 8 (op a b).toNat)
    {rd d2 ra rb : Reg64} {x y : Bool} {s : MachineData}
    (hd1 : (s.regs.get64 rd).setWidth 8 = BitVec.ofNat 8 x.toNat)
    (hd2 : (s.regs.get64 d2).setWidth 8 = BitVec.ofNat 8 y.toNat) :
    _root_.Program.wp [ins8 (insFn (.reg (b8 rd)) (.reg (b8 d2)))] (fun s' =>
      GprHolds (s'.regs.get64 rd) .bool (op x y) ∧
      (x64HasAllImm (sig := [.bool, .bool]) (.gpr ra, .gpr rb, ()) = true →
        AbiGprHolds (s'.regs.get64 rd) .bool (op x y)) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] maskAll) E s := by
  refine x64_wp_step_last (fb rd d2 s) fun _ h => ?_
  rcases h with ⟨st, _, rfl⟩
  exact ⟨by dsimp only [GprHolds]
            rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide : 8 ≤ 64),
              hd1, hd2, hrel],
    (fun hz => by cases hz), rfl, frame_set64_all s rd _ st⟩

private theorem opBoolBin_gprImm_rd_wp [Host] {E : Int64 → MachineData → Prop}
    (op : Bool → Bool → Bool) (insFn : Dst .W8 → Operand .W8 → Operation .W8)
    (bvOp : BitVec 8 → BitVec 8 → BitVec 8) (hcomm : ∀ x y, op x y = op y x)
    (fb : ∀ dst src s0, Directive.FallsTo (ins8 (insFn (.reg (b8 dst)) (.reg (b8 src)))) s0
      (fun s' => ∃ status, status.zf = decide (bvOp ((s0.regs.get64 dst).setWidth 8)
          ((s0.regs.get64 src).setWidth 8) = 0#8) ∧
        s' = { s0 with regs := s0.regs.set64 dst ((s0.regs.get64 dst).replaceLow
          (bvOp ((s0.regs.get64 dst).setWidth 8) ((s0.regs.get64 src).setWidth 8))), status }))
    (hrel : ∀ a b : Bool,
      bvOp (BitVec.ofNat 8 a.toNat) (BitVec.ofNat 8 b.toNat) = BitVec.ofNat 8 (op a b).toNat)
    {pa pb : PArg Reg64 RegMm CondCode .bool} {rd : Reg64} {c : List Instr} {clob : FlagMask}
    {va vb : Bool} {s : MachineData}
    (hkept : (∃ ra rb, pa = .gpr ra ∧ pb = .gpr rb) ∨ (∃ a b, pa = .imm a ∧ pb = .imm b))
    (hc : opBoolBinIns op insFn pa pb (.gpr rd) = some (c, clob))
    (hpa : x64Mach.PArgHolds s .bool pa va) (hpb : x64Mach.PArgHolds s .bool pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) .bool (op va vb) ∧
      (x64HasAllImm (sig := [.bool, .bool]) (pa, pb, ()) = true →
        AbiGprHolds (s'.regs.get64 rd) .bool (op va vb)) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  rcases hkept with ⟨ra, rb, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
  · delta opBoolBinIns at hc; dsimp only at hc
    by_cases har : (ra == rd) = true
    · have heq := (beq_reg64_iff ra rd).1 har; subst ra
      rw [ite_eq_left har] at hc; delta boolBinSelfIns at hc; dsimp only at hc; cases hc
      simp only [emitClean_cons, emitClean_nil]
      exact opBoolBin_step_rd op insFn bvOp fb hrel hpa hpb
    · rw [ite_eq_right har] at hc
      by_cases hbr : (rb == rd) = true
      · have heq := (beq_reg64_iff rb rd).1 hbr; subst rb
        rw [ite_eq_left hbr] at hc; delta boolBinSelfIns at hc; dsimp only at hc; cases hc
        simp only [emitClean_cons, emitClean_nil]; rw [hcomm]
        exact opBoolBin_step_rd op insFn bvOp fb hrel hpb hpa
      · rw [ite_eq_right hbr] at hc
        delta boolBinDstIns boolArgTo8I at hc; dsimp only at hc; cases hc
        simp only [emitClean_cons, emitClean_nil]
        have hrb_ne : rb ≠ rd := fun h => hbr ((beq_reg64_iff rb rd).2 h)
        refine x64_wp_step_dir (fallsTo_boolArgTo8 s rd
          (show boolArgTo8I rd (.gpr ra) = some (x64InsI .W8 (.mov (.reg (b8 rd)) (.reg
            (b8 ra)))) from rfl) hpa) fun _ h1 => ?_
        rcases h1 with ⟨rv1, hrv1, rfl⟩
        refine x64_wp_step_last (fb rd rb _) fun _ h2 => ?_
        rcases h2 with ⟨st, _, rfl⟩
        exact ⟨by dsimp only [GprHolds]
                  rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide : 8 ≤ 64),
                    Reg64s.get64_set64_same, hrv1, Reg64s.get64_set64_of_ne _ rd rb _ hrb_ne.symm,
                    show (s.regs.get64 rb).setWidth 8 = BitVec.ofNat 8 vb.toNat from hpb, hrel],
          (fun hz => by cases hz), rfl, x64_frame_of_eq (fun r hr => by
            have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
            rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm,
              Reg64s.get64_set64_of_ne _ rd r _ hne.symm]) rfl (updFlags_maskAll _ _)⟩
  · rcases hpa with rfl; rcases hpb with rfl; cases hc
    simp only [emitClean_cons, emitClean_nil]
    refine x64_wp_step_last (fallsTo_moviD s rd (BitVec.ofNat 64 (op a b).toNat)) fun _ h => ?_
    subst h
    exact ⟨by dsimp only [GprHolds]; rw [Reg64s.get64_set64_same]; cases op a b <;> rfl,
      (fun _ => by dsimp only [AbiGprHolds]; rw [Reg64s.get64_set64_same]), rfl,
      frame_set64_one s rd _⟩
private def z32Select (w : Width) (pc : PArg Reg64 RegMm CondCode .bool)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) : Bool :=
  (w == .W32) && match pc with
    | .imm b => match if b then pa else pb with
      | .imm _ => true | .gpr rs => rs != rd | .vec _ => false
    | .flag _ | .gpr _ => match pa with
      | .gpr ra => match pb with | .gpr rb => !(ra == rb && ra == rd) | .imm _ | .vec _ => true
      | .imm _ | .vec _ => true
    | .vec _ => false
private def z32Shift (w : Width) (pb : PArg Reg64 RegMm CondCode (.bits w.bits)) : Bool :=
  (w == .W32) && match pb with | .imm cb => cb.toNat % 32 != 0 | .gpr _ => true | .vec _ => false
private def z32CopyBits {n : Nat} (w : Width) (pa : PArg Reg64 RegMm CondCode (.bits n))
    (rd : Reg64) : Bool :=
  (w == .W32) && match pa with | .imm _ => true | .gpr rs => rs != rd | .vec _ => false

private theorem z32Select_spec {w : Width} {pc : PArg Reg64 RegMm CondCode .bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    (hz1 : z32Select w pc pa pb rd = true) :
    w = .W32 ∧ ∀ ra, ¬(pa = .gpr ra ∧ pb = .gpr ra ∧ ra = rd) := by
  obtain ⟨hw', hm'⟩ := Bool.and_eq_true_iff.mp hz1
  refine ⟨(by cases w <;> first | rfl | cases hw'), fun ra ⟨h1, h2, h3⟩ => ?_⟩
  subst h1 h2 h3
  cases pc with
  | imm b =>
    cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte, bne] at hm'
                 rw [(beq_reg64_iff ra ra).2 rfl] at hm'; cases hm')
  | flag _ | gpr _ => dsimp only at hm'; rw [(beq_reg64_iff ra ra).2 rfl] at hm'; cases hm'
  | vec _ => cases hm'

private theorem z32Select_of_zeroExt {w : Width} {pc : PArg Reg64 RegMm CondCode .bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    (hze : x64Gpr.zeroExtOp (.select (.bits w.bits)) (pc, pa, pb, ()) (.gpr rd, ()) = true) :
    w = .W32 ∧ z32Select w pc pa pb rd = true := by
  have hw32 : w = .W32 := by cases w <;> first | rfl | cases hze
  subst hw32
  have hzu : x64ZeroUpper32Op (.select (.bits 32)) (pc, pa, pb, ()) (.gpr rd, ()) = true :=
    ite_tf hze
  rw [x64ZeroUpper32Op_bits32] at hzu
  refine ⟨rfl, ?_⟩
  dsimp only [z32Select]; rw [show (Width.W32 == .W32) = true from rfl, Bool.true_and]
  cases pc with
  | vec _ => exact hzu
  | flag _ | gpr _ =>
    cases pa with
    | gpr _ => cases pb <;> exact hzu
    | imm _ | vec _ => exact hzu
  | imm b =>
    cases b with
    | true => cases pa <;> exact hzu
    | false => cases pb <;> exact hzu
private theorem select_hz_abi {w : Width} {pc : PArg Reg64 RegMm CondCode .bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {vc : Bool} {va vb : BitVec w.bits} {s' : MachineData}
    (hzv : z32Select w pc pa pb rd = true → w = .W32 →
      s'.regs.get64 rd = (if vc then va else vb).setWidth 64)
    (hze : x64Gpr.zeroExtOp (.select (.bits w.bits)) (pc, pa, pb, ()) (.gpr rd, ()) = true) :
    AbiGprHolds (s'.regs.get64 rd) (.bits w.bits) (if vc then va else vb) :=
  let ⟨hw32, hz1⟩ := z32Select_of_zeroExt hze; ⟨width_bits_le_64 w, hzv hz1 hw32⟩
private def SelectWpPost {n : Nat} (pc : PArg Reg64 RegMm CondCode .bool)
    (pa pb : PArg Reg64 RegMm CondCode (.bits n)) (rd : Reg64) (clob : FlagMask)
    (scrOut : List (Reg64 × BitVec 64)) (vc : Bool) (va vb : BitVec n)
    (s s' : MachineData) : Prop :=
  GprHolds (s'.regs.get64 rd) (.bits n) (if vc then va else vb) ∧
  (x64Gpr.zeroExtOp (.select (.bits n)) (pc, pa, pb, ()) (PDst.gpr rd, ()) = true →
    AbiGprHolds (x64Mach.getGpr s' rd) (.bits n) (if vc then va else vb)) ∧
  x64Mach.mem s' = x64Mach.mem s ∧
  x64Mach.Frame x64CondReads s s' ([rd] ++ x64Scratch) [] clob ∧
  ScrOk x64Mach x64Scratch scrOut s'

private theorem select_gpr_fallback [Host] {E : Int64 → MachineData → Prop}
    {scr : List (Reg64 × BitVec 64)} {w : Width} {rc : Reg64}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {ci : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vc : Bool} {va vb : BitVec w.bits} {s : MachineData}
    (hfb : (selectFlagSeqScrIns scr w .nz pa pb rd).map
      (fun p => (x64InsI .W8 (.test (.reg (b8 rc)) (.reg (b8 rc))) :: p.1, maskAll, p.2.2)) =
      some (ci, clob, scrOut))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hrd_sc : rd ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hc' : x64Mach.PArgHolds s .bool (.gpr rc) vc) (ha : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean ci)
      (SelectWpPost (.gpr rc) pa pb rd clob scrOut vc va vb s) E s := by
  obtain ⟨⟨seq, cl0, scr1⟩, hseq, hmk⟩ := Option.map_eq_some_iff.mp hfb; cases hmk
  simp only [emitClean_cons]
  refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_testb_self s rc hc')) fun s1 h1 => ?_
  rcases h1 with ⟨st', rfl, hnz⟩
  have ha1 : x64Mach.PArgHolds { s with status := st' } (.bits w.bits) pa va := by
    cases pa <;> exact ha
  have hb1 : x64Mach.PArgHolds { s with status := st' } (.bits w.bits) pb vb := by
    cases pb <;> exact hb
  refine Program.wp.mono (selectFlagSeqScr_wp (z32Select w (.gpr rc) pa pb rd) w .nz scr
    z32Select_spec hseq hrd_sc hargs hscr ha1 hb1) fun s2 h2 => ?_
  have hrd2 : (s2.regs.get64 rd).setWidth w.bits = if vc then va else vb := by
    rw [← hnz]; exact h2.1
  have hzv2 : z32Select w (.gpr rc) pa pb rd = true → w = .W32 →
      s2.regs.get64 rd = (if vc then va else vb).setWidth 64 := fun h1 h2w => by
    rw [← hnz]; exact h2.2.1 h1 h2w
  exact ⟨(GprHolds.bits_iff w _ _).2 hrd2, select_hz_abi hzv2, h2.2.2.2.1,
    x64_frame_of_eq h2.2.2.1 h2.2.2.2.2.1 (updFlags_maskAll _ _), h2.2.2.2.2.2.2⟩

private def x64SelectScrBody (scr : List (Reg64 × BitVec 64)) (w : Width)
    (pc : PArg Reg64 RegMm CondCode .bool)
    (p q : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    Option (List Instr × FlagMask × List (Reg64 × BitVec 64)) :=
  match pc with
  | .imm b => (opCopyBitsIns w (if b then p else q) rd).map fun x => (x.1, x.2, scr)
  | .flag cc => selectFlagSeqScrIns scr w cc p q rd
  | .gpr rc =>
    let fast? : Option (List Instr × FlagMask × List (Reg64 × BitVec 64)) :=
      match p, q with
      | .imm ca, .imm cb => (selectGprMaskIns w rc ca cb rd).map fun x => (x.1, x.2, scr)
      | _, _ => none
    match fast? with
    | some res => some res
    | none =>
      (selectFlagSeqScrIns scr w .nz p q rd).map fun x =>
        (x.1.cons (x64InsI .W8 (.test (.reg (b8 rc)) (.reg (b8 rc)))), maskAll, x.2.2)
  | .vec _ => none

private theorem x64Gpr_opScr_select_wp [Host] {E : Int64 → MachineData → Prop}
    {scr : List (Reg64 × BitVec 64)} {n : Nat} {pc : PArg Reg64 RegMm CondCode .bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {ci : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vc : Bool} {va vb : BitVec n} {s : MachineData}
    (hw : withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) (fun w pq =>
        x64SelectScrBody scr w pc pq.1 pq.2 rd) = some (ci, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bool, .bits n, .bits n]) (pc, pa, pb, ()), r ∉ x64Scratch)
    (hrd_sc : rd ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hc' : x64Mach.PArgHolds s .bool pc vc) (ha : x64Mach.PArgHolds s (.bits n) pa va)
    (hb : x64Mach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean ci)
      (SelectWpPost pc pa pb rd clob scrOut vc va vb s) E s := by
  refine withWidth_elim hw fun w hn hw' => ?_; clear hw; subst hn
  delta x64SelectScrBody at hw'
  cases pc with
  | vec _ => cases hw'
  | imm b0 =>
    rcases hc' with rfl
    obtain ⟨c0, cl0, hc0', hmk⟩ := opt_map_eq3 hw'; cases hmk; clear hw'
    have hpa' : x64Mach.PArgHolds s (.bits w.bits) (if b0 then pa else pb)
      (if b0 then va else vb) := by cases b0 <;> assumption
    have hne : z32Select w (.imm b0) pa pb rd = true →
        w = .W32 ∧ (if b0 then pa else pb) ≠ .gpr rd := fun hz1 => by
      obtain ⟨hw32b, hmt⟩ := Bool.and_eq_true_iff.mp hz1
      refine ⟨(by cases w <;> first | rfl | cases hw32b), fun heq => ?_⟩
      dsimp only at hmt; rw [heq] at hmt
      dsimp only [bne] at hmt; rw [(beq_reg64_iff rd rd).2 rfl] at hmt; cases hmt
    refine Program.wp.mono (opCopyBits_rd_wp (z32Select w (.imm b0) pa pb rd) w hne hc0' hpa')
      fun s' h => ⟨h.1, select_hz_abi h.2.1, h.2.2.1, frame_weaken_rd h.2.2.2,
        scrOk_of_frame_rd hscr hrd_sc h.2.2.2⟩
  | flag cc =>
    have hcc : cc.interp s.status = vc := hc'
    refine Program.wp.mono (selectFlagSeqScr_wp (z32Select w (.flag cc) pa pb rd) w cc scr
      z32Select_spec hw' hrd_sc (arg3_not_sc hargs) hscr ha hb) fun s' h => ?_
    have hrd' : (s'.regs.get64 rd).setWidth w.bits = if vc then va else vb := by
      rw [← hcc]; exact h.1
    have hzv' : z32Select w (.flag cc) pa pb rd = true → w = .W32 →
        s'.regs.get64 rd = (if vc then va else vb).setWidth 64 := fun h1 h2 => by
      rw [← hcc]; exact h.2.1 h1 h2
    exact ⟨(GprHolds.bits_iff w _ _).2 hrd', select_hz_abi hzv', h.2.2.2.1,
      x64_frame_of_eq h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  | gpr rc =>
    have hargs2 : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch := fun r hr =>
      arg3_not_sc hargs r (List.mem_cons_of_mem rc hr)
    dsimp only at hw'
    cases pa with
    | gpr _ | vec _ => exact select_gpr_fallback hw' hargs2 hrd_sc hscr hc' ha hb
    | imm ca =>
      cases pb with
      | gpr _ | vec _ => exact select_gpr_fallback hw' hargs2 hrd_sc hscr hc' ha hb
      | imm cb =>
        rcases ha with rfl; rcases hb with rfl; dsimp only at hw'
        cases hgm : selectGprMaskIns w rc ca cb rd with
        | none => rw [hgm] at hw'; exact select_gpr_fallback hw' hargs2 hrd_sc hscr hc' rfl rfl
        | some p =>
          rcases p with ⟨c0, cl0⟩; rw [hgm] at hw'; cases hw'
          refine Program.wp.mono (wp_selectGprMask_z (z32Select w (.gpr rc) (.imm ca) (.imm cb) rd)
            w rc hgm hc') fun s' h =>
            ⟨(GprHolds.bits_iff w _ _).2 h.1, select_hz_abi h.2.1, h.2.2.2.1,
              x64_frame_of_eq (fun r hr => h.2.2.1 r fun hm' => hr (List.mem_append_left _ hm'))
                h.2.2.2.2.1 h.2.2.2.2.2,
              scrOk_mono hscr fun r hr => h.2.2.1 r fun hm' =>
                hrd_sc (List.mem_singleton.mp hm' ▸ hr)⟩

private def OpScrGoal (h : x64Mach.Host) (k : Nat) {sig rs : List Ty}
    (code : OpCode sig rs) (pas : Tup (PArg Reg64 RegMm CondCode) sig)
    (dsts : Tup (PDst Reg64 RegMm CondCode) rs) (vs : Tup Val sig) (P : Tup Val rs → Prop)
    (c : List Directive) (clob : FlagMask) (scrOut : List (Reg64 × BitVec 64))
    (s : MachineData) (post : MachineState → Prop) : Prop :=
  x64Mach.FallsTo x64Gpr.condReads h k c (tupDstGprs dsts ++ x64Scratch) [] clob s
    (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') dsts rvs ∧
        (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
          x64Gpr.zeroExtOp code pas dsts = true →
          AbiGprHolds (x64Mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
        (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
            {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
          pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
          x64Gpr.cmpFlagsOut? co w pa pb pd = some lf →
          FlagCmpOk x64Mach x64Gpr s'
            (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
            (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
      x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s') post
private def isBitsCmp : {sig rs : List Ty} → OpCode sig rs → Bool
  | [_, _], [_], .cmp _ (.bits _) .bool _ => true
  | _, _, _ => false
private theorem not_cmp_of_isBitsCmp_false {sig rs : List Ty} {code : OpCode sig rs}
    (hf : isBitsCmp code = false) {co : CmpOp} {w : Nat}
    {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
    (he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)) : False := by
  subst h1 h2 he; cases hf

private theorem finishGprScr_of_wp {h : x64Mach.Host} {k : Nat}
    {sig : List Ty} {t0 : Ty} {code : OpCode sig [t0]}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {rd : Reg64}
    {ci : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val sig} {v : Val t0} {P : Tup Val [t0] → Prop}
    {s : MachineData} {post : MachineState → Prop} (hf : isBitsCmp code = false) (hp : P (v, ()))
    (hwp : ∀ [Host] (E : Int64 → MachineData → Prop), _root_.Program.wp (emitClean ci) (fun s' =>
      GprHolds (s'.regs.get64 rd) t0 v ∧
      (x64Gpr.zeroExtOp code pas (.gpr rd, ()) = true →
        AbiGprHolds (x64Mach.getGpr s' rd) t0 v) ∧
      x64Mach.mem s' = x64Mach.mem s ∧
      x64Mach.Frame x64CondReads s s' ([rd] ++ x64Scratch) [] clob ∧
      ScrOk x64Mach x64Scratch scrOut s') E s) :
    OpScrGoal h k code pas (.gpr rd, ()) vs P (emitClean ci) clob scrOut s post := by
  dsimp only [OpScrGoal]
  refine x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (hwp _) fun s' h =>
    ⟨⟨⟨(v, ()), hp, TRel.cons h.1 .nil,
      fun {_} ht rd' hd' hz => by cases ht; cases hd'; exact h.2.1 hz,
      fun {_ _ _ _ _ _} h1 h2 he _ _ _ =>
        (not_cmp_of_isBitsCmp_false (h1 := h1) (h2 := h2) hf he).elim⟩,
      h.2.2.1, h.2.2.2.2⟩, h.2.2.2.1⟩

private theorem finishRd_scr {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {sig : List Ty} {m : Nat}
    {code : OpCode sig [.bits m]} {pas : Tup (PArg Reg64 RegMm CondCode) sig}
    {rd : Reg64} {ci : List Instr} {clob : FlagMask}
    {vs : Tup Val sig} {v : BitVec m} {P : Tup Val [.bits m] → Prop}
    {s : MachineData} {post : MachineState → Prop} (hf : isBitsCmp code = false)
    (hscr : ScrOk x64Mach x64Scratch scr s) (hrd_sc : rd ∉ x64Scratch) (hp : P (v, ()))
    (hwp' : ∀ [Host] (E : Int64 → MachineData → Prop), _root_.Program.wp (emitClean ci) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits m) v ∧
      (x64Gpr.zeroExtOp code pas (.gpr rd, ()) = true → s'.regs.get64 rd = v.setWidth 64) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s) :
    OpScrGoal h k code pas (.gpr rd, ()) vs P (emitClean ci) clob scr s post :=
  finishGprScr_of_wp hf hp fun {_} _ =>
    Program.wp.mono (hwp' _) fun _ h =>
      ⟨h.1, fun hz => ⟨h.1.1, h.2.1 hz⟩, h.2.2.1, frame_weaken_rd h.2.2.2,
        scrOk_of_frame_rd hscr hrd_sc h.2.2.2⟩

private theorem finishEmpty_scr {h : x64Mach.Host} {k : Nat}
    {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) (hf : isBitsCmp code = false)
    (hc0' : x64Gpr.op code pas dsts vh = some (c, clob)) (hscr0 : scrOut = []) :
    OpScrGoal h k code pas dsts vs P c clob scrOut s post := by
  subst hscr0; dsimp only [OpScrGoal]
  by_cases hz : ∃ t0, ∃ ht : rs = [t0], ∃ rd, dsts = ht ▸ (.gpr rd, ()) ∧
    x64Gpr.zeroExtOp code pas dsts = true
  · obtain ⟨t0, ht, rd, hd, hze⟩ := hz; subst ht; subst hd
    exact fun hinf kont =>
      x64Gpr_op_zext hze hc0' hargs (dst_gpr_not_sc hdst) hvs hwp hinf fun s' hp hfr => by
        obtain ⟨⟨rv, hpv, hab⟩, hm⟩ := hp
        exact kont s' ⟨⟨(rv, ()), hpv, TRel.cons hab.toGprHolds .nil,
          fun {_} ht' rd' hd' _ => by cases ht'; cases hd'; exact hab,
          fun {_ _ _ _ _ _} h1 h2 he _ _ _ =>
            (not_cmp_of_isBitsCmp_false (h1 := h1) (h2 := h2) hf he).elim⟩,
          hm, fun _ hp' => by cases hp'⟩ hfr
  · exact fun hinf kont =>
      x64Gpr_op_spec hc0' hargs hdst hvs hwp hinf fun s' hp hfr => by
        obtain ⟨⟨rvs, hpv, htr⟩, hm⟩ := hp
        exact kont s' ⟨⟨rvs, hpv, htr,
          fun {_} ht' rd' hd' hze => absurd ⟨_, ht', rd', hd', hze⟩ hz,
          fun {_ _ _ _ _ _} h1 h2 he _ _ _ =>
            (not_cmp_of_isBitsCmp_false (h1 := h1) (h2 := h2) hf he).elim⟩,
          hm, fun _ hp' => by cases hp'⟩ hfr

private theorem x64Gpr_opScr_bin_wp [Host] {E : Int64 → MachineData → Prop}
    {scr : List (Reg64 × BitVec 64)} {n : Nat} {ak : AluBinKind}
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64} {vh : VariantHint}
    {ci : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {va vb : BitVec n} {s : MachineData}
    (hw : withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) (fun w pq =>
        opBinScrIns scr w ak pq.1 pq.2 rd vh) = some (ci, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ x64Scratch)
    (hrd_sc : rd ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (ha : x64Mach.PArgHolds s (.bits n) pa va) (hb : x64Mach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits n) (ak.eval va vb) ∧
      (n = 32 → s'.regs.get64 rd = (ak.eval va vb).setWidth 64) ∧
      x64Mach.mem s' = x64Mach.mem s ∧
      x64Mach.Frame x64CondReads s s' ([rd] ++ x64Scratch) [] clob ∧
      ScrOk x64Mach x64Scratch scrOut s') E s := by
  refine withWidth_elim hw fun w hn hw' => ?_; clear hw; subst hn
  refine Program.wp.mono (opBinScr_wp (decide (w = .W32)) w ak scr
    (fun h => of_decide_eq_true h) hw' hrd_sc (arg2_not_sc hargs) hscr ha hb) fun _ h =>
    ⟨h.1.1.1, fun hw32 => by
        have h' := width_eq_W32_of_bits hw32; subst h'; exact h.1.1.2.2.2 rfl rfl,
      h.1.1.2.1, h.1.1.2.2.1, h.2⟩
private theorem scrOk_bitcnt {bk : BitcntKind} {rd : Reg64} {clob : FlagMask}
    {scr : List (Reg64 × BitVec 64)} {s s' : MachineData}
    (hscr : ScrOk x64Mach x64Scratch scr s) (hrd_sc : rd ∉ x64Scratch)
    (hfr : x64Mach.Frame x64CondReads s s' (if bk == .cls then [rd, .r11] else [rd]) [] clob) :
    ScrOk x64Mach x64Scratch (if bk == .cls then x64ScrKill [.r11] scr else scr) s' := by
  cases bk with
  | cls =>
    refine scrOk_kill hscr fun r hr hnot => hfr.1 r fun hm' =>
      (mem_rd_pair_or hm').elim (fun e => hrd_sc (e ▸ hr)) (fun e => hnot (e ▸ List.mem_cons_self))
  | _ => exact scrOk_of_frame_rd hscr hrd_sc hfr
private theorem bcClob_sub_dst (bk : BitcntKind) (rd : Reg64) {r : Reg64}
    (hr : r ∈ (if bk == .cls then [rd, .r11] else [rd])) : r ∈ [rd] ++ x64Scratch := by
  cases bk with
  | cls =>
    exact (mem_rd_pair_or hr).elim (fun e => e ▸ List.mem_cons_self)
      (fun e => List.mem_cons_of_mem _ (e ▸ mem_x64Scratch_r11))
  | _ => exact List.mem_append_left _ hr

private theorem finishBc_scr {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {w : Width} (bk : BitcntKind)
    {code : OpCode [.bits w.bits] [.bits w.bits]}
    {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {va : BitVec w.bits}
    {rd : Reg64} {ci : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {P : Tup Val [.bits w.bits] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hf : isBitsCmp code = false)
    (hrd_sc : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s) (ha : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hw' : opBitcntIns w bk pa rd = some (ci, clob)) (hwp0 : P (bk.eval w va, ()))
    (hs_scr : (if bk == .cls then x64ScrKill [.r11] scr else scr) = scrOut)
    (hze_false : w ≠ .W32 → x64Gpr.zeroExtOp code (pa, ()) (.gpr rd, ()) = false) :
    OpScrGoal h k code (pa, ()) (.gpr rd, ()) (va, ()) P (emitClean ci) clob scrOut s post := by
  subst hs_scr
  refine finishGprScr_of_wp hf hwp0 fun {_} _ => ?_
  by_cases hw32 : w = .W32
  · subst hw32
    exact Program.wp.mono (opBitcnt_scr_zero32_spec bk hw' hargs ha) fun _ hr =>
      ⟨hr.1, fun _ => ⟨by decide, hr.2.2.2 rfl rfl⟩, hr.2.1,
        hr.2.2.1.weaken (fun _ hr' => bcClob_sub_dst bk rd hr') (fun _ hf => hf)
          (BitVec.and_not_self _),
        scrOk_bitcnt hscr hrd_sc hr.2.2.1⟩
  · exact Program.wp.mono (opBitcnt_scr_spec w bk hw' hrd_sc hargs ha) fun _ hr =>
      ⟨hr.1, (fun hze => by rw [hze_false hw32] at hze; cases hze), hr.2.1,
        hr.2.2.1.weaken (fun _ hr' => bcClob_sub_dst bk rd hr') (fun _ hf => hf)
          (BitVec.and_not_self _),
        scrOk_bitcnt hscr hrd_sc hr.2.2.1⟩

private theorem opScr_ofBool_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {n : Nat} {pas : Tup (PArg Reg64 RegMm CondCode) [.bool]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [.bits n]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bool]} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : (x64Op (.ofBool n) pas dsts vh).map (fun p => (p.1, p.2, scr)) =
      some (c, clob, scrOut))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.ofBool n).wp vs P) :
    OpScrGoal h k (.ofBool n) pas dsts vs P c clob scrOut s post := by
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  have ha := trel1 hvs
  obtain ⟨c0, cl0, h0, hmk⟩ := opt_map_eq3 hc0; cases hmk; clear hc0
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0; clear h0
  cases pd with
  | vec _ => dsimp only [x64OpIns] at hc; cases hc
  | gpr rd =>
    delta x64OpIns at hc; dsimp only at hc
    cases hnw : x64BitWidths.contains n with
    | false => rw [hnw] at hc; cases hc
    | true =>
      rw [hnw] at hc; dsimp only [OpCode.wp] at hwp
      obtain ⟨w, rfl⟩ : ∃ w : Width, n = w.bits := by
        rcases mem_x64BitWidths hnw with rfl | rfl | rfl | rfl
        · exact ⟨.W8, rfl⟩
        · exact ⟨.W16, rfl⟩
        · exact ⟨.W32, rfl⟩
        · exact ⟨.W64, rfl⟩
      exact finishRd_scr rfl hscr (dst_gpr_not_sc hdst) hwp fun {_} _ =>
        Program.wp.mono (opOfBool_zext_spec w hc ha) fun _ hr =>
          ⟨hr.1.toGprHolds, fun _ => hr.1.2, hr.2.1, hr.2.2⟩
private def rotOpCode (isRight : Bool) (t : Ty) : OpCode [t, t] [t] :=
  cond isRight (.rotr t) (.rotl t)
private def rotScr (scr : List (Reg64 × BitVec 64)) {n : Nat}
    (pb : PArg Reg64 RegMm CondCode (.bits n)) : List (Reg64 × BitVec 64) :=
  match pb with | .imm _ => scr | .gpr _ | .vec _ => []
private theorem rot_nonbits_none {scr : List (Reg64 × BitVec 64)} (isRight : Bool) {t : Ty}
    (ht : ∀ n, t ≠ .bits n) {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [t]} {vh : VariantHint} :
    x64OpScr scr (rotOpCode isRight t) pas dsts vh = none := by
  cases t with
  | bits n => exact absurd rfl (ht n)
  | bool | float _ | pair _ _ => cases isRight <;> rfl

private theorem rot_zeroExt_spec (isRight : Bool) {w : Width}
    {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {cb : BitVec w.bits} {rd : Reg64}
    (hze : x64Gpr.zeroExtOp (rotOpCode isRight (.bits w.bits)) (pa, .imm cb, ()) (.gpr rd, ()) =
      true) : w = .W32 ∧ ((w == .W32) && (cb.toNat % 32 != 0)) = true := by
  have hw32 : w = .W32 := by cases isRight <;> cases w <;> first | rfl | cases hze
  subst hw32; refine ⟨rfl, ?_⟩
  cases isRight <;> (
    dsimp only [rotOpCode, cond, x64Gpr] at hze; delta x64ZeroExtOp at hze; try dsimp only at hze
    have hze' := ite_tf hze
    first | rw [x64ZeroUpper32Op_rotl] at hze' | rw [x64ZeroUpper32Op_rotr] at hze'
    exact hze')

private theorem opScr_rot_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (isRight : Bool) (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpScr scr (rotOpCode isRight t) pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (rotOpCode isRight t).wp vs P) :
    OpScrGoal h k (rotOpCode isRight t) pas dsts vs P c clob scrOut s post := by
  cases t with
  | bool | float _ | pair _ _ =>
    rw [rot_nonbits_none isRight (fun _ h => by cases h)] at hc0; cases hc0
  | bits n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    obtain ⟨ha, hb⟩ := trel2 hvs
    have hm0 : (x64Op (rotOpCode isRight (.bits n)) (pa, pb, ()) (pd, ()) vh).map
        (fun p => (p.1, p.2, rotScr scr pb)) = some (c, clob, scrOut) := by
      cases isRight <;> cases pb <;> exact hc0
    clear hc0
    obtain ⟨h0, hscr_eq⟩ := opt_map_addScr hm0; clear hm0
    cases pb with
    | gpr _ | vec _ =>
      dsimp only [rotScr] at hscr_eq
      exact finishEmpty_scr hargs hdst hvs hwp (by cases isRight <;> rfl) h0 hscr_eq.symm
    | imm cb =>
      rcases hb with rfl; dsimp only [rotScr] at hscr_eq; subst hscr_eq
      dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0; clear h0
      cases pd with
      | vec _ => cases isRight <;> (dsimp only [rotOpCode, x64OpIns] at hc; cases hc)
      | gpr rd =>
        have hw0 : withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
            PArg Reg64 RegMm CondCode (.bits k)) n (pa, .imm cb)
            (fun w (p, q) => opShiftIns w (if isRight then .rotr else .rotl) p q rd) =
            some (ci, clob) := by cases isRight <;> exact hc
        clear hc
        refine withWidth_elim hw0 fun w hn hw => ?_; clear hw0; subst hn
        have hwp0 : P ((if isRight then ShiftKind.rotr else .rotl).eval va (cb.toNat % w.bits),
            ()) := by
          cases isRight <;>
            (dsimp only [rotOpCode, ShiftKind.eval, OpCode.wp, lift2] at hwp ⊢; exact hwp)
        have hne : ((w == .W32) && (cb.toNat % 32 != 0)) = true →
            w = .W32 ∧ cb.toNat % 32 ≠ 0 := fun hz1 => by
          obtain ⟨hw', hcb'⟩ := Bool.and_eq_true_iff.mp hz1
          exact ⟨(by cases w <;> first | rfl | cases hw'), bne_iff_ne.mp hcb'⟩
        exact finishRd_scr (by cases isRight <;> rfl) hscr (dst_gpr_not_sc hdst) hwp0 fun {_} _ =>
          Program.wp.mono (opShift_imm_rd_wp _ w _ hne hw ha) fun _ hr =>
            ⟨hr.1, fun hze => let ⟨hw32, hz1⟩ := rot_zeroExt_spec isRight hze; hr.2.1 hz1 hw32,
              hr.2.2.1, hr.2.2.2⟩
private theorem scrOk_kill_sc_of_pair {scr : List (Reg64 × BitVec 64)} {s s' : MachineData}
    {rd sc : Reg64} {clob : FlagMask} (hscr : ScrOk x64Mach x64Scratch scr s)
    (hrd_sc : rd ∉ x64Scratch) (hfr : x64Mach.Frame x64CondReads s s' [rd, sc] [] clob) :
    ScrOk x64Mach x64Scratch (x64ScrKill [sc] scr) s' :=
  scrOk_kill hscr fun r hr hnot => hfr.1 r fun hm =>
    (List.mem_cons.mp hm).elim (fun e => hrd_sc (e ▸ hr))
      (fun hm' => hnot (List.mem_singleton.mp hm' ▸ List.mem_cons_self))
private theorem scrOk_funnel_ite {scr : List (Reg64 × BitVec 64)} {s s' : MachineData}
    {rd sc : Reg64} {clob : FlagMask} (b : Bool) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hrd_sc : rd ∉ x64Scratch)
    (hfr : x64Mach.Frame x64CondReads s s' (if b then [rd] else [rd, sc]) [] clob) :
    ScrOk x64Mach x64Scratch (if b then scr else x64ScrKill [sc] scr) s' := by
  cases b
  · exact scrOk_kill_sc_of_pair hscr hrd_sc hfr
  · exact scrOk_of_frame_rd hscr hrd_sc hfr
private theorem mem_funnel_pair {rd sc r : Reg64} (hsc : sc ∈ x64Scratch) (h : r ∈ [rd, sc]) :
    r ∈ [rd] ++ x64Scratch :=
  (List.mem_cons.mp h).elim (fun e => e ▸ List.mem_cons_self)
    (fun hm => List.mem_cons_of_mem _ ((List.mem_singleton.mp hm) ▸ hsc))
private theorem mem_funnel_ite (b : Bool) {rd sc r : Reg64} (hsc : sc ∈ x64Scratch)
    (h : r ∈ if b then [rd] else [rd, sc]) : r ∈ [rd] ++ x64Scratch := by
  cases b with
  | true => exact List.mem_append_left _ h
  | false => exact mem_funnel_pair hsc h

private theorem scrOk_funnel {w : Width} {isRight : Bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {cb : BitVec w.bits} {rd : Reg64}
    {clob : FlagMask} {scr : List (Reg64 × BitVec 64)} {s s' : MachineData}
    (hscr : ScrOk x64Mach x64Scratch scr s) (hrd_sc : rd ∉ x64Scratch)
    (hfr : x64Mach.Frame x64CondReads s s'
      (if cb.toNat % w.bits == 0 then [rd]
       else funnelImmClobRegs w (if isRight then pb else pa) (if isRight then pa else pb) rd)
      [] clob) :
    ScrOk x64Mach x64Scratch (x64FunnelImmScr isRight pa pb (.imm cb) rd scr) s' := by
  delta x64FunnelImmScr; change ScrOk _ _ (if cb.toNat % w.bits == 0 then _ else _) _
  cases h0 : cb.toNat % w.bits == 0 with
  | true =>
    rw [h0] at hfr; exact scrOk_of_frame_rd hscr hrd_sc hfr
  | false =>
    rw [h0, ite_eq_right Bool.false_ne_true] at hfr
    rw [ite_eq_right Bool.false_ne_true]
    cases hdst : (if isRight then pb else pa) <;> cases hsrc : (if isRight then pa else pb)
    all_goals rw [hdst, hsrc] at hfr; dsimp only [funnelImmClobRegs] at hfr ⊢
    all_goals first
      | exact fun _ hp => by cases hp
      | exact scrOk_funnel_ite _ hscr hrd_sc hfr
      | exact scrOk_kill_sc_of_pair hscr hrd_sc hfr

private theorem funnelClob_sub_dst {w : Width} {isRight : Bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {cb : BitVec w.bits} {rd : Reg64} :
    ∀ r ∈ (if cb.toNat % w.bits == 0 then [rd]
      else funnelImmClobRegs w (if isRight then pb else pa) (if isRight then pa else pb) rd),
      r ∈ [rd] ++ x64Scratch := by
  intro r hr
  cases h0 : cb.toNat % w.bits == 0 with
  | true => rw [h0] at hr; exact List.mem_append_left _ hr
  | false =>
    rw [h0, ite_eq_right Bool.false_ne_true] at hr
    cases hdst : (if isRight then pb else pa) <;> cases hsrc : (if isRight then pa else pb)
    all_goals rw [hdst, hsrc] at hr; dsimp only [funnelImmClobRegs] at hr
    all_goals first
      | exact List.mem_append_left _ hr
      | exact mem_funnel_ite _ mem_x64Scratch_r10 hr
      | exact mem_funnel_ite _ mem_x64Scratch_r11 hr
      | exact mem_funnel_pair mem_x64Scratch_r10 hr
      | exact mem_funnel_pair mem_x64Scratch_r11 hr
      | exact hr
private def funnelOpCode (isRight : Bool) (n : Nat) :
    OpCode [.bits n, .bits n, .bits n] [.bits n] :=
  cond isRight (.fshr n) (.fshl n)

private theorem opScr_funnel_imm_wp [Host] {E : Int64 → MachineData → Prop}
    {scr : List (Reg64 × BitVec 64)} (isRight : Bool) {w : Width} (hw' : w = .W32 ∨ w = .W64)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {cb : BitVec w.bits} {rd : Reg64}
    {ci : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hw : opFunnelIns w isRight pa pb (.imm cb) rd = some (ci, clob)) (hrd_sc : rd ∉ x64Scratch)
    (hargs2 : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (ha : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    let code := funnelOpCode isRight w.bits
    let want := if isRight then ((va ++ vb) >>> (cb.toNat % w.bits)).extractLsb' 0 w.bits
      else ((va ++ vb) <<< (cb.toNat % w.bits)).extractLsb' w.bits w.bits
    _root_.Program.wp (emitClean ci) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits w.bits) want ∧
      (x64Gpr.zeroExtOp code (pa, pb, .imm cb, ()) (.gpr rd, ()) = true →
        AbiGprHolds (x64Mach.getGpr s' rd) (.bits w.bits) want) ∧
      x64Mach.mem s' = x64Mach.mem s ∧
      x64Mach.Frame x64CondReads s s' ([rd] ++ x64Scratch) [] clob ∧
      ScrOk x64Mach x64Scratch (x64FunnelImmScr isRight pa pb (.imm cb) rd scr) s') E s := by
  intro code want
  let z32 : Bool := (w == .W32) && (cb.toNat % 32 != 0 ||
    match (if isRight then pb else pa) with | .imm _ => true | .gpr rs => rs != rd | _ => false)
  have hz_fn : z32 = true → w = .W32 ∧
      (cb.toNat % 32 ≠ 0 ∨ (if isRight then pb else pa) ≠ .gpr rd) := fun h1 => by
    obtain ⟨hw32b, hor⟩ := Bool.and_eq_true_iff.mp h1
    refine ⟨(by cases w <;> first | rfl | cases hw32b), ?_⟩
    rcases Bool.or_eq_true_iff.mp hor with hnz | hne
    · exact .inl (bne_iff_ne.mp hnz)
    · refine .inr fun heq => by
        rw [heq] at hne; dsimp only [bne] at hne; rw [(beq_reg64_iff rd rd).2 rfl] at hne; cases hne
  refine Program.wp.mono (opFunnel_imm_clob_wp z32 w hw' isRight hz_fn hw hrd_sc hargs2 ha hb)
    fun s' h => ⟨h.1, fun hze => ?_, h.2.2.1,
      h.2.2.2.weaken (fun r hr => funnelClob_sub_dst r hr) (fun _ hf => hf)
        (BitVec.and_not_self _),
      scrOk_funnel hscr hrd_sc h.2.2.2⟩
  have hw32 : w = .W32 := by
    rcases hw' with rfl | rfl
    · rfl
    · cases isRight <;> cases hze
  subst hw32
  have hz1 : z32 = true := by
    cases isRight
    · cases pa <;> exact ite_tf hze
    · cases pb <;> exact ite_tf hze
  exact ⟨width_bits_le_64 .W32, h.2.1 hz1 rfl⟩
private def funnelScr (scr : List (Reg64 × BitVec 64)) (isRight : Bool) {n : Nat}
    (pa pb pc : PArg Reg64 RegMm CondCode (.bits n))
    (pd : PDst Reg64 RegMm CondCode (.bits n)) : List (Reg64 × BitVec 64) :=
  match pd with | .gpr rd => x64FunnelImmScr isRight pa pb pc rd scr | .vec _ => []

private theorem opScr_funnel_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (isRight : Bool) (n : Nat)
    {pas : Tup (PArg Reg64 RegMm CondCode) [.bits n, .bits n, .bits n]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [.bits n]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bits n, .bits n, .bits n]} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpScr scr (funnelOpCode isRight n) pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (funnelOpCode isRight n).wp vs P) :
    OpScrGoal h k (funnelOpCode isRight n) pas dsts vs P c clob scrOut s post := by
  rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases vs with ⟨va, vb, vc, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  obtain ⟨ha, hb, hc'⟩ := trel3 hvs
  have hm0 : (x64Op (funnelOpCode isRight n) (pa, pb, pc, ()) (pd, ()) vh).map
      (fun p => (p.1, p.2, funnelScr scr isRight pa pb pc pd)) =
      some (c, clob, scrOut) := by
    cases isRight <;> cases pd <;> exact hc0
  clear hc0
  obtain ⟨h0, hscr_eq⟩ := opt_map_addScr hm0; clear hm0
  cases pd with
  | vec _ =>
    cases isRight <;>
      (dsimp only [funnelOpCode, x64Op, emitCleanPair, Option.map, x64OpIns] at h0; cases h0)
  | gpr rd =>
    dsimp only [funnelScr] at hscr_eq
    cases pc with
    | gpr _ | vec _ =>
      have hs0 : scrOut = [] := by cases isRight <;> exact hscr_eq.symm
      exact finishEmpty_scr hargs hdst hvs hwp (by cases isRight <;> rfl) h0 hs0
    | imm cb =>
      rcases hc' with rfl; subst hscr_eq
      dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0; clear h0
      have hw0 : withWideWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
          PArg Reg64 RegMm CondCode (.bits k) × PArg Reg64 RegMm CondCode (.bits k))
          n (pa, pb, .imm cb) (fun w (p, q, r) => opFunnelIns w isRight p q r rd) =
          some (ci, clob) := by
        cases isRight <;> exact hc
      clear hc
      refine withWideWidth_elim hw0 fun w hn hw => ?_; subst hn
      have hw' : w = .W32 ∨ w = .W64 := by
        cases w with
        | W32 => exact .inl rfl
        | W64 => exact .inr rfl
        | W8 | W16 => cases hw0
      clear hw0
      have hwp0 : P ((if isRight then ((va ++ vb) >>> (cb.toNat % w.bits)).extractLsb' 0 w.bits
          else ((va ++ vb) <<< (cb.toNat % w.bits)).extractLsb' w.bits w.bits), ()) := by
        cases isRight <;> (dsimp only [funnelOpCode, OpCode.wp] at hwp ⊢; exact hwp)
      exact finishGprScr_of_wp (by cases isRight <;> rfl) hwp0 fun {_} _ =>
        opScr_funnel_imm_wp isRight hw' hw (dst_gpr_not_sc hdst)
          (fun r hr => arg3_not_sc hargs r (List.mem_append_left _ hr)) hscr ha hb

private theorem opScr_bswap_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {t : Ty}
    {pas : Tup (PArg Reg64 RegMm CondCode) [t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [t]} {P : Tup Val [t] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : (x64Op (.bswap t) pas dsts vh).map (fun p => (p.1, p.2, scr)) =
      some (c, clob, scrOut))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.bswap t).wp vs P) :
    OpScrGoal h k (.bswap t) pas dsts vs P c clob scrOut s post := by
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  have ha := trel1 hvs
  obtain ⟨c0, cl0, h0, hmk⟩ := opt_map_eq3 hc0; cases hmk; clear hc0
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0; clear h0
  cases t with
  | bool | float _ | pair _ _ => dsimp only [x64OpIns] at hc; cases hc
  | bits n =>
    cases pd with
    | vec _ => dsimp only [x64OpIns] at hc; cases hc
    | gpr rd =>
      dsimp only [x64OpIns] at hc; dsimp only [OpCode.wp, lift1] at hwp
      exact finishRd_scr rfl hscr (dst_gpr_not_sc hdst) hwp fun {_} _ =>
        Program.wp.mono (opBswap_rd_wp (decide (n = 32)) n (fun h => of_decide_eq_true h) hc ha)
          fun _ hr => ⟨hr.1, fun hze => by
            have hn32 : n = 32 := x64ZeroExtOp_bswap_eq hze
            exact hr.2.1 (decide_eq_true hn32) hn32, hr.2.2.1, hr.2.2.2⟩
private def bitcntOpCode (bk : BitcntKind) (n : Nat) : OpCode [.bits n] [.bits n] :=
  match bk with | .clz => .clz n | .cls => .cls n | .ctz => .ctz n | .popcnt => .popcnt n

private theorem opScr_bitcnt_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (bk : BitcntKind) (n : Nat)
    {pas : Tup (PArg Reg64 RegMm CondCode) [.bits n]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [.bits n]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bits n]} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpScr scr (bitcntOpCode bk n) pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (bitcntOpCode bk n).wp vs P) :
    OpScrGoal h k (bitcntOpCode bk n) pas dsts vs P c clob scrOut s post := by
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  have ha := trel1 hvs
  have hm0 : (x64Op (bitcntOpCode bk n) (pa, ()) (pd, ()) vh).map
      (fun p => (p.1, p.2, if bk == .cls then x64ScrKill [.r11] scr else scr)) =
      some (c, clob, scrOut) := by cases bk <;> exact hc0
  clear hc0
  obtain ⟨h0, hscr_eq⟩ := opt_map_addScr hm0; clear hm0
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0; clear h0
  cases pd with
  | vec _ => cases bk <;> (dsimp only [bitcntOpCode, x64OpIns] at hc; cases hc)
  | gpr rd =>
    have hw0 : withWidth (F := PArg Reg64 RegMm CondCode ∘ Ty.bits) n pa
        (fun w p => opBitcntIns w bk p rd) = some (ci, clob) := by cases bk <;> exact hc
    clear hc
    refine withWidth_elim hw0 fun w hn hw => ?_; clear hw0; subst hn
    have hwp0 : P (bk.eval w va, ()) := by cases bk <;> exact hwp
    exact finishBc_scr (code := bitcntOpCode bk w.bits) bk (by cases bk <;> rfl)
      (dst_gpr_not_sc hdst)
      (fun r hr => hargs r (List.mem_append_left _ hr)) hscr ha hw hwp0 hscr_eq fun hw32 => by
        cases bk
        · exact x64ZeroExtOp_bitcnt_false w .clz hw32 pa rd
        · exact x64ZeroExtOp_bitcnt_false w .cls hw32 pa rd
        · exact x64ZeroExtOp_bitcnt_false w .ctz hw32 pa rd
        · exact x64ZeroExtOp_bitcnt_false w .popcnt hw32 pa rd
private def extOpCode (ek : Option Bool) (m n : Nat) : OpCode [.bits m] [.bits n] :=
  match ek with | none => .zext m n | some false => .sext m n | some true => .trunc m n

private theorem opScr_ext_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (ek : Option Bool) (m n : Nat)
    {pas : Tup (PArg Reg64 RegMm CondCode) [.bits m]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [.bits n]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bits m]} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : (x64Op (extOpCode ek m n) pas dsts vh).map (fun p => (p.1, p.2, scr)) =
      some (c, clob, scrOut))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (extOpCode ek m n).wp vs P) :
    OpScrGoal h k (extOpCode ek m n) pas dsts vs P c clob scrOut s post := by
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  have ha := trel1 hvs
  obtain ⟨h0, rfl⟩ := opt_map_addScr hc0; clear hc0
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0; clear h0
  cases pd with
  | vec _ => cases ek with
    | none => dsimp only [extOpCode, x64OpIns] at hc; cases hc
    | some b => cases b <;> (dsimp only [extOpCode, x64OpIns] at hc; cases hc)
  | gpr rd =>
    cases ek with
    | none =>
      dsimp only [extOpCode, x64OpIns] at hc
      exact finishRd_scr rfl hscr (dst_gpr_not_sc hdst) hwp fun {_} _ =>
        Program.wp.mono (opZext_zext_spec m n hc ha) fun _ hr =>
          ⟨hr.1.toGprHolds, fun _ => hr.1.2, hr.2.1, hr.2.2⟩
    | some b =>
      cases b with
      | false =>
        dsimp only [extOpCode, x64OpIns] at hc
        let z32 := (n == 32) && (m == 8 || m == 16)
        have hz_fn : z32 = true → n = 32 ∧ (m = 8 ∨ m = 16) := fun hz1 => by
          obtain ⟨hn', hm'⟩ := Bool.and_eq_true_iff.mp hz1
          exact ⟨beq_iff_eq.mp hn', (Bool.or_eq_true_iff.mp hm').imp beq_iff_eq.mp beq_iff_eq.mp⟩
        exact finishRd_scr rfl hscr (dst_gpr_not_sc hdst) hwp fun {_} _ =>
          Program.wp.mono (opSext_rd_wp z32 m n hz_fn hc ha) fun _ hr =>
            ⟨hr.1, fun hze => by
              obtain ⟨hn32, hz1⟩ := x64ZeroExtOp_sext_eq hze
              exact hr.2.1 (by dsimp only [z32]; rw [hn32]; exact hz1) hn32, hr.2.2.1, hr.2.2.2⟩
      | true =>
        dsimp only [extOpCode, x64OpIns] at hc
        let z32 := z32Trunc m n pa rd
        have hz_fn : z32 = true → n = 32 ∧ m = 64 ∧ pa ≠ .gpr rd := fun hz1 => by
          dsimp only [z32, z32Trunc] at hz1
          obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hz1
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
          exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2, fun heq => by
            subst heq; cases rd <;> cases h3⟩
        exact finishRd_scr rfl hscr (dst_gpr_not_sc hdst) hwp fun {_} _ =>
          Program.wp.mono (opTrunc_rd_wp z32 m n hz_fn hc ha) fun _ hr =>
            ⟨hr.1, fun hze => by
              obtain ⟨hn32, hz1⟩ := x64ZeroExtOp_trunc_eq hze
              exact hr.2.1 hz1 hn32, hr.2.2.1, hr.2.2.2⟩
private def aluBinOpCode (ak : AluBinKind) (n : Nat) : OpCode [.bits n, .bits n] [.bits n] :=
  match ak with
  | .add => .add (.bits n) | .sub => .sub (.bits n) | .mul => .mul (.bits n)
  | .and => .and (.bits n) | .or => .or (.bits n) | .xor => .xor (.bits n)

private theorem aluBin_zeroExt_eq32 {ak : AluBinKind} {n : Nat}
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    (hz : x64Gpr.zeroExtOp (aluBinOpCode ak n) (pa, pb, ()) (.gpr rd, ()) = true) : n = 32 := by
  by_cases h32 : n = 32
  · exact h32
  · exfalso
    cases ak <;> (
      have hzu := ite_tf hz; revert hzu; delta x64ZeroUpper32Op; dsimp only
      cases instDecidableEqNat n 32 with
      | isTrue h => exact fun _ => h32 h
      | isFalse _ => intro hzu; cases hzu)

private theorem opScr_bin_bits_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (ak : AluBinKind) (n : Nat)
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bits n, .bits n]} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w pq =>
        opBinScrIns scr w ak pq.1 pq.2 rd vh).map (fun p => (emitClean p.1, p.2.1, p.2.2)) =
        some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs (R := Reg64) (V := RegMm) (C := CondCode) (ts := [.bits n])
      (.gpr rd, ()), r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) (pa, pb, ()) vs) (hwp : (aluBinOpCode ak n).wp vs P) :
    OpScrGoal h k (aluBinOpCode ak n) (pa, pb, ()) (.gpr rd, ()) vs P c clob scrOut s post := by
  rcases vs with ⟨va, vb, ⟨⟩⟩
  obtain ⟨ha, hb⟩ := trel2 hvs
  obtain ⟨⟨ci, cl', s''⟩, hw, hmk⟩ := Option.map_eq_some_iff.mp hc0; cases hmk; clear hc0
  have hwp' : P (ak.eval va vb, ()) := by
    cases ak <;> (
      dsimp only [aluBinOpCode, AluBinKind.eval, OpCode.wp, Ty.hasFloat, lift2] at hwp ⊢; exact hwp)
  exact finishGprScr_of_wp (by cases ak <;> rfl) hwp' fun {_} _ =>
    Program.wp.mono (x64Gpr_opScr_bin_wp hw hargs (dst_gpr_not_sc hdst) hscr ha hb) fun _ hr =>
      ⟨hr.1, fun hz => by
          have h32 := aluBin_zeroExt_eq32 hz; exact ⟨by rw [h32]; decide, hr.2.1 h32⟩,
        hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩

private theorem opScr_cmp_bits_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (co : CmpOp) (n : Nat) {m : Ty} (hm : m = .bool)
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode m}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bits n, .bits n]} {P : Tup Val [m] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w pq =>
        opCmpScrIns scr w co pq.1 pq.2 (cast (congrArg (PDst Reg64 RegMm CondCode) hm) pd)).map
          (fun p => (emitClean p.1, p.2.1, p.2.2)) = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs (ts := [m]) (pd, ()), r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s) (hvs : TRel (x64Mach.PArgHolds s) (pa, pb, ()) vs)
    (hwp : (OpCode.cmp co (.bits n) m hm).wp vs P) :
    OpScrGoal h k (.cmp co (.bits n) m hm) (pa, pb, ()) (pd, ()) vs P c clob scrOut s post := by
  subst hm; rcases vs with ⟨va, vb, ⟨⟩⟩
  obtain ⟨ha, hb⟩ := trel2 hvs; dsimp only [OpCode.wp, Ty.hasFloat, liftCmp] at hwp
  obtain ⟨⟨ci, cl', s''⟩, hw, hmk⟩ := Option.map_eq_some_iff.mp hc0; cases hmk; clear hc0
  refine withWidth_elim hw fun w hn hw' => ?_; clear hw; subst hn
  dsimp only [OpScrGoal]
  refine x64_fallsTo_of_wp fun {_} _ =>
    Program.wp.mono (opCmpScr_wp w co scr hw' (arg2_not_sc hargs)
      (by rw [tupDstGprs_one] at hdst; exact hdst) hscr ha hb) fun _ hr =>
    ⟨⟨⟨(_, ()), hwp, TRel.cons hr.1.1 .nil,
      (fun {_} ht rd' hd' hz => by cases ht; cases hd'; cases hz),
      fun {_ _ _ _ _ _} h1 h2 he hpa' hpd' hlf => by
        cases h1; cases h2; cases hpa'; cases hpd'; cases he; exact hr.2.2 _ hlf⟩,
      hr.1.2.1, hr.2.1⟩, hr.1.2.2⟩

private theorem opScr_select_bits_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (n : Nat) {pc : PArg Reg64 RegMm CondCode .bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bool, .bits n, .bits n]} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w pq =>
        x64SelectScrBody scr w pc pq.1 pq.2 rd).map (fun p => (emitClean p.1, p.2.1, p.2.2)) =
        some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bool, .bits n, .bits n]) (pc, pa, pb, ()), r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs (R := Reg64) (V := RegMm) (C := CondCode) (ts := [.bits n])
      (.gpr rd, ()), r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) (pc, pa, pb, ()) vs)
    (hwp : (OpCode.select (.bits n)).wp vs P) :
    OpScrGoal h k (.select (.bits n)) (pc, pa, pb, ()) (.gpr rd, ()) vs P c clob scrOut s post := by
  rcases vs with ⟨vc, va, vb, ⟨⟩⟩
  obtain ⟨hc', ha, hb⟩ := trel3 hvs; dsimp only [OpCode.wp, Ty.hasFloat] at hwp
  obtain ⟨⟨ci, cl', s''⟩, hw, hmk⟩ := Option.map_eq_some_iff.mp hc0; cases hmk; clear hc0
  exact finishGprScr_of_wp rfl hwp fun {_} _ =>
    x64Gpr_opScr_select_wp hw hargs (dst_gpr_not_sc hdst) hscr hc' ha hb
private def shiftOpCode (sk : ShiftKind) (n : Nat) : OpCode [.bits n, .bits n] [.bits n] :=
  match sk with
  | .shl => .shl (.bits n) | .lshr => .lshr (.bits n) | .ashr => .ashr (.bits n)
  | .rotl => .rotl (.bits n) | .rotr => .rotr (.bits n)
private theorem z32Shift_spec {w : Width} {pb : PArg Reg64 RegMm CondCode (.bits w.bits)}
    (hz1 : z32Shift w pb = true) :
    w = .W32 ∧ (∀ cb, pb = .imm cb → cb.toNat % 32 ≠ 0) ∧ ∀ v, pb ≠ .vec v := by
  obtain ⟨hw_dec, hm_dec⟩ := Bool.and_eq_true_iff.mp hz1
  refine ⟨(by cases w <;> first | rfl | cases hw_dec), fun cb hcb => ?_, fun v hv => ?_⟩
  · subst hcb; exact bne_iff_ne.mp hm_dec
  · subst hv; cases hm_dec
private theorem z32Shift_of_zeroExt {sk : ShiftKind} (hsk : sk = .shl ∨ sk = .lshr ∨ sk = .ashr)
    {w : Width} {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    (hze : x64Gpr.zeroExtOp (shiftOpCode sk w.bits) (pa, pb, ()) (.gpr rd, ()) = true) :
    w = .W32 ∧ z32Shift w pb = true := by
  have hw32 : w = .W32 := by
    rcases hsk with rfl | rfl | rfl <;> (cases w <;> first | rfl | cases hze)
  subst hw32
  exact ⟨rfl, by rcases hsk with rfl | rfl | rfl <;> (cases pb <;> exact ite_tf hze)⟩

private theorem opScr_shift_bits_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (sk : ShiftKind) (hsk : sk = .shl ∨ sk = .lshr ∨ sk = .ashr)
    (n : Nat) {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bits n, .bits n]} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w pq =>
        opShiftScrIns scr w sk pq.1 pq.2 rd).map (fun p => (emitClean p.1, p.2.1, p.2.2)) =
        some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs (R := Reg64) (V := RegMm) (C := CondCode) (ts := [.bits n])
      (.gpr rd, ()), r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) (pa, pb, ()) vs) (hwp : (shiftOpCode sk n).wp vs P) :
    OpScrGoal h k (shiftOpCode sk n) (pa, pb, ()) (.gpr rd, ()) vs P c clob scrOut s post := by
  rcases vs with ⟨va, vb, ⟨⟩⟩
  obtain ⟨ha, hb⟩ := trel2 hvs
  obtain ⟨⟨ci, cl', s''⟩, hw, hmk⟩ := Option.map_eq_some_iff.mp hc0; cases hmk; clear hc0
  refine withWidth_elim hw fun w hn hw' => ?_; clear hw; subst hn
  have hwp' : P (sk.eval va (vb.toNat % w.bits), ()) := by
    rcases hsk with rfl | rfl | rfl <;>
      (dsimp only [shiftOpCode, ShiftKind.eval, OpCode.wp, Ty.hasFloat, lift2] at hwp ⊢; exact hwp)
  exact finishGprScr_of_wp (by rcases hsk with rfl | rfl | rfl <;> rfl) hwp' fun {_} _ =>
    Program.wp.mono (opShiftScr_wp (z32Shift w pb) w sk scr (pa := pa) (pb := pb) hsk
      z32Shift_spec hw' (dst_gpr_not_sc hdst) (arg2_not_sc hargs) hscr ha hb) fun _ hr =>
      ⟨hr.1.1.1, fun hze => let ⟨hw32, hz1⟩ := z32Shift_of_zeroExt hsk hze
        ⟨width_bits_le_64 w, hr.1.2 hz1 hw32⟩, hr.1.1.2.1, hr.1.1.2.2, hr.2⟩
private def boolBinOpCode (bk : Option Bool) : OpCode [.bool, .bool] [.bool] :=
  match bk with | none => .and .bool | some false => .or .bool | some true => .xor .bool
private def boolBinFn (bk : Option Bool) : Bool → Bool → Bool :=
  match bk with | none => (· && ·) | some false => (· || ·) | some true => xor

private theorem opScr_boolBin_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (bk : Option Bool)
    {pa pb : PArg Reg64 RegMm CondCode .bool} {dsts : Tup (PDst Reg64 RegMm CondCode) [.bool]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    {vs : Tup Val [.bool, .bool]} {P : Tup Val [.bool] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hk' : (∃ ra rb, pa = .gpr ra ∧ pb = .gpr rb) ∨ (∃ a b, pa = .imm a ∧ pb = .imm b))
    (h0 : x64Op (boolBinOpCode bk) (pa, pb, ()) dsts vh = some (c, clob))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) (pa, pb, ()) vs) (hwp : (boolBinOpCode bk).wp vs P) :
    OpScrGoal h k (boolBinOpCode bk) (pa, pb, ()) dsts vs P c clob scr s post := by
  rcases vs with ⟨va, vb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  obtain ⟨ha, hb⟩ := trel2 hvs
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0; clear h0
  cases pd with
  | vec _ | flag _ => cases bk with
    | none => dsimp only [boolBinOpCode, x64OpIns] at hc; cases hc
    | some b => cases b <;> (dsimp only [boolBinOpCode, x64OpIns] at hc; cases hc)
  | gpr rd =>
    have hrd_sc : rd ∉ x64Scratch := dst_gpr_not_sc hdst
    have hwp_b : P (boolBinFn bk va vb, ()) := by
      cases bk with
      | none => exact hwp
      | some b => cases b <;> exact hwp
    have hwp_rd : ∀ [Host] (E : Int64 → MachineData → Prop),
        _root_.Program.wp (emitClean ci) (fun s' =>
          GprHolds (s'.regs.get64 rd) .bool (boolBinFn bk va vb) ∧
          (x64HasAllImm (sig := [.bool, .bool]) (pa, pb, ()) = true →
            AbiGprHolds (s'.regs.get64 rd) .bool (boolBinFn bk va vb)) ∧
          s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := fun {_} _ => by
      cases bk with
      | none =>
        dsimp only [boolBinOpCode, boolBinFn, x64OpIns] at hc ⊢
        exact opBoolBin_gprImm_rd_wp _ _ _ Bool.and_comm (fun d s0 st => fallsTo_and8 st d s0)
          (by decide) hk' hc ha hb
      | some b =>
        cases b with
        | false =>
          dsimp only [boolBinOpCode, boolBinFn, x64OpIns] at hc ⊢
          exact opBoolBin_gprImm_rd_wp _ _ _ Bool.or_comm (fun d s0 st => fallsTo_or8 st d s0)
            (by decide) hk' hc ha hb
        | true =>
          dsimp only [boolBinOpCode, boolBinFn, x64OpIns] at hc ⊢
          exact opBoolBin_gprImm_rd_wp _ _ _ Bool.xor_comm (fun d s0 st => fallsTo_xor8 st d s0)
            (by decide) hk' hc ha hb
    exact finishGprScr_of_wp (by cases bk with | none => rfl | some b => cases b <;> rfl) hwp_b
      fun {_} _ => Program.wp.mono (hwp_rd _) fun _ hr =>
        ⟨hr.1, fun hz => hr.2.1 (by
            cases bk with | none => exact hz | some b => cases b <;> exact hz),
          hr.2.2.1, frame_weaken_rd hr.2.2.2, scrOk_of_frame_rd hscr hrd_sc hr.2.2.2⟩

private theorem opCopyBits_finish_scr {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {w : Width} {code : OpCode [.bits w.bits] [.bits w.bits]}
    {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {ci : List Instr} {clob : FlagMask} {va : BitVec w.bits}
    {P : Tup Val [.bits w.bits] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hf : isBitsCmp code = false)
    (hdst : ∀ r ∈ tupDstGprs (R := Reg64) (V := RegMm) (C := CondCode) (ts := [.bits w.bits])
      (.gpr rd, ()), r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (ha : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hw : opCopyBitsIns w pa rd = some (ci, clob)) (hwp : P (va, ()))
    (hz_imp : x64Gpr.zeroExtOp code (pa, ()) (.gpr rd, ()) = true →
      w = .W32 ∧ z32CopyBits w pa rd = true) :
    OpScrGoal h k code (pa, ()) (.gpr rd, ()) (va, ()) P (emitClean ci) clob scr s post := by
  let z32 : Bool := z32CopyBits w pa rd
  have hne : z32 = true → w = .W32 ∧ pa ≠ .gpr rd := fun hz1 => by
    obtain ⟨hw', hm'⟩ := Bool.and_eq_true_iff.mp hz1
    exact ⟨(by cases w <;> first | rfl | cases hw'),
      (fun heq => by subst heq; cases rd <;> cases hm')⟩
  exact finishRd_scr hf hscr (dst_gpr_not_sc hdst) hwp fun {_} _ =>
    Program.wp.mono (opCopyBits_rd_wp z32 w hne hw ha) fun _ hr =>
      ⟨hr.1, fun hze => let ⟨hw32, hz1⟩ := hz_imp hze; hr.2.1 hz1 hw32, hr.2.2.1, hr.2.2.2⟩
private def copyOpCode (isDecl : Bool) (t : Ty) : OpCode [t] [t] :=
  cond isDecl (.declassify t) (.copy t)

private theorem z32CopyBits_of_copy (isDecl : Bool) {w : Width}
    {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    (hze : x64Gpr.zeroExtOp (copyOpCode isDecl (.bits w.bits)) (pa, ()) (.gpr rd, ()) = true) :
    w = .W32 ∧ z32CopyBits w pa rd = true := by
  have hw32 : w = .W32 := by cases isDecl <;> cases w <;> first | rfl | cases hze
  subst hw32; refine ⟨rfl, ?_⟩
  cases isDecl <;> (
    dsimp only [copyOpCode, cond, x64Gpr] at hze; delta x64ZeroExtOp at hze; try dsimp only at hze
    have hze' := ite_tf hze
    first | rw [x64ZeroUpper32Op_copy] at hze' | rw [x64ZeroUpper32Op_declassify] at hze'
    dsimp only [z32CopyBits]; rw [show (Width.W32 == .W32) = true from rfl, Bool.true_and]
    cases pa <;> exact hze')

private theorem opScr_copy_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (isDecl : Bool) (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [t]} {P : Tup Val [t] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : (x64Op (copyOpCode isDecl t) pas dsts vh).map
      (fun p => (p.1, p.2, scr)) = some (c, clob, scrOut))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (copyOpCode isDecl t).wp vs P) :
    OpScrGoal h k (copyOpCode isDecl t) pas dsts vs P c clob scrOut s post := by
  obtain ⟨h0, rfl⟩ := opt_map_addScr hc0; clear hc0
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  have ha := trel1 hvs
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0; clear h0
  cases t with
  | float _ | pair _ _ => cases isDecl <;> (dsimp only [copyOpCode, x64OpIns] at hc; cases hc)
  | bool =>
    cases pd with
    | vec _ | flag _ =>
      cases isDecl <;> (dsimp only [copyOpCode, x64OpIns, opCopyBoolIns] at hc; cases hc)
    | gpr rd =>
      have hc' : opCopyBoolIns pa (.gpr rd) = some (ci, clob) := by cases isDecl <;> exact hc
      clear hc
      have hwp' : P (va, ()) := by cases isDecl <;> exact hwp
      exact finishGprScr_of_wp (by cases isDecl <;> rfl) hwp' fun {_} _ =>
        Program.wp.mono (opCopyBool_rd_wp hc' ha) fun _ hr =>
          ⟨hr.1, fun hz => hr.2.1 (by cases isDecl <;> exact hz), hr.2.2.1,
            frame_weaken_rd hr.2.2.2, scrOk_of_frame_rd hscr (dst_gpr_not_sc hdst) hr.2.2.2⟩
  | bits n =>
    cases pd with
    | vec _ => cases isDecl <;> (dsimp only [copyOpCode, x64OpIns] at hc; cases hc)
    | gpr rd =>
      have hw0 : withWidth (F := PArg Reg64 RegMm CondCode ∘ Ty.bits) n pa
          (fun w p => opCopyBitsIns w p rd) = some (ci, clob) := by cases isDecl <;> exact hc
      clear hc
      refine withWidth_elim hw0 fun w hn hw => ?_; clear hw0; subst hn
      have hwp' : P (va, ()) := by cases isDecl <;> exact hwp
      exact opCopyBits_finish_scr (by cases isDecl <;> rfl) hdst hscr ha hw hwp'
        (z32CopyBits_of_copy isDecl)
private theorem x64OpIns_bitcast_bits_only {t1 t2 : Ty} {hb : t1.size = t2.size}
    {pa : PArg Reg64 RegMm CondCode t1} {pd : PDst Reg64 RegMm CondCode t2} {vh : VariantHint}
    {r : List Instr × FlagMask} (hc : x64OpIns (.bitcast t1 t2 hb) (pa, ()) (pd, ()) vh = some r) :
    ∃ n1 n2, t1 = .bits n1 ∧ t2 = .bits n2 := by
  cases t1 <;> cases t2 <;> first | exact ⟨_, _, rfl, rfl⟩ | (dsimp only [x64OpIns] at hc; cases hc)

private theorem opScr_bitcast_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (t1 t2 : Ty) (hb : t1.size = t2.size)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t1]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t2]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [t1]} {P : Tup Val [t2] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : (x64Op (.bitcast t1 t2 hb) pas dsts vh).map
      (fun p => (p.1, p.2, scr)) = some (c, clob, scrOut))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.bitcast t1 t2 hb).wp vs P) :
    OpScrGoal h k (.bitcast t1 t2 hb) pas dsts vs P c clob scrOut s post := by
  obtain ⟨c0, cl0, h0, hmk⟩ := opt_map_eq3 hc0; cases hmk; clear hc0
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  have ha := trel1 hvs
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0; clear h0
  obtain ⟨n1, n2, rfl, rfl⟩ := x64OpIns_bitcast_bits_only hc
  cases pd with
  | vec _ => dsimp only [x64OpIns] at hc; cases hc
  | gpr rd =>
    delta x64OpIns at hc; dsimp only at hc
    cases hnw : x64BitWidths.contains n2 with
    | false => rw [hnw] at hc; cases hc
    | true =>
      rw [ite_eq_left hnw] at hc
      dsimp only [Ty.size] at hb; subst hb
      refine withWidth_elim hc fun w hn hw => ?_; clear hc; subst hn
      dsimp only [OpCode.wp, toBits, ofBits, BitVec.cast] at hwp
      exact opCopyBits_finish_scr rfl hdst hscr ha hw hwp fun hze => by
        have hw32 : w = .W32 := by cases w <;> first | rfl | cases hze
        subst hw32; refine ⟨rfl, ?_⟩
        have hzu : x64ZeroUpper32Op (.bitcast (.bits 32) (.bits 32) rfl) (pa, ())
            (PDst.gpr rd, ()) = true := ite_tf hze
        dsimp only [z32CopyBits]; rw [show (Width.W32 == .W32) = true from rfl, Bool.true_and]
        cases pa with
        | imm _ => rfl
        | gpr _ | vec _ => rw [x64ZeroUpper32Op_bits32] at hzu; exact hzu

private theorem opScr_neg_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [t]} {P : Tup Val [t] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : (x64Op (.neg t) pas dsts vh).map
      (fun p => (p.1, p.2, scr)) = some (c, clob, scrOut))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.neg t).wp vs P) :
    OpScrGoal h k (.neg t) pas dsts vs P c clob scrOut s post := by
  obtain ⟨c0, cl0, h0, hmk⟩ := opt_map_eq3 hc0; cases hmk; clear hc0
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  have ha := trel1 hvs
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0; clear h0
  cases t with
  | bool | float _ | pair _ _ => dsimp only [x64OpIns] at hc; cases hc
  | bits n =>
    cases pd with
    | vec _ => dsimp only [x64OpIns] at hc; cases hc
    | gpr rd =>
      dsimp only [x64OpIns] at hc; refine withWidth_elim hc fun w hn hw => ?_; clear hc; subst hn
      dsimp only [OpCode.wp, lift1] at hwp
      exact finishRd_scr rfl hscr (dst_gpr_not_sc hdst) hwp fun {_} _ =>
        Program.wp.mono (opNeg_rd_wp (decide (w = .W32)) w hw ha) fun _ hr =>
          ⟨hr.1, fun hze => by
            have hw32 : w = .W32 := by cases w <;> first | rfl | cases hze
            subst hw32; exact hr.2.1 rfl rfl, hr.2.2.1, hr.2.2.2⟩

private theorem opScr_not_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    {vs : Tup Val [t]} {P : Tup Val [t] → Prop} {s : MachineData} {post : MachineState → Prop}
    (h0 : x64Op (.not t) pas dsts vh = some (c, clob))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.not t).wp vs P) :
    OpScrGoal h k (.not t) pas dsts vs P c clob scr s post := by
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  have ha := trel1 hvs
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0; clear h0
  cases t with
  | float _ | pair _ _ => dsimp only [x64OpIns] at hc; cases hc
  | bool =>
    dsimp only [x64OpIns] at hc; dsimp only [OpScrGoal]
    refine x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (opBoolNot_rd_wp hc ha) fun _ hr =>
      ⟨⟨⟨(_, ()), hwp, TRel.cons hr.1 .nil,
        fun {_} ht rd' hd' hz => by cases ht; cases hd'; exact hr.2.1 rd' rfl hz,
        fun {_ _ _ _ _ _} h1 _ _ => by cases h1⟩, hr.2.2.1,
        scrOk_mono hscr fun r hr' =>
          hr.2.2.2.1 r fun hm' => hdst r (by rw [tupDstGprs_one]; exact hm') hr'⟩,
        hr.2.2.2.weaken (fun _ hr' => List.mem_append_left _ (by rw [tupDstGprs_one]; exact hr'))
          (fun _ hf => hf) (BitVec.and_not_self _)⟩
  | bits n =>
    cases pd with
    | vec _ => dsimp only [x64OpIns] at hc; cases hc
    | gpr rd =>
      dsimp only [x64OpIns] at hc; refine withWidth_elim hc fun w hn hw => ?_; clear hc; subst hn
      dsimp only [OpCode.wp, Ty.hasFloat, lift1] at hwp
      exact finishRd_scr rfl hscr (dst_gpr_not_sc hdst) hwp fun {_} _ =>
        Program.wp.mono (opNot_rd_wp (decide (w = .W32)) w hw ha) fun _ hr =>
          ⟨hr.1, fun hze => by
            have hw32 : w = .W32 := by cases w <;> first | rfl | cases hze
            subst hw32; exact hr.2.1 rfl rfl, hr.2.2.1, hr.2.2.2⟩

private theorem finishEmpty_map {h : x64Mach.Host} {k : Nat}
    {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) (hf : isBitsCmp code = false)
    (hc0 : (x64Op code pas dsts vh).map
      (fun p => (p.1, p.2, ([] : List (Reg64 × BitVec 64)))) = some (c, clob, scrOut)) :
    OpScrGoal h k code pas dsts vs P c clob scrOut s post := by
  obtain ⟨c0, cl0, h0, hmk⟩ := opt_map_eq3 hc0; cases hmk
  exact finishEmpty_scr hargs hdst hvs hwp hf h0 rfl
private def boolBinScr (scr : List (Reg64 × BitVec 64))
    (pa pb : PArg Reg64 RegMm CondCode .bool) : List (Reg64 × BitVec 64) :=
  match pa with
  | .gpr _ => match pb with | .gpr _ => scr | .imm _ | .flag _ | .vec _ => []
  | .imm _ => match pb with | .imm _ => scr | .gpr _ | .flag _ | .vec _ => []
  | .flag _ | .vec _ => []

private theorem opScr_boolBin_scr_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (bk : Option Bool)
    {pa pb : PArg Reg64 RegMm CondCode .bool} {dsts : Tup (PDst Reg64 RegMm CondCode) [.bool]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bool, .bool]} {P : Tup Val [.bool] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hbk : (x64Op (boolBinOpCode bk) (pa, pb, ()) dsts vh).map
      (fun p => (p.1, p.2, boolBinScr scr pa pb)) = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bool, .bool]) (pa, pb, ()), r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) (pa, pb, ()) vs) (hwp : (boolBinOpCode bk).wp vs P) :
    OpScrGoal h k (boolBinOpCode bk) (pa, pb, ()) dsts vs P c clob scrOut s post := by
  obtain ⟨h0, hscr_eq⟩ := opt_map_addScr hbk; clear hbk
  have hf : isBitsCmp (boolBinOpCode bk) = false := by
    cases bk with | none => rfl | some b => cases b <;> rfl
  cases pa <;> cases pb <;> (
    dsimp only [boolBinScr] at hscr_eq
    first
    | (subst hscr_eq; exact opScr_boolBin_case bk (.inl ⟨_, _, rfl, rfl⟩) h0 hdst hscr hvs hwp)
    | (subst hscr_eq; exact opScr_boolBin_case bk (.inr ⟨_, _, rfl, rfl⟩) h0 hdst hscr hvs hwp)
    | exact finishEmpty_scr hargs hdst hvs hwp hf h0 hscr_eq.symm)
private def aluBinTyOpCode (ak : AluBinKind) (t : Ty) : OpCode [t, t] [t] :=
  match ak with
  | .add => .add t | .sub => .sub t | .mul => .mul t
  | .and => .and t | .or => .or t | .xor => .xor t

private theorem opScr_bin_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (ak : AluBinKind) (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpScr scr (aluBinTyOpCode ak t) pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (aluBinTyOpCode ak t).wp vs P) :
    OpScrGoal h k (aluBinTyOpCode ak t) pas dsts vs P c clob scrOut s post := by
  have hf : isBitsCmp (aluBinTyOpCode ak t) = false := by cases ak <;> rfl
  cases t with
  | bits n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd with
    | vec vd =>
      have hm : (x64Op (aluBinTyOpCode ak (.bits n)) (pa, pb, ()) (.vec vd, ()) vh).map
          (fun p => (p.1, p.2, ([] : List (Reg64 × BitVec 64)))) = some (c, clob, scrOut) := by
        cases ak <;> exact hc0
      exact finishEmpty_map hargs hdst hvs hwp hf hm
    | gpr rd =>
      have hm : (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
          PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w pq =>
          opBinScrIns scr w ak pq.1 pq.2 rd vh).map (fun p => (emitClean p.1, p.2.1, p.2.2)) =
          some (c, clob, scrOut) := by
        cases ak <;> exact hc0
      exact opScr_bin_bits_case ak n hm hargs hdst hscr hvs (by cases ak <;> exact hwp)
  | bool =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩
    cases ak with
    | add | sub | mul =>
      dsimp only [aluBinTyOpCode, x64OpScr] at hc0
      obtain ⟨_, _, h0, _⟩ := opt_map_eq3 hc0
      dsimp only [x64Op, emitCleanPair, Option.map] at h0; cases h0
    | and =>
      exact opScr_boolBin_scr_case none (by cases pa <;> cases pb <;> exact hc0)
        hargs hdst hscr hvs hwp
    | or =>
      exact opScr_boolBin_scr_case (some false) (by cases pa <;> cases pb <;> exact hc0)
        hargs hdst hscr hvs hwp
    | xor =>
      exact opScr_boolBin_scr_case (some true) (by cases pa <;> cases pb <;> exact hc0)
        hargs hdst hscr hvs hwp
  | float _ | pair _ _ =>
    have hm : (x64Op (aluBinTyOpCode ak _) pas dsts vh).map
        (fun p => (p.1, p.2, ([] : List (Reg64 × BitVec 64)))) = some (c, clob, scrOut) := by
      cases ak <;> exact hc0
    exact finishEmpty_map hargs hdst hvs hwp hf hm

private theorem opScr_cmp_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (co : CmpOp) (t m : Ty) (hm : m = t.mask)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [m]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [t, t]} {P : Tup Val [m] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpScr scr (.cmp co t m hm) pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.cmp co t m hm).wp vs P) :
    OpScrGoal h k (.cmp co t m hm) pas dsts vs P c clob scrOut s post := by
  cases t with
  | bits n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    dsimp only [x64OpScr] at hc0
    exact opScr_cmp_bits_case co n hm hc0 hargs hdst hscr hvs hwp
  | bool | float _ | pair _ _ =>
    dsimp only [x64OpScr] at hc0
    exact finishEmpty_map hargs hdst hvs hwp (by subst hm; rfl) hc0

private theorem opScr_select_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (t : Ty) {pas : Tup (PArg Reg64 RegMm CondCode) [.bool, t, t]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bool, t, t]} {P : Tup Val [t] → Prop} {s : MachineData}
    {post : MachineState → Prop}
    (hc0 : x64OpScr scr (.select t) pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.select t).wp vs P) :
    OpScrGoal h k (.select t) pas dsts vs P c clob scrOut s post := by
  cases t with
  | bits n =>
    rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd with
    | vec _ => dsimp only [x64OpScr] at hc0; exact finishEmpty_map hargs hdst hvs hwp rfl hc0
    | gpr rd =>
      dsimp only [x64OpScr] at hc0; exact opScr_select_bits_case n hc0 hargs hdst hscr hvs hwp
  | bool | float _ | pair _ _ =>
    dsimp only [x64OpScr] at hc0; exact finishEmpty_map hargs hdst hvs hwp rfl hc0
private def shiftTyOpCode (sk : ShiftKind) (t : Ty) : OpCode [t, t] [t] :=
  match sk with
  | .shl => .shl t | .lshr => .lshr t | .ashr => .ashr t
  | .rotl => .rotl t | .rotr => .rotr t

private theorem opScr_shift_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (sk : ShiftKind)
    (hsk : sk = .shl ∨ sk = .lshr ∨ sk = .ashr) (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpScr scr (shiftTyOpCode sk t) pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (shiftTyOpCode sk t).wp vs P) :
    OpScrGoal h k (shiftTyOpCode sk t) pas dsts vs P c clob scrOut s post := by
  have hf : isBitsCmp (shiftTyOpCode sk t) = false := by cases sk <;> rfl
  cases t with
  | bits n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd with
    | vec vd =>
      have hm : (x64Op (shiftTyOpCode sk (.bits n)) (pa, pb, ()) (.vec vd, ()) vh).map
          (fun p => (p.1, p.2, ([] : List (Reg64 × BitVec 64)))) = some (c, clob, scrOut) := by
        rcases hsk with rfl | rfl | rfl <;> exact hc0
      exact finishEmpty_map hargs hdst hvs hwp hf hm
    | gpr rd =>
      have hm : (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
          PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w pq =>
          opShiftScrIns scr w sk pq.1 pq.2 rd).map (fun p => (emitClean p.1, p.2.1, p.2.2)) =
          some (c, clob, scrOut) := by
        rcases hsk with rfl | rfl | rfl <;> exact hc0
      exact opScr_shift_bits_case sk hsk n hm hargs hdst hscr hvs
        (by rcases hsk with rfl | rfl | rfl <;> exact hwp)
  | bool | float _ | pair _ _ =>
    have hm : (x64Op (shiftTyOpCode sk _) pas dsts vh).map
        (fun p => (p.1, p.2, ([] : List (Reg64 × BitVec 64)))) = some (c, clob, scrOut) := by
      rcases hsk with rfl | rfl | rfl <;> exact hc0
    exact finishEmpty_map hargs hdst hvs hwp hf hm

private theorem opScr_not_scr_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [t]} {P : Tup Val [t] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpScr scr (.not t) pas dsts vh = some (c, clob, scrOut))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.not t).wp vs P) :
    OpScrGoal h k (.not t) pas dsts vs P c clob scrOut s post := by
  cases t with
  | float _ | pair _ _ =>
    dsimp only [x64OpScr] at hc0
    obtain ⟨_, _, h0, _⟩ := opt_map_eq3 hc0
    dsimp only [x64Op, emitCleanPair, Option.map, x64OpIns] at h0; cases h0
  | bool | bits _ =>
    dsimp only [x64OpScr] at hc0
    obtain ⟨c0, cl0, h0, hmk⟩ := opt_map_eq3 hc0; cases hmk
    exact opScr_not_case _ h0 hdst hscr hvs hwp

public section

theorem x64Gpr_opScr_spec {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpScr scr code pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    x64Mach.FallsTo x64Gpr.condReads h k c (tupDstGprs dsts ++ x64Scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            x64Gpr.zeroExtOp code pas dsts = true →
            AbiGprHolds (x64Mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            x64Gpr.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk x64Mach x64Gpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s') post := by
  change OpScrGoal h k code pas dsts vs P c clob scrOut s post
  cases code
  case add t => exact opScr_bin_case .add t hc0 hargs hdst hscr hvs hwp
  case sub t => exact opScr_bin_case .sub t hc0 hargs hdst hscr hvs hwp
  case mul t => exact opScr_bin_case .mul t hc0 hargs hdst hscr hvs hwp
  case and t => exact opScr_bin_case .and t hc0 hargs hdst hscr hvs hwp
  case or t => exact opScr_bin_case .or t hc0 hargs hdst hscr hvs hwp
  case xor t => exact opScr_bin_case .xor t hc0 hargs hdst hscr hvs hwp
  case cmp co t m hm => exact opScr_cmp_case co t m hm hc0 hargs hdst hscr hvs hwp
  case select t => exact opScr_select_case t hc0 hargs hdst hscr hvs hwp
  case shl t => exact opScr_shift_case .shl (.inl rfl) t hc0 hargs hdst hscr hvs hwp
  case lshr t => exact opScr_shift_case .lshr (.inr (.inl rfl)) t hc0 hargs hdst hscr hvs hwp
  case ashr t => exact opScr_shift_case .ashr (.inr (.inr rfl)) t hc0 hargs hdst hscr hvs hwp
  case copy t => dsimp only [x64OpScr] at hc0; exact opScr_copy_case false t hc0 hdst hscr hvs hwp
  case declassify t =>
    dsimp only [x64OpScr] at hc0; exact opScr_copy_case true t hc0 hdst hscr hvs hwp
  case bitcast t1 t2 hb =>
    dsimp only [x64OpScr] at hc0; exact opScr_bitcast_case t1 t2 hb hc0 hdst hscr hvs hwp
  case neg t => dsimp only [x64OpScr] at hc0; exact opScr_neg_case t hc0 hdst hscr hvs hwp
  case not t => exact opScr_not_scr_case t hc0 hdst hscr hvs hwp
  case zext m n =>
    dsimp only [x64OpScr] at hc0; exact opScr_ext_case none m n hc0 hdst hscr hvs hwp
  case sext m n =>
    dsimp only [x64OpScr] at hc0; exact opScr_ext_case (some false) m n hc0 hdst hscr hvs hwp
  case trunc m n =>
    dsimp only [x64OpScr] at hc0; exact opScr_ext_case (some true) m n hc0 hdst hscr hvs hwp
  case ofBool n => dsimp only [x64OpScr] at hc0; exact opScr_ofBool_case hc0 hdst hscr hvs hwp
  case bswap t => dsimp only [x64OpScr] at hc0; exact opScr_bswap_case hc0 hdst hscr hvs hwp
  case clz n => exact opScr_bitcnt_case .clz n hc0 hargs hdst hscr hvs hwp
  case cls n => exact opScr_bitcnt_case .cls n hc0 hargs hdst hscr hvs hwp
  case ctz n => exact opScr_bitcnt_case .ctz n hc0 hargs hdst hscr hvs hwp
  case popcnt n => exact opScr_bitcnt_case .popcnt n hc0 hargs hdst hscr hvs hwp
  case rotl t => exact opScr_rot_case false t hc0 hargs hdst hscr hvs hwp
  case rotr t => exact opScr_rot_case true t hc0 hargs hdst hscr hvs hwp
  case fshl n => exact opScr_funnel_case false n hc0 hargs hdst hscr hvs hwp
  case fshr n => exact opScr_funnel_case true n hc0 hargs hdst hscr hvs hwp
  all_goals dsimp only [x64OpScr] at hc0; exact finishEmpty_map hargs hdst hvs hwp rfl hc0

private theorem x64Gpr_opAddrScr_spec {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {sa : Option (ScrAddr Reg64)} {sig rs : List Ty}
    {code : OpCode sig rs} {pas : Tup (PArg Reg64 RegMm CondCode) sig}
    {dsts : Tup (PDst Reg64 RegMm CondCode) rs} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {saOut : Option (ScrAddr Reg64)} {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpAddrScr scr sa code pas dsts vh = some (c, clob, scrOut, saOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (_hsa : ScrAddrOk x64Mach x64Scratch x64Gpr.scrAddrReg? sa s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    x64Mach.FallsTo x64Gpr.condReads h k c (tupDstGprs dsts ++ x64Scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            x64Gpr.zeroExtOp code pas dsts = true →
            AbiGprHolds (x64Mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            x64Gpr.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk x64Mach x64Gpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s' ∧
        ScrAddrOk x64Mach x64Scratch x64Gpr.scrAddrReg? (killScrAddr (tupDstGprs dsts) saOut) s')
      post := by
  unfold x64OpAddrScr at hc0
  obtain ⟨⟨c', cl', s'⟩, h0, hmk⟩ := Option.map_eq_some_iff.mp hc0; cases hmk
  exact fun hinf kont =>
    x64Gpr_opScr_spec h0 hargs hdst hscr hvs hwp hinf
      fun s'' hr hfr => kont s'' ⟨hr.1, hr.2.1, hr.2.2, trivial⟩ hfr

private def AluZeroGoal (h : x64Mach.Host) (k : Nat) {sig : List Ty} (w : Nat)
    (code : OpCode sig [.bits w]) (pas : Tup (PArg Reg64 RegMm CondCode) sig)
    (pd : PDst Reg64 RegMm CondCode (.bits w)) (eqNe : Bool) (c : List Directive)
    (clob : FlagMask) (scrOut : List (Reg64 × BitVec 64)) (saOut : Option (ScrAddr Reg64))
    (P : Tup Val [.bits w] → Prop) (s : MachineData) (post : MachineState → Prop) : Prop :=
  x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
    (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧ x64Mach.PDstHolds s' (.bits w) pd rv ∧
        (∀ rd, w = 32 → pd = .gpr rd →
          x64Gpr.zeroUpper32Op code pas (.gpr rd, ()) = true →
          x64Mach.getGpr s' rd = rv.setWidth 64) ∧
        FlagCmpOk x64Mach x64Gpr s' rv 0#w eqNe) ∧
      x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s' ∧
      ScrAddrOk x64Mach x64Scratch x64Gpr.scrAddrReg? (killScrAddr pd.gprs saOut) s') post

private theorem opAddrScr_aluZero_bin_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (ak : AluBinKind) (hnmul : ak ≠ .mul) {w : Nat}
    {pas : Tup (PArg Reg64 RegMm CondCode) [.bits w, .bits w]} {rd : Reg64}
    {eqNe : Bool} {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg64 × BitVec 64)} {vs : Tup Val [.bits w, .bits w]}
    {P : Tup Val [.bits w] → Prop} {s : MachineData} {post : MachineState → Prop}
    (heq : (ak == .add || ak == .sub) = eqNe) (hcl : clob ≠ FlagMask.none)
    (hc1 : (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) w (pas.1, pas.2.1) fun w' pq =>
        opBinScrIns scr w' ak pq.1 pq.2 rd vh).map (fun p => (emitClean p.1, p.2.1, p.2.2)) =
        some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hrd_sc : rd ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (aluBinOpCode ak w).wp vs P) :
    AluZeroGoal h k w (aluBinOpCode ak w) pas (.gpr rd) eqNe c clob scrOut none P s post := by
  rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
  obtain ⟨ha, hb⟩ := trel2 hvs
  have hwp' : P (ak.eval va vb, ()) := by
    cases ak <;> (
      dsimp only [aluBinOpCode, AluBinKind.eval, OpCode.wp, Ty.hasFloat, lift2] at hwp ⊢; exact hwp)
  obtain ⟨⟨ci, cl', s''⟩, h0, hmk⟩ := Option.map_eq_some_iff.mp hc1; cases hmk; clear hc1
  refine withWidth_elim h0 fun w' hn hw => ?_; clear h0; subst hn
  have hwn := width_bits_cases w'
  dsimp only [AluZeroGoal]
  refine x64_fallsTo_of_wp fun {_} _ =>
    Program.wp.mono (opBinScr_wp (decide (w' = .W32)) w' ak scr
      (fun h => of_decide_eq_true h) hw hrd_sc (arg2_not_sc hargs) hscr ha hb) fun _ hr => ?_
  refine ⟨⟨⟨_, hwp', hr.1.1.1, fun rd' hn heq' _ => by
      cases heq'; have hw32 := width_eq_W32_of_bits hn; subst hw32; exact hr.1.1.2.2.2 rfl rfl, ?_⟩,
    hr.1.1.2.1, hr.2, trivial⟩, hr.1.1.2.2.1⟩
  have hf := hr.1.2 hcl
  cases ak with
  | mul => exact absurd rfl hnmul
  | add | sub => subst heq; exact x64FlagCmpOk_of_zf hf
  | and | or | xor =>
    subst heq; obtain ⟨_, hst⟩ := hf; exact x64FlagCmpOk_of_testFlags hwn hst

private theorem opAddrScr_aluZero_neg_case {h : x64Mach.Host} {k w : Nat}
    {scr : List (Reg64 × BitVec 64)} {pas : Tup (PArg Reg64 RegMm CondCode) [.bits w]}
    {rd : Reg64} {eqNe : Bool} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bits w]} {P : Tup Val [.bits w] → Prop}
    {s : MachineData} {post : MachineState → Prop} (heq : true = eqNe) (hcl : clob ≠ FlagMask.none)
    (hc1 : (x64Op (.neg (.bits w)) pas (.gpr rd, ()) vh).map (fun p => (p.1, p.2, scr)) =
      some (c, clob, scrOut))
    (hrd_sc : rd ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.neg (.bits w)).wp vs P) :
    AluZeroGoal h k w (.neg (.bits w)) pas (.gpr rd) eqNe c clob scrOut none P s post := by
  subst heq
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
  obtain ⟨ci, cl', h0, hmk⟩ := opt_map_eq3 hc1; cases hmk; clear hc1
  dsimp only [x64Op] at h0; obtain ⟨ci0, h0', rfl⟩ := emitCleanPair_eq_some.mp h0; clear h0
  dsimp only [x64OpIns] at h0'
  refine withWidth_elim h0' fun w' hn hw => ?_; clear h0'; subst hn
  dsimp only [OpCode.wp, Ty.hasFloat, lift1] at hwp
  cases pa with
  | vec _ => cases hw
  | imm _ => cases hw; exact absurd rfl hcl
  | gpr rs =>
    cases hw; dsimp only [AluZeroGoal]
    refine x64_fallsTo_of_wp fun {_} _ => ?_
    simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
    refine Program.wp.append (wp_optMovW w' s rd rs ha.2) fun s1 h1 => ?_
    refine x64_wp_step_last (fallsTo_negW_z w' s1 rd) fun _ h2 => ?_
    rcases h2 with ⟨rv, st, hrv, hrvz, hzf, rfl⟩
    exact ⟨⟨⟨-va, hwp, (GprHolds.bits_iff w' _ _).2 (by
      dsimp only [x64Mach, Machine.getGpr]; rw [Reg64s.get64_set64_same, hrv, h1.1]),
        fun rd' hn heq' _ => by
          cases heq'; have hw32 := width_eq_W32_of_bits hn; subst hw32
          rw [Reg64s.get64_set64_same, hrvz rfl, h1.1],
        x64FlagCmpOk_of_zf (by rw [h1.1] at hzf; exact hzf)⟩,
      h1.2.2.1, scrOk_mono hscr (fun r hr => by
        have hne : r ≠ rd := fun h => hrd_sc (h ▸ hr)
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm, h1.2.1 r hne]), trivial⟩,
      x64_frame_of_eq (fun r hr => by
        have hne : r ≠ rd := fun e => hr (e ▸ List.mem_cons_self)
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm, h1.2.1 r hne])
      h1.2.2.2.1 (updFlags_maskAll _ _)⟩

private theorem x64AluZeroOut_elim {w : Nat} {sig : List Ty} {code : OpCode sig [.bits w]}
    {rd : Reg64} {eqNe : Bool} (hfl : x64AluZeroOut w code (.gpr rd) = some eqNe)
    {Q : ∀ {sig}, OpCode sig [.bits w] → Bool → Prop}
    (hbin : ∀ (ak : AluBinKind), ak ≠ .mul → Q (aluBinOpCode ak w) (ak == .add || ak == .sub))
    (hneg : Q (.neg (.bits w)) true) : Q code eqNe := by
  cases code
  case add => cases Option.some.inj hfl; exact hbin .add (by decide)
  case sub => cases Option.some.inj hfl; exact hbin .sub (by decide)
  case and => cases Option.some.inj hfl; exact hbin .and (by decide)
  case or => cases Option.some.inj hfl; exact hbin .or (by decide)
  case xor => cases Option.some.inj hfl; exact hbin .xor (by decide)
  case neg => cases Option.some.inj hfl; exact hneg
  case vmovemask t =>
    cases t <;> exact none_ne_some (show x64AluZeroOut _ _ (.gpr rd) = none from rfl) hfl
  all_goals exact none_ne_some (show x64AluZeroOut w _ (.gpr rd) = none from rfl) hfl

private theorem x64Gpr_opAddrScr_aluZero_spec {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {sa : Option (ScrAddr Reg64)} {sig : List Ty} {w : Nat}
    {code : OpCode sig [.bits w]} {pas : Tup (PArg Reg64 RegMm CondCode) sig}
    {pd : PDst Reg64 RegMm CondCode (.bits w)} {eqNe : Bool} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {saOut : Option (ScrAddr Reg64)} {vs : Tup Val sig} {P : Tup Val [.bits w] → Prop}
    {s : MachineData} {post : MachineState → Prop} (hfl : x64Gpr.aluZeroOut? w code pd = some eqNe)
    (hcl : clob ≠ FlagMask.none)
    (hc0 : x64OpAddrScr scr sa code pas (pd, ()) vh = some (c, clob, scrOut, saOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (_hsa : ScrAddrOk x64Mach x64Scratch x64Gpr.scrAddrReg? sa s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    AluZeroGoal h k w code pas pd eqNe c clob scrOut saOut P s post := by
  unfold x64OpAddrScr at hc0
  obtain ⟨⟨c', cl', s'⟩, hc1, hmk⟩ := Option.map_eq_some_iff.mp hc0; cases hmk; clear hc0
  dsimp only [x64Gpr] at hfl
  cases pd with
  | vec _ => exact none_ne_some (show x64AluZeroOut w code (.vec _) = none from rfl) hfl
  | gpr rd =>
    have hrd_sc : rd ∉ x64Scratch := hdst rd List.mem_cons_self
    refine x64AluZeroOut_elim hfl
      (Q := fun {sig} code eqNe => ∀ pas vs,
        x64OpScr scr code pas (.gpr rd, ()) vh = some (c, clob, scrOut) →
        (∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) → TRel (x64Mach.PArgHolds s) pas vs →
        code.wp vs P → AluZeroGoal h k w code pas (.gpr rd) eqNe c clob scrOut none P s post)
      (fun ak hnmul pas vs hc1 hargs hvs hwp => ?_) (fun pas vs hc1 _ hvs hwp => ?_)
      pas vs hc1 hargs hvs hwp
    · have hm : (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
          PArg Reg64 RegMm CondCode (.bits k)) w (pas.1, pas.2.1) fun w' pq =>
          opBinScrIns scr w' ak pq.1 pq.2 rd vh).map (fun p => (emitClean p.1, p.2.1, p.2.2)) =
          some (c, clob, scrOut) := by
        rcases pas with ⟨_, _, ⟨⟩⟩; cases ak <;> first | exact absurd rfl hnmul | exact hc1
      exact opAddrScr_aluZero_bin_case ak hnmul rfl hcl hm hargs hrd_sc hscr hvs hwp
    · exact opAddrScr_aluZero_neg_case rfl hcl hc1 hrd_sc hscr hvs hwp

private theorem storeScr_noLab_fb {t : Ty} {pa : PArg Reg64 RegMm CondCode t} {a : AddrArg Reg64}
    {c : List Directive} {clob : FlagMask} {scr1 scrOut : List (Reg64 × BitVec 64)}
    (hm : ((x64StoreIns t pa a).map fun p => (emitClean p.1, p.2, scr1)) =
      some (c, clob, scrOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by
  obtain ⟨⟨ci, _⟩, _, hmk⟩ := Option.map_eq_some_iff.mp hm
  rcases Prod.mk.inj hmk with ⟨rfl, _⟩; exact emitClean_noLab ci l

theorem x64Gpr_storeScr_noLab {scr : List (Reg64 × BitVec 64)} {t : Ty}
    {pa : PArg Reg64 RegMm CondCode t} {a : AddrArg Reg64} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    (h : x64StoreScr scr t pa a = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  intro l
  delta x64StoreScr at h
  cases hv : x64AddrValid a with
  | false => rw [hv] at h; cases h
  | true =>
    rw [hv, Bool.not_true, ite_eq_right Bool.false_ne_true] at h
    cases t with
    | bool =>
      cases pa with
      | flag _ => dsimp only at h; cases h; exact emitClean_noLab _ l
      | imm _ | gpr _ | vec _ => exact storeScr_noLab_fb h l
    | bits n =>
      by_cases h64 : n = 64
      · subst h64
        cases pa with
        | imm cv =>
          change (if fitsImm32 cv = true then _ else _) = _ at h
          cases hfit : fitsImm32 cv with
          | true => rw [hfit] at h; cases h; exact emitClean_noLab _ l
          | false => rw [hfit] at h; cases h; exact emitClean_noLab _ l
        | gpr _ | vec _ => exact storeScr_noLab_fb h l
      · delta x64StoreScr.match_3 x64StoreScr._sparseCasesOn_3 at h
        dsimp only at h; rw [dif_neg_p h64] at h; exact storeScr_noLab_fb h l
    | float _ | pair _ _ => exact storeScr_noLab_fb h l

theorem x64Gpr_loadScr_noLab {scr : List (Reg64 × BitVec 64)} {t : Ty} {rd : Reg64}
    {a : AddrArg Reg64} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    (h : x64LoadScr scr t rd a = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  unfold x64LoadScr at h; nolab_auto h

private theorem noLab_of_map_emitClean {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg64 × BitVec 64)}
    {opt : Option (List Instr × FlagMask × List (Reg64 × BitVec 64))}
    (hm : (opt.map fun p => (emitClean p.1, p.2.1, p.2.2)) = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := fun l => by
  obtain ⟨⟨ci, _, _⟩, _, hmk⟩ := Option.map_eq_some_iff.mp hm
  rcases Prod.mk.inj hmk with ⟨rfl, _⟩; exact emitClean_noLab ci l

private theorem noLab_of_map_x64Op {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {f : List Directive × FlagMask → List Directive × FlagMask × List (Reg64 × BitVec 64)}
    (hf : ∀ p, (f p).1 = p.1) (hm : (x64Op code pas dsts vh).map f = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  obtain ⟨⟨c0, cl0⟩, h0, hmk⟩ := Option.map_eq_some_iff.mp hm
  have hc_eq : c0 = c := (hf (c0, cl0)).symm.trans (Prod.mk.inj hmk).1
  subst hc_eq; exact emitCleanPair_noLab h0

private theorem noLab_opScr_bin {scr : List (Reg64 × BitVec 64)} (ak : AluBinKind) (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    (h : x64OpScr scr (aluBinTyOpCode ak t) pas dsts vh = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  cases t with
  | bits _ =>
    rcases pas with ⟨_, _, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd with
    | gpr _ =>
      cases ak <;> (dsimp only [aluBinTyOpCode, x64OpScr] at h; exact noLab_of_map_emitClean h)
    | vec _ =>
      cases ak <;>
        (dsimp only [aluBinTyOpCode, x64OpScr] at h; exact noLab_of_map_x64Op (fun _ => rfl) h)
  | bool | float _ | pair _ _ =>
    cases ak <;>
      (dsimp only [aluBinTyOpCode, x64OpScr] at h; exact noLab_of_map_x64Op (fun _ => rfl) h)

private theorem noLab_opScr_shift {scr : List (Reg64 × BitVec 64)} (sk : ShiftKind)
    (hsk : sk = .shl ∨ sk = .lshr ∨ sk = .ashr) (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    (h : x64OpScr scr (shiftTyOpCode sk t) pas dsts vh = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  cases t with
  | bits _ =>
    rcases pas with ⟨_, _, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd with
    | gpr _ =>
      rcases hsk with rfl | rfl | rfl <;>
        (dsimp only [shiftTyOpCode, x64OpScr] at h; exact noLab_of_map_emitClean h)
    | vec _ =>
      rcases hsk with rfl | rfl | rfl <;>
        (dsimp only [shiftTyOpCode, x64OpScr] at h; exact noLab_of_map_x64Op (fun _ => rfl) h)
  | bool | float _ | pair _ _ =>
    rcases hsk with rfl | rfl | rfl <;>
      (dsimp only [shiftTyOpCode, x64OpScr] at h; exact noLab_of_map_x64Op (fun _ => rfl) h)

private theorem noLab_opScr_cmp {scr : List (Reg64 × BitVec 64)} (co : CmpOp) (t m : Ty)
    (hm : m = t.mask) {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [m]} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    (h : x64OpScr scr (.cmp co t m hm) pas dsts vh = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  cases t with
  | bits _ =>
    rcases pas with ⟨_, _, ⟨⟩⟩; rcases dsts with ⟨_, ⟨⟩⟩
    dsimp only [x64OpScr] at h; exact noLab_of_map_emitClean h
  | bool | float _ | pair _ _ =>
    dsimp only [x64OpScr] at h; exact noLab_of_map_x64Op (fun _ => rfl) h

private theorem noLab_opScr_select {scr : List (Reg64 × BitVec 64)} (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [.bool, t, t]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [t]} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    (h : x64OpScr scr (.select t) pas dsts vh = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  cases t with
  | bits _ =>
    rcases pas with ⟨_, _, _, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd with
    | gpr _ => dsimp only [x64OpScr] at h; exact noLab_of_map_emitClean h
    | vec _ => dsimp only [x64OpScr] at h; exact noLab_of_map_x64Op (fun _ => rfl) h
  | bool | float _ | pair _ _ =>
    dsimp only [x64OpScr] at h; exact noLab_of_map_x64Op (fun _ => rfl) h

theorem x64Gpr_opScr_noLab {scr : List (Reg64 × BitVec 64)} {sig rs : List Ty}
    {code : OpCode sig rs} {pas : Tup (PArg Reg64 RegMm CondCode) sig}
    {dsts : Tup (PDst Reg64 RegMm CondCode) rs} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    (h : x64OpScr scr code pas dsts vh = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  cases code
  case add t => exact noLab_opScr_bin .add t h
  case sub t => exact noLab_opScr_bin .sub t h
  case mul t => exact noLab_opScr_bin .mul t h
  case and t => exact noLab_opScr_bin .and t h
  case or t => exact noLab_opScr_bin .or t h
  case xor t => exact noLab_opScr_bin .xor t h
  case shl t => exact noLab_opScr_shift .shl (.inl rfl) t h
  case lshr t => exact noLab_opScr_shift .lshr (.inr (.inl rfl)) t h
  case ashr t => exact noLab_opScr_shift .ashr (.inr (.inr rfl)) t h
  case cmp co t m hm => exact noLab_opScr_cmp co t m hm h
  case select t => exact noLab_opScr_select t h
  all_goals dsimp only [x64OpScr] at h; exact noLab_of_map_x64Op (fun _ => rfl) h

theorem x64Gpr_opAddrScr_noLab {scr : List (Reg64 × BitVec 64)} {sa : Option (ScrAddr Reg64)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg64 RegMm CondCode) sig}
    {dsts : Tup (PDst Reg64 RegMm CondCode) rs} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {saOut : Option (ScrAddr Reg64)}
    (h : x64OpAddrScr scr sa code pas dsts vh = some (c, clob, scrOut, saOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  unfold x64OpAddrScr at h
  obtain ⟨⟨_, _, _⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
  rcases Prod.mk.inj h2 with ⟨rfl, _⟩; exact x64Gpr_opScr_noLab h1

theorem x64Gpr_cmpMemAddrScr_noLab {scr : List (Reg64 × BitVec 64)} {sa : Option (ScrAddr Reg64)}
    {co : CmpOp} {n : Nat} {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {pd : PDst Reg64 RegMm CondCode .bool} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg64 × BitVec 64)} {saOut : Option (ScrAddr Reg64)}
    (h : x64CmpMemAddrScr scr sa co n a pb pd = some (c, clob, scrOut, saOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  unfold x64CmpMemAddrScr at h; nolab_auto h

theorem x64Gpr_testOpScr_noLab {scr : List (Reg64 × BitVec 64)} {n : Nat} {neg : Bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    (h : x64TestOpScr scr n neg pa pb pd = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  unfold x64TestOpScr at h; nolab_auto h

theorem x64Gpr_testMemScr_noLab {scr : List (Reg64 × BitVec 64)} {n : Nat} {neg : Bool}
    {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {pd : PDst Reg64 RegMm CondCode .bool} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg64 × BitVec 64)}
    (h : x64TestMemScr scr n neg a pb pd = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  unfold x64TestMemScr at h; nolab_auto h

private theorem x64Gpr_testMemZextIdx_core {h : x64Mach.Host} {k n : Nat} {neg : Bool}
    {rb ri : Reg64} {sc : AddrScale} {disp : Int64}
    {pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Directive} {clob : FlagMask} {va : BitVec n} {vb : BitVec 64} {vi : BitVec 32}
    {vb_arg : BitVec n} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64TestMemZextIdx n neg rb ri sc disp pb pd = some (c, clob))
    (hrb : rb ∉ x64Scratch) (_hri : ri ∉ x64Scratch)
    (hpb_ns : ∀ r ∈ pb.gprs, r ∉ x64Scratch) (_hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hvb : GprHolds (x64Mach.getGpr s rb) (.bits 64) vb)
    (hvi : GprHolds (x64Mach.getGpr s ri) (.bits 32) vi) (hlv : loadVal (x64Mach.mem s) (.bits n)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb_arg) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb_arg) 0#n
        x64Mach.PDstHolds s' .bool pd res ∧
        (if neg then CondCode.nz else CondCode.z).interp s'.status = res ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64TestMemZextIdx] at hc0
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hc0; clear hc0
  dsimp only [x64TestMemZextIdxIns] at hci
  by_cases hfit : fitsImm32 disp.toBitVec = true
  · rw [hfit, Bool.not_true, ite_eq_right Bool.false_ne_true] at hci
    obtain ⟨⟨ins, clob'⟩, hins, hmk⟩ := Option.map_eq_some_iff.mp hci; cases hmk; clear hci
    refine x64_fallsTo_of_wp fun {_} _ => ?_
    simp only [emitClean_cons]
    refine x64_wp_step_dir (fallsTo_movlD s .r10 ri) fun _ hs1 => ?_; subst hs1
    let s1 : MachineData :=
      { s with regs := s.regs.set64 .r10 (((s.regs.get64 ri).setWidth 32).setWidth 64) }
    have hr10_ne_rb : .r10 ≠ rb := fun he => hrb (he ▸ mem_x64Scratch_r10)
    have hs1_rb : s1.regs.get64 rb = vb := by
      dsimp only [x64Mach, Machine.getGpr, GprHolds] at hvb; rw [BitVec.setWidth_eq] at hvb
      dsimp only [s1]; rw [Reg64s.get64_set64_of_ne _ .r10 rb _ hr10_ne_rb, hvb.2]
    have hs1_r10 : s1.regs.get64 .r10 = vi.setWidth 64 := by
      have hvi' : (s.regs.get64 ri).setWidth 32 = vi := (GprHolds.bits_iff .W32 _ _).1 hvi
      dsimp only [s1]; rw [Reg64s.get64_set64_same, hvi']
    have hlv1 : loadVal (x64Mach.mem s1) (.bits n)
        ((AddrArg.baseIdxDisp rb .r10 sc disp).eval (x64Mach.getGpr s1)) = some va := by
      dsimp only [AddrArg.eval, x64Mach, Machine.getGpr, Machine.mem]
      rwa [hs1_rb, hs1_r10]
    have hpb1 : x64Mach.PArgHolds s1 (.bits n) pb vb_arg := by
      cases pb with
      | gpr r =>
        have hr10_ne : .r10 ≠ r := fun he => hpb_ns r List.mem_cons_self (he ▸ mem_x64Scratch_r10)
        dsimp only [s1, Machine.PArgHolds, x64Mach, Machine.getGpr] at hpb ⊢
        rwa [Reg64s.get64_set64_of_ne _ .r10 r _ hr10_ne]
      | imm _ | vec _ => exact hpb
    refine Program.wp.mono
      (wp_x64TestMemIns hins (Or.inr ⟨rb, sc, disp, rfl, hfit, hrb⟩) hpb_ns hlv1 hpb1)
      fun s2 h2 => ⟨h2.1, fun r hr => by
        have hr10_ne : .r10 ≠ r := fun he => hr (List.mem_append_right _ (he ▸ mem_x64Scratch_r10))
        exact (h2.2.1 r hr).trans (Reg64s.get64_set64_of_ne _ .r10 r _ hr10_ne),
        h2.2.2.1, h2.2.2.2⟩
  · rw [Bool.eq_false_iff.mpr hfit, Bool.not_false, ite_eq_left rfl] at hci; cases hci

private theorem x64Gpr_testMemZextIdx_spec
    {fn : (w : Nat) → Bool → Reg64 → Reg64 → AddrScale → Int64 →
      PArg Reg64 RegMm CondCode (.bits w) → PDst Reg64 RegMm CondCode .bool →
      Option (List Directive × FlagMask)}
    {h : x64Mach.Host} {k n : Nat} {neg : Bool} {rb ri : Reg64} {sc : AddrScale} {disp : Int64}
    {pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Directive} {clob : FlagMask} {va : BitVec n} {vb : BitVec 64} {vi : BitVec 32}
    {vb_arg : BitVec n} {s : MachineData} {post : MachineState → Prop}
    (hfn : x64Gpr.testMemZextIdx? = some fn) (hc0 : fn n neg rb ri sc disp pb pd = some (c, clob))
    (hrb : rb ∉ x64Scratch) (hri : ri ∉ x64Scratch)
    (hpb_ns : ∀ r ∈ pb.gprs, r ∉ x64Scratch) (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hvb : GprHolds (x64Mach.getGpr s rb) (.bits 64) vb)
    (hvi : GprHolds (x64Mach.getGpr s ri) (.bits 32) vi) (hlv : loadVal (x64Mach.mem s) (.bits n)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb_arg) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' => x64Mach.PDstHolds s' .bool pd
          ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb_arg) 0#n) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  cases hfn
  exact fun hinf kont =>
    x64Gpr_testMemZextIdx_core hc0 hrb hri hpb_ns hdst hvb hvi hlv hpb hinf
      fun s' hr hfr => kont s' ⟨hr.1, hr.2.2⟩ hfr

private theorem x64Gpr_testMemZextIdx_boolFlag_spec (_ : x64Gpr.hasTestFlags = true)
    {fn : (w : Nat) → Bool → Reg64 → Reg64 → AddrScale → Int64 →
      PArg Reg64 RegMm CondCode (.bits w) → PDst Reg64 RegMm CondCode .bool →
      Option (List Directive × FlagMask)}
    {h : x64Mach.Host} {k n : Nat} {neg : Bool} {rb ri : Reg64} {sc : AddrScale} {disp : Int64}
    {pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Directive} {clob : FlagMask} {va : BitVec n} {vb : BitVec 64} {vi : BitVec 32}
    {vb_arg : BitVec n} {cc : CondCode} {s : MachineData} {post : MachineState → Prop}
    (hfn : x64Gpr.testMemZextIdx? = some fn) (_hcl : clob ≠ FlagMask.none)
    (hcc : x64Gpr.condOfCmp? (if neg then .ne else .eq) = some cc)
    (hc0 : fn n neg rb ri sc disp pb pd = some (c, clob))
    (hrb : rb ∉ x64Scratch) (hri : ri ∉ x64Scratch)
    (hpb_ns : ∀ r ∈ pb.gprs, r ∉ x64Scratch) (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hvb : GprHolds (x64Mach.getGpr s rb) (.bits 64) vb)
    (hvi : GprHolds (x64Mach.getGpr s ri) (.bits 32) vi) (hlv : loadVal (x64Mach.mem s) (.bits n)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb_arg) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb_arg) 0#n
        x64Mach.PDstHolds s' .bool pd res ∧ x64Mach.evalCond s' cc = res ∧
          x64Mach.mem s' = x64Mach.mem s) post := by
  cases hfn
  have hcc_eq : cc = if neg then CondCode.nz else CondCode.z := by
    cases neg <;> (
      dsimp only [x64Gpr, Function.comp_apply] at hcc; exact (Option.some.inj hcc).symm)
  subst hcc_eq
  exact x64Gpr_testMemZextIdx_core hc0 hrb hri hpb_ns hdst hvb hvi hlv hpb

/-- Assembled `GprTarget` proof package for `x64Gpr` over `x64Mach` and `x64Scratch`. -/
theorem x64GprSpec : GprTarget x64Mach x64Gpr x64Scratch where
  negCond_reads := x64Gpr_negCond_reads; negCond_eval := x64Gpr_negCond_eval
  clearFlags_spec := x64Gpr_clearFlags_spec; mov_spec := x64Gpr_mov_spec
  movi_spec := x64Gpr_movi_spec
  setcc_spec := x64Gpr_setcc_spec; jmp_spec := x64Gpr_jmp_spec; jcc_spec := x64Gpr_jcc_spec
  jnzGpr_spec := x64Gpr_jnzGpr_spec; op_spec := x64Gpr_op_spec
  load_spec := x64Gpr_load_spec; store_spec := x64Gpr_store_spec
  load_zero32 := fun h0 {_ _ _ _ _ _ s post v} hc hrd ha hlv =>
    x64Gpr_load_zero32 h0 (s := s) (post := post) (v := v) hc hrd ha hlv
  load_zext := fun _ {_ _ _ _ _ _ _ v s post} hc hrd ha hlv =>
    x64Gpr_load_zext (v := v) (s := s) (post := post) hc hrd ha hlv
  op_zero32 := x64Gpr_op_zero32
  testOp_spec := x64Gpr_testOp_spec
  testJcc_spec := x64Gpr_testJcc_spec
  cmpMem_spec := x64Gpr_cmpMem_spec
  testMem_spec := x64Gpr_testMem_spec
  loadSext_spec := x64Gpr_loadSext_spec
  aluMem_spec := x64Gpr_aluMem_spec
  aluMem_zero32 := x64Gpr_aluMem_zero32
  jnzMem_spec := x64Gpr_jnzMem_spec
  rmwMem_spec := x64Gpr_rmwMem_spec
  leaArith_spec := x64Gpr_leaArith_spec
  leaArith_zero32 := x64Gpr_leaArith_zero32
  jnzGprInv_spec := fun hfn => x64Gpr_jnzGprInv_spec hfn
  op_boolFlag_spec := x64Gpr_op_boolFlag_spec
  op_cmpFlags_spec := x64Gpr_op_cmpFlags_spec
  op_aluZero_spec := x64Gpr_op_aluZero_spec
  testOp_boolFlag_spec := x64Gpr_testOp_boolFlag_spec
  testMem_boolFlag_spec := x64Gpr_testMem_boolFlag_spec
  cmpMem_flags_spec := x64Gpr_cmpMem_flags_spec
  moviDeadFlags?_spec := fun hfn => by cases hfn; exact x64Gpr_moviDeadFlags_spec
  op_zext := x64Gpr_op_zext
  storeScr_spec := fun hfn => by cases hfn; exact x64Gpr_storeScr_spec
  loadScr_spec := fun hfn => by cases hfn; exact x64Gpr_loadScr_spec
  opScr_spec := fun hfn => by cases hfn; exact x64Gpr_opScr_spec

/-- Assembled `GprTargetExt` proof package for `x64Gpr` over `x64Mach` and `x64Scratch`. -/
theorem x64GprSpecExt : GprTargetExt x64Mach x64Gpr x64Scratch where
  opAddrScr_spec := fun hfn => by cases hfn; exact x64Gpr_opAddrScr_spec
  opAddrScr_aluZero_spec := fun hfn => by cases hfn; exact x64Gpr_opAddrScr_aluZero_spec
  cmpMemAddrScr_spec := fun hfn => by cases hfn; exact x64Gpr_cmpMemAddrScr_spec
  testMemZextIdx_spec := x64Gpr_testMemZextIdx_spec
  testMemZextIdx_boolFlag_spec := x64Gpr_testMemZextIdx_boolFlag_spec
  testOpScr_spec := fun hfn => by cases hfn; exact x64Gpr_testOpScr_spec
  testMemScr_spec := fun hfn => by cases hfn; exact x64Gpr_testMemScr_spec

end

end LeanQbe.T.Amd64
